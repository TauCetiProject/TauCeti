/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Data.Matrix.Countable
import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Automorphic forms on the negative of a hermitian space

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, and `W` one of
signs `-s` such that `g ↦ g⁻` (`TauCeti.adelicUnitaryGroup.negEquiv`), the isomorphism
`G(s) ≃ G(-s)` keeping the matrices, carries the rational points `Γ_V` onto `Γ_W`. The negative
`V⁻` of `V` (`TauCeti.FramedHermitianSpace.neg`) is such a space, by
`TauCeti.FramedHermitianSpace.negEquiv_mem_rationalPoints_neg_iff`. Then `F ↦ F⁻`,
`F⁻(g⁻) = F(g)`, identifies the automorphic functions on `V` with those on `W`. It keeps the
supremum norm, the action of `G_f`, the Petersson product over the quotients by the rational
points, and the forms of a type: forms of type `e` go to forms of type `e⁻`, `e⁻(x⁻) = e(x)`.

As the measures on `G(s)` and `G_∞(s)` are parameters, those on `G(-s)` and `G_∞(-s)` are the
measures carried over along `g ↦ g⁻`.

## Main definitions

* `TauCeti.FramedHermitianSpace.BoundedAutomorphicFunction.negEquiv`: the linear isometry `F ↦ F⁻`
  from the bounded automorphic functions on `V` to those on `W`.
* `TauCeti.FramedHermitianSpace.formsOfTypeNegEquiv`: its restriction to the forms of type `e`,
  and `TauCeti.FramedHermitianSpace.formsOfTypeNegEquivOfEq`: the same onto a space whose signs
  are only equal to `-s`, with the measure and type given up to equality; it commutes with the
  action of `G_f` (`TauCeti.FramedHermitianSpace.formsOfTypeNegEquivOfEq_toRepresentation`).

## Main results

* `TauCeti.adelicUnitaryGroup.infiniteConv_comp_negEquiv_symm`,
  `TauCeti.adelicUnitaryGroup.petersson_comp_negEquiv_symm`: convolution over the real points and
  the Petersson product of functions carried over along `g ↦ g⁻`.
* `TauCeti.FramedHermitianSpace.identDistrib_cutoffMeasure_comp_negEquiv`: integrals over
  `Γ_V \ G(s)` and over `Γ_W \ G(-s)` agree.
* `TauCeti.FramedHermitianSpace.petersson_cutoffMeasure_negEquiv`: `⟨F⁻, F'⁻⟩ = ⟨F, F'⟩` over
  these quotients.
* `FramedHermitianSpace.BoundedAutomorphicFunction.negEquiv_boundedAutomorphicRepresentation`:
  `F ↦ F⁻` commutes with right translation by `G_f`.
* `TauCeti.FramedHermitianSpace.BoundedAutomorphicFunction.negEquiv_mem_formsOfType_iff`: `F⁻` is a
  form of type `e⁻` exactly when `F` is a form of type `e`.

## Attribution

Adapted from `New.Exchange.isForm_neg_iff_and_integral_neg` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` and `New.integral_neg_quotMeasure`,
`New.formNegEquiv`, `New.formNegEquiv_apply_neg` and `New.formNegEquiv_formRep` in
`src/New/Determinant/Chain/TriangleLifts.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the types are the discrete series
kernels and the measures are fixed; here both are parameters.
-/

public section

noncomputable section

open BoundedContinuousFunction MeasureTheory NumberField ProbabilityTheory
open scoped BoundedContinuousFunction ComplexConjugate

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

/-! ### Convolution and the Petersson product -/

namespace adelicUnitaryGroup

/-- **Right convolution over the real points under `G(s) ≃ G(-s)`**: `R(k⁻)F⁻(g⁻) = R(k)F(g)` for
`k⁻(x⁻) = k(x)`, `F⁻(g⁻) = F(g)` and the measure on `G_∞(-s)` carried over from `G_∞(s)`. -/
@[simp]
theorem infiniteConv_comp_negEquiv_symm [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    [MeasurableSpace (infiniteAdelicUnitaryGroup E (-s))]
    [BorelSpace (infiniteAdelicUnitaryGroup E (-s))]
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (F : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E (-s)) :
    infiniteConv (μ.map (infiniteAdelicUnitaryGroup.negEquiv E s))
        (k ∘ (infiniteAdelicUnitaryGroup.negEquiv E s).symm) (F ∘ (negEquiv E s).symm) g =
      infiniteConv μ k F ((negEquiv E s).symm g) := by
  rw [infiniteConv_apply, infiniteConv_apply,
    infiniteAdelicUnitaryGroup.measurableEmbedding_negEquiv.integral_map]
  simp [← negEquiv_ofInfinite]

variable [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  [MeasurableSpace (adelicUnitaryGroup E (-s))] [BorelSpace (adelicUnitaryGroup E (-s))]

/-- **The Petersson product under `G(s) ≃ G(-s)`**: `⟨F⁻, F'⁻⟩ = ⟨F, F'⟩` for `F⁻(g⁻) = F(g)` and
the measure on `G(-s)` carried over from `G(s)`. -/
@[simp]
theorem petersson_comp_negEquiv_symm (ν : Measure (adelicUnitaryGroup E s))
    (F F' : adelicUnitaryGroup E s → ℂ) :
    petersson (ν.map (negEquiv E s)) (F ∘ (negEquiv E s).symm) (F' ∘ (negEquiv E s).symm) =
      petersson ν F F' := by
  simp [petersson_def, measurableEmbedding_negEquiv.integral_map]

end adelicUnitaryGroup

namespace FramedHermitianSpace

variable {V : FramedHermitianSpace E s} {W : FramedHermitianSpace E (-s)}

/-! ### Bounded automorphic functions -/

/-- **Automorphic functions under `G(s) ≃ G(-s)`**: for a space `W` of signs `-s` with the rational
points of `V`, for instance `V⁻`, the isometry `F ↦ F⁻`, `F⁻(g⁻) = F(g)`, from the bounded
automorphic functions on `V` to those on `W`. -/
def BoundedAutomorphicFunction.negEquiv
    (hW : ∀ g, adelicUnitaryGroup.negEquiv E s g ∈ W.rationalPoints ↔ g ∈ V.rationalPoints) :
    V.BoundedAutomorphicFunction ≃ₗᵢ[ℂ] W.BoundedAutomorphicFunction where
  toFun F := ⟨F.val.compContinuous ⟨_, map_continuous (adelicUnitaryGroup.negEquiv E s).symm⟩, by
    obtain ⟨K, hK⟩ := F.exists_openSubgroup
    refine (W.mem_boundedAutomorphicFunctions_iff _).2 ⟨fun γ hγ g ↦ ?_, K, fun k hk g ↦ ?_⟩
    · obtain ⟨γ, rfl⟩ := (adelicUnitaryGroup.negEquiv E s).surjective γ
      simpa using F.rationalPoint_mul ((hW γ).1 hγ) _
    · simpa using hK k hk _⟩
  invFun F := ⟨F.val.compContinuous ⟨_, map_continuous (adelicUnitaryGroup.negEquiv E s)⟩, by
    obtain ⟨K, hK⟩ := F.exists_openSubgroup
    refine (V.mem_boundedAutomorphicFunctions_iff _).2 ⟨fun γ hγ g ↦ ?_, K, fun k hk g ↦ ?_⟩
    · simpa using F.rationalPoint_mul ((hW γ).2 hγ) _
    · simpa using hK k hk _⟩
  map_add' F F' := by ext; simp
  map_smul' c F := by ext; simp
  left_inv F := by ext; simp
  right_inv F := by ext; simp
  norm_map' F := by
    refine le_antisymm (BoundedContinuousFunction.norm_compContinuous_le _ _)
      ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun g ↦ ?_)
    simpa using (F.val.compContinuous
      ⟨_, map_continuous (adelicUnitaryGroup.negEquiv E s).symm⟩).norm_coe_le_norm
        (adelicUnitaryGroup.negEquiv E s g)

section

variable (hW : ∀ g, adelicUnitaryGroup.negEquiv E s g ∈ W.rationalPoints ↔ g ∈ V.rationalPoints)

/-- The function of `F⁻` is `g⁻ ↦ F(g)`. -/
@[simp]
theorem BoundedAutomorphicFunction.coe_negEquiv (F : V.BoundedAutomorphicFunction) :
    ⇑(BoundedAutomorphicFunction.negEquiv hW F) = F ∘ (adelicUnitaryGroup.negEquiv E s).symm :=
  (rfl)

/-- The inverse of `F ↦ F⁻` is `F ↦ (g ↦ F(g⁻))`. -/
@[simp]
theorem BoundedAutomorphicFunction.coe_negEquiv_symm (F : W.BoundedAutomorphicFunction) :
    ⇑((BoundedAutomorphicFunction.negEquiv hW).symm F) = F ∘ adelicUnitaryGroup.negEquiv E s :=
  (rfl)

/-- `F ↦ F⁻` commutes with right translation by `G_f`. -/
theorem BoundedAutomorphicFunction.negEquiv_boundedAutomorphicRepresentation
    (k : finiteAdelicUnitaryGroup E ι) (F : V.BoundedAutomorphicFunction) :
    BoundedAutomorphicFunction.negEquiv hW (V.boundedAutomorphicRepresentation k F) =
      W.boundedAutomorphicRepresentation k (BoundedAutomorphicFunction.negEquiv hW F) := by
  ext g
  simp

end

/-! ### The quotient measure -/

section Quotient

variable [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  [MeasurableSpace (adelicUnitaryGroup E (-s))] [BorelSpace (adelicUnitaryGroup E (-s))]

/-- **Integration over `Γ_V \ G(s)` and `Γ_W \ G(-s)`**, for a space `W` of signs `-s` with the
rational points of `V`: a measurable `Γ_W`-invariant `F` on `G(-s)` has the same distribution as
`g ↦ F(g⁻)`, for the quotient measures of `μ` and of the measure carried over from `μ`. -/
theorem identDistrib_cutoffMeasure_comp_negEquiv
    (hW : ∀ g, adelicUnitaryGroup.negEquiv E s g ∈ W.rationalPoints ↔ g ∈ V.rationalPoints)
    {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    {Z : Type*} [MeasurableSpace Z] {F : adelicUnitaryGroup E (-s) → Z} (hF : Measurable F)
    (hF_inv : ∀ γ ∈ W.rationalPoints, ∀ g, F (γ * g) = F g) :
    IdentDistrib (F ∘ adelicUnitaryGroup.negEquiv E s) F (V.rationalPoints.cutoffMeasure μ)
      (W.rationalPoints.cutoffMeasure (μ.map (adelicUnitaryGroup.negEquiv E s))) := by
  have : MeasurableMul₂ (adelicUnitaryGroup E s) := ContinuousMul.measurableMul₂
  have : MeasurableMul₂ (adelicUnitaryGroup E (-s)) := ContinuousMul.measurableMul₂
  have : MeasurableSMul₂ V.rationalPoints (adelicUnitaryGroup E s) :=
    ⟨measurable_fst.subtypeVal.mul measurable_snd⟩
  have : MeasurableSMul₂ W.rationalPoints (adelicUnitaryGroup E (-s)) :=
    ⟨measurable_fst.subtypeVal.mul measurable_snd⟩
  have : Countable V.rationalPoints := V.rationalPoints_def ▸ Set.countable_range _
  have : MeasurableInv V.rationalPoints := ⟨measurable_of_countable _⟩
  -- `γ ↦ γ⁻` is a bijection `Γ_V ≃ Γ_W`, so it carries counting measure to counting measure.
  let σ : V.rationalPoints ≃ W.rationalPoints :=
    (adelicUnitaryGroup.negEquiv E s).toEquiv.subtypeEquiv fun g ↦ (hW g).symm
  have : Countable W.rationalPoints := σ.symm.injective.countable
  let σm : V.rationalPoints ≃ᵐ W.rationalPoints :=
    ⟨σ, measurable_of_countable _, measurable_of_countable _⟩
  have hσ : MeasurePreserving σm (Measure.count : Measure V.rationalPoints) Measure.count :=
    σ.measurePreserving_count
  let T : adelicUnitaryGroup E s ≃ᵐ adelicUnitaryGroup E (-s) :=
    (adelicUnitaryGroup.negEquiv E s).toHomeomorph.toMeasurableEquiv
  -- `T` and `σm` are `g ↦ g⁻`, and the rational points act by left multiplication.
  have hT (γ : V.rationalPoints) (g : adelicUnitaryGroup E s) : T (γ • g) = σm γ • T g := by
    simp [T, σm, σ, Subgroup.smul_def]
  have : HasOrbitCutoff (Measure.count : Measure W.rationalPoints) (adelicUnitaryGroup E (-s)) :=
    hσ.map_eq ▸ ((Measure.isOrbitCutoff_orbitCutoff _).map σm.measurable T hT).hasOrbitCutoff
  exact identDistrib_cutoffMeasure_comp hσ (T.measurable.measurePreserving μ) hT hF
    fun γ g ↦ hF_inv γ γ.property g

/-- The quotient of `G(-s)` by `Γ_W` has finite volume if that of `G(s)` by `Γ_V` has, for a space
`W` of signs `-s` with the rational points of `V`. -/
theorem isFiniteMeasure_cutoffMeasure_map_negEquiv
    (hW : ∀ g, adelicUnitaryGroup.negEquiv E s g ∈ W.rationalPoints ↔ g ∈ V.rationalPoints)
    {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)] :
    IsFiniteMeasure
      (W.rationalPoints.cutoffMeasure (μ.map (adelicUnitaryGroup.negEquiv E s))) := by
  have h := (identDistrib_cutoffMeasure_comp_negEquiv hW (μ := μ)
    (measurable_const (a := (1 : ENNReal))) fun _ _ _ ↦ rfl).lintegral_eq
  refine ⟨?_⟩
  simp only [Function.comp_def, lintegral_const, one_mul] at h
  exact h ▸ measure_lt_top _ _

/-- **The Petersson product under `F ↦ F⁻`**: `⟨F⁻, F'⁻⟩ = ⟨F, F'⟩` for bounded automorphic `F` and
`F'` on `V`, over the quotients `Γ_W \ G(-s)` and `Γ_V \ G(s)`. -/
theorem petersson_cutoffMeasure_negEquiv
    (hW : ∀ g, adelicUnitaryGroup.negEquiv E s g ∈ W.rationalPoints ↔ g ∈ V.rationalPoints)
    {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    (F F' : V.BoundedAutomorphicFunction) :
    adelicUnitaryGroup.petersson
        (W.rationalPoints.cutoffMeasure (μ.map (adelicUnitaryGroup.negEquiv E s)))
        (BoundedAutomorphicFunction.negEquiv hW F) (BoundedAutomorphicFunction.negEquiv hW F') =
      adelicUnitaryGroup.petersson (V.rationalPoints.cutoffMeasure μ) F F' := by
  set P := BoundedAutomorphicFunction.negEquiv hW F with hP
  set P' := BoundedAutomorphicFunction.negEquiv hW F' with hP'
  rw [adelicUnitaryGroup.petersson_def, adelicUnitaryGroup.petersson_def,
    ← (identDistrib_cutoffMeasure_comp_negEquiv hW (μ := μ)
      (by fun_prop : Measurable fun g ↦ conj (P g) * P' g) fun γ hγ g ↦ by
        rw [P.rationalPoint_mul hγ, P'.rationalPoint_mul hγ]).integral_eq]
  simp [hP, hP']

end Quotient

/-! ### Forms of a type -/

section FormsOfType

variable (hW : ∀ g, adelicUnitaryGroup.negEquiv E s g ∈ W.rationalPoints ↔ g ∈ V.rationalPoints)
variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E (-s))]
  [BorelSpace (infiniteAdelicUnitaryGroup E (-s))]
  {μ : Measure (infiniteAdelicUnitaryGroup E s)} {e : infiniteAdelicUnitaryGroup E s → ℂ}

/-- **Forms under `G(s) ≃ G(-s)`**: `F⁻` is a form of type `e⁻` on `W` exactly when `F` is a form
of type `e` on `V`, where `e⁻(x⁻) = e(x)`. -/
theorem BoundedAutomorphicFunction.negEquiv_mem_formsOfType_iff
    (F : V.BoundedAutomorphicFunction) :
    BoundedAutomorphicFunction.negEquiv hW F ∈
        W.formsOfType (μ.map (infiniteAdelicUnitaryGroup.negEquiv E s))
          (e ∘ (infiniteAdelicUnitaryGroup.negEquiv E s).symm) ↔
      F ∈ V.formsOfType μ e := by
  have he : Integrable (e ∘ (infiniteAdelicUnitaryGroup.negEquiv E s).symm)
      (μ.map (infiniteAdelicUnitaryGroup.negEquiv E s)) ↔ Integrable e μ := by
    simp [infiniteAdelicUnitaryGroup.measurableEmbedding_negEquiv.integrable_map_iff,
      Function.comp_def]
  simp only [mem_formsOfType_iff, he, coe_negEquiv,
    adelicUnitaryGroup.infiniteConv_comp_negEquiv_symm, Function.comp_apply,
    (adelicUnitaryGroup.negEquiv E s).symm.surjective.forall]

variable (μ e) in
/-- **Forms of a type under `G(s) ≃ G(-s)`**: the linear isomorphism `F ↦ F⁻`, `F⁻(g⁻) = F(g)`, from
the forms of type `e` on `V` to the forms of type `e⁻` on `W`, where `e⁻(x⁻) = e(x)`. -/
def formsOfTypeNegEquiv :
    (V.formsOfType μ e).toSubmodule ≃ₗ[ℂ]
      (W.formsOfType (μ.map (infiniteAdelicUnitaryGroup.negEquiv E s))
        (e ∘ (infiniteAdelicUnitaryGroup.negEquiv E s).symm)).toSubmodule :=
  (BoundedAutomorphicFunction.negEquiv hW).toLinearEquiv.ofSubmodules _ _ <| by
    ext F
    obtain ⟨F, rfl⟩ := (BoundedAutomorphicFunction.negEquiv hW).surjective F
    simp [-mem_formsOfType_iff, BoundedAutomorphicFunction.negEquiv_mem_formsOfType_iff]

/-- The bounded automorphic function underlying `formsOfTypeNegEquiv hW μ e F` is `F⁻`. -/
@[simp]
theorem coe_formsOfTypeNegEquiv (F : (V.formsOfType μ e).toSubmodule) :
    (formsOfTypeNegEquiv hW μ e F).val = BoundedAutomorphicFunction.negEquiv hW F.val :=
  (rfl)

/-- The bounded automorphic function underlying the inverse image of a form `F` of type `e⁻` on `W`
is `g ↦ F(g⁻)`. -/
@[simp]
theorem coe_formsOfTypeNegEquiv_symm
    (F : (W.formsOfType (μ.map (infiniteAdelicUnitaryGroup.negEquiv E s))
      (e ∘ (infiniteAdelicUnitaryGroup.negEquiv E s).symm)).toSubmodule) :
    ((formsOfTypeNegEquiv hW μ e).symm F).val =
      (BoundedAutomorphicFunction.negEquiv hW).symm F.val :=
  (rfl)

/-- On forms of a type, `F ↦ F⁻` commutes with right translation by `G_f`. -/
theorem formsOfTypeNegEquiv_toRepresentation (k : finiteAdelicUnitaryGroup E ι)
    (F : (V.formsOfType μ e).toSubmodule) :
    formsOfTypeNegEquiv hW μ e ((V.formsOfType μ e).toRepresentation k F) =
      (W.formsOfType _ _).toRepresentation k (formsOfTypeNegEquiv hW μ e F) :=
  Subtype.ext <| by
    simp only [coe_formsOfTypeNegEquiv, Subrepresentation.coe_toRepresentation_apply,
      BoundedAutomorphicFunction.negEquiv_boundedAutomorphicRepresentation]

end FormsOfType

/-! ### Forms of a type onto signs equal to `-s` -/

section FormsOfTypeOfEq

variable {s' : ι → ℤˣ} {W' : FramedHermitianSpace E s'}
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s')]
  [BorelSpace (infiniteAdelicUnitaryGroup E s')]

/-- **Forms of a type under `G(s) ≃ G(s')` for `s' = -s`**: `formsOfTypeNegEquiv`, for a space
`W'` whose signs are only equal to `-s`, and a measure and a type on `G_∞(s')` equal to the
images of those on `G_∞(s)`. -/
def formsOfTypeNegEquivOfEq (hs : s' = -s)
    (hW : ∀ g, adelicUnitaryGroup.negEquivOfEq hs g ∈ W'.rationalPoints ↔ g ∈ V.rationalPoints)
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    {μ' : Measure (infiniteAdelicUnitaryGroup E s')} {e' : infiniteAdelicUnitaryGroup E s' → ℂ}
    (hμ : μ' = μ.map (infiniteAdelicUnitaryGroup.negEquivOfEq hs))
    (he : e' = e ∘ (infiniteAdelicUnitaryGroup.negEquivOfEq hs).symm) :
    (V.formsOfType μ e).toSubmodule ≃ₗ[ℂ] (W'.formsOfType μ' e').toSubmodule := by
  subst hs
  exact (formsOfTypeNegEquiv (fun g ↦ adelicUnitaryGroup.negEquivOfEq_rfl (E := E) (s := s) ▸ hW g)
    μ e).trans (LinearEquiv.ofEq _ _ (by rw [hμ, he, infiniteAdelicUnitaryGroup.negEquivOfEq_rfl]))

/-- Along `rfl`, `formsOfTypeNegEquivOfEq` is `formsOfTypeNegEquiv` followed by the identification
of the forms for the equal measures and types. -/
private theorem formsOfTypeNegEquivOfEq_rfl {W'' : FramedHermitianSpace E (-s)}
    [MeasurableSpace (infiniteAdelicUnitaryGroup E (-s))]
    [BorelSpace (infiniteAdelicUnitaryGroup E (-s))]
    (hW : ∀ g, adelicUnitaryGroup.negEquivOfEq (rfl : -s = -s) g ∈ W''.rationalPoints ↔
      g ∈ V.rationalPoints)
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    {μ' : Measure (infiniteAdelicUnitaryGroup E (-s))}
    {e' : infiniteAdelicUnitaryGroup E (-s) → ℂ}
    (hμ : μ' = μ.map (infiniteAdelicUnitaryGroup.negEquivOfEq rfl))
    (he : e' = e ∘ (infiniteAdelicUnitaryGroup.negEquivOfEq rfl).symm) :
    formsOfTypeNegEquivOfEq rfl hW μ e hμ he =
      (formsOfTypeNegEquiv (fun g ↦ adelicUnitaryGroup.negEquivOfEq_rfl (E := E) (s := s) ▸ hW g)
        μ e).trans
        (LinearEquiv.ofEq _ _ (by rw [hμ, he, infiniteAdelicUnitaryGroup.negEquivOfEq_rfl])) :=
  rfl

/-- The form `F⁻` takes at `g⁻` the value of `F` at `g`. -/
@[simp]
theorem formsOfTypeNegEquivOfEq_apply (hs : s' = -s)
    (hW : ∀ g, adelicUnitaryGroup.negEquivOfEq hs g ∈ W'.rationalPoints ↔ g ∈ V.rationalPoints)
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    {μ' : Measure (infiniteAdelicUnitaryGroup E s')} {e' : infiniteAdelicUnitaryGroup E s' → ℂ}
    (hμ : μ' = μ.map (infiniteAdelicUnitaryGroup.negEquivOfEq hs))
    (he : e' = e ∘ (infiniteAdelicUnitaryGroup.negEquivOfEq hs).symm)
    (F : (V.formsOfType μ e).toSubmodule) (g : adelicUnitaryGroup E s) :
    (formsOfTypeNegEquivOfEq hs hW μ e hμ he F).val (adelicUnitaryGroup.negEquivOfEq hs g) =
      F.val g := by
  subst hs
  rw [formsOfTypeNegEquivOfEq_rfl, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  simp only [adelicUnitaryGroup.negEquivOfEq_rfl]
  rw [coe_formsOfTypeNegEquiv, BoundedAutomorphicFunction.coe_negEquiv, Function.comp_apply,
    ContinuousMulEquiv.symm_apply_apply]

/-- The inverse of `F ↦ F⁻` takes at `g` the value of `F` at `g⁻`. -/
@[simp]
theorem formsOfTypeNegEquivOfEq_symm_apply (hs : s' = -s)
    (hW : ∀ g, adelicUnitaryGroup.negEquivOfEq hs g ∈ W'.rationalPoints ↔ g ∈ V.rationalPoints)
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    {μ' : Measure (infiniteAdelicUnitaryGroup E s')} {e' : infiniteAdelicUnitaryGroup E s' → ℂ}
    (hμ : μ' = μ.map (infiniteAdelicUnitaryGroup.negEquivOfEq hs))
    (he : e' = e ∘ (infiniteAdelicUnitaryGroup.negEquivOfEq hs).symm)
    (F : (W'.formsOfType μ' e').toSubmodule) (g : adelicUnitaryGroup E s) :
    ((formsOfTypeNegEquivOfEq hs hW μ e hμ he).symm F).val g =
      F.val (adelicUnitaryGroup.negEquivOfEq hs g) := by
  rw [← formsOfTypeNegEquivOfEq_apply hs hW μ e hμ he, LinearEquiv.apply_symm_apply]

/-- On forms of a type, `F ↦ F⁻` onto signs `s' = -s` commutes with right translation by `G_f`. -/
theorem formsOfTypeNegEquivOfEq_toRepresentation (hs : s' = -s)
    (hW : ∀ g, adelicUnitaryGroup.negEquivOfEq hs g ∈ W'.rationalPoints ↔ g ∈ V.rationalPoints)
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    {μ' : Measure (infiniteAdelicUnitaryGroup E s')} {e' : infiniteAdelicUnitaryGroup E s' → ℂ}
    (hμ : μ' = μ.map (infiniteAdelicUnitaryGroup.negEquivOfEq hs))
    (he : e' = e ∘ (infiniteAdelicUnitaryGroup.negEquivOfEq hs).symm)
    (k : finiteAdelicUnitaryGroup E ι) (F : (V.formsOfType μ e).toSubmodule) :
    formsOfTypeNegEquivOfEq hs hW μ e hμ he ((V.formsOfType μ e).toRepresentation k F) =
      (W'.formsOfType μ' e').toRepresentation k (formsOfTypeNegEquivOfEq hs hW μ e hμ he F) := by
  subst hs
  rw [formsOfTypeNegEquivOfEq_rfl, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    formsOfTypeNegEquiv_toRepresentation]
  exact Subtype.ext (by simp only [LinearEquiv.coe_ofEq_apply,
    Subrepresentation.coe_toRepresentation_apply])

end FormsOfTypeOfEq

end FramedHermitianSpace

end TauCeti
