/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Product
public import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.Analysis.InnerProductSpace.SesquilinearForm
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Operators on the forms of a type and a level

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, `e` a function on `G_∞(s)` and
`K` a compact open subgroup of `G_f`. Write `π` for the action of `G_f` on bounded automorphic
functions by right translation, and `e_K` for the average over `K`. The average maps forms of type
`e` to forms of type `e` and level `K`, and fixes the latter. So an element `a` of the group algebra
`ℂ[G_f]` acts on the space `𝒜(V, e, K)` of forms of type `e` and level `K` by `e_K ∘ π(a)`. This is
the action of `a` where `π(a)` preserves the level.

The Petersson product over `Γ_V \ G(s)`, when this has finite volume, is a positive definite
hermitian form on `𝒜(V, e, K)`, and `e_K` is self-adjoint for it.

## Main definitions

* `TauCeti.FramedHermitianSpace.levelAverage`: the average `e_K`.
* `TauCeti.FramedHermitianSpace.levelOperator`: the operator `e_K ∘ π(a)` on `𝒜(V, e, K)`.
* `TauCeti.FramedHermitianSpace.formsPetersson`: the Petersson product on `𝒜(V, e, K)`.

## Main results

* `TauCeti.FramedHermitianSpace.levelAverage_apply_mem` and
  `TauCeti.FramedHermitianSpace.levelAverage_apply_of_mem`: `e_K` is a projection of the forms of
  type `e` onto those of level `K`.
* `TauCeti.FramedHermitianSpace.coe_levelOperator_apply_of_mem`: `levelOperator` is the action of
  `a` where this has level `K`.
* `TauCeti.FramedHermitianSpace.peterssonForm_levelAverage`: the Petersson product of a form of type
  `e` and level `K` with `e_K F` is its product with `F`.
* `TauCeti.FramedHermitianSpace.exists_basis_formsOfTypeOfLevel_orthonormal`: a basis of
  `𝒜(V, e, K)` that is orthonormal for the Petersson product.

## Attribution

The positive definite Petersson product on forms is adapted from `New.Space.peterssonCore` in
`src/Lib/Adelic/AutomorphicForms/Basic.lean`, and the use of an orthonormal basis of forms from
`New.Space.volume_mul_trace_eq` in `src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). The second assumes that `π(a)` preserves
`𝒜(V, e, K)`. The average `levelAverage` and the operator `levelOperator` are not in that proof;
they are added here to remove this assumption.
-/

public section

noncomputable section

open MeasureTheory NumberField Representation
open scoped ComplexConjugate

namespace TauCeti.FramedHermitianSpace

open adelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}

section Average

variable (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))

/-- The average `e_K` over a compact open subgroup `K` of `G_f`, on bounded automorphic functions,
for the action of `G_f` by right translation. -/
def levelAverage : V.BoundedAutomorphicFunction →ₗ[ℂ] V.BoundedAutomorphicFunction :=
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  smoothAverage (V.boundedAutomorphicRepresentation.comp K.toSubgroup.subtype)
    (hasUnitProOrder_of_algebra ℚ)

/-- `levelAverage` is the smooth average of the action of `K` by right translation. -/
theorem levelAverage_def [CompactSpace K.toSubgroup] :
    V.levelAverage hK = smoothAverage (V.boundedAutomorphicRepresentation.comp K.toSubgroup.subtype)
      (hasUnitProOrder_of_algebra ℚ) :=
  (rfl)

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)

variable {μ e} in
/-- The average over `K` maps forms of type `e` to forms of type `e` and level `K`. -/
theorem levelAverage_apply_mem {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType μ e) :
    V.levelAverage hK F ∈ V.formsOfTypeOfLevel μ e K := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  let σ : Representation ℂ K.toSubgroup V.BoundedAutomorphicFunction :=
    V.boundedAutomorphicRepresentation.comp K.toSubgroup.subtype
  refine (mem_formsOfTypeOfLevel_iff _ _).2
    ⟨smoothAverage_apply_mem σ (hasUnitProOrder_of_algebra ℚ)
      ((V.formsOfType μ e).res K.toSubgroup.subtype) hF, fun k hk g ↦ ?_⟩
  have h := smoothAverage_apply_mem_invariants σ (hasUnitProOrder_of_algebra ℚ) F ⟨k, hk⟩
  rw [← V.boundedAutomorphicRepresentation_apply k]
  exact congrArg (fun F' : V.BoundedAutomorphicFunction ↦ F' g) h

variable {μ e} in
/-- The average over `K` fixes the forms of type `e` and level `K`. -/
theorem levelAverage_apply_of_mem {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.formsOfTypeOfLevel μ e K) : V.levelAverage hK F = F := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  refine smoothAverage_apply_of_mem_invariants _ (hasUnitProOrder_of_algebra ℚ) fun k ↦ ?_
  ext g
  exact (V.boundedAutomorphicRepresentation_apply k.val F g).trans
    (((mem_formsOfTypeOfLevel_iff _ _).1 hF).2 k.val k.property g)

/-- The operator `e_K ∘ π(a)` on the forms of type `e` and level `K`, for a compact open subgroup
`K` of `G_f` and an element `a` of the group algebra of `G_f`: act by `a` through right translation,
then average over `K`. -/
def levelOperator (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) :
    Module.End ℂ (V.formsOfTypeOfLevel μ e K) :=
  (V.levelAverage hK ∘ₗ V.boundedAutomorphicRepresentation.asAlgebraHom a).restrict fun F hF ↦ by
    -- `π(a)` preserves the subrepresentation of forms of type `e`
    have h := (V.formsOfType μ e).coe_toRepresentation_asAlgebraHom_apply a
      ⟨F, ((mem_formsOfTypeOfLevel_iff _ _).1 hF).1⟩
    exact V.levelAverage_apply_mem hK (h ▸ Subtype.property _)

/-- `levelOperator` averages the action of `a` over `K`. -/
@[simp]
theorem coe_levelOperator_apply (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι))
    (F : V.formsOfTypeOfLevel μ e K) :
    (V.levelOperator hK μ e a F : V.BoundedAutomorphicFunction) =
      V.levelAverage hK (V.boundedAutomorphicRepresentation.asAlgebraHom a F) :=
  (rfl)

/-- Where the action of `a` on a form of type `e` and level `K` has level `K` again, `levelOperator`
is the action of `a`. -/
theorem coe_levelOperator_apply_of_mem {a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)}
    {F : V.formsOfTypeOfLevel μ e K}
    (h : V.boundedAutomorphicRepresentation.asAlgebraHom a F ∈ V.formsOfTypeOfLevel μ e K) :
    (V.levelOperator hK μ e a F : V.BoundedAutomorphicFunction) =
      V.boundedAutomorphicRepresentation.asAlgebraHom a F :=
  V.levelAverage_apply_of_mem hK h

end Average

/-! ### The Petersson product on the forms of a type and a level -/

variable {μ : Measure (infiniteAdelicUnitaryGroup E s)} {e : infiniteAdelicUnitaryGroup E s → ℂ}
  [IsFiniteMeasure (V.rationalPoints.cutoffMeasure (prodHaar E s μ))]

variable (μ) in
/-- The Petersson product over `Γ_V \ G(s)`, of finite volume, on the forms of type `e` and level
`K`. -/
def formsPetersson :
    V.formsOfTypeOfLevel μ e K →ₗ⋆[ℂ] V.formsOfTypeOfLevel μ e K →ₗ[ℂ] ℂ :=
  (V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ))).domRestrict₁₂ _ _

/-- `formsPetersson` is the Petersson product of the underlying functions. -/
@[simp]
theorem formsPetersson_apply (v w : V.formsOfTypeOfLevel μ e K) :
    V.formsPetersson μ v w =
      petersson (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) v.val w.val :=
  peterssonForm_apply v.val w.val

/-- The Petersson product on the forms of type `e` and level `K` is hermitian. -/
theorem isSymm_formsPetersson :
    (V.formsPetersson μ : V.formsOfTypeOfLevel μ e K →ₗ⋆[ℂ] _ →ₗ[ℂ] ℂ).IsSymm :=
  ⟨fun v w ↦ by simpa only [formsPetersson_apply] using conj_petersson _ v.val w.val⟩

variable [μ.IsHaarMeasure]

/-- The rational points act on `G(s)` with an orbit cutoff. -/
private theorem hasOrbitCutoff_count [MeasurableSpace (adelicUnitaryGroup E s)]
    [BorelSpace (adelicUnitaryGroup E s)] :
    HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s) := by
  have : IsClosed (V.rationalPoints : Set (adelicUnitaryGroup E s)) :=
    V.rationalPoints.isClosed_of_discreteTopology
  exact Subgroup.hasOrbitCutoff_of_isClosed _

/-- The Petersson product over `Γ_V \ G(s)`, of finite volume, on the forms of type `e` and level
`K` is positive definite. -/
theorem re_formsPetersson_self_pos (v : V.formsOfTypeOfLevel μ e K) (hv : v ≠ 0) :
    0 < RCLike.re (V.formsPetersson μ v v) := by
  have : Countable V.rationalPoints := V.rationalPoints.countable_of_discreteTopology
  have : MeasurableMul₂ (adelicUnitaryGroup E s) := ContinuousMul.measurableMul₂
  have := V.hasOrbitCutoff_count
  rw [formsPetersson_apply, RCLike.re_to_complex]
  refine (re_petersson_self_nonneg _ _).lt_of_ne' fun h ↦ hv (Subtype.ext ?_)
  rw [petersson_self, Complex.ofReal_re] at h
  exact (peterssonForm_cutoffMeasure_self_eq_zero_iff (μ := prodHaar E s μ) v.val).1
    (by rw [peterssonForm_apply, petersson_self, h, Complex.ofReal_zero])

/-- The Petersson product over `Γ_V \ G(s)`, of finite volume, of a form of type `e` and level `K`
with the average over `K` of a bounded automorphic function `F` is its product with `F`. -/
theorem peterssonForm_levelAverage
    (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) {v : V.BoundedAutomorphicFunction}
    (hv : v ∈ V.formsOfTypeOfLevel μ e K) (F : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) v (V.levelAverage hK F) =
      V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ)) v F := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  have : (prodHaar E s μ).IsMulRightInvariant :=
    V.rationalPoints.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure
  have : Countable V.rationalPoints := V.rationalPoints.countable_of_discreteTopology
  have : MeasurableMul₂ (adelicUnitaryGroup E s) := ContinuousMul.measurableMul₂
  have := V.hasOrbitCutoff_count
  -- the average is self-adjoint, as right translation preserves the Petersson product
  have h := isSelfAdjoint_smoothAverage
    (V.boundedAutomorphicRepresentation.comp K.toSubgroup.subtype) (hasUnitProOrder_of_algebra ℚ)
    (V.peterssonForm (V.rationalPoints.cutoffMeasure (prodHaar E s μ)))
    (fun k F F' ↦ peterssonForm_boundedAutomorphicRepresentation k.val F F') F v
  rw [← V.levelAverage_def hK, V.levelAverage_apply_of_mem hK hv] at h
  exact h

variable (K μ e) in
/-- **Orthonormal bases of forms.** If `Γ_V \ G(s)` has finite volume and the space of forms of type
`e` and level `K` has finite dimension, this space has a basis that is orthonormal for the Petersson
product. -/
theorem exists_basis_formsOfTypeOfLevel_orthonormal
    [FiniteDimensional ℂ (V.formsOfTypeOfLevel μ e K)] :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ (V.formsOfTypeOfLevel μ e K))) ℂ
        (V.formsOfTypeOfLevel μ e K),
      ∀ i j, V.formsPetersson μ (b i) (b j) = if i = j then 1 else 0 :=
  LinearMap.IsSymm.exists_basis_orthonormal (𝕜 := ℂ) (E := V.formsOfTypeOfLevel μ e K)
    (h := V.formsPetersson μ) V.isSymm_formsPetersson V.re_formsPetersson_self_pos

end TauCeti.FramedHermitianSpace
