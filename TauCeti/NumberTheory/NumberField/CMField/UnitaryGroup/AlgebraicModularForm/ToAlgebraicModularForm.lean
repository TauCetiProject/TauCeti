/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Reconstruction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# Forms of a type as algebraic modular forms

At compact infinity, let `π` be a finite-dimensional, strongly continuous, irreducible unitary
representation of the archimedean unitary group `H` and `v` a unit vector. Take the kernel
`e(z) = d ⟪v, π(z) v⟫` (`d` the dimension of `π`) and the Haar probability measure on `H`. A form of
type `e` and open level `K` is the scalar coefficient with `v` of a unique algebraic modular form of
level `K` (`coefficient_convolution_eq_iff_existsUnique_algebraicModularForm`). This file makes the
assignment a linear map, and a linear equivalence when `K` has finitely many rational classes, so
that scalar coefficients of forms are bounded.

## Main definitions

* `TauCeti.FramedHermitianSpace.scalarCoefficient`: the scalar coefficients `φ ↦ φ_v` of algebraic
  modular forms of level `K`, as a linear map.
* `TauCeti.FramedHermitianSpace.toAlgebraicModularForm`: the linear map from forms of type `e` and
  level `K` to algebraic modular forms of level `K`.
* `TauCeti.FramedHermitianSpace.boundedScalarCoefficient`: the scalar coefficient of an algebraic
  modular form, as a bounded automorphic function, when `K` has finitely many rational classes.
* `TauCeti.FramedHermitianSpace.formsOfTypeOfLevelEquivAlgebraicModularForms`: the map
  `toAlgebraicModularForm` as a linear equivalence, when `K` has finitely many rational classes.

## Main results

* `TauCeti.FramedHermitianSpace.scalarCoefficient_injective`: scalar coefficients with a nonzero
  vector determine an algebraic modular form.
* `TauCeti.FramedHermitianSpace.isAutomorphicFunction_scalarCoefficient`,
  `TauCeti.FramedHermitianSpace.scalarCoefficient_mul_ofFinite`: scalar coefficients of forms of
  level `K` are automorphic and right invariant under `K`.
* `TauCeti.FramedHermitianSpace.scalarCoefficient_toAlgebraicModularForm`: the scalar coefficient
  with `v` of `toAlgebraicModularForm F` is `F`.
* `TauCeti.FramedHermitianSpace.val_toAlgebraicModularForm`: `toAlgebraicModularForm F` is the
  reconstruction of `F`.
* `TauCeti.FramedHermitianSpace.toAlgebraicModularForm_injective`: `toAlgebraicModularForm` is
  injective.
* `TauCeti.FramedHermitianSpace.boundedScalarCoefficient_mem_formsOfTypeOfLevel`,
  `TauCeti.FramedHermitianSpace.toAlgebraicModularForm_surjective`: the scalar coefficient of an
  algebraic modular form of level `K` is a form of type `e` and level `K`, so
  `toAlgebraicModularForm` is onto.

## Provenance

This is `New.Space.toAlgForm` in `Lib/Adelic/AutomorphicForms/AutomorphicAsAlgebraic.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh) (Apache 2.0, Copyright
2026 Anthropic, PBC), here obtained from the existence and uniqueness of the reconstruction.
-/

public section

noncomputable section

open MeasureTheory Module NumberField Representation
open scoped InnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (V : FramedHermitianSpace E s) (π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E s) W)
  (v : W)

local notation "H" => infiniteAdelicUnitaryGroup E s
local notation "Gf" => finiteAdelicUnitaryGroup E ι
local notation "G" => adelicUnitaryGroup E s

/-- The **scalar coefficients** `φ ↦ φ_v` with a vector `v` of the algebraic modular forms of level
`K`: `φ_v(g) = ⟪v, π(g_∞)⁻¹ φ(g_f)⟫`. -/
def scalarCoefficient (K : Subgroup Gf) :
    V.algebraicModularFormsOfLevel π.toRepresentation K 1 →ₗ[ℂ] G → ℂ :=
  adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap ∘ₗ
    (coindV V.finiteRationalEmbedding (V.coefficientRep π.toRepresentation)).subtype ∘ₗ
      (V.algebraicModularFormsOfLevel π.toRepresentation K 1).subtype

/-- `φ_v` is the adelic function of the values of `φ` for the linear form `⟪v, ·⟫`. -/
theorem scalarCoefficient_apply (K : Subgroup Gf)
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K 1) :
    V.scalarCoefficient π v K φ =
      adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ.val.val := by
  simp [scalarCoefficient]

variable {V π v}

/-- For an irreducible unitary `π` and a nonzero vector `v`, the scalar coefficients with `v`
determine an algebraic modular form. -/
theorem scalarCoefficient_injective (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation) (hv : v ≠ 0) (K : Subgroup Gf) :
    Function.Injective (V.scalarCoefficient π v K) := fun φ ψ h ↦
  Subtype.ext (Subtype.ext (π.adelicFunction_innerSL_injective (hi := hi) hu hv
    (by simpa only [scalarCoefficient_apply] using h)))

/-- The scalar coefficients of an algebraic modular form of level `K` are right invariant under
`K`: `φ_v(g (1, k)) = φ_v(g)` for `k ∈ K`. -/
theorem scalarCoefficient_mul_ofFinite (K : Subgroup Gf)
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K 1) {k : Gf} (hk : k ∈ K) (g : G) :
    V.scalarCoefficient π v K φ (g * adelicUnitaryGroup.ofFinite E s k) =
      V.scalarCoefficient π v K φ g := by
  have hφk : (fun h ↦ φ.val.val (h * k)) = φ.val.val := funext fun h ↦ by
    simpa using ((V.mem_algebraicModularFormsOfLevel_iff _).1 φ.property).2 ⟨k, hk⟩ h
  rw [scalarCoefficient_apply, adelicFunction_mul_ofFinite, hφk]

/-- For a strongly continuous `π`, the scalar coefficients of an algebraic modular form are
automorphic: continuous and left invariant under the rational points. -/
theorem isAutomorphicFunction_scalarCoefficient (hπ : ∀ w, Continuous fun z ↦ π z w)
    (K : Subgroup Gf) (φ : V.algebraicModularFormsOfLevel π.toRepresentation K 1) :
    V.IsAutomorphicFunction (V.scalarCoefficient π v K φ) := by
  rw [scalarCoefficient_apply]
  exact V.isAutomorphicFunction_adelicFunction (fun w ↦ by
    simpa [ContRepresentation.toRepresentation_apply] using continuous_const.inner (hπ w))
    ((V.mem_algebraicModularFormsOfLevel_iff _).1 φ.property).1

/-- For a level with finitely many rational classes, the scalar coefficients of an algebraic
modular form are bounded: by unitarity their norm at `g` is at most `‖v‖` times that of the value at
the representative of the class of `g_f`. -/
theorem exists_norm_scalarCoefficient_le (hu : π.IsUnitary) (K : Subgroup Gf)
    [Finite (DoubleCoset.Quotient (V.finiteRationalPoints : Set Gf) (K : Set Gf))]
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K 1) :
    ∃ C, ∀ g, ‖V.scalarCoefficient π v K φ g‖ ≤ C := by
  have := Fintype.ofFinite
    (DoubleCoset.Quotient (V.finiteRationalPoints : Set Gf) (K : Set Gf))
  refine ⟨‖v‖ * ∑ q : DoubleCoset.Quotient (V.finiteRationalPoints : Set Gf) (K : Set Gf),
    ‖φ.val.val (Quotient.out q)‖, fun g ↦ ?_⟩
  rw [scalarCoefficient_apply, π.adelicFunction_innerSL_apply hu]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hu.norm_map, V.apply_eq_coefficientRep_classRationalPart π.toRepresentation
    K DoubleCoset.out_eq' φ.property, coefficientRep_apply,
    ContRepresentation.toRepresentation_apply, hu.norm_map]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun q : DoubleCoset.Quotient (V.finiteRationalPoints : Set Gf) (K : Set Gf) ↦
      ‖φ.val.val (Quotient.out q)‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg v)

section Bounded

variable (v) (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
  (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
  [Finite (DoubleCoset.Quotient
    (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    ((K : Subgroup (finiteAdelicUnitaryGroup E ι)) : Set (finiteAdelicUnitaryGroup E ι)))]

/-- The scalar coefficient with `v` of an algebraic modular form of a level with finitely many
rational classes, as a bounded automorphic function. -/
def boundedScalarCoefficient
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    V.BoundedAutomorphicFunction :=
  .ofFunction V (V.scalarCoefficient π v K φ)
    (isAutomorphicFunction_scalarCoefficient hπ K φ).continuous
    (exists_norm_scalarCoefficient_le hu K φ).choose
    (exists_norm_scalarCoefficient_le hu K φ).choose_spec
    (fun _ hγ ↦ (isAutomorphicFunction_scalarCoefficient hπ K φ).rationalPoint_mul hγ) K
    fun _ hk g ↦ scalarCoefficient_mul_ofFinite K.toSubgroup φ (OpenSubgroup.mem_toSubgroup.2 hk) g

/-- The function of `boundedScalarCoefficient v hπ hu K φ` is the scalar coefficient `φ_v`. -/
@[simp]
theorem coe_boundedScalarCoefficient
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    ⇑(boundedScalarCoefficient v hπ hu K φ) = V.scalarCoefficient π v K φ := by
  rw [boundedScalarCoefficient, BoundedAutomorphicFunction.coe_ofFunction,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

end Bounded

variable [CompactSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]

/-- A form of type `d ⟪v, π(·) v⟫` for the Haar probability measure is fixed by the coefficient
convolution of `π.adelicReconstruction`. -/
theorem mul_integral_inner_mul_eq_of_mem_formsOfType (hπv : Continuous fun z ↦ π z v)
    {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.formsOfType (haarProb H) fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) (g : G) :
    (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * adelicUnitaryGroup.ofInfinite E s z)
      ∂haarProb H) = F g := by
  have hcont : Continuous fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ :=
    continuous_const.mul (continuous_const.inner hπv)
  have h := (mem_formsOfType_iff F).1 hF hcont.integrable_of_compactSpace g
  rw [adelicUnitaryGroup.infiniteConv_apply] at h
  simpa only [mul_assoc, integral_const_mul] using h

variable [FiniteDimensional ℂ W] (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
  (hi : Representation.IsIrreducible π.toRepresentation) (hv : ‖v‖ = 1)
  (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))

include hπ hu hi hv in
/-- A form of type `d ⟪v, π(·) v⟫` and open level `K` is the scalar coefficient with `v` of a
unique algebraic modular form of level `K`. -/
theorem existsUnique_scalarCoefficient_eq
    (F : V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K) :
    ∃! φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1,
      V.scalarCoefficient π v K φ = F.val := by
  simp only [scalarCoefficient_apply]
  obtain ⟨hF, hK⟩ := (mem_formsOfTypeOfLevel_iff _ _).1 F.property
  exact (coefficient_convolution_eq_iff_existsUnique_algebraicModularForm V π hπ hu hi hv
    (fun g ↦ adelicUnitaryGroup.integrable_comp_mul_ofInfinite F.val.val _)
    (fun γ hγ g ↦ F.val.rationalPoint_mul hγ g) K hK).1
    (mul_integral_inner_mul_eq_of_mem_formsOfType (hπ v) hF)

/-- **Forms of a type as algebraic modular forms.** At compact infinity, for a strongly continuous,
irreducible unitary `π`, a unit vector `v` and an open level `K`, the linear map sending a form `F`
of type `d ⟪v, π(·) v⟫` (Haar probability measure) and level `K` to the unique algebraic modular
form of level `K` whose scalar coefficient with `v` is `F`. -/
def toAlgebraicModularForm :
    V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K →ₗ[ℂ]
      V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1 where
  toFun F := (existsUnique_scalarCoefficient_eq hπ hu hi hv K F).exists.choose
  map_add' F F' := scalarCoefficient_injective hu hi
    (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)) _ (by
      rw [map_add, (existsUnique_scalarCoefficient_eq hπ hu hi hv K _).exists.choose_spec,
        (existsUnique_scalarCoefficient_eq hπ hu hi hv K _).exists.choose_spec,
        (existsUnique_scalarCoefficient_eq hπ hu hi hv K _).exists.choose_spec]
      exact funext fun g ↦ by simp)
  map_smul' c F := scalarCoefficient_injective hu hi
    (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)) _ (by
      rw [map_smul, (existsUnique_scalarCoefficient_eq hπ hu hi hv K _).exists.choose_spec,
        (existsUnique_scalarCoefficient_eq hπ hu hi hv K _).exists.choose_spec]
      exact funext fun g ↦ by simp)

/-- The scalar coefficient with `v` of `toAlgebraicModularForm F` is `F`. -/
@[simp]
theorem scalarCoefficient_toAlgebraicModularForm
    (F : V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K) :
    V.scalarCoefficient π v K (toAlgebraicModularForm hπ hu hi hv K F) = F.val :=
  (existsUnique_scalarCoefficient_eq hπ hu hi hv K F).exists.choose_spec

/-- `toAlgebraicModularForm F` is the reconstruction of `F` from its values on archimedean
slices. -/
theorem val_toAlgebraicModularForm
    (F : V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K) :
    (toAlgebraicModularForm hπ hu hi hv K F).val.val = π.adelicReconstruction v F.val := by
  rw [← scalarCoefficient_toAlgebraicModularForm hπ hu hi hv K F, scalarCoefficient_apply,
    π.adelicReconstruction_adelicFunction hπ hu hi hv]

/-- `toAlgebraicModularForm` is injective. -/
theorem toAlgebraicModularForm_injective :
    Function.Injective (toAlgebraicModularForm (V := V) hπ hu hi hv K) :=
  fun F F' h ↦ Subtype.ext (Subtype.ext (by
    have h' := congrArg (V.scalarCoefficient π v K) h
    rw [scalarCoefficient_toAlgebraicModularForm, scalarCoefficient_toAlgebraicModularForm] at h'
    exact BoundedContinuousFunction.ext (congrFun h')))

/-! ### Algebraic modular forms as forms of a type -/

section Surjective

variable [Finite (DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  ((K : Subgroup (finiteAdelicUnitaryGroup E ι)) : Set (finiteAdelicUnitaryGroup E ι)))]

include hi hv in
/-- The scalar coefficient of an algebraic modular form of level `K` is a form of type
`d ⟪v, π(·) v⟫` and level `K`. -/
theorem boundedScalarCoefficient_mem_formsOfTypeOfLevel
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    boundedScalarCoefficient v hπ hu K φ ∈
      V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K := by
  set F := boundedScalarCoefficient v hπ hu K φ
  have hlevel : ∀ k ∈ K, ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g := fun k hk g ↦ by
    simpa only [F, coe_boundedScalarCoefficient] using
      scalarCoefficient_mul_ofFinite K.toSubgroup φ (OpenSubgroup.mem_toSubgroup.2 hk) g
  have hfix := (coefficient_convolution_eq_iff_existsUnique_algebraicModularForm V π hπ hu hi hv
    (fun g ↦ adelicUnitaryGroup.integrable_comp_mul_ofInfinite F.val _)
    (fun γ hγ g ↦ F.rationalPoint_mul hγ g) K hlevel).2
    ⟨φ, by simp [F, scalarCoefficient_apply], fun ψ hψ ↦
      scalarCoefficient_injective hu hi (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)) _
        (by simpa [F, scalarCoefficient_apply] using hψ)⟩
  refine (mem_formsOfTypeOfLevel_iff _ _).2 ⟨(mem_formsOfType_iff _).2 fun _ g ↦ ?_, hlevel⟩
  rw [adelicUnitaryGroup.infiniteConv_apply]
  simpa only [mul_assoc, integral_const_mul] using hfix g

/-- `toAlgebraicModularForm` sends the scalar coefficient of an algebraic modular form back to
the form. -/
@[simp]
theorem toAlgebraicModularForm_boundedScalarCoefficient
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    toAlgebraicModularForm hπ hu hi hv K
      ⟨_, boundedScalarCoefficient_mem_formsOfTypeOfLevel hπ hu hi hv K φ⟩ = φ :=
  scalarCoefficient_injective hu hi (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)) _
    ((scalarCoefficient_toAlgebraicModularForm hπ hu hi hv K _).trans
      (coe_boundedScalarCoefficient v hπ hu K φ))

/-- For a level with finitely many rational classes, `toAlgebraicModularForm` is onto. -/
theorem toAlgebraicModularForm_surjective :
    Function.Surjective (toAlgebraicModularForm (V := V) hπ hu hi hv K) :=
  fun φ ↦ ⟨_, toAlgebraicModularForm_boundedScalarCoefficient hπ hu hi hv K φ⟩

/-- **Forms of a type are algebraic modular forms.** At compact infinity, for a level `K` with
finitely many rational classes, `toAlgebraicModularForm` is a linear equivalence between the
forms of type `d ⟪v, π(·) v⟫` and level `K` and the algebraic modular forms of level `K`. -/
def formsOfTypeOfLevelEquivAlgebraicModularForms :
    V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K ≃ₗ[ℂ]
      V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1 :=
  .ofBijective (toAlgebraicModularForm hπ hu hi hv K)
    ⟨toAlgebraicModularForm_injective hπ hu hi hv K,
      toAlgebraicModularForm_surjective hπ hu hi hv K⟩

/-- `formsOfTypeOfLevelEquivAlgebraicModularForms` is `toAlgebraicModularForm` as a function. -/
@[simp]
theorem formsOfTypeOfLevelEquivAlgebraicModularForms_apply
    (F : V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K) :
    formsOfTypeOfLevelEquivAlgebraicModularForms hπ hu hi hv K F =
      toAlgebraicModularForm hπ hu hi hv K F :=
  LinearEquiv.ofBijective_apply _ _

/-- The inverse of `formsOfTypeOfLevelEquivAlgebraicModularForms` sends an algebraic modular
form to its scalar coefficient with `v`. -/
@[simp]
theorem formsOfTypeOfLevelEquivAlgebraicModularForms_symm_apply
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    (formsOfTypeOfLevelEquivAlgebraicModularForms hπ hu hi hv K).symm φ =
      ⟨boundedScalarCoefficient v hπ hu K φ,
        boundedScalarCoefficient_mem_formsOfTypeOfLevel hπ hu hi hv K φ⟩ := by
  rw [LinearEquiv.symm_apply_eq, formsOfTypeOfLevelEquivAlgebraicModularForms_apply,
    toAlgebraicModularForm_boundedScalarCoefficient]

end Surjective

end TauCeti.FramedHermitianSpace
