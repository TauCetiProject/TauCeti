/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Reconstruction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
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

* `TauCeti.FramedHermitianSpace.coefficientMap`: the scalar coefficients `φ ↦ φ_v` of algebraic
  modular forms of level `K`, as a linear map.
* `TauCeti.FramedHermitianSpace.toAlgForm`: the linear map from forms of type `e` and level `K` to
  algebraic modular forms of level `K`.
* `TauCeti.FramedHermitianSpace.coefficientFunction`: the scalar coefficient of an algebraic modular
  form, as a bounded automorphic function, when `K` has finitely many rational classes.
* `TauCeti.FramedHermitianSpace.algFormEquiv`: `toAlgForm` as a linear equivalence, when `K` has
  finitely many rational classes.

## Main results

* `TauCeti.FramedHermitianSpace.coefficientMap_injective`: scalar coefficients with a nonzero vector
  determine an algebraic modular form.
* `TauCeti.FramedHermitianSpace.coefficientMap_toAlgForm`: the scalar coefficient with `v` of
  `toAlgForm F` is `F`.
* `TauCeti.FramedHermitianSpace.val_toAlgForm`: `toAlgForm F` is the reconstruction of `F`.
* `TauCeti.FramedHermitianSpace.toAlgForm_injective`: `toAlgForm` is injective.
* `TauCeti.FramedHermitianSpace.coefficientFunction_mem_formsOfTypeOfLevel`,
  `TauCeti.FramedHermitianSpace.toAlgForm_surjective`: the scalar coefficient of an algebraic
  modular form of level `K` is a form of type `e` and level `K`, so `toAlgForm` is onto.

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
def coefficientMap (K : Subgroup Gf) :
    V.algebraicModularFormsOfLevel π.toRepresentation K 1 →ₗ[ℂ] G → ℂ :=
  adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap ∘ₗ
    (coindV V.finiteRationalEmbedding (V.coefficientRep π.toRepresentation)).subtype ∘ₗ
      (V.algebraicModularFormsOfLevel π.toRepresentation K 1).subtype

/-- `φ_v` is the adelic function of the values of `φ` for the linear form `⟪v, ·⟫`. -/
theorem coefficientMap_apply (K : Subgroup Gf)
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K 1) :
    V.coefficientMap π v K φ =
      adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ.val.val := by
  simp [coefficientMap]

variable {V π v}

/-- For an irreducible unitary `π` and a nonzero vector `v`, the scalar coefficients with `v`
determine an algebraic modular form. -/
theorem coefficientMap_injective (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation) (hv : v ≠ 0) (K : Subgroup Gf) :
    Function.Injective (V.coefficientMap π v K) := fun φ ψ h ↦
  Subtype.ext (Subtype.ext (π.adelicFunction_innerSL_injective (hi := hi) hu hv
    (by simpa only [coefficientMap_apply] using h)))

variable [CompactSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]

/-- A form of type `d ⟪v, π(·) v⟫` for the Haar probability measure is fixed by the coefficient
convolution of `π.adelicReconstruction`. -/
theorem mul_integral_inner_mul_eq_of_mem_formsOfType (hπ : ∀ w, Continuous fun z ↦ π z w)
    {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.formsOfType (haarProb H) fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) (g : G) :
    (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * adelicUnitaryGroup.ofInfinite E s z)
      ∂haarProb H) = F g := by
  have hcont : Continuous fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ :=
    continuous_const.mul (continuous_const.inner (hπ v))
  have h := (mem_formsOfType_iff F).1 hF
    (hcont.integrable_of_hasCompactSupport (.of_compactSpace _)) g
  rw [adelicUnitaryGroup.infiniteConv_apply] at h
  simpa only [mul_assoc, integral_const_mul] using h

/-- A bounded automorphic function is integrable on each archimedean slice. -/
theorem integrable_comp_ofFinite_mul_ofInfinite (F : V.BoundedAutomorphicFunction) (g : Gf) :
    Integrable (fun z ↦ F (adelicUnitaryGroup.ofFinite E s g * adelicUnitaryGroup.ofInfinite E s z))
      (haarProb H) :=
  (F.continuous.comp (continuous_const.mul (adelicUnitaryGroup.continuous_ofInfinite s))
    ).integrable_of_hasCompactSupport (.of_compactSpace _)

variable [FiniteDimensional ℂ W] (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
  (hi : Representation.IsIrreducible π.toRepresentation) (hv : ‖v‖ = 1)
  (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))

include hπ hu hi hv in
/-- A form of type `d ⟪v, π(·) v⟫` and open level `K` is the scalar coefficient with `v` of a
unique algebraic modular form of level `K`. -/
theorem existsUnique_coefficientMap_eq
    (F : V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K) :
    ∃! φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1,
      V.coefficientMap π v K φ = F.val := by
  simp only [coefficientMap_apply]
  obtain ⟨hF, hK⟩ := (mem_formsOfTypeOfLevel_iff _ _).1 F.property
  exact (coefficient_convolution_eq_iff_existsUnique_algebraicModularForm V π hπ hu hi hv
    (integrable_comp_ofFinite_mul_ofInfinite F.val) (fun γ hγ g ↦ F.val.rationalPoint_mul hγ g) K
    hK).1 (mul_integral_inner_mul_eq_of_mem_formsOfType hπ hF)

/-- **Forms of a type as algebraic modular forms.** At compact infinity, for a strongly continuous,
irreducible unitary `π`, a unit vector `v` and an open level `K`, the linear map sending a form `F`
of type `d ⟪v, π(·) v⟫` (Haar probability measure) and level `K` to the unique algebraic modular
form of level `K` whose scalar coefficient with `v` is `F`. -/
def toAlgForm :
    V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K →ₗ[ℂ]
      V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1 where
  toFun F := (existsUnique_coefficientMap_eq hπ hu hi hv K F).exists.choose
  map_add' F F' := coefficientMap_injective hu hi (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)) _
    (by
      rw [map_add, (existsUnique_coefficientMap_eq hπ hu hi hv K _).exists.choose_spec,
        (existsUnique_coefficientMap_eq hπ hu hi hv K _).exists.choose_spec,
        (existsUnique_coefficientMap_eq hπ hu hi hv K _).exists.choose_spec]
      exact funext fun g ↦ by simp)
  map_smul' c F := coefficientMap_injective hu hi (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)) _
    (by
      rw [map_smul, (existsUnique_coefficientMap_eq hπ hu hi hv K _).exists.choose_spec,
        (existsUnique_coefficientMap_eq hπ hu hi hv K _).exists.choose_spec]
      exact funext fun g ↦ by simp)

/-- The scalar coefficient with `v` of `toAlgForm F` is `F`. -/
theorem coefficientMap_toAlgForm
    (F : V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K) :
    V.coefficientMap π v K (toAlgForm hπ hu hi hv K F) = F.val :=
  (existsUnique_coefficientMap_eq hπ hu hi hv K F).exists.choose_spec

/-- `toAlgForm F` is the reconstruction of `F` from its values on archimedean slices. -/
theorem val_toAlgForm
    (F : V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K) :
    (toAlgForm hπ hu hi hv K F).val.val = π.adelicReconstruction v F.val := by
  rw [← coefficientMap_toAlgForm hπ hu hi hv K F, coefficientMap_apply,
    π.adelicReconstruction_adelicFunction hπ hu hi hv]

/-- `toAlgForm` is injective. -/
theorem toAlgForm_injective : Function.Injective (toAlgForm (V := V) hπ hu hi hv K) :=
  fun F F' h ↦ Subtype.ext (Subtype.ext (by
    have h' := congrArg (V.coefficientMap π v K) h
    rw [coefficientMap_toAlgForm, coefficientMap_toAlgForm] at h'
    exact BoundedContinuousFunction.ext (congrFun h')))

omit [CompactSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [FiniteDimensional ℂ W] in
include hπ in
/-- The scalar coefficients of an algebraic modular form are continuous. -/
theorem continuous_coefficientMap
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    Continuous (V.coefficientMap π v K φ) := by
  rw [coefficientMap_apply]
  exact continuous_adelicFunction _ _ (fun w ↦ by
    simpa [ContRepresentation.toRepresentation_apply] using continuous_const.inner (hπ w))
    (V.isLocallyConstant_val_of_mem_algebraicModularForms _
      ((V.mem_algebraicModularFormsOfLevel_iff _).1 φ.property).1)

/-! ### Algebraic modular forms as forms of a type -/

section Surjective

variable [Finite (DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  ((K : Subgroup (finiteAdelicUnitaryGroup E ι)) : Set (finiteAdelicUnitaryGroup E ι)))]

omit [CompactSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [FiniteDimensional ℂ W] in
include hu hv in
/-- For a level with finitely many rational classes, the scalar coefficients of an algebraic
modular form are bounded: by unitarity their norm at `g` is at most that of the value at the
representative of the class of `g_f`. -/
theorem exists_norm_coefficientMap_le
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    ∃ C, ∀ g, ‖V.coefficientMap π v K φ g‖ ≤ C := by
  have := Fintype.ofFinite (DoubleCoset.Quotient
    (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    ((K : Subgroup (finiteAdelicUnitaryGroup E ι)) : Set (finiteAdelicUnitaryGroup E ι)))
  refine ⟨∑ q : DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      ((K : Subgroup (finiteAdelicUnitaryGroup E ι)) : Set (finiteAdelicUnitaryGroup E ι)),
      ‖φ.val.val (Quotient.out q)‖, fun g ↦ ?_⟩
  rw [coefficientMap_apply, π.adelicFunction_innerSL_apply hu]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hu.norm_map, hv, one_mul, V.apply_eq_coefficientRep_classRationalPart π.toRepresentation
    K.toSubgroup DoubleCoset.out_eq' φ.property, coefficientRep_apply,
    ContRepresentation.toRepresentation_apply, hu.norm_map]
  exact Finset.single_le_sum (f := fun q : DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      ((K : Subgroup (finiteAdelicUnitaryGroup E ι)) : Set (finiteAdelicUnitaryGroup E ι)) ↦
      ‖φ.val.val (Quotient.out q)‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ _)

/-- The scalar coefficient with `v` of an algebraic modular form of a level with finitely many
rational classes, as a bounded automorphic function. -/
def coefficientFunction (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    V.BoundedAutomorphicFunction :=
  ⟨.ofNormedAddCommGroup _ (continuous_coefficientMap hπ K φ)
      (exists_norm_coefficientMap_le hu hv K φ).choose
      (exists_norm_coefficientMap_le hu hv K φ).choose_spec, by
    refine (V.mem_boundedAutomorphicFunctions_iff _).2 ⟨fun γ hγ g ↦ ?_, ⟨K, fun k hk g ↦ ?_⟩⟩
    · simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, coefficientMap_apply]
        using adelicFunction_rationalPoint_mul _ _ φ.val.property hγ g
    · have hφk : (fun h ↦ φ.val.val (h * k)) = φ.val.val := funext fun h ↦ by
        simpa using ((V.mem_algebraicModularFormsOfLevel_iff _).1 φ.property).2 ⟨k, hk⟩ h
      simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, coefficientMap_apply,
        adelicFunction_mul_ofFinite, hφk]⟩

omit [CompactSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [FiniteDimensional ℂ W] in
@[simp]
theorem coe_coefficientFunction
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    ⇑(coefficientFunction hπ hu hv K φ) = V.coefficientMap π v K φ := by
  ext g
  simp [coefficientFunction]

include hi in
/-- The scalar coefficient of an algebraic modular form of level `K` is a form of type
`d ⟪v, π(·) v⟫` and level `K`. -/
theorem coefficientFunction_mem_formsOfTypeOfLevel
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    coefficientFunction hπ hu hv K φ ∈
      V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K := by
  set F := coefficientFunction hπ hu hv K φ
  have hlevel : ∀ k ∈ K, ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g := by
    intro k hk g
    have hφk : (fun h ↦ φ.val.val (h * k)) = φ.val.val := funext fun h ↦ by
      simpa using ((V.mem_algebraicModularFormsOfLevel_iff _).1 φ.property).2 ⟨k, hk⟩ h
    simp only [F, coe_coefficientFunction, coefficientMap_apply, adelicFunction_mul_ofFinite, hφk]
  have hfix := (coefficient_convolution_eq_iff_existsUnique_algebraicModularForm V π hπ hu hi hv
    (integrable_comp_ofFinite_mul_ofInfinite F) (fun γ hγ g ↦ F.rationalPoint_mul hγ g) K
    hlevel).2 ⟨φ, by simp [F, coefficientMap_apply], fun ψ hψ ↦
      coefficientMap_injective hu hi (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)) _
        (by simpa [F, coefficientMap_apply] using hψ)⟩
  refine (mem_formsOfTypeOfLevel_iff _ _).2 ⟨(mem_formsOfType_iff _).2 fun _ g ↦ ?_, hlevel⟩
  rw [adelicUnitaryGroup.infiniteConv_apply]
  simpa only [mul_assoc, integral_const_mul] using hfix g

/-- `toAlgForm` sends the scalar coefficient of an algebraic modular form back to the form. -/
theorem toAlgForm_coefficientFunction
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    toAlgForm hπ hu hi hv K ⟨_, coefficientFunction_mem_formsOfTypeOfLevel hπ hu hi hv K φ⟩ = φ :=
  coefficientMap_injective hu hi (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)) _
    (coefficientMap_toAlgForm hπ hu hi hv K _)

/-- For a level with finitely many rational classes, `toAlgForm` is onto. -/
theorem toAlgForm_surjective : Function.Surjective (toAlgForm (V := V) hπ hu hi hv K) :=
  fun φ ↦ ⟨_, toAlgForm_coefficientFunction hπ hu hi hv K φ⟩

/-- **Forms of a type are algebraic modular forms.** At compact infinity, for a level `K` with
finitely many rational classes, `toAlgForm` is a linear equivalence between the forms of type
`d ⟪v, π(·) v⟫` and level `K` and the algebraic modular forms of level `K`. -/
def algFormEquiv :
    V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K ≃ₗ[ℂ]
      V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1 :=
  .ofBijective (toAlgForm hπ hu hi hv K)
    ⟨toAlgForm_injective hπ hu hi hv K, toAlgForm_surjective hπ hu hi hv K⟩

@[simp]
theorem algFormEquiv_apply
    (F : V.formsOfTypeOfLevel (haarProb H) (fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ) K) :
    algFormEquiv hπ hu hi hv K F = toAlgForm hπ hu hi hv K F :=
  LinearEquiv.ofBijective_apply _ _

end Surjective

end TauCeti.FramedHermitianSpace
