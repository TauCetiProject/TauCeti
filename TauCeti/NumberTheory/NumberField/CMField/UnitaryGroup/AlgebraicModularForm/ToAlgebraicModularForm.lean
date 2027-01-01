/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Reconstruction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Group.FiniteType
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# Forms of a type as algebraic modular forms

At compact infinity, let `π` be a finite-dimensional, strongly continuous, irreducible unitary
representation of the archimedean unitary group `H` and `v` a unit vector. Take the kernel
`e(z) = d ⟪v, π(z) v⟫` (`d` the dimension of `π`) and the Haar probability measure on `H`. Every
form of type `e` is the scalar coefficient with `v` of a unique algebraic modular form, of the same
levels (`coefficient_convolution_eq_iff_existsUnique_algebraicModularForm`). This file makes the
assignment a linear map, and a linear equivalence when `G_f ⧸ Γ_{V,f}` is compact; at a level `K`
it restricts to the forms of level `K`, and it is a linear equivalence there when `K` has finitely
many rational classes, so that scalar coefficients of forms are bounded.

## Main definitions

* `TauCeti.FramedHermitianSpace.scalarCoefficient`: the scalar coefficients `φ ↦ φ_v` of algebraic
  modular forms, as a linear map.
* `TauCeti.FramedHermitianSpace.toAlgebraicModularForm`: the linear map from forms of type `e` to
  algebraic modular forms, and `toAlgebraicModularFormOfLevel`, its restriction to level `K`.
* `TauCeti.FramedHermitianSpace.boundedScalarCoefficient`,
  `TauCeti.FramedHermitianSpace.boundedScalarCoefficientOfLevel`: scalar coefficients as bounded
  automorphic functions, when `G_f ⧸ Γ_{V,f}` is compact, respectively when `K` has finitely many
  rational classes.
* `TauCeti.FramedHermitianSpace.formsOfTypeEquivAlgebraicModularForms`,
  `TauCeti.FramedHermitianSpace.formsOfTypeOfLevelEquivAlgebraicModularForms`: the two maps as
  linear equivalences.

## Main results

* `TauCeti.FramedHermitianSpace.scalarCoefficient_injective`: scalar coefficients with a nonzero
  vector determine an algebraic modular form.
* `TauCeti.FramedHermitianSpace.isAutomorphicFunction_scalarCoefficient`,
  `TauCeti.FramedHermitianSpace.scalarCoefficient_mul_ofFinite`: scalar coefficients are
  automorphic, and right invariant under the level of the form.
* `TauCeti.FramedHermitianSpace.scalarCoefficient_toAlgebraicModularForm`,
  `TauCeti.FramedHermitianSpace.val_toAlgebraicModularForm`: the scalar coefficient with `v` of
  `toAlgebraicModularForm F` is `F`, and `toAlgebraicModularForm F` is the reconstruction of `F`.
* `TauCeti.FramedHermitianSpace.toAlgebraicModularForm_eq_iff`: the reconstruction of `F` equals
  an algebraic modular form precisely when `F` is its scalar coefficient with `v`.
* `TauCeti.FramedHermitianSpace.toAlgebraicModularForm_mem_algebraicModularFormsOfLevel`: forms of
  level `K` go to algebraic modular forms of level `K`.
* `TauCeti.FramedHermitianSpace.mem_formsOfType_of_coe_eq_scalarCoefficient`: a bounded function
  that is the scalar coefficient of an algebraic modular form is a form of type `e`.

## Provenance

This is `New.Space.toAlgForm` in `Lib/Adelic/AutomorphicForms/AutomorphicAsAlgebraic.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh) (Apache 2.0, Copyright
2026 Anthropic, PBC), here obtained from the existence and uniqueness of the reconstruction. The
equivalences `TauCeti.FramedHermitianSpace.formsOfTypeEquivAlgebraicModularForms` and
`TauCeti.FramedHermitianSpace.formsOfTypeOfLevelEquivAlgebraicModularForms` follow
`New.Space.algFormEquiv` in the same file.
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
local notation "𝒜" => Subrepresentation.toSubmodule (V.algebraicModularForms π.toRepresentation)
local notation "levelInclusion" =>
  Submodule.inclusion (V.algebraicModularFormsOfLevel_le_algebraicModularForms π.toRepresentation 1)
local notation "Classes" => DoubleCoset.Quotient (V.finiteRationalPoints : Set Gf)

/-- The **scalar coefficients** `φ ↦ φ_v` with a vector `v` of the algebraic modular forms:
`φ_v(g) = ⟪v, π(g_∞)⁻¹ φ(g_f)⟫`. -/
def scalarCoefficient : 𝒜 →ₗ[ℂ] G → ℂ :=
  adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap ∘ₗ
    (coindV V.finiteRationalEmbedding (V.coefficientRep π.toRepresentation)).subtype ∘ₗ
      Submodule.subtype 𝒜

/-- `φ_v` is the adelic function of the values of `φ` for the linear form `⟪v, ·⟫`. -/
theorem scalarCoefficient_apply (φ : 𝒜) :
    V.scalarCoefficient π v φ =
      adelicFunction π.toRepresentation (innerSL ℂ v).toLinearMap φ.val.val := by
  simp [scalarCoefficient]

variable {V π v}

/-- For an irreducible unitary `π` and a nonzero vector `v`, the scalar coefficients with `v`
determine an algebraic modular form. -/
theorem scalarCoefficient_injective (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation) (hv : v ≠ 0) :
    Function.Injective (V.scalarCoefficient π v) := fun φ ψ h ↦
  Subtype.ext (Subtype.ext (π.adelicFunction_innerSL_injective (hi := hi) hu hv
    (by simpa only [scalarCoefficient_apply] using h)))

/-- The scalar coefficients of a form of level `(K, 1)` are right invariant under `K`:
`φ_v(g (1, k)) = φ_v(g)` for `k ∈ K`. -/
theorem scalarCoefficient_mul_ofFinite {K : Subgroup Gf} {φ : 𝒜}
    (hφ : φ.val ∈ V.algebraicModularFormsOfLevel π.toRepresentation K 1) {k : Gf} (hk : k ∈ K)
    (g : G) :
    V.scalarCoefficient π v φ (g * adelicUnitaryGroup.ofFinite E s k) =
      V.scalarCoefficient π v φ g := by
  have hφk : (fun h ↦ φ.val.val (h * k)) = φ.val.val := funext fun h ↦ by
    simpa using ((V.mem_algebraicModularFormsOfLevel_iff _).1 hφ).2 ⟨k, hk⟩ h
  rw [scalarCoefficient_apply, adelicFunction_mul_ofFinite, hφk]

/-- For a strongly continuous `π`, the scalar coefficients of an algebraic modular form are
automorphic: continuous and left invariant under the rational points. -/
theorem isAutomorphicFunction_scalarCoefficient (hπ : ∀ w, Continuous fun z ↦ π z w) (φ : 𝒜) :
    V.IsAutomorphicFunction (V.scalarCoefficient π v φ) := by
  rw [scalarCoefficient_apply]
  exact V.isAutomorphicFunction_adelicFunction (fun w ↦ by
    simpa [ContRepresentation.toRepresentation_apply] using continuous_const.inner (hπ w))
    φ.property

/-- For a form of level `(K, 1)`, with `K` having finitely many rational classes, the scalar
coefficient `φ_v` is bounded. -/
theorem exists_norm_scalarCoefficient_le (hu : π.IsUnitary) (K : Subgroup Gf)
    [Finite (Classes (K : Set Gf))]
    {φ : 𝒜} (hφ : φ.val ∈ V.algebraicModularFormsOfLevel π.toRepresentation K 1) :
    ∃ C, ∀ g, ‖V.scalarCoefficient π v φ g‖ ≤ C := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun q : Classes (K : Set Gf) ↦ ‖φ.val.val (Quotient.out q)‖
  refine ⟨‖v‖ * C, fun g ↦ ?_⟩
  rw [scalarCoefficient_apply, π.adelicFunction_innerSL_apply hu]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hu.norm_map, V.apply_eq_coefficientRep_classRationalPart π.toRepresentation
    K DoubleCoset.out_eq' hφ, coefficientRep_apply,
    ContRepresentation.toRepresentation_apply, hu.norm_map]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg v)

section Bounded

variable (v) (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)

/-- The scalar coefficient with `v` of an algebraic modular form of a level `K` with finitely many
rational classes, as a bounded automorphic function. -/
def boundedScalarCoefficientOfLevel (K : OpenSubgroup Gf)
    [Finite (Classes (K.toSubgroup : Set Gf))] :
    V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1 →ₗ[ℂ]
      V.BoundedAutomorphicFunction where
  toFun φ :=
    -- `(Submodule.inclusion _ φ).val` is `φ.val`.
    have hφ : (levelInclusion φ).val ∈ V.algebraicModularFormsOfLevel π.toRepresentation K 1 := by
      rw [Submodule.coe_inclusion]
      exact φ.property
    .ofFunction V (V.scalarCoefficient π v (levelInclusion φ))
    (isAutomorphicFunction_scalarCoefficient hπ _).continuous
    (exists_norm_scalarCoefficient_le hu K hφ).choose
    (exists_norm_scalarCoefficient_le hu K hφ).choose_spec
    (fun _ hγ ↦ (isAutomorphicFunction_scalarCoefficient hπ _).rationalPoint_mul hγ) K
    fun _ hk g ↦ scalarCoefficient_mul_ofFinite hφ (OpenSubgroup.mem_toSubgroup.2 hk) g
  map_add' φ ψ := BoundedAutomorphicFunction.ext fun g ↦ by
    simp only [BoundedAutomorphicFunction.coe_ofFunction,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, Submodule.coe_add,
      FunLike.coe_add, Pi.add_apply, map_add]
  map_smul' c φ := BoundedAutomorphicFunction.ext fun g ↦ by
    simp only [BoundedAutomorphicFunction.coe_ofFunction,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, Submodule.coe_smul,
      FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply, map_smul]

/-- The function of `boundedScalarCoefficientOfLevel v hπ hu K φ` is the scalar coefficient
`φ_v`. -/
@[simp]
theorem coe_boundedScalarCoefficientOfLevel (K : OpenSubgroup Gf)
    [Finite (Classes (K.toSubgroup : Set Gf))]
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    ⇑(boundedScalarCoefficientOfLevel v hπ hu K φ) =
      V.scalarCoefficient π v (levelInclusion φ) := by
  rw [boundedScalarCoefficientOfLevel, LinearMap.coe_mk, AddHom.coe_mk,
    BoundedAutomorphicFunction.coe_ofFunction, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

variable [CompactSpace (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints)]

/-- When `G_f ⧸ Γ_{V,f}` is compact, the scalar coefficient with `v` of an algebraic modular form,
as a bounded automorphic function. -/
def boundedScalarCoefficient : 𝒜 →ₗ[ℂ] V.BoundedAutomorphicFunction where
  toFun φ :=
    have h := (V.mem_algebraicModularForms_iff_exists_isUnitaryLevel _).1 φ.property
    have := Subgroup.finite_doubleCoset_of_compactSpace_quotient V.finiteRationalPoints _
      h.choose_spec.1.isOpen
    .ofFunction V (V.scalarCoefficient π v φ)
      (isAutomorphicFunction_scalarCoefficient hπ φ).continuous
      (exists_norm_scalarCoefficient_le hu _ h.choose_spec.2).choose
      (exists_norm_scalarCoefficient_le hu _ h.choose_spec.2).choose_spec
      (fun _ hγ ↦ (isAutomorphicFunction_scalarCoefficient hπ φ).rationalPoint_mul hγ)
      ⟨h.choose, h.choose_spec.1.isOpen⟩
      fun _ hk g ↦ scalarCoefficient_mul_ofFinite h.choose_spec.2 hk g
  map_add' φ ψ := BoundedAutomorphicFunction.ext fun g ↦ by
    simp only [BoundedAutomorphicFunction.coe_ofFunction,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, Submodule.coe_add,
      FunLike.coe_add, Pi.add_apply, map_add]
  map_smul' c φ := BoundedAutomorphicFunction.ext fun g ↦ by
    simp only [BoundedAutomorphicFunction.coe_ofFunction,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, Submodule.coe_smul,
      FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply, map_smul]

/-- The function of `boundedScalarCoefficient v hπ hu φ` is the scalar coefficient `φ_v`. -/
@[simp]
theorem coe_boundedScalarCoefficient (φ : 𝒜) :
    ⇑(boundedScalarCoefficient v hπ hu φ) = V.scalarCoefficient π v φ := by
  rw [boundedScalarCoefficient, LinearMap.coe_mk, AddHom.coe_mk,
    BoundedAutomorphicFunction.coe_ofFunction, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

end Bounded

variable [CompactSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)] [BorelSpace (infiniteAdelicUnitaryGroup E s)]

local notation "e" => fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ

/-- A form of type `d ⟪v, π(·) v⟫` for the Haar probability measure is fixed by right convolution
with the normalized coefficient `z ↦ d ⟪v, π z v⟫`, in the form used by
`coefficient_convolution_eq_iff_existsUnique_algebraicModularForm`. -/
theorem mul_integral_inner_mul_eq_of_mem_formsOfType (hπv : Continuous fun z ↦ π z v)
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType (haarProb H) e) (g : G) :
    (finrank ℂ W : ℂ) * (∫ z, ⟪v, π z v⟫_ℂ * F (g * adelicUnitaryGroup.ofInfinite E s z)
      ∂haarProb H) = F g := by
  have hcont : Continuous fun z ↦ (finrank ℂ W : ℂ) * ⟪v, π z v⟫_ℂ :=
    continuous_const.mul (continuous_const.inner hπv)
  have h := (mem_formsOfType_iff F).1 hF hcont.integrable_of_compactSpace g
  rw [adelicUnitaryGroup.infiniteConv_apply] at h
  simpa only [mul_assoc, integral_const_mul] using h

variable [FiniteDimensional ℂ W] (hπ : ∀ w, Continuous fun z ↦ π z w) (hu : π.IsUnitary)
  (hi : Representation.IsIrreducible π.toRepresentation) (hv : ‖v‖ = 1)

include hπ hu hi hv in
/-- A form of type `d ⟪v, π(·) v⟫` and level `K` is the scalar coefficient with `v` of an algebraic
modular form of level `K`. -/
theorem exists_scalarCoefficient_eq_of_mem_formsOfTypeOfLevel (K : OpenSubgroup Gf)
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfTypeOfLevel (haarProb H) e K) :
    ∃ φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1,
      V.scalarCoefficient π v (levelInclusion φ) = F := by
  obtain ⟨hF, hK⟩ := (mem_formsOfTypeOfLevel_iff _ _).1 hF
  obtain ⟨φ, hφ, -⟩ := (coefficient_convolution_eq_iff_existsUnique_algebraicModularForm V π hπ hu
    hi hv (fun g ↦ adelicUnitaryGroup.integrable_comp_mul_ofInfinite F.val _)
    (fun γ hγ g ↦ F.rationalPoint_mul hγ g) K hK).1
    (mul_integral_inner_mul_eq_of_mem_formsOfType (hπ v) hF)
  exact ⟨φ, by rw [scalarCoefficient_apply, Submodule.coe_inclusion]; exact hφ⟩

include hπ hu hi hv in
/-- A form of type `d ⟪v, π(·) v⟫` is the scalar coefficient with `v` of a unique algebraic modular
form. -/
theorem existsUnique_scalarCoefficient_eq (F : (V.formsOfType (haarProb H) e).toSubmodule) :
    ∃! φ : 𝒜, V.scalarCoefficient π v φ = F.val := by
  obtain ⟨-, U, hU⟩ := (V.mem_boundedAutomorphicFunctions_iff _).1 F.val.property
  obtain ⟨φ, hφ⟩ := exists_scalarCoefficient_eq_of_mem_formsOfTypeOfLevel hπ hu hi hv U
    ((mem_formsOfTypeOfLevel_iff _ _).2 ⟨F.property, hU⟩)
  exact ⟨_, hφ, fun ψ hψ ↦ scalarCoefficient_injective hu hi
    (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)) (hψ.trans hφ.symm)⟩

/-- **Forms of a type as algebraic modular forms.** At compact infinity, for a strongly continuous,
irreducible unitary `π` and a unit vector `v`, the linear map sending a form `F` of type
`d ⟪v, π(·) v⟫` (Haar probability measure) to the unique algebraic modular form whose scalar
coefficient with `v` is `F`. -/
def toAlgebraicModularForm : (V.formsOfType (haarProb H) e).toSubmodule →ₗ[ℂ] 𝒜 where
  toFun F := (existsUnique_scalarCoefficient_eq hπ hu hi hv F).exists.choose
  map_add' F F' := scalarCoefficient_injective hu hi
    (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)) (by
      rw [map_add, (existsUnique_scalarCoefficient_eq hπ hu hi hv _).exists.choose_spec,
        (existsUnique_scalarCoefficient_eq hπ hu hi hv _).exists.choose_spec,
        (existsUnique_scalarCoefficient_eq hπ hu hi hv _).exists.choose_spec]
      exact funext fun g ↦ by simp)
  map_smul' c F := scalarCoefficient_injective hu hi
    (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)) (by
      rw [map_smul, (existsUnique_scalarCoefficient_eq hπ hu hi hv _).exists.choose_spec,
        (existsUnique_scalarCoefficient_eq hπ hu hi hv _).exists.choose_spec]
      exact funext fun g ↦ by simp)

/-- The scalar coefficient with `v` of `toAlgebraicModularForm F` is `F`. -/
@[simp]
theorem scalarCoefficient_toAlgebraicModularForm (F : (V.formsOfType (haarProb H) e).toSubmodule) :
    V.scalarCoefficient π v (toAlgebraicModularForm hπ hu hi hv F) = F.val :=
  (existsUnique_scalarCoefficient_eq hπ hu hi hv F).exists.choose_spec

/-- The reconstruction of a form of type `d ⟪v, π(·) v⟫` equals an algebraic modular form `φ`
exactly when the original form is the scalar coefficient of `φ` with `v`. -/
theorem toAlgebraicModularForm_eq_iff (F : (V.formsOfType (haarProb H) e).toSubmodule) (φ : 𝒜) :
    toAlgebraicModularForm hπ hu hi hv F = φ ↔ F.val = V.scalarCoefficient π v φ := by
  have hinj := scalarCoefficient_injective (V := V) hu hi (norm_ne_zero_iff.1
    (hv.trans_ne one_ne_zero))
  rw [← hinj.eq_iff, scalarCoefficient_toAlgebraicModularForm]

/-- `toAlgebraicModularForm F` is the reconstruction of `F` from its values on archimedean
slices. -/
theorem val_toAlgebraicModularForm (F : (V.formsOfType (haarProb H) e).toSubmodule) :
    (toAlgebraicModularForm hπ hu hi hv F).val.val = π.adelicReconstruction v F.val := by
  rw [← scalarCoefficient_toAlgebraicModularForm hπ hu hi hv F, scalarCoefficient_apply,
    π.adelicReconstruction_adelicFunction hπ hu hi hv]

/-- `toAlgebraicModularForm` is injective. -/
theorem toAlgebraicModularForm_injective :
    Function.Injective (toAlgebraicModularForm (V := V) hπ hu hi hv) := fun F F' h ↦
  Subtype.ext (BoundedAutomorphicFunction.ext fun g ↦ by
    have h' := congrArg (V.scalarCoefficient π v) h
    rw [scalarCoefficient_toAlgebraicModularForm, scalarCoefficient_toAlgebraicModularForm] at h'
    exact congrFun h' g)

/-- `toAlgebraicModularForm` intertwines right translation by `G_f`. -/
theorem toAlgebraicModularForm_toRepresentation (k : Gf)
    (F : (V.formsOfType (haarProb H) e).toSubmodule) :
    toAlgebraicModularForm hπ hu hi hv ((V.formsOfType (haarProb H) e).toRepresentation k F) =
      (V.algebraicModularForms π.toRepresentation).toRepresentation k
        (toAlgebraicModularForm hπ hu hi hv F) := by
  apply (toAlgebraicModularForm_eq_iff hπ hu hi hv _ _).2
  funext g
  rw [scalarCoefficient_apply]
  have h1 : (((V.algebraicModularForms π.toRepresentation).toRepresentation k
      (toAlgebraicModularForm hπ hu hi hv F)).val.val) =
      fun h ↦ (toAlgebraicModularForm hπ hu hi hv F).val.val (h * k) := by
    rw [Subrepresentation.coe_toRepresentation_apply]
    funext h
    exact Representation.coe_coind_apply _ _ k h _
  rw [h1, ← adelicFunction_mul_ofFinite, ← scalarCoefficient_apply,
    scalarCoefficient_toAlgebraicModularForm, Subrepresentation.coe_toRepresentation_apply,
    boundedAutomorphicRepresentation_apply]

/-- A form of type `d ⟪v, π(·) v⟫` and level `K` goes to an algebraic modular form of level `K`. -/
theorem toAlgebraicModularForm_mem_algebraicModularFormsOfLevel (K : OpenSubgroup Gf)
    {F : (V.formsOfType (haarProb H) e).toSubmodule}
    (hF : F.val ∈ V.formsOfTypeOfLevel (haarProb H) e K) :
    (toAlgebraicModularForm hπ hu hi hv F).val ∈
      V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1 := by
  obtain ⟨φ, hφ⟩ := exists_scalarCoefficient_eq_of_mem_formsOfTypeOfLevel hπ hu hi hv K hF
  have h : toAlgebraicModularForm hπ hu hi hv F = levelInclusion φ :=
    (toAlgebraicModularForm_eq_iff hπ hu hi hv F _).2 hφ.symm
  rw [h, Submodule.coe_inclusion]
  exact φ.property

/-- The restriction of `toAlgebraicModularForm` to the forms of type `d ⟪v, π(·) v⟫` and level `K`,
with values in the algebraic modular forms of level `K`. -/
def toAlgebraicModularFormOfLevel (K : OpenSubgroup Gf) :
    V.formsOfTypeOfLevel (haarProb H) e K →ₗ[ℂ]
      V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1 :=
  LinearMap.codRestrict _
    (Submodule.subtype 𝒜 ∘ₗ toAlgebraicModularForm hπ hu hi hv ∘ₗ
      Submodule.inclusion (V.formsOfTypeOfLevel_le_formsOfType (haarProb H) e K))
    fun F ↦ toAlgebraicModularForm_mem_algebraicModularFormsOfLevel hπ hu hi hv K F.property

/-- `toAlgebraicModularFormOfLevel` is `toAlgebraicModularForm` on forms of level `K`. -/
@[simp]
theorem inclusion_toAlgebraicModularFormOfLevel (K : OpenSubgroup Gf)
    (F : V.formsOfTypeOfLevel (haarProb H) e K) :
    levelInclusion (toAlgebraicModularFormOfLevel hπ hu hi hv K F) =
      toAlgebraicModularForm hπ hu hi hv
        (Submodule.inclusion (V.formsOfTypeOfLevel_le_formsOfType (haarProb H) e K) F) :=
  (rfl)

/-- `toAlgebraicModularFormOfLevel` is injective. -/
theorem toAlgebraicModularFormOfLevel_injective (K : OpenSubgroup Gf) :
    Function.Injective (toAlgebraicModularFormOfLevel (V := V) hπ hu hi hv K) := fun F F' h ↦ by
  have h₁ := congrArg levelInclusion h
  rw [inclusion_toAlgebraicModularFormOfLevel, inclusion_toAlgebraicModularFormOfLevel] at h₁
  exact Submodule.inclusion_injective _ (toAlgebraicModularForm_injective hπ hu hi hv h₁)

/-! ### Algebraic modular forms as forms of a type -/

include hπ hu hi hv in
/-- A bounded automorphic function that is the scalar coefficient with `v` of an algebraic modular
form is a form of type `d ⟪v, π(·) v⟫`. -/
theorem mem_formsOfType_of_coe_eq_scalarCoefficient {F : V.BoundedAutomorphicFunction} {φ : 𝒜}
    (hF : ⇑F = V.scalarCoefficient π v φ) : F ∈ V.formsOfType (haarProb H) e := by
  obtain ⟨U, hU, hφU⟩ := (V.mem_algebraicModularForms_iff_exists_isUnitaryLevel _).1 φ.property
  have hlevel : ∀ k ∈ U, ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g := fun k hk g ↦ by
    simpa only [hF] using scalarCoefficient_mul_ofFinite hφU hk g
  have hfix := (coefficient_convolution_eq_iff_existsUnique_algebraicModularForm V π hπ hu hi hv
    (fun g ↦ adelicUnitaryGroup.integrable_comp_mul_ofInfinite F.val _)
    (fun γ hγ g ↦ F.rationalPoint_mul hγ g) ⟨U, hU.isOpen⟩ hlevel).2
    ⟨⟨φ.val, hφU⟩, by rw [hF, scalarCoefficient_apply], fun ψ hψ ↦
      Submodule.inclusion_injective
        (V.algebraicModularFormsOfLevel_le_algebraicModularForms π.toRepresentation 1)
        (scalarCoefficient_injective hu hi (norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero))
          (by rw [scalarCoefficient_apply, scalarCoefficient_apply, Submodule.coe_inclusion,
            Submodule.coe_inclusion, hψ, hF, scalarCoefficient_apply]))⟩
  refine (mem_formsOfType_iff _).2 fun _ g ↦ ?_
  rw [adelicUnitaryGroup.infiniteConv_apply]
  simpa only [mul_assoc, integral_const_mul] using hfix g

section Compact

variable [CompactSpace (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints)]

/-- `toAlgebraicModularForm` sends the scalar coefficient of an algebraic modular form back to
the form. -/
@[simp]
theorem toAlgebraicModularForm_boundedScalarCoefficient (φ : 𝒜) :
    toAlgebraicModularForm hπ hu hi hv
      ⟨_, mem_formsOfType_of_coe_eq_scalarCoefficient hπ hu hi hv
        (coe_boundedScalarCoefficient v hπ hu φ)⟩ = φ :=
  (toAlgebraicModularForm_eq_iff hπ hu hi hv _ φ).2 (coe_boundedScalarCoefficient v hπ hu φ)

/-- **Forms of a type are algebraic modular forms.** At compact infinity, when `G_f ⧸ Γ_{V,f}` is
compact, `toAlgebraicModularForm` is a linear equivalence between the forms of type
`d ⟪v, π(·) v⟫` and the algebraic modular forms. -/
def formsOfTypeEquivAlgebraicModularForms : (V.formsOfType (haarProb H) e).toSubmodule ≃ₗ[ℂ] 𝒜 :=
  .ofBijective (toAlgebraicModularForm hπ hu hi hv)
    ⟨toAlgebraicModularForm_injective hπ hu hi hv,
      fun φ ↦ ⟨_, toAlgebraicModularForm_boundedScalarCoefficient hπ hu hi hv φ⟩⟩

/-- `formsOfTypeEquivAlgebraicModularForms` is `toAlgebraicModularForm` as a function. -/
@[simp]
theorem formsOfTypeEquivAlgebraicModularForms_apply
    (F : (V.formsOfType (haarProb H) e).toSubmodule) :
    formsOfTypeEquivAlgebraicModularForms hπ hu hi hv F = toAlgebraicModularForm hπ hu hi hv F :=
  LinearEquiv.ofBijective_apply _ _

/-- The inverse of `formsOfTypeEquivAlgebraicModularForms` sends an algebraic modular form to its
scalar coefficient with `v`. -/
@[simp]
theorem formsOfTypeEquivAlgebraicModularForms_symm_apply (φ : 𝒜) :
    (formsOfTypeEquivAlgebraicModularForms hπ hu hi hv).symm φ =
      ⟨boundedScalarCoefficient v hπ hu φ, mem_formsOfType_of_coe_eq_scalarCoefficient hπ hu hi hv
        (coe_boundedScalarCoefficient v hπ hu φ)⟩ := by
  rw [LinearEquiv.symm_apply_eq, formsOfTypeEquivAlgebraicModularForms_apply,
    toAlgebraicModularForm_boundedScalarCoefficient]

end Compact

section Level

variable (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
  [Finite (DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    (K.toSubgroup : Set (finiteAdelicUnitaryGroup E ι)))]

include hi hv in
/-- The scalar coefficient of an algebraic modular form of level `K` is a form of type
`d ⟪v, π(·) v⟫` and level `K`. -/
theorem boundedScalarCoefficientOfLevel_mem_formsOfTypeOfLevel
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    boundedScalarCoefficientOfLevel v hπ hu K φ ∈ V.formsOfTypeOfLevel (haarProb H) e K := by
  refine (mem_formsOfTypeOfLevel_iff _ _).2 ⟨mem_formsOfType_of_coe_eq_scalarCoefficient hπ hu hi hv
    (coe_boundedScalarCoefficientOfLevel v hπ hu K φ), fun k hk g ↦ ?_⟩
  rw [coe_boundedScalarCoefficientOfLevel]
  exact scalarCoefficient_mul_ofFinite (by rw [Submodule.coe_inclusion]; exact φ.property)
    (OpenSubgroup.mem_toSubgroup.2 hk) g

/-- `toAlgebraicModularFormOfLevel` sends the scalar coefficient of a form of level `K` back to
the form. -/
@[simp]
theorem toAlgebraicModularFormOfLevel_boundedScalarCoefficientOfLevel
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    toAlgebraicModularFormOfLevel hπ hu hi hv K
      ⟨_, boundedScalarCoefficientOfLevel_mem_formsOfTypeOfLevel hπ hu hi hv K φ⟩ = φ := by
  have h : toAlgebraicModularForm hπ hu hi hv
      (Submodule.inclusion (V.formsOfTypeOfLevel_le_formsOfType (haarProb H) e K)
        ⟨_, boundedScalarCoefficientOfLevel_mem_formsOfTypeOfLevel hπ hu hi hv K φ⟩) =
        levelInclusion φ :=
    (toAlgebraicModularForm_eq_iff hπ hu hi hv _ _).2
      (coe_boundedScalarCoefficientOfLevel v hπ hu K φ)
  rw [← inclusion_toAlgebraicModularFormOfLevel] at h
  exact Submodule.inclusion_injective _ h

/-- **Forms of a type and level are algebraic modular forms.** At compact infinity, for a level `K`
with finitely many rational classes, `toAlgebraicModularFormOfLevel` is a linear equivalence
between the forms of type `d ⟪v, π(·) v⟫` and level `K` and the algebraic modular forms of level
`K`. -/
def formsOfTypeOfLevelEquivAlgebraicModularForms :
    V.formsOfTypeOfLevel (haarProb H) e K ≃ₗ[ℂ]
      V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1 :=
  .ofBijective (toAlgebraicModularFormOfLevel hπ hu hi hv K)
    ⟨toAlgebraicModularFormOfLevel_injective hπ hu hi hv K, fun φ ↦
      ⟨_, toAlgebraicModularFormOfLevel_boundedScalarCoefficientOfLevel hπ hu hi hv K φ⟩⟩

/-- `formsOfTypeOfLevelEquivAlgebraicModularForms` is `toAlgebraicModularFormOfLevel` as a
function. -/
@[simp]
theorem formsOfTypeOfLevelEquivAlgebraicModularForms_apply
    (F : V.formsOfTypeOfLevel (haarProb H) e K) :
    formsOfTypeOfLevelEquivAlgebraicModularForms hπ hu hi hv K F =
      toAlgebraicModularFormOfLevel hπ hu hi hv K F :=
  LinearEquiv.ofBijective_apply _ _

/-- The inverse of `formsOfTypeOfLevelEquivAlgebraicModularForms` sends an algebraic modular
form of level `K` to its scalar coefficient with `v`. -/
@[simp]
theorem formsOfTypeOfLevelEquivAlgebraicModularForms_symm_apply
    (φ : V.algebraicModularFormsOfLevel π.toRepresentation K.toSubgroup 1) :
    (formsOfTypeOfLevelEquivAlgebraicModularForms hπ hu hi hv K).symm φ =
      ⟨boundedScalarCoefficientOfLevel v hπ hu K φ,
        boundedScalarCoefficientOfLevel_mem_formsOfTypeOfLevel hπ hu hi hv K φ⟩ := by
  rw [LinearEquiv.symm_apply_eq, formsOfTypeOfLevelEquivAlgebraicModularForms_apply,
    toAlgebraicModularFormOfLevel_boundedScalarCoefficientOfLevel]

end Level

end TauCeti.FramedHermitianSpace
