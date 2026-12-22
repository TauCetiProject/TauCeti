/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.OrthogonalGroup
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
public import TauCeti.NumberTheory.Padics.LocalGlobalLattice
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Polar.Basic

/-!
# Localizing an integral lattice at a prime

Let `L` be an integral lattice in a rational vector space `V`, with rational form `B`, and let `p`
be a prime.  Two `p`-adic objects are attached to `L`, and they are kept apart:

* the **integral localization** `L_p = ℤ_p ⊗[ℤ] L`, with the base change
  `B_{L,p} = L.integralForm.baseChange ℤ_p` of the integral form on the carrier;
* the **completed rational space** `V_p = ℚ_p ⊗[ℚ] V`, with the base change
  `B_{V,p} = B.baseChange ℚ_p` of the rational form.

The integral object is where scale, norm, Jordan splittings and integral duality live; the rational
object is where dimension, determinant square class and Hasse invariant live.  This file builds the
canonical `ℤ_p`-linear map `L_p → V_p`, `a ⊗ x ↦ a ⊗ x`, and proves that it is the bridge between
them:

* it is injective, and it becomes an isomorphism after extending scalars from `ℤ_p` to `ℚ_p`
  (`isBaseChange_localizationToCompletion`), so its image is a full `ℤ_p`-lattice in `V_p`;
* the localized integral form is the restriction of the completed rational form along it
  (`completedRationalForm_localizationToCompletion`).

Nothing here inverts `2`: bilinear-form base change needs no such hypothesis, so the construction
applies at `p = 2` exactly as at odd `p`.  The Gram matrix of `L_p` in a base-changed basis is the
image of the integral Gram matrix of `L`, and both local forms are nondegenerate exactly when `B`
is.

An isometry of the integral localizations of two lattices extends to an isometry of their
completed rational spaces, so integral local isometry implies rational local isometry
(`completedRationalForm_equivalent_of_localIntegralForm_equivalent`). This is what carries the
local data of the genus over to the rational quadratic spaces.

## Main definitions

* `TauCeti.IntegralLattice.LocalCarrier`: the integral localization `ℤ_p ⊗[ℤ] L`.
* `TauCeti.IntegralLattice.localIntegralForm`: its base-changed integral form.
* `TauCeti.IntegralLattice.completedRationalForm`: the rational form base-changed to the
  completed rational space `ℚ_p ⊗[ℚ] V`.
* `TauCeti.IntegralLattice.localizationToCompletion`: the canonical map `L_p → V_p`.
* `TauCeti.IntegralLattice.Isometry.localCarrierIsometry` and
  `TauCeti.IntegralLattice.Isometry.completedIsometry`: an isometry `L ≅ M` induces isometries
  `L_p ≅ M_p` and `V_p ≅ W_p`.
* `TauCeti.IntegralLattice.completedRationalFormIsometryEquiv`: the scalar extension of the
  localized integral form to `ℚ_p` is the completed rational form.
* `TauCeti.IntegralLattice.completedIsometryEquiv`: an isometry `L_p ≅ M_p` of the localized
  integral forms extends to an isometry `V_p ≅ W_p` of the completed rational forms.
* `TauCeti.IntegralLattice.localIsometryEquivOfMapsRange`: conversely, an isometry `V_p ≅ W_p`
  carrying the image of `L_p` onto that of `M_p` restricts to an isometry `L_p ≅ M_p`.

## Main results

* `TauCeti.IntegralLattice.isBaseChange_localizationToCompletion`: `V_p` is the scalar extension
  of `L_p` from `ℤ_p` to `ℚ_p` along the canonical map.
* `TauCeti.IntegralLattice.localizationToCompletion_injective`: the canonical map is injective.
* `TauCeti.IntegralLattice.span_range_localizationToCompletion`: its image spans `V_p` over `ℚ_p`.
* `TauCeti.IntegralLattice.range_localizationToCompletion`: its image is the localization
  `Submodule.padicLocalization` of the carrier of `L`, the `ℤ_p`-span of the vectors `1 ⊗ x`.
* `TauCeti.IntegralLattice.mem_range_localizationToCompletion_iff`: in the rational basis of a
  basis of `L`, its image consists of the vectors with `p`-adic integral coordinates.
* `TauCeti.IntegralLattice.completedRationalForm_localizationToCompletion`: the localized integral
  form is the restriction of the completed rational form.
* `TauCeti.IntegralLattice.norm_baseChange_localizationToCompletion`,
  `TauCeti.IntegralLattice.isOrthoᵢ_associated_localizationToCompletion` and
  `TauCeti.IntegralLattice.norm_norm_localizationToCompletion_eq_iff`: on the image of `L_p`, the
  norm form of `V_p` is read off the localized integral form, orthogonal families stay orthogonal,
  and values of the same `p`-adic norm are self-pairings of the same valuation.
* `TauCeti.IntegralLattice.toMatrix_localIntegralForm`: the Gram matrix of `L_p` is the image of
  the Gram matrix of `L`.
* `TauCeti.IntegralLattice.det_toMatrix_localIntegralForm`: its determinant in any base-changed
  carrier basis is the image of the lattice's signed determinant.
* `TauCeti.IntegralLattice.nondegenerate_localIntegralForm_iff` and
  `TauCeti.IntegralLattice.nondegenerate_completedRationalForm_iff`: both local forms are
  nondegenerate exactly when the rational form of `L` is.
* `TauCeti.IntegralLattice.orthogonalGroup_norm_baseChange`: the local orthogonal group `O(V_p)`
  of the completed norm form is the isometry group of the completed rational form.
* `TauCeti.IntegralLattice.Isometry.localizationToCompletion_localCarrierIsometry`: the canonical
  map is natural in isometries.
* `TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_exists_isometryEquiv`: the integral
  localizations are isometric exactly when an isometry of the completions carries one image onto
  the other.
* `TauCeti.IntegralLattice.completedRationalForm_equivalent_of_localIntegralForm_equivalent`:
  isometric integral localizations have isometric completed rational spaces.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, Chapter VIII, for lattices in a quadratic
  space over the fraction field of a Dedekind domain, applied here to `ℤ_p ⊂ ℚ_p`.
* J. W. S. Cassels, *Rational Quadratic Forms*, Chapter 8, for integral forms over `ℤ_p`.
-/

public section

open Module TensorProduct

namespace TauCeti

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

namespace IntegralLattice

variable (L : IntegralLattice V) (p : ℕ) [Fact p.Prime]

/-- The integral localization `ℤ_p ⊗[ℤ] L` of the carrier of an integral lattice. -/
abbrev LocalCarrier := ℤ_[p] ⊗[ℤ] L.carrier

/-- The integral form of an integral lattice, base-changed from `ℤ` to `ℤ_p`.  This is built from
the integral form on the carrier, not from the rational form on the ambient space. -/
noncomputable def localIntegralForm : LinearMap.BilinForm ℤ_[p] (L.LocalCarrier p) :=
  L.integralForm.baseChange ℤ_[p]

/-- The localized integral form is the base change of the integral carrier form. -/
theorem localIntegralForm_def :
    L.localIntegralForm p = L.integralForm.baseChange ℤ_[p] :=
  (rfl)

/-- The rational form of an integral lattice, base-changed from `ℚ` to `ℚ_p`. -/
noncomputable def completedRationalForm : LinearMap.BilinForm ℚ_[p] (ℚ_[p] ⊗[ℚ] V) :=
  L.form.baseChange ℚ_[p]

/-- The completed rational form is the base change of the ambient rational form. -/
theorem completedRationalForm_def :
    L.completedRationalForm p = L.form.baseChange ℚ_[p] :=
  (rfl)

/-- The localized integral form on pure tensors. -/
@[simp]
theorem localIntegralForm_tmul (a b : ℤ_[p]) (x y : L) :
    L.localIntegralForm p (a ⊗ₜ x) (b ⊗ₜ y) = a * b * (L.integralForm x y : ℤ_[p]) := by
  rw [localIntegralForm, LinearMap.BilinForm.baseChange_tmul, zsmul_eq_mul]
  ring

/-- The completed rational form on pure tensors. -/
@[simp]
theorem completedRationalForm_tmul (a b : ℚ_[p]) (x y : V) :
    L.completedRationalForm p (a ⊗ₜ x) (b ⊗ₜ y) = a * b * (L.form x y : ℚ_[p]) := by
  rw [completedRationalForm, LinearMap.BilinForm.baseChange_tmul, Rat.smul_def]
  ring

/-- The localized integral form is symmetric. -/
theorem isSymm_localIntegralForm : (L.localIntegralForm p).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℤ_[p]
      (LinearMap.BilinForm.isSymm_iff.mp L.isSymm_integralForm))

/-- The completed rational form is symmetric. -/
theorem isSymm_completedRationalForm : (L.completedRationalForm p).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℚ_[p]
      (LinearMap.BilinForm.isSymm_iff.mp L.isSymm))

/-- The completed norm form is the norm form of the completed rational form. -/
theorem norm_baseChange :
    L.norm.baseChange ℚ_[p] = (L.completedRationalForm p).toQuadraticMap := by
  ext v
  simp [norm_apply]

/-- The local orthogonal group `O(V_p)` is the isometry group of the completed rational form. -/
theorem orthogonalGroup_norm_baseChange :
    QuadraticMap.orthogonalGroup (L.norm.baseChange ℚ_[p]) =
      (L.completedRationalForm p).isometryGroup := by
  rw [norm_baseChange]
  exact QuadraticMap.orthogonalGroup_toQuadraticMap_eq_isometryGroup
    ((isUnit_of_invertible (2 : ℚ_[p])).isSMulRegular ℚ_[p]) (L.isSymm_completedRationalForm p)

/-- The canonical `ℤ_p`-linear map from the integral localization of `L` to the completion of its
ambient space, sending `a ⊗ x` to `a ⊗ x`. -/
noncomputable def localizationToCompletion : L.LocalCarrier p →ₗ[ℤ_[p]] ℚ_[p] ⊗[ℚ] V :=
  (((TensorProduct.mk ℚ ℚ_[p] V 1).restrictScalars ℤ).comp L.carrier.subtype).liftBaseChange ℤ_[p]

/-- The canonical map on pure tensors. -/
@[simp]
theorem localizationToCompletion_tmul (a : ℤ_[p]) (x : L) :
    L.localizationToCompletion p (a ⊗ₜ x) = (a : ℚ_[p]) ⊗ₜ (x : V) := by
  rw [localizationToCompletion, LinearMap.liftBaseChange_tmul]
  simp [TensorProduct.smul_tmul', Algebra.smul_def]

/-- **The completion is the scalar extension of the localization.**  Extending scalars along the
canonical map `L_p → V_p` from `ℤ_p` to `ℚ_p` is an isomorphism `ℚ_p ⊗[ℤ_p] L_p ≃ V_p`. -/
theorem isBaseChange_localizationToCompletion :
    IsBaseChange ℚ_[p] (L.localizationToCompletion p) := by
  refine (TensorProduct.isBaseChange ℤ L ℤ_[p]).of_comp ?_
  -- Restricted to the unit pure tensors, the canonical map is `x ↦ 1 ⊗ x`, which is the
  -- composite of the rationalization `L → V` and the completion `V → V_p`: both base changes.
  -- The two composites carry different (propositionally equal) `ℤ`-module structures on `V_p`,
  -- one restricted from `ℤ_p` and one from `ℚ`, so they are matched by `convert`.
  convert (Submodule.isBaseChange_subtype L.carrier).comp
    (TensorProduct.isBaseChange ℚ V ℚ_[p])
  ext x
  simp

/-- **The canonical map `L_p → V_p` is injective.** -/
theorem localizationToCompletion_injective :
    Function.Injective (L.localizationToCompletion p) :=
  (LinearMap.injective_iff_tensorProduct_mk_injective
    (L.isBaseChange_localizationToCompletion p).liftBaseChange_injective).mpr
    (Module.Flat.tensorProduct_mk_injective ℤ_[p] (L.LocalCarrier p) ℚ_[p])

/-- **The image of `L_p` spans `V_p` over `ℚ_p`**, so `L_p` is full in the completion. -/
theorem span_range_localizationToCompletion :
    Submodule.span ℚ_[p] (Set.range (L.localizationToCompletion p)) = ⊤ := by
  have h := L.isBaseChange_localizationToCompletion p
  refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
  obtain ⟨t, rfl⟩ := h.equiv.surjective v
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    rw [h.equiv_tmul]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨x, rfl⟩)
  | add s t hs ht => simpa only [map_add] using add_mem hs ht

/-- The image of the integral localization is a full `ℤ_p`-lattice in the completion. -/
instance isFullLattice_range_localizationToCompletion :
    (LinearMap.range (L.localizationToCompletion p)).IsFullLattice ℚ_[p] where
  toIsLattice := Submodule.IsLattice.of_fg ℚ_[p] (Submodule.fg_range _)
  span_eq_top := by
    rw [LinearMap.coe_range]
    exact L.span_range_localizationToCompletion p

/-- **The image of `L_p` in `V_p` is the localization of the carrier of `L`**, the `ℤ_p`-span of
the vectors `1 ⊗ x` with `x ∈ L`. -/
theorem range_localizationToCompletion :
    LinearMap.range (L.localizationToCompletion p) = L.carrier.padicLocalization p := by
  rw [localizationToCompletion, LinearMap.range_liftBaseChange, LinearMap.range_comp,
    Submodule.range_subtype, Submodule.map_coe, Submodule.padicLocalization_def]
  rfl

section Coordinates

variable {ι : Type*} (e : Basis ι ℤ L)

/-- The canonical map `L_p → V_p` carries the scalar extension of a basis of `L` to the scalar
extension of the corresponding rational basis of `V`. -/
theorem localizationToCompletion_basis_baseChange (i : ι) :
    L.localizationToCompletion p (e.baseChange ℤ_[p] i) =
      (e.extendOfIsFullLattice ℚ).baseChange ℚ_[p] i := by
  simp [Basis.baseChange_apply, Basis.extendOfIsFullLattice_apply]

/-- The coordinates of a vector of `L_p`, read in `V_p`, are the images of its `ℤ_p`-coordinates:
in the rational basis of a basis `e` of `L`, the image of `L_p` has `p`-adic integral
coordinates. -/
theorem repr_localizationToCompletion (x : L.LocalCarrier p) (i : ι) :
    ((e.extendOfIsFullLattice ℚ).baseChange ℚ_[p]).repr (L.localizationToCompletion p x) i =
      ((e.baseChange ℤ_[p]).repr x i : ℚ_[p]) := by
  classical
  -- Both sides are `ℤ_p`-linear in `x`; compare them on the basis `e.baseChange ℤ_p`.
  have h : (((e.extendOfIsFullLattice ℚ).baseChange ℚ_[p]).coord i).restrictScalars ℤ_[p] ∘ₗ
      L.localizationToCompletion p =
        Algebra.linearMap ℤ_[p] ℚ_[p] ∘ₗ (e.baseChange ℤ_[p]).coord i :=
    (e.baseChange ℤ_[p]).ext fun j ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply,
        localizationToCompletion_basis_baseChange, LinearMap.restrictScalars_apply,
        Basis.coord_apply, Basis.repr_self, Algebra.linearMap_apply]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
  exact LinearMap.congr_fun h x

/-- In the rational basis of a basis `e` of `L`, the image of `L_p` in `V_p` consists of the
vectors whose coordinates are `p`-adic integers. -/
theorem mem_range_localizationToCompletion_iff (x : ℚ_[p] ⊗[ℚ] V) :
    x ∈ LinearMap.range (L.localizationToCompletion p) ↔
      ∀ i, ‖((e.extendOfIsFullLattice ℚ).baseChange ℚ_[p]).repr x i‖ ≤ 1 := by
  rw [range_localizationToCompletion]
  exact Submodule.mem_padicLocalization_iff_repr_mem e x

end Coordinates

/-- **The localized integral form is the restriction of the completed rational form** along the
canonical map `L_p → V_p`. -/
@[simp]
theorem completedRationalForm_localizationToCompletion (x y : L.LocalCarrier p) :
    L.completedRationalForm p (L.localizationToCompletion p x)
        (L.localizationToCompletion p y) =
      algebraMap ℤ_[p] ℚ_[p] (L.localIntegralForm p x y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b y =>
      rw [localizationToCompletion_tmul, localizationToCompletion_tmul,
        completedRationalForm_tmul, localIntegralForm_tmul, ← L.integralForm_cast x y,
        Rat.cast_intCast, PadicInt.algebraMap_apply]
      push_cast
      ring

section Gram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of the localized integral form in a base-changed carrier basis is the image
of the integral Gram matrix of the lattice. -/
@[simp]
theorem toMatrix_localIntegralForm (e : Basis ι ℤ L) :
    LinearMap.BilinForm.toMatrix (e.baseChange ℤ_[p]) (L.localIntegralForm p) =
      (L.gramMatrix e).map (Int.cast : ℤ → ℤ_[p]) := by
  rw [localIntegralForm, LinearMap.BilinForm.toMatrix_baseChange, gramMatrix_eq_toMatrix,
    algebraMap_int_eq, Int.coe_castRingHom]

/-- The determinant of the localized integral form in any base-changed carrier basis is the
image of the lattice's basis-independent signed determinant. -/
theorem det_toMatrix_localIntegralForm (e : Basis ι ℤ L) :
    ((L.localIntegralForm p).toMatrix (e.baseChange ℤ_[p])).det =
      (L.determinant : ℤ_[p]) := by
  rw [toMatrix_localIntegralForm, L.determinant_eq_gramDet e, gramDet_def, Int.cast_det]

end Gram

/-- **The localized form of a rank-one lattice.** In a basis indexed by a one-element type, the
localized integral form pairs any two base-changed basis vectors to the determinant of the
lattice. -/
theorem localIntegralForm_baseChange_apply_of_unique {ι : Type*} [Unique ι] (e : Basis ι ℤ L)
    (j k : ι) :
    L.localIntegralForm p (e.baseChange ℤ_[p] j) (e.baseChange ℤ_[p] k) =
      (L.determinant : ℤ_[p]) := by
  classical
  have h := L.det_toMatrix_localIntegralForm p e
  rw [Matrix.det_unique, LinearMap.BilinForm.toMatrix_apply] at h
  rwa [Subsingleton.elim j default, Subsingleton.elim k default]

/-- The localized integral form is nondegenerate exactly when the rational form of the lattice
is. -/
theorem nondegenerate_localIntegralForm_iff :
    (L.localIntegralForm p).Nondegenerate ↔ L.form.Nondegenerate := by
  rw [localIntegralForm,
    L.integralForm.nondegenerate_baseChange_iff (Module.Free.chooseBasis ℤ L),
    nondegenerate_integralForm_iff]

/-- The completed rational form is nondegenerate exactly when the rational form of the lattice
is. -/
theorem nondegenerate_completedRationalForm_iff :
    (L.completedRationalForm p).Nondegenerate ↔ L.form.Nondegenerate := by
  rw [completedRationalForm, L.form.nondegenerate_baseChange_iff L.rationalBasis]

/-- The norm form of `V_p` on the image of a vector `x` of `L_p` is the self-pairing of `x`. -/
theorem norm_baseChange_localizationToCompletion (x : L.LocalCarrier p) :
    L.norm.baseChange ℚ_[p] (L.localizationToCompletion p x) =
      algebraMap ℤ_[p] ℚ_[p] (L.localIntegralForm p x x) := by
  rw [norm_baseChange, LinearMap.BilinMap.toQuadraticMap_apply,
    completedRationalForm_localizationToCompletion]

/-- An orthogonal family of `L_p` is carried to an orthogonal family of `V_p`. -/
theorem isOrthoᵢ_associated_localizationToCompletion {ι : Type*} {v : ι → L.LocalCarrier p}
    (hv : (L.localIntegralForm p).iIsOrtho v) :
    (QuadraticMap.associated (L.norm.baseChange ℚ_[p])).IsOrthoᵢ
      (L.localizationToCompletion p ∘ v) := by
  intro i j hij
  have h : L.localIntegralForm p (v i) (v j) = 0 := hv hij
  rw [Function.onFun, norm_baseChange,
    QuadraticMap.associated_left_inverse _ (L.isSymm_completedRationalForm p).eq,
    Function.comp_apply, Function.comp_apply, completedRationalForm_localizationToCompletion, h,
    map_zero]

/-- On vectors of `L_p` with nonzero self-pairing, the norm form of `V_p` takes values of the same
`p`-adic norm exactly when the self-pairings have the same valuation. -/
theorem norm_norm_localizationToCompletion_eq_iff {x y : L.LocalCarrier p}
    (hx : L.localIntegralForm p x x ≠ 0) (hy : L.localIntegralForm p y y ≠ 0) :
    ‖L.norm.baseChange ℚ_[p] (L.localizationToCompletion p x)‖ =
        ‖L.norm.baseChange ℚ_[p] (L.localizationToCompletion p y)‖ ↔
      (L.localIntegralForm p x x).valuation = (L.localIntegralForm p y y).valuation := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [norm_baseChange_localizationToCompletion, norm_baseChange_localizationToCompletion,
    PadicInt.algebraMap_apply, PadicInt.algebraMap_apply, ← PadicInt.norm_def,
    ← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hx,
    PadicInt.norm_eq_zpow_neg_valuation hy, zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne',
    neg_inj, Nat.cast_inj]

section LocalIsometry

/-- The scalar extension from `ℤ_p` to `ℚ_p` of the localized integral form is the completed
rational form, through the canonical isomorphism `ℚ_p ⊗[ℤ_p] L_p ≃ V_p`. -/
noncomputable def completedRationalFormIsometryEquiv :
    ((L.localIntegralForm p).baseChange ℚ_[p]).IsometryEquiv (L.completedRationalForm p) :=
  (L.isBaseChange_localizationToCompletion p).bilinFormIsometryEquiv _ _
    (L.completedRationalForm_localizationToCompletion p)

/-- The isomorphism `ℚ_p ⊗[ℤ_p] L_p ≃ V_p` sends `a ⊗ x` to `a` times the image of `x` in the
completion. -/
@[simp]
theorem completedRationalFormIsometryEquiv_tmul (a : ℚ_[p]) (x : L.LocalCarrier p) :
    L.completedRationalFormIsometryEquiv p (a ⊗ₜ x) = a • L.localizationToCompletion p x := by
  rw [completedRationalFormIsometryEquiv, IsBaseChange.bilinFormIsometryEquiv_apply,
    IsBaseChange.equiv_tmul]

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {L} {M : IntegralLattice W}

/-- **An isometry of integral localizations extends to the completed rational spaces.** An
isometry `L_p ≃ M_p` of the localized integral forms extends `ℚ_p`-linearly to an isometry
`V_p ≃ W_p` of the completed rational forms. -/
noncomputable def completedIsometryEquiv
    (e : (L.localIntegralForm p).IsometryEquiv (M.localIntegralForm p)) :
    (L.completedRationalForm p).IsometryEquiv (M.completedRationalForm p) :=
  (L.completedRationalFormIsometryEquiv p).symm.trans
    ((e.baseChange ℚ_[p]).trans (M.completedRationalFormIsometryEquiv p))

/-- The completed isometry extends the integral one along the canonical maps `L_p → V_p` and
`M_p → W_p`. -/
@[simp]
theorem completedIsometryEquiv_localizationToCompletion
    (e : (L.localIntegralForm p).IsometryEquiv (M.localIntegralForm p)) (x : L.LocalCarrier p) :
    completedIsometryEquiv p e (L.localizationToCompletion p x) =
      M.localizationToCompletion p (e x) := by
  have hx : L.localizationToCompletion p x = L.completedRationalFormIsometryEquiv p (1 ⊗ₜ x) := by
    rw [completedRationalFormIsometryEquiv_tmul, one_smul]
  rw [hx, completedIsometryEquiv]
  simp only [LinearMap.BilinForm.IsometryEquiv.trans_apply,
    LinearMap.BilinForm.IsometryEquiv.symm_apply_apply]
  simp

/-- The linear equivalence `L_p ≃ M_p` underlying `localIsometryEquivOfMapsRange`. -/
private noncomputable def localLinearEquivOfMapsRange
    (φ : (L.completedRationalForm p).IsometryEquiv (M.completedRationalForm p))
    (hφ : ∀ x, φ x ∈ LinearMap.range (M.localizationToCompletion p) ↔
      x ∈ LinearMap.range (L.localizationToCompletion p)) :
    L.LocalCarrier p ≃ₗ[ℤ_[p]] M.LocalCarrier p :=
  have hmap : (LinearMap.range (L.localizationToCompletion p)).map
      (φ.toLinearEquiv.restrictScalars ℤ_[p] : _ →ₗ[ℤ_[p]] _) =
        LinearMap.range (M.localizationToCompletion p) :=
    Submodule.map_equiv_eq_iff.mpr hφ
  (LinearEquiv.ofInjective _ (L.localizationToCompletion_injective p)).trans
    ((LinearEquiv.ofSubmodules (φ.toLinearEquiv.restrictScalars ℤ_[p]) _ _ hmap).trans
      (LinearEquiv.ofInjective _ (M.localizationToCompletion_injective p)).symm)

private theorem localizationToCompletion_localLinearEquivOfMapsRange
    (φ : (L.completedRationalForm p).IsometryEquiv (M.completedRationalForm p))
    (hφ : ∀ x, φ x ∈ LinearMap.range (M.localizationToCompletion p) ↔
      x ∈ LinearMap.range (L.localizationToCompletion p)) (x : L.LocalCarrier p) :
    M.localizationToCompletion p (localLinearEquivOfMapsRange p φ hφ x) =
      φ (L.localizationToCompletion p x) := by
  simp [localLinearEquivOfMapsRange, LinearEquiv.ofInjective_apply]

private theorem localLinearEquivOfMapsRange_map_app
    (φ : (L.completedRationalForm p).IsometryEquiv (M.completedRationalForm p))
    (hφ : ∀ x, φ x ∈ LinearMap.range (M.localizationToCompletion p) ↔
      x ∈ LinearMap.range (L.localizationToCompletion p)) (x y : L.LocalCarrier p) :
    M.localIntegralForm p (localLinearEquivOfMapsRange p φ hφ x)
        (localLinearEquivOfMapsRange p φ hφ y) = L.localIntegralForm p x y := by
  apply FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]
  rw [← completedRationalForm_localizationToCompletion,
    ← completedRationalForm_localizationToCompletion,
    localizationToCompletion_localLinearEquivOfMapsRange,
    localizationToCompletion_localLinearEquivOfMapsRange, φ.map_app]

/-- An isometry of the completed rational spaces which carries the image of `L_p` onto that of
`M_p` restricts to an isometry of the integral localizations. -/
noncomputable def localIsometryEquivOfMapsRange
    (φ : (L.completedRationalForm p).IsometryEquiv (M.completedRationalForm p))
    (hφ : ∀ x, φ x ∈ LinearMap.range (M.localizationToCompletion p) ↔
      x ∈ LinearMap.range (L.localizationToCompletion p)) :
    (L.localIntegralForm p).IsometryEquiv (M.localIntegralForm p) where
  toLinearEquiv := localLinearEquivOfMapsRange p φ hφ
  map_app' := localLinearEquivOfMapsRange_map_app p φ hφ

/-- The restricted isometry agrees with the completed one along the canonical maps. -/
@[simp]
theorem localizationToCompletion_localIsometryEquivOfMapsRange
    (φ : (L.completedRationalForm p).IsometryEquiv (M.completedRationalForm p))
    (hφ : ∀ x, φ x ∈ LinearMap.range (M.localizationToCompletion p) ↔
      x ∈ LinearMap.range (L.localizationToCompletion p)) (x : L.LocalCarrier p) :
    M.localizationToCompletion p (localIsometryEquivOfMapsRange p φ hφ x) =
      φ (L.localizationToCompletion p x) :=
  localizationToCompletion_localLinearEquivOfMapsRange p φ hφ x

/-- **Integral local isometry is completed isometry preserving the integral lattices.** The
integral localizations of `L` and `M` at `p` are isometric exactly when some isometry of their
completed rational spaces carries the image of `L_p` onto that of `M_p`. -/
theorem localIntegralForm_equivalent_iff_exists_isometryEquiv :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) ↔
      ∃ φ : (L.completedRationalForm p).IsometryEquiv (M.completedRationalForm p),
        ∀ x, φ x ∈ LinearMap.range (M.localizationToCompletion p) ↔
          x ∈ LinearMap.range (L.localizationToCompletion p) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨completedIsometryEquiv p e, fun x ↦ ⟨?_, ?_⟩⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨localIsometryEquivOfMapsRange p φ hφ⟩⟩
  · rintro ⟨y, hy⟩
    have h := completedIsometryEquiv_localizationToCompletion p e (e.symm y)
    rw [e.apply_symm_apply] at h
    exact ⟨e.symm y, (completedIsometryEquiv p e).injective (h.trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e y, (completedIsometryEquiv_localizationToCompletion p e y).symm⟩

/-- **Integral local isometry implies rational local isometry**: if the integral localizations of
`L` and `M` at `p` are isometric, then so are their completed rational spaces. -/
theorem completedRationalForm_equivalent_of_localIntegralForm_equivalent
    (h : (L.localIntegralForm p).Equivalent (M.localIntegralForm p)) :
    (L.completedRationalForm p).Equivalent (M.completedRationalForm p) :=
  h.map (completedIsometryEquiv p)

end LocalIsometry

namespace Isometry

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {L} {M : IntegralLattice W}

/-- An isometry of integral lattices localizes to an isometry of the localized integral forms: the
base change to `ℤ_p` of its carrier equivalence. -/
noncomputable def localCarrierIsometry (e : Isometry L M) :
    (L.localIntegralForm p).IsometryEquiv (M.localIntegralForm p) :=
  LinearMap.BilinForm.IsometryEquiv.baseChange ℤ_[p]
    ⟨e.carrierEquiv, e.carrierEquiv_map_integralForm⟩

/-- The localized isometry on pure tensors. -/
@[simp]
theorem localCarrierIsometry_tmul (e : Isometry L M) (a : ℤ_[p]) (x : L) :
    e.localCarrierIsometry p (a ⊗ₜ x) = a ⊗ₜ e.carrierEquiv x :=
  LinearMap.BilinForm.IsometryEquiv.baseChange_tmul _ a x

/-- An isometry of integral lattices extends to an isometry of the completed rational forms. -/
noncomputable def completedIsometry (e : Isometry L M) :
    (L.completedRationalForm p).IsometryEquiv (M.completedRationalForm p) :=
  e.toIsometryEquiv.baseChange ℚ_[p]

/-- The completed isometry on pure tensors. -/
@[simp]
theorem completedIsometry_tmul (e : Isometry L M) (a : ℚ_[p]) (v : V) :
    e.completedIsometry p (a ⊗ₜ v) = a ⊗ₜ e v :=
  LinearMap.BilinForm.IsometryEquiv.baseChange_tmul _ a v

/-- **Localization is natural in isometries**: the canonical maps `L_p → V_p` and `M_p → W_p`
intertwine the localized and the completed isometries. -/
theorem localizationToCompletion_localCarrierIsometry (e : Isometry L M)
    (x : L.LocalCarrier p) :
    M.localizationToCompletion p (e.localCarrierIsometry p x) =
      e.completedIsometry p (L.localizationToCompletion p x) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a x => simp

/-- Extending the localized isometry of a lattice isometry to the completions recovers the
completed isometry. -/
@[simp]
theorem completedIsometryEquiv_localCarrierIsometry (e : Isometry L M) :
    completedIsometryEquiv p (e.localCarrierIsometry p) = e.completedIsometry p := by
  -- Both are `ℚ_p`-linear, so they agree once they agree on the image of `L_p`, which spans.
  have h := (L.isBaseChange_localizationToCompletion p).algHom_ext
    (completedIsometryEquiv p (e.localCarrierIsometry p)).toLinearEquiv.toLinearMap
    (e.completedIsometry p).toLinearEquiv.toLinearMap fun x ↦ by
      simp [localizationToCompletion_localCarrierIsometry]
  exact DFunLike.ext _ _ fun v ↦ by simpa using LinearMap.congr_fun h v

end Isometry

end IntegralLattice

end TauCeti
