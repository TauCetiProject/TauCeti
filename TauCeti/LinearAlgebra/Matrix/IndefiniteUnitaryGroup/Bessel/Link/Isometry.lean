/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Lattice
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Isometry
public import TauCeti.LinearAlgebra.Pi.Sum
public import TauCeti.LinearAlgebra.SesquilinearForm.Link
public import TauCeti.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.RingTheory.Ideal.BigOperators
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The link isometry of a Bessel isometry

Let `h` be the split form of `ϱ` hyperbolic pairs `(e_a, e*_a)` and the middle form
`diag(1_κ, -N)` of `X₀ ⊥ E z_N`, where `X₀` has an orthonormal basis indexed by `κ` and `z_N` has
the norm `-N`. Let `A` be the span of the `e_a`, so that `A^⊥ / A = X₀ ⊥ E z_N`. The link
`TauCeti.splitLink (middleGram N) γ` of an isometry `γ` is the module of the pairs
(class of `t`, class of `γ⁻¹ t`) for `t` orthogonal to `A` and `γ A`.

* **Stability.** For `u`, `u'` in the unipotent Bessel group `U`, the link of `u⁻¹ γ u'` is the link
  of `γ` (`TauCeti.splitLink_inv_mul_mul_of_mem_besselU`): elements of `U` preserve `A^⊥` and the
  classes, so this is `LinearMap.isometryLink_trans_eq`.
* **Dimension.** For an invertible middle block `T` the link has dimension `|μ|`
  (`TauCeti.finrank_splitLink`); for `diag(1_κ, -N)` with `N ≠ 0` this is `|κ| + 1`
  (`TauCeti.finrank_splitLink_middleGram`).
* **The link isometry.** Write a pair as `(y₀ + λ' z_N, y₀' + λ z_N)` and let `z⁺` be a vector of
  norm `N`, so that the form of `X₀ ⊥ E z⁺` is that of `middleGram (-N) = diag(1_κ, N)`. If it is
  anisotropic, there is a unique isometry `Υ_γ` of `X₀ ⊥ E z⁺` with
  `Υ_γ (y₀ + λ z⁺) = y₀' + λ' z⁺` exactly for the pairs of the link
  (`TauCeti.existsUnique_besselLinkIsometry`, `TauCeti.besselLinkIsometry`,
  `TauCeti.mem_splitLink_iff_besselLinkIsometry`). Exchanging `λ` and `λ'` turns the
  indefinite middle form into the form of `X₀ ⊥ E z⁺`. If `γ w = y` and neither has
  `e*`-coordinates, then `Υ_γ (y₀ + w_z z⁺) = w₀ + y_z z⁺`
  (`TauCeti.besselLinkIsometry_apply_of_mulVec_eq`).
* **Congruent links.** The signed pairing on the middle coordinates of two congruent links belongs
  to the congruence ideal if the first matrix preserves the split form modulo that ideal
  (`TauCeti.toLinearMapₛₗ₂'_comp_inl_sub_mem_of_mem_splitLink`).
* **The link is Lagrangian** for the doubled form `(p, q) ↦ T(p₁, q₁) - T(p₂, q₂)` of the middle
  block: it is isotropic (`TauCeti.toLinearMapₛₗ₂'_comp_inl_eq_of_mem_splitLink`), since on `A^⊥`
  the split form is the form of `T` on the classes, and for invertible `T` it is its own orthogonal
  (`TauCeti.mem_splitLink_iff_forall_toLinearMapₛₗ₂'_eq`), by
  `LinearMap.isometryLink_eq_orthogonalBilin_doubled`. Exchanging `λ` and `λ'`
  (`TauCeti.toLinearMapₛₗ₂'_besselLinkSource_sub_besselLinkTarget`) gives the same statements for
  the difference of the products in `X₀ ⊥ E z⁺` of the sources and of the targets
  (`TauCeti.toLinearMapₛₗ₂'_besselLinkSource_eq_of_mem_splitLink`, and for `N ≠ 0`
  `TauCeti.mem_splitLink_iff_forall_besselLinkSource_eq`).

The dimension and the isometry come from the general statements `LinearMap.finrank_isometryLink`
and `LinearMap.existsUnique_isometry_of_isometryLink` for the reduction of `A^⊥` to its middle
coordinates `TauCeti.splitClass` (`TauCeti.mem_splitLink_iff_mem_isometryLink`), split as `(y₀, λ)`
by `TauCeti.besselClass` (`TauCeti.mem_splitLink_iff_besselPairEquiv_mem_isometryLink`); the
isometry is carried back to functions on `κ ⊕ Unit` by `LinearMap.isometryGroupCongr`.

## References

* Adapted from `New.Filling.link_inv_mul_mul_of_mem_besselU`,
  `New.Filling.finrank_link`, `New.Filling.linkIsometry`, `New.Filling.linkIsometry_linkSource`,
  `New.Filling.mem_link_iff_linkIsometry`, `New.Filling.linkIsometry_eq_of_link_eq`,
  `New.Filling.linkIsometry_inv_mul_mul_of_mem_besselU`,
  `New.Filling.form_linkSource_eq_form_linkTarget`,
  `New.Filling.eq_zero_of_linkSource_or_linkTarget_eq_zero`, `New.mem_link_iff_orthogonal` and
  `New.Filling.linkIsometry_frameImage_mulVec` in
  `src/New/Spanning/Unfolding/Link.lean` of leanprover-community/riemann-hypothesis at
  `bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0,
  Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There the
  link isometry is built from the dimension count directly; here both come from
  `TauCeti.LinearAlgebra.SesquilinearForm.Link`.
-/

public section

open Matrix Module

namespace TauCeti

section Stable

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- **Links are stable under the unipotent Bessel group.** For `u`, `u'` in `U` and any invertible
`γ`, the link of `u⁻¹ γ u'` is the link of `γ`. -/
theorem splitLink_inv_mul_mul_of_mem_besselU {γ : GL (BesselIndex ϱ κ) R}
    {u u' : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T) :
    splitLink T ((u : GL (BesselIndex ϱ κ) R)⁻¹ * γ * (u' : GL (BesselIndex ϱ κ) R)) =
      splitLink T γ := by
  -- an element of `U` keeps the last two blocks of a vector orthogonal to `A`
  have hfix {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ besselU ϱ T)
      {t : BesselIndex ϱ κ → R} (ht : ∀ a, t (.inr (.inr a)) = 0) (i : (κ ⊕ Unit) ⊕ Fin ϱ) :
      matrixLinearEquiv (v : GL (BesselIndex ϱ κ) R) t (.inr i) = t (.inr i) := by
    rw [matrixLinearEquiv, MulEquiv.trans_apply, matrixGeneralLinearEquiv_apply]
    exact mulVec_apply_of_mem_unipotentBelow (i := .inr i)
      ((unipotentBelow_eq_besselU le_rfl).ge hv) (fun c _ ↦ ht c) (fun _ _ ↦ by simp)
  have hperp {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ besselU ϱ T)
      {t : BesselIndex ϱ κ → R} (ht : t ∈ (splitIsotropicFrameSpan R ϱ (κ ⊕ Unit)).orthogonalBilin
        (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T))) :
      matrixLinearEquiv (v : GL (BesselIndex ϱ κ) R) t ∈
        (splitIsotropicFrameSpan R ϱ (κ ⊕ Unit)).orthogonalBilin
          (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)) := by
    have ht' := mem_orthogonalBilin_splitIsotropicFrameSpan_iff.1 ht
    exact mem_orthogonalBilin_splitIsotropicFrameSpan_iff.2 fun a ↦
      (hfix hv ht' (.inr a)).trans (ht' a)
  have hiff {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ besselU ϱ T) (t : BesselIndex ϱ κ → R) :
      matrixLinearEquiv (v : GL (BesselIndex ϱ κ) R) t ∈
          (splitIsotropicFrameSpan R ϱ (κ ⊕ Unit)).orthogonalBilin
            (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)) ↔
        t ∈ (splitIsotropicFrameSpan R ϱ (κ ⊕ Unit)).orthogonalBilin
          (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)) := by
    refine ⟨fun h ↦ ?_, hperp hv⟩
    have := hperp (inv_mem hv) h
    rwa [Subgroup.coe_inv, map_inv, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply] at this
  have hcls {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ besselU ϱ T)
      (x y : (splitIsotropicFrameSpan R ϱ (κ ⊕ Unit)).orthogonalBilin
        (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)))
      (hxy : matrixLinearEquiv (v : GL (BesselIndex ϱ κ) R) (x : BesselIndex ϱ κ → R) = y) :
      splitClass T x = splitClass T y := by
    ext m
    rw [splitClass_apply, splitClass_apply, ← hxy]
    exact (hfix hv (mem_orthogonalBilin_splitIsotropicFrameSpan_iff.1 x.property) (.inl m)).symm
  -- `(u⁻¹ γ u')⁻¹ = u'⁻¹ γ⁻¹ u` acts as `u`, then `γ⁻¹`, then `u'⁻¹`
  have hinv : matrixLinearEquiv
      ((u : GL (BesselIndex ϱ κ) R)⁻¹ * γ * (u' : GL (BesselIndex ϱ κ) R))⁻¹ =
        (matrixLinearEquiv (u : GL (BesselIndex ϱ κ) R)).trans
          ((matrixLinearEquiv γ⁻¹).trans
            (matrixLinearEquiv ((u'⁻¹ : unitaryGroupOf (splitGram ϱ T)) :
              GL (BesselIndex ϱ κ) R))) := by
    ext t
    simp
  ext p
  rw [mem_splitLink_iff_mem_isometryLink, mem_splitLink_iff_mem_isometryLink, hinv,
    LinearMap.isometryLink_trans_eq _ _ _ _ _ (hiff hu) (hiff (inv_mem hu')) (hcls hu)
      (hcls (inv_mem hu'))]

end Stable

section Reduction

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*}

variable (R κ) in
/-- The class `(y₀, λ)` in `A^⊥ / A` of a vector orthogonal to `A`: `TauCeti.splitClass`, with
the middle coordinates `y₀ + λ z_N` split by `LinearEquiv.sumUnitArrowEquivProd`. -/
def besselClass [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} :
    (splitIsotropicFrameSpan R ϱ (κ ⊕ Unit)).orthogonalBilin
        (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)) →ₗ[R]
      (κ → R) × R :=
  (LinearEquiv.sumUnitArrowEquivProd R κ R).toLinearMap.comp (splitClass T)

variable [Fintype κ] [DecidableEq κ]

/-- The form of `diag(1_κ, -N)` in coordinates: `star y₀ ⬝ᵥ y₀' - star λ * N * λ'`. -/
theorem toLinearMapₛₗ₂'_middleGram_apply (N : R) (x y : κ ⊕ Unit → R) :
    toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (middleGram N) x y =
      star (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) - star (x (.inr ())) * N * y (.inr ()) := by
  simp only [toLinearMapₛₗ₂'_apply', dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, middleGram_inl_inl, middleGram_inl_inr,
    middleGram_inr_inl, middleGram_inr_inr, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add, starRingEnd_apply, Function.comp_apply,
    Pi.star_apply, ite_mul, one_mul, zero_mul]
  ring

@[simp]
theorem besselClass_apply {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}
    (t : (splitIsotropicFrameSpan R ϱ (κ ⊕ Unit)).orthogonalBilin
      (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T))) :
    besselClass R κ t =
      (fun j ↦ (t : BesselIndex ϱ κ → R) (.inr (.inl (.inl j))),
        (t : BesselIndex ϱ κ → R) (.inr (.inl (.inr ())))) := by
  simp only [besselClass, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    splitClass_apply, LinearEquiv.sumUnitArrowEquivProd_apply]

/-- On `A^⊥`, the split form of `diag(1_κ, -N)` is the form of the classes:
`star y₀ ⬝ᵥ y₀' - star λ * N * λ'` for the classes `(y₀, λ)` and `(y₀', λ')`. -/
theorem toLinearMapₛₗ₂'_splitGram_middleGram_eq_sub (N : R)
    (x y : (splitIsotropicFrameSpan R ϱ (κ ⊕ Unit)).orthogonalBilin
      (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ (middleGram (κ := κ) N)))) :
    toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ (middleGram N))
        (x : BesselIndex ϱ κ → R) y =
      toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (1 : Matrix κ κ R)
          (besselClass R κ x).1 (besselClass R κ y).1 -
        scalarSesqForm R N (besselClass R κ x).2 (besselClass R κ y).2 := by
  rw [toLinearMapₛₗ₂'_splitGram_eq_splitClass, toLinearMapₛₗ₂'_middleGram_apply]
  simp only [besselClass_apply, splitClass_apply, toLinearMapₛₗ₂'_apply', one_mulVec,
    scalarSesqForm_apply, starRingEnd_apply, Function.comp_def, Pi.star_def]

theorem besselClass_surjective (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    Function.Surjective (besselClass R κ (ϱ := ϱ) (T := T)) :=
  (LinearEquiv.sumUnitArrowEquivProd R κ R).surjective.comp (splitClass_surjective T)

theorem ker_besselClass (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    LinearMap.ker (besselClass R κ (ϱ := ϱ) (T := T)) =
      (splitIsotropicFrameSpan R ϱ (κ ⊕ Unit)).comap (Submodule.subtype _) := by
  rw [besselClass, LinearEquiv.ker_comp, ker_splitClass]

variable (R κ) in
/-- A pair of middle vectors `p = (y₀ + λ' z_N, y₀' + λ z_N)` as the pair of its two classes
`((y₀, λ'), (y₀', λ))`. -/
def besselPairEquiv :
    ((κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) ≃ₗ[R] ((κ → R) × R) × ((κ → R) × R) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ R R).trans
    ((LinearEquiv.sumUnitArrowEquivProd R κ R).prodCongr
      (LinearEquiv.sumUnitArrowEquivProd R κ R))

omit [StarRing R] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem besselPairEquiv_apply (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    besselPairEquiv R κ p = ((fun j ↦ p (.inl (.inl j)), p (.inl (.inr ()))),
      (fun j ↦ p (.inr (.inl j)), p (.inr (.inr ())))) := by
  ext <;> simp [besselPairEquiv]

omit [StarRing R] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem besselPairEquiv_symm_apply (x : ((κ → R) × R) × ((κ → R) × R)) :
    (besselPairEquiv R κ).symm x =
      Sum.elim (Sum.elim x.1.1 fun _ ↦ x.1.2) (Sum.elim x.2.1 fun _ ↦ x.2.2) := by
  rw [LinearEquiv.symm_apply_eq]
  simp

omit [StarRing R] [Fintype κ] [DecidableEq κ]

variable (R κ) in
/-- The class `y₀ + λ z⁺` of the pair `p = (y₀ + λ' z_N, y₀' + λ z_N)`. -/
def besselLinkSource : ((κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) →ₗ[R] κ ⊕ Unit → R :=
  LinearMap.funLeft R R (Sum.elim (fun j ↦ .inl (.inl j)) fun u ↦ .inr (.inr u))

variable (R κ) in
/-- The class `y₀' + λ' z⁺` of the pair `p = (y₀ + λ' z_N, y₀' + λ z_N)`. -/
def besselLinkTarget : ((κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) →ₗ[R] κ ⊕ Unit → R :=
  LinearMap.funLeft R R (Sum.elim (fun j ↦ .inr (.inl j)) fun u ↦ .inl (.inr u))

@[simp]
theorem besselLinkSource_apply_inl (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) (j : κ) :
    besselLinkSource R κ p (.inl j) = p (.inl (.inl j)) :=
  (rfl)

@[simp]
theorem besselLinkSource_apply_inr (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) (u : Unit) :
    besselLinkSource R κ p (.inr u) = p (.inr (.inr u)) :=
  (rfl)

@[simp]
theorem besselLinkTarget_apply_inl (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) (j : κ) :
    besselLinkTarget R κ p (.inl j) = p (.inr (.inl j)) :=
  (rfl)

@[simp]
theorem besselLinkTarget_apply_inr (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) (u : Unit) :
    besselLinkTarget R κ p (.inr u) = p (.inl (.inr u)) :=
  (rfl)

/-- The source of a pair in terms of its two classes `((y₀, λ'), (y₀', λ))`: it is `(y₀, λ)`. -/
theorem sumUnitArrowEquivProd_besselLinkSource (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    LinearEquiv.sumUnitArrowEquivProd R κ R (besselLinkSource R κ p) =
      ((besselPairEquiv R κ p).1.1, (besselPairEquiv R κ p).2.2) := by
  simp

/-- The target of a pair in terms of its two classes `((y₀, λ'), (y₀', λ))`: it is `(y₀', λ')`. -/
theorem sumUnitArrowEquivProd_besselLinkTarget (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    LinearEquiv.sumUnitArrowEquivProd R κ R (besselLinkTarget R κ p) =
      ((besselPairEquiv R κ p).2.1, (besselPairEquiv R κ p).1.2) := by
  simp

variable (R κ) in
/-- The pair `(y₀ + λ' z_N, y₀' + λ z_N)` with classes `a = y₀ + λ z⁺` and `b = y₀' + λ' z⁺`. -/
def besselLinkPair (a b : κ ⊕ Unit → R) : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R :=
  Sum.elim (Sum.elim (a ∘ Sum.inl) (b ∘ Sum.inr)) (Sum.elim (b ∘ Sum.inl) (a ∘ Sum.inr))

@[simp]
theorem besselLinkSource_besselLinkPair (a b : κ ⊕ Unit → R) :
    besselLinkSource R κ (besselLinkPair R κ a b) = a := by
  ext (j | u) <;> simp [besselLinkPair]

@[simp]
theorem besselLinkTarget_besselLinkPair (a b : κ ⊕ Unit → R) :
    besselLinkTarget R κ (besselLinkPair R κ a b) = b := by
  ext (j | u) <;> simp [besselLinkPair]

@[simp]
theorem besselLinkPair_besselLinkSource_besselLinkTarget (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    besselLinkPair R κ (besselLinkSource R κ p) (besselLinkTarget R κ p) = p := by
  ext ((j | u) | (j | u)) <;> simp [besselLinkPair]

omit [CommRing R] in
@[simp]
theorem besselLinkPair_apply_inl_inl (a b : κ ⊕ Unit → R) (j : κ) :
    besselLinkPair R κ a b (.inl (.inl j)) = a (.inl j) := by
  simp [besselLinkPair]

omit [CommRing R] in
@[simp]
theorem besselLinkPair_apply_inl_inr (a b : κ ⊕ Unit → R) (u : Unit) :
    besselLinkPair R κ a b (.inl (.inr u)) = b (.inr u) := by
  simp [besselLinkPair]

omit [CommRing R] in
@[simp]
theorem besselLinkPair_apply_inr_inl (a b : κ ⊕ Unit → R) (j : κ) :
    besselLinkPair R κ a b (.inr (.inl j)) = b (.inl j) := by
  simp [besselLinkPair]

omit [CommRing R] in
@[simp]
theorem besselLinkPair_apply_inr_inr (a b : κ ⊕ Unit → R) (u : Unit) :
    besselLinkPair R κ a b (.inr (.inr u)) = a (.inr u) := by
  simp [besselLinkPair]

@[simp]
theorem besselLinkPair_zero : besselLinkPair R κ 0 0 = 0 := by
  ext ((_ | _) | (_ | _)) <;> simp [besselLinkPair]

/-- Exchanging `λ` and `λ'`: the difference of the products in `X₀ ⊥ E z⁺`, the form of
`diag(1_κ, N)`, of the sources and of the targets of two pairs is the difference of the products by
`diag(1_κ, -N)` of their first and of their second halves. -/
theorem toLinearMapₛₗ₂'_besselLinkSource_sub_besselLinkTarget [StarRing R] [Fintype κ]
    [DecidableEq κ] (N : R) (p q : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (middleGram (-N))
          (besselLinkSource R κ p) (besselLinkSource R κ q) -
        toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (middleGram (-N))
          (besselLinkTarget R κ p) (besselLinkTarget R κ q) =
      toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (middleGram N) (p ∘ Sum.inl)
          (q ∘ Sum.inl) -
        toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (middleGram N) (p ∘ Sum.inr)
          (q ∘ Sum.inr) := by
  simp only [toLinearMapₛₗ₂'_middleGram_apply, Function.comp_def, besselLinkSource_apply_inl,
    besselLinkSource_apply_inr, besselLinkTarget_apply_inl, besselLinkTarget_apply_inr]
  ring

end Reduction

section Isotropy

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ}

section Split

variable {μ : Type*} [Fintype μ] [DecidableEq μ] {T : Matrix μ μ R} {γ : GL (SplitIndex ϱ μ) R}

/-- For an isometry `γ`, the link is the reduced relation of the element `γ⁻¹` of the isometry
group. -/
private theorem mem_splitLink_iff_mem_isometryLink_equivIsometryGroup
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ T)) {p : μ ⊕ μ → R} :
    p ∈ splitLink T γ ↔
      (p ∘ Sum.inl, p ∘ Sum.inr) ∈
        (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)).isometryLink
          (splitIsotropicFrameSpan R ϱ μ) (splitClass T)
          (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩).val := by
  rw [mem_splitLink_iff_mem_isometryLink, unitaryGroupOf.coe_equivIsometryGroup]

local notation "ι" => SplitIndex ϱ μ
local notation "Mat" => Matrix ι ι R

/-- For invertible matrices `g` and `g'` congruent modulo `I`, if `g` preserves the split form
modulo `I`, then `diag(T, -T)` pairs vectors of their links into `I`. Here `T` is the middle Gram
matrix of the split form.

This gives the congruence underlying `New.Filling.HasIntegralLifts.isIntMatrix_linkForm` in
`src/New/Spanning/RemainingTerms/Cut.lean` of the `riemann-hypothesis` formalization
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`). -/
theorem toLinearMapₛₗ₂'_comp_inl_sub_mem_of_mem_splitLink {g g' : GL ι R} {I : Ideal R}
    (hg : ∀ a b : ι → R, star ((g : Mat) *ᵥ a) ⬝ᵥ splitGram ϱ T *ᵥ ((g : Mat) *ᵥ b) -
      star a ⬝ᵥ splitGram ϱ T *ᵥ b ∈ I)
    (hI : ∀ i j, ((g' : Mat) - (g : Mat)) i j ∈ I)
    {p q : μ ⊕ μ → R} (hp : p ∈ splitLink T g) (hq : q ∈ splitLink T g') :
    toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T (p ∘ Sum.inl) (q ∘ Sum.inl) -
      toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T (p ∘ Sum.inr) (q ∘ Sum.inr) ∈ I := by
  rw [mem_splitLink_iff_mem_isometryLink] at hp hq
  have h := LinearMap.doubled_mem_of_mem_isometryLink _ (splitClass T)
    (C := toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T)
    (fun x y ↦ (toLinearMapₛₗ₂'_splitGram_eq_splitClass T x y).symm) (S := I) (fun a b ↦ ?_) hp hq
  · rwa [LinearMap.doubled_apply] at h
  -- write `a = g v` and `b = g' w`, and replace `g'` by `g` in the second argument
  have forward (A : GL ι R) (c : ι → R) :
      ∃ v, matrixLinearEquiv A⁻¹ c = v ∧ (A : Mat) *ᵥ v = c := by
    refine ⟨_, rfl, ?_⟩
    simp only [matrixLinearEquiv, MulEquiv.trans_apply, matrixGeneralLinearEquiv_apply,
      GeneralLinearGroup.mulVec_inv_mulVec]
  obtain ⟨v, hv, rfl⟩ := forward g a
  obtain ⟨w, hw, rfl⟩ := forward g' b
  simp only [hv, hw, toLinearMapₛₗ₂'_apply', starRingEnd_comp_eq_star, SetLike.mem_coe]
  have hchange :
      star ((g : Mat) *ᵥ v) ⬝ᵥ splitGram ϱ T *ᵥ ((g' : Mat) *ᵥ w) -
        star ((g : Mat) *ᵥ v) ⬝ᵥ splitGram ϱ T *ᵥ ((g : Mat) *ᵥ w) ∈ I := by
    rw [← dotProduct_sub, ← mulVec_sub, ← sub_mulVec]
    simp only [dotProduct, mulVec]
    exact I.sum_mem fun i _ ↦ I.mul_mem_left _ <|
      I.sum_mem fun j _ ↦ I.mul_mem_left _ <|
        I.sum_mem fun k _ ↦ I.mul_mem_right _ (hI j k)
  simpa only [sub_add_sub_cancel] using I.add_mem hchange (hg v w)

/-- The signed pairing of `p` in the link of `g` with `q` in the link of a matrix `g'` congruent
to `g` modulo `I` belongs to `I` when `g` is an isometry of the split form. -/
theorem toLinearMapₛₗ₂'_comp_inl_sub_mem_of_mem_unitaryGroupOf {g g' : GL ι R}
    (hg : g ∈ unitaryGroupOf (splitGram ϱ T)) {I : Ideal R}
    (hI : ∀ i j, ((g' : Mat) - (g : Mat)) i j ∈ I)
    {p q : μ ⊕ μ → R} (hp : p ∈ splitLink T g) (hq : q ∈ splitLink T g') :
    toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T (p ∘ Sum.inl) (q ∘ Sum.inl) -
      toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T (p ∘ Sum.inr) (q ∘ Sum.inr) ∈ I := by
  refine toLinearMapₛₗ₂'_comp_inl_sub_mem_of_mem_splitLink (fun a b ↦ ?_) hI hp hq
  rw [(mem_unitaryGroupOf_iff_forall_dotProduct.1 hg) a b, sub_self]
  exact I.zero_mem

/-- **The link is isotropic.** For pairs `p`, `q` in the link of `γ`, the products by `T` of their
first halves and of their second halves agree. -/
theorem toLinearMapₛₗ₂'_comp_inl_eq_of_mem_splitLink (hγ : γ ∈ unitaryGroupOf (splitGram ϱ T))
    {p q : μ ⊕ μ → R} (hp : p ∈ splitLink T γ) (hq : q ∈ splitLink T γ) :
    toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T (p ∘ Sum.inl) (q ∘ Sum.inl) =
      toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T (p ∘ Sum.inr) (q ∘ Sum.inr) := by
  exact sub_eq_zero.1 (Ideal.mem_bot.1 <|
    toLinearMapₛₗ₂'_comp_inl_sub_mem_of_mem_unitaryGroupOf (I := ⊥) hγ
      (fun i j ↦ by simp) hp hq)

end Split

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {N : R} {γ : GL (BesselIndex ϱ κ) R}

/-- The link of an invertible `γ`, for any middle block `T`, read through the classes `(y₀, λ)` of
`TauCeti.besselClass`. -/
theorem mem_splitLink_iff_besselPairEquiv_mem_isometryLink
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R} :
    p ∈ splitLink T γ ↔
      besselPairEquiv R κ p ∈
        (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)).isometryLink
          (splitIsotropicFrameSpan R ϱ (κ ⊕ Unit)) (besselClass R κ) (matrixLinearEquiv γ⁻¹) := by
  rw [mem_splitLink_iff_mem_isometryLink, LinearMap.mem_isometryLink_iff,
    LinearMap.mem_isometryLink_iff]
  refine exists₂_congr fun x y ↦ and_congr_right fun _ ↦ ?_
  simp only [besselClass_apply, besselPairEquiv_apply, splitClass_apply, Prod.mk.injEq,
    funext_iff, Function.comp_apply, Sum.forall, Unique.forall_iff, PUnit.default_eq_unit]

/-- For pairs `p`, `q` in the link, the products in `X₀ ⊥ E z⁺` of their sources and of their
targets agree. -/
theorem toLinearMapₛₗ₂'_besselLinkSource_eq_of_mem_splitLink
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {p q : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R} (hp : p ∈ splitLink (middleGram N) γ)
    (hq : q ∈ splitLink (middleGram N) γ) :
    toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (middleGram (-N))
        (besselLinkSource R κ p) (besselLinkSource R κ q) =
      toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (middleGram (-N))
        (besselLinkTarget R κ p) (besselLinkTarget R κ q) := by
  rw [← sub_eq_zero, toLinearMapₛₗ₂'_besselLinkSource_sub_besselLinkTarget, sub_eq_zero]
  exact toLinearMapₛₗ₂'_comp_inl_eq_of_mem_splitLink hγ hp hq

end Isotropy

section Link

variable {K : Type*} [Field K] [StarRing K] {ϱ : ℕ}

section Split

variable {μ : Type*} [Fintype μ] [DecidableEq μ] {T : Matrix μ μ K} {γ : GL (SplitIndex ϱ μ) K}

/-- The link of an isometry `γ` of the split form of an invertible `T` has dimension `|μ|`, the
dimension of `A^⊥ / A`. -/
theorem finrank_splitLink (hT : IsUnit T) (hγ : γ ∈ unitaryGroupOf (splitGram ϱ T)) :
    finrank K (splitLink T γ) = Fintype.card μ := by
  have h : splitLink T γ =
      ((toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ T)).isometryLink
        (splitIsotropicFrameSpan K ϱ μ) (splitClass T)
        (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩).val).comap
          (LinearEquiv.sumArrowLequivProdArrow μ μ K K).toLinearMap := by
    ext p
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.sumArrowLequivProdArrow_apply]
    exact mem_splitLink_iff_mem_isometryLink_equivIsometryGroup hγ
  rw [h, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  refine (LinearMap.finrank_isometryLink (τ := starRingAut) _ _ _
    (separatingLeft_toLinearMapₛₗ₂'_splitGram hT)
    (splitIsotropicFrameSpan_le_orthogonalBilin _) (splitClass_surjective _)
    (ker_splitClass _)).trans ?_
  simp

/-- **The link is a Lagrangian.** For invertible `T`, a pair `p` lies in the link if and only if
the products by `T` of the first halves and of the second halves of `p` and of every pair of the
link agree: the link is isotropic of half the dimension of the space of pairs. -/
theorem mem_splitLink_iff_forall_toLinearMapₛₗ₂'_eq (hT : IsUnit T)
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ T)) {p : μ ⊕ μ → K} :
    p ∈ splitLink T γ ↔ ∀ q ∈ splitLink T γ,
      toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) T (q ∘ Sum.inl) (p ∘ Sum.inl) =
        toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) T (q ∘ Sum.inr) (p ∘ Sum.inr) := by
  have hL := LinearMap.isometryLink_eq_orthogonalBilin_doubled (τ := starRingAut) _ (splitClass T)
    (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩)
    (C := toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) T)
    (separatingLeft_toLinearMapₛₗ₂'_splitGram hT)
    (splitIsotropicFrameSpan_le_orthogonalBilin _) (splitClass_surjective _) (ker_splitClass _)
    (fun x y ↦ (toLinearMapₛₗ₂'_splitGram_eq_splitClass T x y).symm)
  refine (mem_splitLink_iff_mem_isometryLink_equivIsometryGroup hγ).trans
    ((SetLike.ext_iff.1 hL _).trans ?_)
  rw [Submodule.mem_orthogonalBilin,
    (LinearEquiv.sumArrowLequivProdArrow μ μ K K).surjective.forall]
  simp only [LinearEquiv.sumArrowLequivProdArrow_apply,
    mem_splitLink_iff_mem_isometryLink_equivIsometryGroup hγ]
  exact forall₂_congr fun _ _ ↦ (Eq.congr_left (LinearMap.doubled_apply _ _ _)).trans sub_eq_zero

end Split

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {N : K} {γ : GL (BesselIndex ϱ κ) K}

/-- The link of an isometry `γ` of the split form of `diag(1_κ, -N)`, `N ≠ 0`, has dimension
`|κ| + 1`. -/
theorem finrank_splitLink_middleGram (hN : N ≠ 0)
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    finrank K (splitLink (middleGram N) γ) = Fintype.card κ + 1 := by
  rw [finrank_splitLink (isUnit_middleGram hN.isUnit) hγ, Fintype.card_sum, Fintype.card_unit]

/-- **The link is a Lagrangian.** If `N ≠ 0`, a pair `p` lies in the link if and only if it is
orthogonal to the link for the form `(p, q) ↦ C(source p, source q) - C(target p, target q)`,
where `C` is the form of `X₀ ⊥ E z⁺`. -/
theorem mem_splitLink_iff_forall_besselLinkSource_eq (hN : N ≠ 0)
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ splitLink (middleGram N) γ ↔
      ∀ q ∈ splitLink (middleGram N) γ,
        toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (middleGram (-N))
            (besselLinkSource K κ q) (besselLinkSource K κ p) =
          toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (middleGram (-N))
            (besselLinkTarget K κ q) (besselLinkTarget K κ p) := by
  rw [mem_splitLink_iff_forall_toLinearMapₛₗ₂'_eq (isUnit_middleGram hN.isUnit) hγ]
  refine forall₂_congr fun q _ ↦ ?_
  rw [← sub_eq_zero (b := toLinearMapₛₗ₂' K _ _ _ (besselLinkTarget K κ q) _),
    toLinearMapₛₗ₂'_besselLinkSource_sub_besselLinkTarget, sub_eq_zero]

/-- **The link isometry.** Let `N` be such that the form of `diag(1_κ, N)`, that is of
`X₀ ⊥ E z⁺`, is anisotropic, and let `γ` be an isometry of the split form of `diag(1_κ, -N)`.
There is a unique isometry `Υ` of `X₀ ⊥ E z⁺` whose graph, read through `besselLinkSource` and
`besselLinkTarget`, is the link of `γ`. -/
theorem existsUnique_besselLinkIsometry
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    ∃! u : (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K)
        (middleGram (κ := κ) (-N))).isometryGroup,
      ∀ p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K,
        p ∈ splitLink (middleGram N) γ ↔
          (u : (κ ⊕ Unit → K) ≃ₗ[K] (κ ⊕ Unit → K)) (besselLinkSource K κ p) =
            besselLinkTarget K κ p := by
  have hN₀ : IsUnit N := (isLeftRegular_of_anisotropic_middleGram_neg hpos).ne_zero.isUnit
  let e := LinearEquiv.sumUnitArrowEquivProd K κ K
  -- the form of `X₀ ⊥ E z⁺` on pairs `(y₀, λ)`: the sum of `star y₀ ⬝ᵥ y₀'` and `star λ * N * λ'`
  let F := toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (1 : Matrix κ κ K)
  let C : ((κ → K) × K) →ₛₗ[starRingEnd K] ((κ → K) × K) →ₗ[K] K :=
    (F.comp (LinearMap.fst K _ _)).compl₂ (LinearMap.fst K _ _) +
      ((scalarSesqForm K N).comp (LinearMap.snd K _ _)).compl₂ (LinearMap.snd K _ _)
  have he (x y : κ ⊕ Unit → K) : C (e x) (e y) =
      toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (middleGram (-N)) x y := by
    simp only [C, F, e, LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.sumUnitArrowEquivProd_apply]
    rw [toLinearMapₛₗ₂'_middleGram_apply, toLinearMapₛₗ₂'_apply', one_mulVec, scalarSesqForm_apply,
      starRingEnd_comp_eq_star, mul_neg, neg_mul, sub_neg_eq_add]
    simp only [Function.comp_def]
  have hdef (x : (κ → K) × K) (hx : C x x = 0) : x = 0 := by
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [he, toLinearMapₛₗ₂'_apply', starRingEnd_comp_eq_star] at hx
    rw [hpos v hx, map_zero]
  have hC : ∃! u : C.isometryGroup, ∀ x y : (κ → K) × K,
      (x, y) ∈ (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K)
          (splitGram ϱ (middleGram N))).isometryLink
            (splitIsotropicFrameSpan K ϱ (κ ⊕ Unit)) (besselClass K κ)
            (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩).val ↔
        u.val (x.1, y.2) = (y.1, x.2) :=
    LinearMap.existsUnique_isometry_of_isometryLink (τ := starRingAut) _ (besselClass K κ)
      (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩) F (scalarSesqForm K N)
      (separatingLeft_toLinearMapₛₗ₂'_splitGram (isUnit_middleGram hN₀))
      (splitIsotropicFrameSpan_le_orthogonalBilin _) (besselClass_surjective _)
      (ker_besselClass _) (toLinearMapₛₗ₂'_splitGram_middleGram_eq_sub N) hdef
  refine ((LinearMap.isometryGroupCongr e he).toEquiv.existsUnique_congr fun u ↦ ?_).2 hC
  rw [← Prod.forall', (besselPairEquiv K κ).surjective.forall]
  refine forall_congr' fun p ↦ ?_
  -- `e` carries the source and target of `p` to the exchanged classes of `p`
  rw [mem_splitLink_iff_besselPairEquiv_mem_isometryLink,
    ← unitaryGroupOf.coe_equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩,
    ← sumUnitArrowEquivProd_besselLinkSource, ← sumUnitArrowEquivProd_besselLinkTarget,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, LinearMap.coe_isometryGroupCongr_apply,
    LinearEquiv.symm_apply_apply, e.injective.eq_iff]

open Classical in
/-- The link isometry `Υ_γ` of `X₀ ⊥ E z⁺`: for a pair `(y₀ + λ' z_N, y₀' + λ z_N)` in the link of
`γ`, it sends `y₀ + λ z⁺` to `y₀' + λ' z⁺` (`TauCeti.mem_splitLink_iff_besselLinkIsometry`). It is
the identity when the form of `X₀ ⊥ E z⁺` is isotropic
(`TauCeti.besselLinkIsometry_of_not_anisotropic`). -/
noncomputable def besselLinkIsometry (N : K)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (middleGram (κ := κ) (-N))).isometryGroup :=
  if hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0 then
    (existsUnique_besselLinkIsometry hpos γ.property).exists.choose
  else 1

/-- If the form of `X₀ ⊥ E z⁺` is anisotropic, the link of `γ` is the graph of `Υ_γ`. -/
theorem mem_splitLink_iff_besselLinkIsometry
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) ↔
      (besselLinkIsometry N γ).val (besselLinkSource K κ p) = besselLinkTarget K κ p := by
  rw [besselLinkIsometry, dite_eq_left hpos]
  exact (existsUnique_besselLinkIsometry hpos γ.property).exists.choose_spec p

/-- **The link isometry on a pair of vectors.** Let the form of `X₀ ⊥ E z⁺` be anisotropic. If
`γ w = y` and neither `y` nor `w` has `e*`-coordinates, then `Υ_γ` sends `y₀ + w_z z⁺` to
`w₀ + y_z z⁺`, where `y₀`, `w₀` are the parts in `X₀` and `y_z`, `w_z` the `z`-coordinates. -/
theorem besselLinkIsometry_apply_of_mulVec_eq
    (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))} {y w : BesselIndex ϱ κ → K}
    (hwy : ((γ : GL (BesselIndex ϱ κ) K) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) *ᵥ w = y)
    (hy : ∀ a : Fin ϱ, y (.inr (.inr a)) = 0) (hw : ∀ a : Fin ϱ, w (.inr (.inr a)) = 0) :
    (besselLinkIsometry N γ).val
        (Sum.elim (fun i ↦ y (.inr (.inl (.inl i)))) fun _ ↦ w (BesselIndex.z ϱ κ)) =
      Sum.elim (fun i ↦ w (.inr (.inl (.inl i)))) fun _ ↦ y (BesselIndex.z ϱ κ) := by
  -- The pair of the middle blocks of `y` and `w` lies in the link.
  set p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K :=
    Sum.elim (fun i ↦ y (.inr (.inl i))) (fun i ↦ w (.inr (.inl i)))
  have hp : p ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) := by
    refine mem_splitLink_iff.2 ⟨fun a ↦ w (.inl a), ?_⟩
    have hw' : Sum.elim (fun a ↦ w (.inl a)) (Sum.elim (p ∘ Sum.inr) 0) = w := by
      funext k
      rcases k with a | i | a
      exacts [rfl, rfl, (hw a).symm]
    rw [hw', hwy]
    funext k
    rcases k with i | a
    exacts [rfl, hy a]
  have h := (mem_splitLink_iff_besselLinkIsometry hpos γ).1 hp
  have hs : besselLinkSource K κ p =
      Sum.elim (fun i ↦ y (.inr (.inl (.inl i)))) fun _ ↦ w (BesselIndex.z ϱ κ) := by
    funext k
    rcases k with i | ⟨⟩
    exacts [besselLinkSource_apply_inl p i, besselLinkSource_apply_inr p ()]
  have ht : besselLinkTarget K κ p =
      Sum.elim (fun i ↦ w (.inr (.inl (.inl i)))) fun _ ↦ y (BesselIndex.z ϱ κ) := by
    funext k
    rcases k with i | ⟨⟩
    exacts [besselLinkTarget_apply_inl p i, besselLinkTarget_apply_inr p ()]
  rwa [hs, ht] at h

/-- If the form of `X₀ ⊥ E z⁺` is not anisotropic, `Υ_γ` is the identity by convention. -/
theorem besselLinkIsometry_of_not_anisotropic
    (h : ¬ ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) : besselLinkIsometry N γ = 1 :=
  dite_eq_right h

/-- Two isometries with the same link have the same link isometry. -/
theorem besselLinkIsometry_eq_of_splitLink_eq
    {γ γ' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (h : splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) =
      splitLink (middleGram N) (γ' : GL (BesselIndex ϱ κ) K)) :
    besselLinkIsometry N γ = besselLinkIsometry N γ' := by
  by_cases hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0
  · exact (existsUnique_besselLinkIsometry hpos γ.property).unique
      (fun _ ↦ mem_splitLink_iff_besselLinkIsometry hpos γ)
      (fun _ ↦ h ▸ mem_splitLink_iff_besselLinkIsometry hpos γ')
  · rw [besselLinkIsometry_of_not_anisotropic hpos, besselLinkIsometry_of_not_anisotropic hpos]

/-- **The link isometry is stable under `U`**: for `u`, `u'` in the unipotent Bessel group,
`Υ_{u⁻¹ γ u'} = Υ_γ`. -/
theorem besselLinkIsometry_inv_mul_mul_of_mem_besselU
    {γ u u' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hu : u ∈ besselU ϱ (middleGram N)) (hu' : u' ∈ besselU ϱ (middleGram N)) :
    besselLinkIsometry N (u⁻¹ * γ * u') = besselLinkIsometry N γ :=
  besselLinkIsometry_eq_of_splitLink_eq (splitLink_inv_mul_mul_of_mem_besselU hu hu')

variable (hpos : ∀ v : κ ⊕ Unit → K, star v ⬝ᵥ middleGram (-N) *ᵥ v = 0 → v = 0)
  (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
include hpos

/-- If the form of `X₀ ⊥ E z⁺` is anisotropic, every class `a` of `X₀ ⊥ E z⁺` is
`besselLinkSource p` for a pair `p` in the link. -/
theorem besselLinkPair_mem_splitLink (a : κ ⊕ Unit → K) :
    besselLinkPair K κ a ((besselLinkIsometry N γ).val a) ∈
      splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) := by
  rw [mem_splitLink_iff_besselLinkIsometry hpos, besselLinkSource_besselLinkPair,
    besselLinkTarget_besselLinkPair]

/-- If the form of `X₀ ⊥ E z⁺` is anisotropic, a pair in the link with vanishing source vanishes. -/
theorem eq_zero_of_mem_splitLink_of_besselLinkSource_eq_zero {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K}
    (hp : p ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K))
    (h : besselLinkSource K κ p = 0) : p = 0 := by
  have ht := (mem_splitLink_iff_besselLinkIsometry hpos γ).1 hp
  rw [h, map_zero] at ht
  rw [← besselLinkPair_besselLinkSource_besselLinkTarget p, h, ← ht, besselLinkPair_zero]

/-- If the form of `X₀ ⊥ E z⁺` is anisotropic, a pair in the link with vanishing target vanishes. -/
theorem eq_zero_of_mem_splitLink_of_besselLinkTarget_eq_zero {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K}
    (hp : p ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K))
    (h : besselLinkTarget K κ p = 0) : p = 0 := by
  refine eq_zero_of_mem_splitLink_of_besselLinkSource_eq_zero hpos γ hp ?_
  have ht := (mem_splitLink_iff_besselLinkIsometry hpos γ).1 hp
  rw [h, LinearEquiv.map_eq_zero_iff] at ht
  exact ht

end Link

end TauCeti
