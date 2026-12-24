/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Isometry
public import TauCeti.LinearAlgebra.Pi.Sum
public import TauCeti.LinearAlgebra.SesquilinearForm.Link
public import TauCeti.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent
import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Basic
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Rank
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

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
  norm `N`. If the form `star y₀ ⬝ᵥ y₀ + star λ * N * λ` of `X₀ ⊥ E z⁺`
  (`TauCeti.besselLinkForm`) is anisotropic, there is a unique isometry `Υ_γ` of `X₀ ⊥ E z⁺` with
  `Υ_γ (y₀ + λ z⁺) = y₀' + λ' z⁺` exactly for the pairs of the link
  (`TauCeti.existsUnique_besselLinkIsometry`, `TauCeti.besselLinkIsometry`,
  `TauCeti.mem_splitLink_iff_besselLinkIsometry`). Exchanging `λ` and `λ'` turns the
  indefinite middle form into the form `besselLinkForm` of `X₀ ⊥ E z⁺`.
* **The link is Lagrangian** for the doubled form `(p, q) ↦ T(p₁, q₁) - T(p₂, q₂)` of the middle
  block: it is isotropic (`TauCeti.toLinearMapₛₗ₂'_comp_inl_eq_of_mem_splitLink`), since on `A^⊥`
  the split form is the form of `T` on the classes, and for invertible `T` it is its own orthogonal
  (`TauCeti.mem_splitLink_iff_forall_toLinearMapₛₗ₂'_eq`), by the dimension count. Exchanging `λ`
  and `λ'` (`TauCeti.besselLinkForm_sub_besselLinkForm`) gives the same statements for the
  difference of the forms `besselLinkForm` of the sources and of the targets
  (`TauCeti.besselLinkForm_besselLinkSource_eq`, and for `N ≠ 0`
  `TauCeti.mem_splitLink_iff_forall_besselLinkForm_eq`).

The dimension and the isometry come from the general statements `LinearMap.finrank_isometryLink`
and `LinearMap.existsUnique_isometry_of_isometryLink` for the reduction of `A^⊥` to its middle
coordinates `TauCeti.splitClass` (`TauCeti.mem_splitLink_iff_mem_isometryLink`), split as `(y₀, λ)`
by `TauCeti.besselClass` (`TauCeti.mem_splitLink_iff_besselPairEquiv_mem_isometryLink`).

## References

* Adapted from `New.Filling.link_inv_mul_mul_of_mem_besselU`,
  `New.Filling.finrank_link`, `New.Filling.linkIsometry`, `New.Filling.linkIsometry_linkSource`,
  `New.Filling.mem_link_iff_linkIsometry`, `New.Filling.linkIsometry_eq_of_link_eq`,
  `New.Filling.linkIsometry_inv_mul_mul_of_mem_besselU`,
  `New.Filling.form_linkSource_eq_form_linkTarget`,
  `New.Filling.eq_zero_of_linkSource_or_linkTarget_eq_zero` and `New.mem_link_iff_orthogonal` in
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

/-- **Links are stable under the unipotent Bessel group.** For `u`, `u'` in `U`, the link of
`u⁻¹ γ u'` is the link of `γ`. -/
theorem splitLink_inv_mul_mul_of_mem_besselU {γ u u' : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T) :
    splitLink T ((u⁻¹ * γ * u' : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) =
      splitLink T (γ : GL (BesselIndex ϱ κ) R) := by
  -- an element of `U` keeps the last two blocks of a vector orthogonal to `A`
  have hfix {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ besselU ϱ T)
      {t : BesselIndex ϱ κ → R} (ht : ∀ a, t (.inr (.inr a)) = 0) (i : (κ ⊕ Unit) ⊕ Fin ϱ) :
      matrixLinearEquiv (v : GL (BesselIndex ϱ κ) R) t (.inr i) = t (.inr i) :=
    (congrFun (matrixGeneralLinearEquiv_apply _ t) _).trans
      (mulVec_apply_of_mem_unipotentBelow (i := .inr i) ((unipotentBelow_eq_besselU le_rfl).ge hv)
        (fun c _ ↦ ht c) (fun _ _ ↦ by simp))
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
      ((u⁻¹ * γ * u' : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R)⁻¹ =
        (matrixLinearEquiv (u : GL (BesselIndex ϱ κ) R)).trans
          ((matrixLinearEquiv (γ : GL (BesselIndex ϱ κ) R)⁻¹).trans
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

variable (R κ) in
/-- The form `((y₀, λ), (y₀', λ')) ↦ star y₀ ⬝ᵥ y₀' + star λ * N * λ'` of `X₀ ⊥ E z⁺`, where
`X₀` has the orthonormal basis indexed by `κ` and `z⁺` has the norm `N`. -/
def besselLinkForm [Fintype κ] [DecidableEq κ] (N : R) :
    ((κ → R) × R) →ₛₗ[starRingEnd R] ((κ → R) × R) →ₗ[R] R :=
  ((toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (1 : Matrix κ κ R)).comp
    (LinearMap.fst R (κ → R) R)).compl₂
      (LinearMap.fst R (κ → R) R) +
    ((scalarSesqForm R N).comp (LinearMap.snd R (κ → R) R)).compl₂ (LinearMap.snd R (κ → R) R)

@[simp]
theorem besselLinkForm_apply [Fintype κ] [DecidableEq κ] (N : R) (x y : (κ → R) × R) :
    besselLinkForm R κ N x y = star x.1 ⬝ᵥ y.1 + star x.2 * N * y.2 := by
  simp only [besselLinkForm, LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, toLinearMapₛₗ₂'_apply',
    starRingEnd_comp_eq_star, scalarSesqForm_apply, one_mulVec]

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
def besselLinkSource : ((κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) →ₗ[R] (κ → R) × R :=
  (LinearMap.funLeft R R fun j ↦ .inl (.inl j)).prod (LinearMap.proj (.inr (.inr ())))

variable (R κ) in
/-- The class `y₀' + λ' z⁺` of the pair `p = (y₀ + λ' z_N, y₀' + λ z_N)`. -/
def besselLinkTarget : ((κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) →ₗ[R] (κ → R) × R :=
  (LinearMap.funLeft R R fun j ↦ .inr (.inl j)).prod (LinearMap.proj (.inl (.inr ())))

@[simp]
theorem besselLinkSource_fst (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    (besselLinkSource R κ p).1 = fun j ↦ p (.inl (.inl j)) :=
  (rfl)

@[simp]
theorem besselLinkSource_snd (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    (besselLinkSource R κ p).2 = p (.inr (.inr ())) :=
  (rfl)

@[simp]
theorem besselLinkTarget_fst (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    (besselLinkTarget R κ p).1 = fun j ↦ p (.inr (.inl j)) :=
  (rfl)

@[simp]
theorem besselLinkTarget_snd (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    (besselLinkTarget R κ p).2 = p (.inl (.inr ())) :=
  (rfl)

/-- The source of a pair in terms of its two classes `((y₀, λ'), (y₀', λ))`: it is `(y₀, λ)`. -/
theorem besselLinkSource_eq_besselPairEquiv (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    besselLinkSource R κ p = ((besselPairEquiv R κ p).1.1, (besselPairEquiv R κ p).2.2) := by
  ext <;> simp

/-- The target of a pair in terms of its two classes `((y₀, λ'), (y₀', λ))`: it is `(y₀', λ')`. -/
theorem besselLinkTarget_eq_besselPairEquiv (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    besselLinkTarget R κ p = ((besselPairEquiv R κ p).2.1, (besselPairEquiv R κ p).1.2) := by
  ext <;> simp

variable (R κ) in
/-- The pair `(y₀ + λ' z_N, y₀' + λ z_N)` with classes `a = (y₀, λ)` and `b = (y₀', λ')`. -/
def besselLinkPair (a b : (κ → R) × R) : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R :=
  Sum.elim (Sum.elim a.1 fun _ ↦ b.2) (Sum.elim b.1 fun _ ↦ a.2)

@[simp]
theorem besselLinkSource_besselLinkPair (a b : (κ → R) × R) :
    besselLinkSource R κ (besselLinkPair R κ a b) = a :=
  (rfl)

@[simp]
theorem besselLinkTarget_besselLinkPair (a b : (κ → R) × R) :
    besselLinkTarget R κ (besselLinkPair R κ a b) = b :=
  (rfl)

@[simp]
theorem besselLinkPair_besselLinkSource_besselLinkTarget (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    besselLinkPair R κ (besselLinkSource R κ p) (besselLinkTarget R κ p) = p := by
  ext ((j | ⟨⟩) | (j | ⟨⟩)) <;> simp [besselLinkPair]

@[simp]
theorem besselLinkPair_zero : besselLinkPair R κ 0 0 = 0 := by
  ext ((_ | ⟨⟩) | (_ | ⟨⟩)) <;> simp [besselLinkPair]

/-- Exchanging `λ` and `λ'`: the difference of the `besselLinkForm` products of the sources and of
the targets of two pairs is the difference of the products by `diag(1_κ, -N)` of their first and
of their second halves. -/
theorem besselLinkForm_sub_besselLinkForm [StarRing R] [Fintype κ] [DecidableEq κ] (N : R)
    (p q : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    besselLinkForm R κ N (besselLinkSource R κ p) (besselLinkSource R κ q) -
        besselLinkForm R κ N (besselLinkTarget R κ p) (besselLinkTarget R κ q) =
      toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (middleGram N) (p ∘ Sum.inl)
          (q ∘ Sum.inl) -
        toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (middleGram N) (p ∘ Sum.inr)
          (q ∘ Sum.inr) := by
  rw [toLinearMapₛₗ₂'_middleGram_apply, toLinearMapₛₗ₂'_middleGram_apply]
  simp only [besselLinkForm_apply, besselLinkSource_fst, besselLinkSource_snd,
    besselLinkTarget_fst, besselLinkTarget_snd, Function.comp_def]
  ring

end Reduction

section Link

variable {K : Type*} [Field K] [StarRing K] {ϱ : ℕ}

section Split

variable {μ : Type*} [Fintype μ] [DecidableEq μ] {T : Matrix μ μ K} {γ : GL (SplitIndex ϱ μ) K}

/-- For an isometry `γ`, the link is the reduced relation of the element `γ⁻¹` of the isometry
group. -/
private theorem mem_splitLink_iff_mem_isometryLink_equivIsometryGroup
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ T)) {p : μ ⊕ μ → K} :
    p ∈ splitLink T γ ↔
      (p ∘ Sum.inl, p ∘ Sum.inr) ∈
        (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ T)).isometryLink
          (splitIsotropicFrameSpan K ϱ μ) (splitClass T)
          (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩).val := by
  have h : (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩).val = matrixLinearEquiv γ⁻¹ :=
    LinearEquiv.ext fun v ↦ (unitaryGroupOf.equivIsometryGroup_apply _ _ v).trans
      (matrixGeneralLinearEquiv_apply _ v).symm
  rw [mem_splitLink_iff_mem_isometryLink, h]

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

/-- **The link is isotropic.** For pairs `p`, `q` in the link of `γ`, the products by `T` of their
first halves and of their second halves agree. -/
theorem toLinearMapₛₗ₂'_comp_inl_eq_of_mem_splitLink (hγ : γ ∈ unitaryGroupOf (splitGram ϱ T))
    {p q : μ ⊕ μ → K} (hp : p ∈ splitLink T γ) (hq : q ∈ splitLink T γ) :
    toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) T (p ∘ Sum.inl) (q ∘ Sum.inl) =
      toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) T (p ∘ Sum.inr) (q ∘ Sum.inr) := by
  have h := LinearMap.isometryLink_le_orthogonalBilin_doubled _ (splitClass T)
    (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩)
    (C := toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) T)
    (fun x y ↦ (toLinearMapₛₗ₂'_splitGram_eq_splitClass T x y).symm)
    ((mem_splitLink_iff_mem_isometryLink_equivIsometryGroup hγ).1 hq) _
    ((mem_splitLink_iff_mem_isometryLink_equivIsometryGroup hγ).1 hp)
  rwa [LinearMap.doubled_apply, sub_eq_zero] at h

/-- **The link is a Lagrangian.** For invertible `T`, a pair `p` lies in the link if and only if
the products by `T` of the first halves and of the second halves of `p` and of every pair of the
link agree: the link is isotropic of half the dimension of the space of pairs. -/
theorem mem_splitLink_iff_forall_toLinearMapₛₗ₂'_eq (hT : IsUnit T)
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ T)) {p : μ ⊕ μ → K} :
    p ∈ splitLink T γ ↔ ∀ q ∈ splitLink T γ,
      toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) T (q ∘ Sum.inl) (p ∘ Sum.inl) =
        toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) T (q ∘ Sum.inr) (p ∘ Sum.inr) := by
  set e := LinearEquiv.sumArrowLequivProdArrow μ μ K K
  have he (q : μ ⊕ μ → K) : e q = (q ∘ Sum.inl, q ∘ Sum.inr) :=
    LinearEquiv.sumArrowLequivProdArrow_apply q
  set L := (splitLink T γ).map e.toLinearMap
  have hL : L ≤ L.orthogonalBilin (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) T).doubled := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simpa [he, LinearMap.doubled_apply, sub_eq_zero] using
      toLinearMapₛₗ₂'_comp_inl_eq_of_mem_splitLink hγ hq hp
  have hsep : (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) T).SeparatingLeft :=
    LinearMap.separatingLeft_of_isUnit_toMatrix₂ star_injective (Pi.basisFun K _) (by simpa)
  have hsum : finrank K L + finrank K (L.orthogonalBilin
      (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) T).doubled) =
        finrank K ((μ → K) × (μ → K)) :=
    L.finrank_add_finrank_orthogonalBilin (σ := starRingAut)
      ((LinearMap.separatingLeft_doubled_iff _).2 hsep)
  have hL' := Submodule.eq_of_le_of_finrank_eq hL (by
    rw [e.finrank_map_eq, finrank_splitLink hT hγ, finrank_prod, finrank_fintype_fun_eq_card]
      at hsum
    rw [e.finrank_map_eq, finrank_splitLink hT hγ]
    omega)
  have hmem (q : μ ⊕ μ → K) : q ∈ splitLink T γ ↔ e q ∈ L := by simp [L]
  rw [hmem, hL', Submodule.mem_orthogonalBilin]
  simp only [L, Submodule.mem_map, LinearEquiv.coe_toLinearMap, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, LinearMap.doubled_apply, he, sub_eq_zero]

end Split

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {N : K} {γ : GL (BesselIndex ϱ κ) K}

/-- The link of an isometry `γ` of the split form of `diag(1_κ, -N)`, `N ≠ 0`, has dimension
`|κ| + 1`. -/
theorem finrank_splitLink_middleGram (hN : N ≠ 0)
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    finrank K (splitLink (middleGram N) γ) = Fintype.card κ + 1 := by
  rw [finrank_splitLink (isUnit_middleGram hN.isUnit) hγ, Fintype.card_sum, Fintype.card_unit]

/-- The link of `γ` read through the classes `(y₀, λ)` of `TauCeti.besselClass`. -/
theorem mem_splitLink_iff_besselPairEquiv_mem_isometryLink
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ splitLink (middleGram N) γ ↔
      besselPairEquiv K κ p ∈
        (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ (middleGram N))).isometryLink
          (splitIsotropicFrameSpan K ϱ (κ ⊕ Unit)) (besselClass K κ)
          (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩).val := by
  rw [mem_splitLink_iff_mem_isometryLink_equivIsometryGroup hγ, LinearMap.mem_isometryLink_iff,
    LinearMap.mem_isometryLink_iff]
  refine exists₂_congr fun x y ↦ and_congr_right fun _ ↦ ?_
  simp only [besselClass_apply, besselPairEquiv_apply, splitClass_apply, Prod.mk.injEq,
    funext_iff, Function.comp_apply, Sum.forall, Unique.forall_iff, PUnit.default_eq_unit]

/-- For pairs `p`, `q` in the link, the products of their sources and of their targets agree. -/
theorem besselLinkForm_besselLinkSource_eq
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {p q : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} (hp : p ∈ splitLink (middleGram N) γ)
    (hq : q ∈ splitLink (middleGram N) γ) :
    besselLinkForm K κ N (besselLinkSource K κ p) (besselLinkSource K κ q) =
      besselLinkForm K κ N (besselLinkTarget K κ p) (besselLinkTarget K κ q) := by
  rw [← sub_eq_zero, besselLinkForm_sub_besselLinkForm, sub_eq_zero]
  exact toLinearMapₛₗ₂'_comp_inl_eq_of_mem_splitLink hγ hp hq

/-- **The link is a Lagrangian.** If `N ≠ 0`, a pair `p` lies in the link if and only if it is
orthogonal to the link for the form `(p, q) ↦ C(source p, source q) - C(target p, target q)`,
where `C` is the form of `X₀ ⊥ E z⁺`. -/
theorem mem_splitLink_iff_forall_besselLinkForm_eq (hN : N ≠ 0)
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ splitLink (middleGram N) γ ↔
      ∀ q ∈ splitLink (middleGram N) γ,
        besselLinkForm K κ N (besselLinkSource K κ q) (besselLinkSource K κ p) =
          besselLinkForm K κ N (besselLinkTarget K κ q) (besselLinkTarget K κ p) := by
  rw [mem_splitLink_iff_forall_toLinearMapₛₗ₂'_eq (isUnit_middleGram hN.isUnit) hγ]
  refine forall₂_congr fun q _ ↦ ?_
  rw [← sub_eq_zero (a := besselLinkForm K κ N (besselLinkSource K κ q) _),
    besselLinkForm_sub_besselLinkForm, sub_eq_zero]

/-- **The link isometry.** Let `N` be such that the form `star y₀ ⬝ᵥ y₀ + star λ * N * λ` of
`X₀ ⊥ E z⁺` is anisotropic, and let `γ` be an isometry of the split form of `diag(1_κ, -N)`.
There is a unique isometry `Υ` of `X₀ ⊥ E z⁺` whose graph, read through `besselLinkSource` and
`besselLinkTarget`, is the link of `γ`. -/
theorem existsUnique_besselLinkIsometry
    (hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0)
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    ∃! u : (besselLinkForm K κ N).isometryGroup, ∀ p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K,
      p ∈ splitLink (middleGram N) γ ↔
        (u : ((κ → K) × K) ≃ₗ[K] ((κ → K) × K)) (besselLinkSource K κ p) =
          besselLinkTarget K κ p := by
  have hN₀ : IsUnit N := by
    refine isUnit_iff_ne_zero.2 fun h ↦ ?_
    simpa using congrArg Prod.snd (hN (0, 1) (by rw [besselLinkForm_apply]; simp [h]))
  have hdef (x : (κ → K) × K)
      (hx : toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (1 : Matrix κ κ K) x.1 x.1 +
        scalarSesqForm K N x.2 x.2 = 0) : x = 0 := hN x <| by
    simpa only [besselLinkForm_apply, toLinearMapₛₗ₂'_apply', starRingEnd_comp_eq_star,
      one_mulVec, scalarSesqForm_apply] using hx
  -- `besselLinkForm K κ N` is by definition the form `C` of the general theorem, for the forms
  -- `star y₀ ⬝ᵥ y₀'` and `star λ * N * λ'`.
  obtain ⟨u, hu, huniq⟩ : ∃! u : (besselLinkForm K κ N).isometryGroup, ∀ x y : (κ → K) × K,
      (x, y) ∈ (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K)
          (splitGram ϱ (middleGram N))).isometryLink
            (splitIsotropicFrameSpan K ϱ (κ ⊕ Unit)) (besselClass K κ)
            (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩).val ↔
        u.val (x.1, y.2) = (y.1, x.2) :=
    LinearMap.existsUnique_isometry_of_isometryLink (τ := starRingAut)
      (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ (middleGram N)))
      (besselClass K κ)
      (unitaryGroupOf.equivIsometryGroup (splitGram ϱ (middleGram N)) ⟨γ⁻¹, inv_mem hγ⟩)
      (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (1 : Matrix κ κ K)) (scalarSesqForm K N)
      (separatingLeft_toLinearMapₛₗ₂'_splitGram (isUnit_middleGram hN₀))
      (splitIsotropicFrameSpan_le_orthogonalBilin _) (besselClass_surjective _)
      (ker_besselClass _)
      (toLinearMapₛₗ₂'_splitGram_middleGram_eq_sub N) hdef
  refine ⟨u, fun p ↦ ?_, fun v hv ↦ huniq v fun x y ↦ ?_⟩
  · rw [mem_splitLink_iff_besselPairEquiv_mem_isometryLink hγ, besselLinkSource_eq_besselPairEquiv,
      besselLinkTarget_eq_besselPairEquiv]
    exact hu _ _
  · have := hv ((besselPairEquiv K κ).symm (x, y))
    rwa [mem_splitLink_iff_besselPairEquiv_mem_isometryLink hγ, besselLinkSource_eq_besselPairEquiv,
      besselLinkTarget_eq_besselPairEquiv, LinearEquiv.apply_symm_apply] at this

open Classical in
/-- The link isometry `Υ_γ` of `X₀ ⊥ E z⁺`: for a pair `(y₀ + λ' z_N, y₀' + λ z_N)` in the link of
`γ`, it sends `y₀ + λ z⁺` to `y₀' + λ' z⁺` (`TauCeti.mem_splitLink_iff_besselLinkIsometry`). It is
the identity when the form of `X₀ ⊥ E z⁺` is isotropic. -/
noncomputable def besselLinkIsometry (N : K)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    (besselLinkForm K κ N).isometryGroup :=
  if hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0 then
    (existsUnique_besselLinkIsometry hN γ.property).exists.choose
  else 1

/-- The link of `γ` is the graph of `Υ_γ`. -/
theorem mem_splitLink_iff_besselLinkIsometry
    (hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) ↔
      ((besselLinkIsometry N γ : (besselLinkForm K κ N).isometryGroup) :
        ((κ → K) × K) ≃ₗ[K] ((κ → K) × K)) (besselLinkSource K κ p) = besselLinkTarget K κ p := by
  unfold besselLinkIsometry
  split_ifs with h
  · exact (existsUnique_besselLinkIsometry h γ.property).exists.choose_spec p
  · exact absurd hN h

/-- Two isometries with the same link have the same link isometry. -/
theorem besselLinkIsometry_eq_of_splitLink_eq
    {γ γ' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (h : splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) =
      splitLink (middleGram N) (γ' : GL (BesselIndex ϱ κ) K)) :
    besselLinkIsometry N γ = besselLinkIsometry N γ' := by
  by_cases hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0
  · exact (existsUnique_besselLinkIsometry hN γ.property).unique
      (fun _ ↦ mem_splitLink_iff_besselLinkIsometry hN γ)
      (fun _ ↦ h ▸ mem_splitLink_iff_besselLinkIsometry hN γ')
  · simp only [besselLinkIsometry, hN, ↓reduceDIte]

/-- **The link isometry is stable under `U`**: for `u`, `u'` in the unipotent Bessel group,
`Υ_{u⁻¹ γ u'} = Υ_γ`. -/
theorem besselLinkIsometry_inv_mul_mul_of_mem_besselU
    {γ u u' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hu : u ∈ besselU ϱ (middleGram N)) (hu' : u' ∈ besselU ϱ (middleGram N)) :
    besselLinkIsometry N (u⁻¹ * γ * u') = besselLinkIsometry N γ :=
  besselLinkIsometry_eq_of_splitLink_eq (splitLink_inv_mul_mul_of_mem_besselU hu hu')

variable (hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0)
  (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
include hN

/-- Every class `a` of `X₀ ⊥ E z⁺` is `besselLinkSource p` for a pair `p` in the link. -/
theorem besselLinkPair_mem_splitLink (a : (κ → K) × K) :
    besselLinkPair K κ a
        (((besselLinkIsometry N γ : (besselLinkForm K κ N).isometryGroup) :
          ((κ → K) × K) ≃ₗ[K] ((κ → K) × K)) a) ∈
      splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) := by
  rw [mem_splitLink_iff_besselLinkIsometry hN, besselLinkSource_besselLinkPair,
    besselLinkTarget_besselLinkPair]

/-- A pair in the link with vanishing source vanishes. -/
theorem eq_zero_of_mem_splitLink_of_besselLinkSource_eq_zero {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K}
    (hp : p ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K))
    (h : besselLinkSource K κ p = 0) : p = 0 := by
  have ht := (mem_splitLink_iff_besselLinkIsometry hN γ).1 hp
  rw [h, map_zero] at ht
  rw [← besselLinkPair_besselLinkSource_besselLinkTarget p, h, ← ht, besselLinkPair_zero]

/-- A pair in the link with vanishing target vanishes. -/
theorem eq_zero_of_mem_splitLink_of_besselLinkTarget_eq_zero {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K}
    (hp : p ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K))
    (h : besselLinkTarget K κ p = 0) : p = 0 := by
  refine eq_zero_of_mem_splitLink_of_besselLinkSource_eq_zero hN γ hp ?_
  have ht := (mem_splitLink_iff_besselLinkIsometry hN γ).1 hp
  rw [h, LinearEquiv.map_eq_zero_iff] at ht
  exact ht

end Link

end TauCeti
