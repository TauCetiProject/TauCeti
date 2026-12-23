/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Isometry
public import TauCeti.LinearAlgebra.SesquilinearForm.Link
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Dual
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Basic
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# The link isometry of a Bessel isometry

Let `h` be the split form of `ϱ` hyperbolic pairs `(e_a, e*_a)` and the middle form
`diag(1_κ, -N)` of `X₀ ⊥ E z_N`, where `X₀` has an orthonormal basis indexed by `κ` and `z_N` has
the norm `-N`. Let `A` be the span of the `e_a`, so that `A^⊥ / A = X₀ ⊥ E z_N`. The link
`TauCeti.splitLink (middleGram N) γ` of an isometry `γ` is the module of the pairs
(class of `t`, class of `γ⁻¹ t`) for `t` orthogonal to `A` and `γ A`.

* **Stability.** For `u`, `u'` in the unipotent Bessel group `U`, the link of `u⁻¹ γ u'` is the link
  of `γ` (`TauCeti.splitLink_inv_mul_mul_of_mem_besselU`).
* **Dimension.** For `N ≠ 0` the link has dimension `|κ| + 1` (`TauCeti.finrank_splitLink`).
* **The link isometry.** Write a pair as `(y₀ + λ' z_N, y₀' + λ z_N)` and let `z⁺` be a vector of
  norm `N`. If the form `star y₀ ⬝ᵥ y₀ + star λ * N * λ` of `X₀ ⊥ E z⁺`
  (`TauCeti.besselLinkForm`) is anisotropic, there is a unique isometry `Υ_γ` of `X₀ ⊥ E z⁺` with
  `Υ_γ (y₀ + λ z⁺) = y₀' + λ' z⁺` exactly for the pairs of the link
  (`TauCeti.existsUnique_besselLinkIsometry`, `TauCeti.besselLinkIsometry`,
  `TauCeti.mem_splitLink_iff_besselLinkIsometry`). Exchanging `λ` and `λ'` turns the
  indefinite middle form into the form `besselLinkForm` of `X₀ ⊥ E z⁺`.
* **The link is Lagrangian** for the difference of the forms of the two classes
  (`TauCeti.mem_splitLink_iff_forall_besselLinkForm_eq`), as the graph of an isometry is
  (`LinearMap.orthogonalBilin_graph_doubled_eq_iff`).

The dimension and the isometry come from the general statements `LinearMap.finrank_isometryLink`
and `LinearMap.existsUnique_isometry_of_isometryLink` for the reduction of `A^⊥` to the classes
`TauCeti.besselClass` (`TauCeti.mem_splitLink_iff_mem_isometryLink`).

## References

* Adapted from `New.mulVec_apply_inr_of_mem_besselU`, `New.Filling.link_inv_mul_mul_of_mem_besselU`,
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

/-- An element of the unipotent Bessel group fixes the middle and last blocks of a vector whose
last block vanishes. -/
theorem mulVec_apply_inr_of_mem_besselU {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) {t : BesselIndex ϱ κ → R} (ht : ∀ a, t (.inr (.inr a)) = 0)
    (i : (κ ⊕ Unit) ⊕ Fin ϱ) :
    (((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ t)
      (.inr i) = t (.inr i) := by
  have h := (mem_besselU_iff_forall_le ϱ T).1 hu
  rw [mulVec, dotProduct, Finset.sum_eq_single (.inr i)]
  · rw [h _ _ le_rfl, one_apply_eq, one_mul]
  · rintro (a | m | a) - hj
    · rw [h _ _ (by
        rcases i with m | b
        · simp
        · simpa using show (a : ℕ) ≤ 2 * ϱ - b by omega), one_apply_ne hj.symm, zero_mul]
    · rcases i with m' | b
      · rw [h _ _ (by simp), one_apply_ne hj.symm, zero_mul]
      · rw [h _ _ (by simpa using show ϱ ≤ 2 * ϱ - b by omega), one_apply_ne hj.symm, zero_mul]
    · rw [ht, mul_zero]
  · simp

/-- **Links are stable under the unipotent Bessel group.** For `u`, `u'` in `U`, the link of
`u⁻¹ γ u'` is the link of `γ`. -/
theorem splitLink_inv_mul_mul_of_mem_besselU {γ u u' : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T) :
    splitLink T ((u⁻¹ * γ * u' : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) =
      splitLink T (γ : GL (BesselIndex ϱ κ) R) := by
  -- `t ↦ v t` carries the vectors defining one link to those defining the other.
  have h_le {v w g : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ besselU ϱ T)
      (hw : w ∈ besselU ϱ T) :
      splitLink T (g : GL (BesselIndex ϱ κ) R) ≤
        splitLink T ((v * g * w⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) := by
    intro p hp
    rw [mem_splitLink_iff g.property] at hp
    rw [mem_splitLink_iff (v * g * w⁻¹).property]
    obtain ⟨x, hx⟩ := hp
    set t : BesselIndex ϱ κ → R := Sum.elim x (Sum.elim (p ∘ Sum.inr) 0)
    have ht : ∀ a, t (.inr (.inr a)) = 0 := fun _ ↦ rfl
    set W : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R := ↑(w : GL (BesselIndex ϱ κ) R)
    set G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R := ↑(g : GL (BesselIndex ϱ κ) R)
    set s := W *ᵥ t
    refine ⟨fun a ↦ s (.inl a), ?_⟩
    have hs : Sum.elim (fun a ↦ s (.inl a)) (Sum.elim (p ∘ Sum.inr) 0) = s := by
      ext (a | m | a)
      · rfl
      · exact (mulVec_apply_inr_of_mem_besselU hw ht (.inl m)).symm
      · exact (mulVec_apply_inr_of_mem_besselU hw ht (.inr a)).symm
    rw [hs]
    have hgt : G *ᵥ t = Sum.elim (fun a ↦ (G *ᵥ t) (.inl a)) (Sum.elim (p ∘ Sum.inl) 0) := by
      ext (a | m | a)
      · rfl
      · exact congrFun hx (.inl m)
      · exact congrFun hx (.inr a)
    have hcalc : (((v * g * w⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ s =
          ((v : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
            (G *ᵥ t) := by
      simp [s, W, G, mulVec_mulVec, Matrix.mul_assoc]
    rw [hcalc, hgt]
    ext (m | a)
    · exact (mulVec_apply_inr_of_mem_besselU hv (fun _ ↦ rfl) (.inl m))
    · exact (mulVec_apply_inr_of_mem_besselU hv (fun _ ↦ rfl) (.inr a))
  refine le_antisymm ?_ ?_
  · simpa [mul_assoc] using h_le (g := u⁻¹ * γ * u') hu hu'
  · simpa using h_le (g := γ) (inv_mem hu) (inv_mem hu')

end Stable

section Reduction

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*}

variable (R ϱ κ) in
/-- The span `A` of `e_0, …, e_{ϱ-1}`: the vectors whose middle and last blocks vanish. -/
def besselIsotropicFrameSpan : Submodule R (BesselIndex ϱ κ → R) :=
  LinearMap.ker (LinearMap.funLeft R R Sum.inr)

omit [StarRing R] in
theorem mem_besselIsotropicFrameSpan_iff {t : BesselIndex ϱ κ → R} :
    t ∈ besselIsotropicFrameSpan R ϱ κ ↔ ∀ i, t (.inr i) = 0 := by
  simp [besselIsotropicFrameSpan, funext_iff, LinearMap.funLeft_apply]

/-- A vector is orthogonal to `A` for the split form if and only if its last block vanishes. -/
theorem mem_orthogonalBilin_besselIsotropicFrameSpan_iff [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {t : BesselIndex ϱ κ → R} :
    t ∈ (besselIsotropicFrameSpan R ϱ κ).orthogonalBilin
        (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)) ↔
      ∀ a, t (.inr (.inr a)) = 0 := by
  simp only [Submodule.mem_orthogonalBilin, toLinearMapₛₗ₂'_apply', starRingEnd_comp_eq_star,
    mem_besselIsotropicFrameSpan_iff]
  constructor
  · intro h a
    have := h (Pi.single (.inl a) 1) (fun i ↦ by simp)
    simpa [Pi.star_single, single_dotProduct] using this
  · intro h s hs
    simp [dotProduct, Fintype.sum_sum_type, hs, h]

variable (R κ) in
/-- The class in `A^⊥ / A` of a vector orthogonal to `A`, split as `(y₀, λ)` where `y₀` are the
coordinates in `κ` and `λ` the coordinate at the last middle index. -/
def besselClass [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} :
    (besselIsotropicFrameSpan R ϱ κ).orthogonalBilin
        (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)) →ₗ[R]
      (κ → R) × R :=
  ((LinearMap.funLeft R R (fun j ↦ (.inr (.inl (.inl j)) : BesselIndex ϱ κ))).prod
    (LinearMap.proj (.inr (.inl (.inr ()))))).comp (Submodule.subtype _)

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

@[simp]
theorem besselClass_apply [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}
    (t : (besselIsotropicFrameSpan R ϱ κ).orthogonalBilin
      (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T))) :
    besselClass R κ t =
      (fun j ↦ (t : BesselIndex ϱ κ → R) (.inr (.inl (.inl j))),
        (t : BesselIndex ϱ κ → R) (.inr (.inl (.inr ())))) :=
  (rfl)

variable [Fintype κ] [DecidableEq κ]

/-- On `A^⊥`, the split form of `diag(1_κ, -N)` is the form of the classes:
`star y₀ ⬝ᵥ y₀' - star λ * N * λ'` for the classes `(y₀, λ)` and `(y₀', λ')`. -/
theorem toLinearMapₛₗ₂'_splitGram_middleGram_eq_sub (N : R)
    (x y : (besselIsotropicFrameSpan R ϱ κ).orthogonalBilin
      (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ (middleGram (κ := κ) N)))) :
    toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ (middleGram N))
        (x : BesselIndex ϱ κ → R) y =
      toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (1 : Matrix κ κ R)
          (besselClass R κ x).1 (besselClass R κ y).1 -
        scalarSesqForm R N (besselClass R κ x).2 (besselClass R κ y).2 := by
  have hx := mem_orthogonalBilin_besselIsotropicFrameSpan_iff.1 x.property
  have hy := mem_orthogonalBilin_besselIsotropicFrameSpan_iff.1 y.property
  simp only [toLinearMapₛₗ₂'_apply', starRingEnd_comp_eq_star, scalarSesqForm_apply,
    besselClass_apply, one_mulVec]
  simp [dotProduct, mulVec, Fintype.sum_sum_type, hx, hy, Matrix.one_apply, sub_eq_add_neg,
    mul_comm, mul_left_comm]
  ring

theorem besselIsotropicFrameSpan_le_orthogonalBilin (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    besselIsotropicFrameSpan R ϱ κ ≤
      (besselIsotropicFrameSpan R ϱ κ).orthogonalBilin
        (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)) :=
  fun _ ht ↦ mem_orthogonalBilin_besselIsotropicFrameSpan_iff.2 fun a ↦
    mem_besselIsotropicFrameSpan_iff.1 ht (.inr a)

theorem besselClass_surjective (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    Function.Surjective (besselClass R κ (ϱ := ϱ) (T := T)) := by
  rintro ⟨y₀, c⟩
  refine ⟨⟨Sum.elim 0 (Sum.elim (Sum.elim y₀ fun _ ↦ c) 0),
    mem_orthogonalBilin_besselIsotropicFrameSpan_iff.2 fun _ ↦ rfl⟩, rfl⟩

theorem ker_besselClass (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    LinearMap.ker (besselClass R κ (ϱ := ϱ) (T := T)) =
      (besselIsotropicFrameSpan R ϱ κ).comap (Submodule.subtype _) := by
  ext ⟨t, ht⟩
  have ht' := mem_orthogonalBilin_besselIsotropicFrameSpan_iff.1 ht
  simp only [LinearMap.mem_ker, besselClass_apply, Submodule.mem_comap, Submodule.coe_subtype,
    mem_besselIsotropicFrameSpan_iff, Prod.mk_eq_zero, funext_iff, Pi.zero_apply]
  constructor
  · rintro ⟨h₀, h₁⟩ ((j | ⟨⟩) | a)
    exacts [h₀ j, h₁, ht' a]
  · intro h
    exact ⟨fun j ↦ h _, h _⟩

/-- For a unit `N`, the split form of `diag(1_κ, -N)` is separating on the left. -/
theorem separatingLeft_toLinearMapₛₗ₂'_splitGram_middleGram {N : R} (hN : IsUnit N) :
    (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R)
      (splitGram ϱ (middleGram (κ := κ) N))).SeparatingLeft :=
  LinearMap.separatingLeft_of_isUnit_toMatrix₂ star_injective (Pi.basisFun R _)
    (by simpa using isUnit_splitGram ϱ (isUnit_middleGram hN))

variable (R κ) in
/-- A pair of middle vectors `p = (y₀ + λ' z_N, y₀' + λ z_N)` as the pair of its two classes
`((y₀, λ'), (y₀', λ))`. -/
def besselPairEquiv :
    ((κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) ≃ₗ[R] ((κ → R) × R) × ((κ → R) × R) :=
  let e : (κ ⊕ Unit → R) ≃ₗ[R] (κ → R) × R :=
    (LinearEquiv.sumArrowLequivProdArrow κ Unit R R).trans
      ((LinearEquiv.refl R _).prodCongr (LinearEquiv.funUnique Unit R R))
  (LinearEquiv.sumArrowLequivProdArrow _ _ R R).trans (e.prodCongr e)

omit [StarRing R] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem besselPairEquiv_apply (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R) :
    besselPairEquiv R κ p = ((fun j ↦ p (.inl (.inl j)), p (.inl (.inr ()))),
      (fun j ↦ p (.inr (.inl j)), p (.inr (.inr ())))) :=
  (rfl)

omit [StarRing R] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem besselPairEquiv_symm_apply (x : ((κ → R) × R) × ((κ → R) × R)) :
    (besselPairEquiv R κ).symm x =
      Sum.elim (Sum.elim x.1.1 fun _ ↦ x.1.2) (Sum.elim x.2.1 fun _ ↦ x.2.2) :=
  (rfl)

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

end Reduction

section Link

variable {K : Type*} [Field K] [StarRing K] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : K} {γ : GL (BesselIndex ϱ κ) K}

/-- The link of `γ` is the reduced relation of the isometry `γ⁻¹` on `A^⊥ / A`, read through the
classes `(y₀, λ)`. -/
theorem mem_splitLink_iff_mem_isometryLink
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ splitLink (middleGram N) γ ↔
      besselPairEquiv K κ p ∈
        (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ (middleGram N))).isometryLink
          (besselIsotropicFrameSpan K ϱ κ) (besselClass K κ)
          (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩).val := by
  rw [splitLink_def, Submodule.mem_map, LinearMap.mem_isometryLink_iff, besselPairEquiv_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ht₀, ht₁⟩ := (mem_splitIsotropicPerp_iff hγ).1 ht
    refine ⟨⟨t, mem_orthogonalBilin_besselIsotropicFrameSpan_iff.2 ht₀⟩,
      ⟨_, mem_orthogonalBilin_besselIsotropicFrameSpan_iff.2 ht₁⟩,
      unitaryGroupOf.equivIsometryGroup_apply _ _ _, ?_⟩
    simp only [mulVecLin_apply, splitLinkMatrix_mulVec, Sum.elim_inl, Sum.elim_inr,
      besselClass_apply]
  · rintro ⟨x, y, hxy, h⟩
    have hx := mem_orthogonalBilin_besselIsotropicFrameSpan_iff.1 x.property
    simp only [unitaryGroupOf.equivIsometryGroup_apply] at hxy
    refine ⟨x, (mem_splitIsotropicPerp_iff hγ).2 ⟨hx, by
      rw [hxy]; exact mem_orthogonalBilin_besselIsotropicFrameSpan_iff.1 y.property⟩, ?_⟩
    simp only [besselClass_apply, Prod.mk.injEq, funext_iff] at h
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
    rw [mulVecLin_apply, splitLinkMatrix_mulVec, hxy]
    ext ((j | ⟨⟩) | (j | ⟨⟩))
    exacts [h₁ j, h₂, h₃ j, h₄]

/-- The link of an isometry `γ` of the split form of `diag(1_κ, -N)`, `N ≠ 0`, has dimension
`|κ| + 1`, the dimension of `A^⊥ / A`. -/
theorem finrank_splitLink (hN : N ≠ 0)
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    finrank K (splitLink (middleGram N) γ) = Fintype.card κ + 1 := by
  have h : splitLink (middleGram N) γ =
      ((toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ (middleGram N))).isometryLink
        (besselIsotropicFrameSpan K ϱ κ) (besselClass K κ)
        (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩).val).comap
          (besselPairEquiv K κ).toLinearMap :=
    Submodule.ext fun _ ↦ mem_splitLink_iff_mem_isometryLink hγ
  rw [h, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  refine (LinearMap.finrank_isometryLink (τ := starRingAut) _ _ _
    (separatingLeft_toLinearMapₛₗ₂'_splitGram_middleGram hN.isUnit)
    (besselIsotropicFrameSpan_le_orthogonalBilin _) (besselClass_surjective _)
    (ker_besselClass _)).trans ?_
  simp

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
  obtain ⟨u, hu, huniq⟩ := LinearMap.existsUnique_isometry_of_isometryLink (τ := starRingAut)
    (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ (middleGram N)))
    (besselClass K κ)
    (unitaryGroupOf.equivIsometryGroup (splitGram ϱ (middleGram N)) ⟨γ⁻¹, inv_mem hγ⟩)
    (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (1 : Matrix κ κ K)) (scalarSesqForm K N)
    (separatingLeft_toLinearMapₛₗ₂'_splitGram_middleGram hN₀)
    (besselIsotropicFrameSpan_le_orthogonalBilin _) (besselClass_surjective _)
    (ker_besselClass _)
    (toLinearMapₛₗ₂'_splitGram_middleGram_eq_sub N) fun x hx ↦ hN x hx
  refine ⟨u, fun p ↦ (mem_splitLink_iff_mem_isometryLink hγ).trans (hu _ _), fun v hv ↦
    huniq v fun x y ↦ ?_⟩
  have := hv ((besselPairEquiv K κ).symm (x, y))
  rwa [mem_splitLink_iff_mem_isometryLink hγ, LinearEquiv.apply_symm_apply] at this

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
    (hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0)
    {γ γ' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (h : splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) =
      splitLink (middleGram N) (γ' : GL (BesselIndex ϱ κ) K)) :
    besselLinkIsometry N γ = besselLinkIsometry N γ' :=
  (existsUnique_besselLinkIsometry hN γ.property).unique
    (fun _ ↦ mem_splitLink_iff_besselLinkIsometry hN γ)
    (fun _ ↦ h ▸ mem_splitLink_iff_besselLinkIsometry hN γ')

/-- **The link isometry is stable under `U`**: for `u`, `u'` in the unipotent Bessel group,
`Υ_{u⁻¹ γ u'} = Υ_γ`. -/
theorem besselLinkIsometry_inv_mul_mul_of_mem_besselU
    (hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0)
    {γ u u' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hu : u ∈ besselU ϱ (middleGram N)) (hu' : u' ∈ besselU ϱ (middleGram N)) :
    besselLinkIsometry N (u⁻¹ * γ * u') = besselLinkIsometry N γ :=
  besselLinkIsometry_eq_of_splitLink_eq hN (splitLink_inv_mul_mul_of_mem_besselU hu hu')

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

/-- For pairs `p`, `q` in the link, the products of their sources and of their targets agree. -/
theorem besselLinkForm_besselLinkSource_eq {p q : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K}
    (hp : p ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K))
    (hq : q ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K)) :
    besselLinkForm K κ N (besselLinkSource K κ p) (besselLinkSource K κ q) =
      besselLinkForm K κ N (besselLinkTarget K κ p) (besselLinkTarget K κ q) := by
  rw [← (mem_splitLink_iff_besselLinkIsometry hN γ).1 hp,
    ← (mem_splitLink_iff_besselLinkIsometry hN γ).1 hq, LinearMap.isometryGroup_map_app]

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

/-- **The link is a Lagrangian.** A pair `p` lies in the link if and only if it is orthogonal to the
link for the form `(p, q) ↦ C(source p, source q) - C(target p, target q)`, where `C` is the form
of `X₀ ⊥ E z⁺`: the graph of the isometry `Υ_γ` is its own orthogonal for the doubled form. -/
theorem mem_splitLink_iff_forall_besselLinkForm_eq {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) ↔
      ∀ q ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K),
        besselLinkForm K κ N (besselLinkSource K κ q) (besselLinkSource K κ p) =
          besselLinkForm K κ N (besselLinkTarget K κ q) (besselLinkTarget K κ p) := by
  set u : ((κ → K) × K) ≃ₗ[K] ((κ → K) × K) :=
    ((besselLinkIsometry N γ : (besselLinkForm K κ N).isometryGroup) :
      ((κ → K) × K) ≃ₗ[K] ((κ → K) × K))
  have hgraph : (u : ((κ → K) × K) →ₗ[K] ((κ → K) × K)).graph.orthogonalBilin
      (besselLinkForm K κ N).doubled = (u : ((κ → K) × K) →ₗ[K] ((κ → K) × K)).graph :=
    ((besselLinkForm K κ N).orthogonalBilin_graph_doubled_eq_iff _ u.surjective
      (LinearMap.isometryGroup_map_app _ (besselLinkIsometry N γ))).2 fun y hy ↦ hN y (hy y)
  -- a pair is in the link exactly when (source, target) is in the graph of `Υ_γ`
  have hmem (q : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) :
      q ∈ splitLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) ↔
        (besselLinkSource K κ q, besselLinkTarget K κ q) ∈
          (u : ((κ → K) × K) →ₗ[K] ((κ → K) × K)).graph := by
    rw [mem_splitLink_iff_besselLinkIsometry hN, LinearMap.mem_graph_iff,
      LinearEquiv.coe_toLinearMap]
    exact eq_comm
  rw [hmem, ← hgraph, Submodule.mem_orthogonalBilin]
  constructor
  · intro h q hq
    have := h _ ((hmem q).1 hq)
    rwa [LinearMap.doubled_apply, sub_eq_zero] at this
  · rintro h ⟨a, b⟩ hab
    have hq := (hmem (besselLinkPair K κ a b)).2 (by simpa using hab)
    rw [LinearMap.doubled_apply, sub_eq_zero]
    simpa using h _ hq

end Link

end TauCeti
