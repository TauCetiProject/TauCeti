/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Link.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Isometry
public import TauCeti.LinearAlgebra.SesquilinearForm.Link
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# The link isometry of a Bessel isometry

Let `h` be the split form of `ϱ` hyperbolic pairs `(e_a, e*_a)` and the middle form
`diag(1_κ, -N)` of `X₀ ⊥ E z_N`, where `X₀` has an orthonormal basis indexed by `κ` and `z_N` has
the norm `-N`. Let `A` be the span of the `e_a`, so that `A^⊥ / A = X₀ ⊥ E z_N`. The link
`TauCeti.besselLink (middleGram N) γ` of an isometry `γ` is the module of the pairs
(class of `t`, class of `γ⁻¹ t`) for `t` orthogonal to `A` and `γ A`.

* **Stability.** For `u`, `u'` in the unipotent Bessel group `U`, the link of `u⁻¹ γ u'` is the link
  of `γ` (`TauCeti.besselLink_inv_mul_mul_of_mem_besselU`).
* **Dimension.** For `N ≠ 0` the link has dimension `|κ| + 1` (`TauCeti.finrank_besselLink`).
* **The link isometry.** Write a pair as `(y₀ + λ' z_N, y₀' + λ z_N)` and let `z⁺` be a vector of
  norm `N`. If the form `star y₀ ⬝ᵥ y₀ + star λ * N * λ` of `X₀ ⊥ E z⁺`
  (`TauCeti.besselLinkForm`) is anisotropic, there is a unique isometry `Υ_γ` of `X₀ ⊥ E z⁺` with
  `Υ_γ (y₀ + λ z⁺) = y₀' + λ' z⁺` exactly for the pairs of the link
  (`TauCeti.existsUnique_besselLinkIsometry`, `TauCeti.besselLinkIsometry`,
  `TauCeti.mem_besselLink_iff_besselLinkIsometry`). Exchanging `λ` and `λ'` turns the
  indefinite middle form into the positive one.
* **The link is Lagrangian** for the difference of the forms of the two classes
  (`TauCeti.mem_besselLink_iff_forall_besselLinkForm_eq`).

The dimension and the isometry come from the general statements `LinearMap.finrank_isometryLink`
and `LinearMap.existsUnique_isometry_of_isometryLink` for the reduction of `A^⊥` to the classes
`TauCeti.besselClass` (`TauCeti.mem_besselLink_iff_mem_isometryLink`).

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
    · rw [h _ _ (by rcases i with m | b <;> simp; omega), one_apply_ne hj.symm, zero_mul]
    · rcases i with m' | b
      · rw [h _ _ (by simp), one_apply_ne hj.symm, zero_mul]
      · rw [h _ _ (by simp; omega), one_apply_ne hj.symm, zero_mul]
    · rw [ht, mul_zero]
  · simp

/-- **Links are stable under the unipotent Bessel group.** For `u`, `u'` in `U`, the link of
`u⁻¹ γ u'` is the link of `γ`. -/
theorem besselLink_inv_mul_mul_of_mem_besselU {γ u u' : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) (hu' : u' ∈ besselU ϱ T) :
    besselLink T ((u⁻¹ * γ * u' : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) =
      besselLink T (γ : GL (BesselIndex ϱ κ) R) := by
  -- `t ↦ v t` carries the vectors defining one link to those defining the other.
  have h_le {v w g : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ besselU ϱ T)
      (hw : w ∈ besselU ϱ T) :
      besselLink T (g : GL (BesselIndex ϱ κ) R) ≤
        besselLink T ((v * g * w⁻¹ : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) := by
    intro p hp
    rw [mem_besselLink_iff g.property] at hp
    rw [mem_besselLink_iff (v * g * w⁻¹).property]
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

variable {K : Type*} [Field K] [StarRing K]

variable {ϱ : ℕ} {κ : Type*}

variable (K ϱ κ) in
/-- The span `A` of `e_0, …, e_{ϱ-1}`: the vectors whose middle and last blocks vanish. -/
def besselFrameIsotropicSpan : Submodule K (BesselIndex ϱ κ → K) :=
  LinearMap.ker (LinearMap.funLeft K K Sum.inr)

omit [StarRing K] in
theorem mem_besselFrameIsotropicSpan_iff {t : BesselIndex ϱ κ → K} :
    t ∈ besselFrameIsotropicSpan K ϱ κ ↔ ∀ i, t (.inr i) = 0 := by
  simp [besselFrameIsotropicSpan, funext_iff, LinearMap.funLeft_apply]

/-- A vector is orthogonal to `A` for the split form if and only if its last block vanishes. -/
theorem mem_orthogonalBilin_besselFrameIsotropicSpan_iff [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} {t : BesselIndex ϱ κ → K} :
    t ∈ (besselFrameIsotropicSpan K ϱ κ).orthogonalBilin
        (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ T)) ↔
      ∀ a, t (.inr (.inr a)) = 0 := by
  simp only [Submodule.mem_orthogonalBilin, toLinearMapₛₗ₂'_apply', starRingEnd_comp_eq_star,
    mem_besselFrameIsotropicSpan_iff]
  constructor
  · intro h a
    have := h (Pi.single (.inl a) 1) (fun i ↦ by simp)
    simpa [Pi.star_single, single_dotProduct] using this
  · intro h s hs
    simp [dotProduct, Fintype.sum_sum_type, hs, h]

variable (K κ) in
/-- The class in `A^⊥ / A` of a vector orthogonal to `A`, split as `(y₀, λ)` where `y₀` are the
coordinates in `κ` and `λ` the coordinate at the last middle index. -/
def besselClass [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K} :
    (besselFrameIsotropicSpan K ϱ κ).orthogonalBilin
        (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ T)) →ₗ[K]
      (κ → K) × K :=
  ((LinearMap.funLeft K K (fun j ↦ (.inr (.inl (.inl j)) : BesselIndex ϱ κ))).prod
    (LinearMap.proj (.inr (.inl (.inr ()))))).comp (Submodule.subtype _)

variable (K) in
/-- The form `(a, b) ↦ star a * N * b` on the line `K`. -/
def scalarSesqForm (N : K) : K →ₛₗ[starRingEnd K] K →ₗ[K] K :=
  LinearMap.mk₂'ₛₗ _ _ (fun a b ↦ star a * N * b)
    (fun a a' b ↦ by simp [add_mul])
    (fun c a b ↦ by simp [mul_assoc, starRingEnd_apply])
    (fun a b b' ↦ by simp [mul_add])
    (fun c a b ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring)

@[simp]
theorem scalarSesqForm_apply (N a b : K) : scalarSesqForm K N a b = star a * N * b :=
  (rfl)

variable (K κ) in
/-- The positive form `((y₀, λ), (y₀', λ')) ↦ star y₀ ⬝ᵥ y₀' + star λ * N * λ'` of `X₀ ⊥ E z⁺`,
where `X₀` has the orthonormal basis indexed by `κ` and `z⁺` has the norm `N`. -/
def besselLinkForm [Fintype κ] [DecidableEq κ] (N : K) :
    ((κ → K) × K) →ₛₗ[starRingEnd K] ((κ → K) × K) →ₗ[K] K :=
  ((toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (1 : Matrix κ κ K)).comp
    (LinearMap.fst K (κ → K) K)).compl₂
      (LinearMap.fst K (κ → K) K) +
    ((scalarSesqForm K N).comp (LinearMap.snd K (κ → K) K)).compl₂ (LinearMap.snd K (κ → K) K)

@[simp]
theorem besselLinkForm_apply [Fintype κ] [DecidableEq κ] (N : K) (x y : (κ → K) × K) :
    besselLinkForm K κ N x y = star x.1 ⬝ᵥ y.1 + star x.2 * N * y.2 := by
  simp only [besselLinkForm, LinearMap.add_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, toLinearMapₛₗ₂'_apply',
    starRingEnd_comp_eq_star, scalarSesqForm_apply, one_mulVec]

theorem besselClass_apply [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K}
    (t : (besselFrameIsotropicSpan K ϱ κ).orthogonalBilin
      (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ T))) :
    besselClass K κ t =
      (fun j ↦ (t : BesselIndex ϱ κ → K) (.inr (.inl (.inl j))),
        (t : BesselIndex ϱ κ → K) (.inr (.inl (.inr ())))) :=
  (rfl)

section Link

variable [Fintype κ] [DecidableEq κ]

/-- On `A^⊥`, the split form of `diag(1_κ, -N)` is the form of the classes:
`star y₀ ⬝ᵥ y₀' - star λ * N * λ'` for the classes `(y₀, λ)` and `(y₀', λ')`. -/
theorem toLinearMapₛₗ₂'_splitGram_middleGram_eq_sub (N : K)
    (x y : (besselFrameIsotropicSpan K ϱ κ).orthogonalBilin
      (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ (middleGram (κ := κ) N)))) :
    toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ (middleGram N))
        (x : BesselIndex ϱ κ → K) y =
      toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (1 : Matrix κ κ K)
          (besselClass K κ x).1 (besselClass K κ y).1 -
        scalarSesqForm K N (besselClass K κ x).2 (besselClass K κ y).2 := by
  have hx := mem_orthogonalBilin_besselFrameIsotropicSpan_iff.1 x.property
  have hy := mem_orthogonalBilin_besselFrameIsotropicSpan_iff.1 y.property
  simp only [toLinearMapₛₗ₂'_apply', starRingEnd_comp_eq_star, scalarSesqForm_apply,
    besselClass_apply, one_mulVec]
  simp [dotProduct, mulVec, Fintype.sum_sum_type, hx, hy, Matrix.one_apply, sub_eq_add_neg,
    mul_comm, mul_left_comm]
  ring

theorem besselFrameIsotropicSpan_le_orthogonalBilin (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) :
    besselFrameIsotropicSpan K ϱ κ ≤
      (besselFrameIsotropicSpan K ϱ κ).orthogonalBilin
        (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ T)) :=
  fun _ ht ↦ mem_orthogonalBilin_besselFrameIsotropicSpan_iff.2 fun a ↦
    mem_besselFrameIsotropicSpan_iff.1 ht (.inr a)

theorem besselClass_surjective (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) :
    Function.Surjective (besselClass K κ (ϱ := ϱ) (T := T)) := by
  rintro ⟨y₀, c⟩
  refine ⟨⟨Sum.elim 0 (Sum.elim (Sum.elim y₀ fun _ ↦ c) 0),
    mem_orthogonalBilin_besselFrameIsotropicSpan_iff.2 fun _ ↦ rfl⟩, rfl⟩

theorem ker_besselClass (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) K) :
    LinearMap.ker (besselClass K κ (ϱ := ϱ) (T := T)) =
      (besselFrameIsotropicSpan K ϱ κ).comap (Submodule.subtype _) := by
  ext ⟨t, ht⟩
  have ht' := mem_orthogonalBilin_besselFrameIsotropicSpan_iff.1 ht
  simp only [LinearMap.mem_ker, besselClass_apply, Submodule.mem_comap, Submodule.coe_subtype,
    mem_besselFrameIsotropicSpan_iff, Prod.mk_eq_zero, funext_iff, Pi.zero_apply]
  constructor
  · rintro ⟨h₀, h₁⟩ ((j | ⟨⟩) | a)
    exacts [h₀ j, h₁, ht' a]
  · intro h
    exact ⟨fun j ↦ h _, h _⟩

variable {N : K} {γ : GL (BesselIndex ϱ κ) K}

variable (K κ) in
/-- A pair of middle vectors `p = (y₀ + λ' z_N, y₀' + λ z_N)` as the pair of its two classes
`((y₀, λ'), (y₀', λ))`. -/
def besselPairEquiv :
    ((κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) ≃ₗ[K] ((κ → K) × K) × ((κ → K) × K) :=
  let e : (κ ⊕ Unit → K) ≃ₗ[K] (κ → K) × K :=
    (LinearEquiv.sumArrowLequivProdArrow κ Unit K K).trans
      ((LinearEquiv.refl K _).prodCongr (LinearEquiv.funUnique Unit K K))
  (LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans (e.prodCongr e)

omit [StarRing K] [Fintype κ] [DecidableEq κ] in
theorem besselPairEquiv_apply (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) :
    besselPairEquiv K κ p = ((fun j ↦ p (.inl (.inl j)), p (.inl (.inr ()))),
      (fun j ↦ p (.inr (.inl j)), p (.inr (.inr ())))) :=
  (rfl)

/-- The link of `γ` is the reduced relation of the isometry `γ⁻¹` on `A^⊥ / A`, read through the
classes `(y₀, λ)`. -/
theorem mem_besselLink_iff_mem_isometryLink
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ besselLink (middleGram N) γ ↔
      besselPairEquiv K κ p ∈
        (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ (middleGram N))).isometryLink
          (besselFrameIsotropicSpan K ϱ κ) (besselClass K κ)
          (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩).val := by
  rw [besselLink_def, Submodule.mem_map, LinearMap.mem_isometryLink_iff, besselPairEquiv_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ht₀, ht₁⟩ := (mem_besselIsotropicPerp_iff hγ).1 ht
    refine ⟨⟨t, mem_orthogonalBilin_besselFrameIsotropicSpan_iff.2 ht₀⟩,
      ⟨_, mem_orthogonalBilin_besselFrameIsotropicSpan_iff.2 ht₁⟩,
      unitaryGroupOf.equivIsometryGroup_apply _ _ _, ?_⟩
    simp only [mulVecLin_apply, besselLinkMatrix_mulVec, Sum.elim_inl, Sum.elim_inr]
    rfl
  · rintro ⟨x, y, hxy, h⟩
    have hx := mem_orthogonalBilin_besselFrameIsotropicSpan_iff.1 x.property
    simp only [unitaryGroupOf.equivIsometryGroup_apply] at hxy
    refine ⟨x, (mem_besselIsotropicPerp_iff hγ).2 ⟨hx, by
      rw [hxy]; exact mem_orthogonalBilin_besselFrameIsotropicSpan_iff.1 y.property⟩, ?_⟩
    simp only [besselClass_apply, Prod.mk.injEq, funext_iff] at h
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
    rw [mulVecLin_apply, besselLinkMatrix_mulVec, hxy]
    ext ((j | ⟨⟩) | (j | ⟨⟩))
    exacts [h₁ j, h₂, h₃ j, h₄]

/-- The link of an isometry `γ` of the split form of `diag(1_κ, -N)`, `N ≠ 0`, has dimension
`|κ| + 1`, the dimension of `A^⊥ / A`. -/
theorem finrank_besselLink (hN : N ≠ 0)
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    finrank K (besselLink (middleGram N) γ) = Fintype.card κ + 1 := by
  have h : besselLink (middleGram N) γ =
      ((toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ (middleGram N))).isometryLink
        (besselFrameIsotropicSpan K ϱ κ) (besselClass K κ)
        (unitaryGroupOf.equivIsometryGroup _ ⟨γ⁻¹, inv_mem hγ⟩).val).comap
          (besselPairEquiv K κ).toLinearMap :=
    Submodule.ext fun _ ↦ mem_besselLink_iff_mem_isometryLink hγ
  have hB : (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K)
      (splitGram ϱ (middleGram (κ := κ) N))).SeparatingLeft :=
    LinearMap.separatingLeft_of_isUnit_toMatrix₂ star_injective (Pi.basisFun K _)
      (by simpa using isUnit_splitGram ϱ (isUnit_middleGram hN.isUnit))
  rw [h, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  refine (LinearMap.finrank_isometryLink (τ := starRingAut) _ _ _ hB
    (besselFrameIsotropicSpan_le_orthogonalBilin _) (besselClass_surjective _)
    (ker_besselClass _)).trans ?_
  simp

variable (K κ) in
/-- The class `y₀ + λ z⁺` of the pair `p = (y₀ + λ' z_N, y₀' + λ z_N)`. -/
def besselLinkSource (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) : (κ → K) × K :=
  (fun j ↦ p (.inl (.inl j)), p (.inr (.inr ())))

variable (K κ) in
/-- The class `y₀' + λ' z⁺` of the pair `p = (y₀ + λ' z_N, y₀' + λ z_N)`. -/
def besselLinkTarget (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) : (κ → K) × K :=
  (fun j ↦ p (.inr (.inl j)), p (.inl (.inr ())))

omit [Field K] [StarRing K] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem besselLinkSource_fst (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) :
    (besselLinkSource K κ p).1 = fun j ↦ p (.inl (.inl j)) :=
  (rfl)

omit [Field K] [StarRing K] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem besselLinkSource_snd (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) :
    (besselLinkSource K κ p).2 = p (.inr (.inr ())) :=
  (rfl)

omit [Field K] [StarRing K] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem besselLinkTarget_fst (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) :
    (besselLinkTarget K κ p).1 = fun j ↦ p (.inr (.inl j)) :=
  (rfl)

omit [Field K] [StarRing K] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem besselLinkTarget_snd (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) :
    (besselLinkTarget K κ p).2 = p (.inl (.inr ())) :=
  (rfl)

/-- **The link isometry.** Let `N` be such that the form `star y₀ ⬝ᵥ y₀ + star λ * N * λ` of
`X₀ ⊥ E z⁺` is anisotropic, and let `γ` be an isometry of the split form of `diag(1_κ, -N)`.
There is a unique isometry `Υ` of `X₀ ⊥ E z⁺` whose graph, read through `besselLinkSource` and
`besselLinkTarget`, is the link of `γ`. -/
theorem existsUnique_besselLinkIsometry
    (hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0)
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    ∃! u : (besselLinkForm K κ N).isometryGroup, ∀ p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K,
      p ∈ besselLink (middleGram N) γ ↔
        (u : ((κ → K) × K) ≃ₗ[K] ((κ → K) × K)) (besselLinkSource K κ p) =
          besselLinkTarget K κ p := by
  have hN₀ : IsUnit N := by
    refine isUnit_iff_ne_zero.2 fun h ↦ ?_
    simpa using congrArg Prod.snd (hN (0, 1) (by rw [besselLinkForm_apply]; simp [h]))
  have hB : (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K)
      (splitGram ϱ (middleGram (κ := κ) N))).SeparatingLeft :=
    LinearMap.separatingLeft_of_isUnit_toMatrix₂ star_injective (Pi.basisFun K _)
      (by simpa using isUnit_splitGram ϱ (isUnit_middleGram hN₀))
  obtain ⟨u, hu, huniq⟩ := LinearMap.existsUnique_isometry_of_isometryLink (τ := starRingAut)
    (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (splitGram ϱ (middleGram N)))
    (besselClass K κ)
    (unitaryGroupOf.equivIsometryGroup (splitGram ϱ (middleGram N)) ⟨γ⁻¹, inv_mem hγ⟩)
    (toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) (1 : Matrix κ κ K)) (scalarSesqForm K N)
    hB (besselFrameIsotropicSpan_le_orthogonalBilin _) (besselClass_surjective _)
    (ker_besselClass _)
    (toLinearMapₛₗ₂'_splitGram_middleGram_eq_sub N) fun x hx ↦ hN x hx
  refine ⟨u, fun p ↦ (mem_besselLink_iff_mem_isometryLink hγ).trans (hu _ _), fun v hv ↦
    huniq v fun x y ↦ ?_⟩
  have := hv ((besselPairEquiv K κ).symm (x, y))
  rwa [mem_besselLink_iff_mem_isometryLink hγ, LinearEquiv.apply_symm_apply] at this

open Classical in
/-- The link isometry `Υ_γ` of `X₀ ⊥ E z⁺`: for a pair `(y₀ + λ' z_N, y₀' + λ z_N)` in the link of
`γ`, it sends `y₀ + λ z⁺` to `y₀' + λ' z⁺` (`TauCeti.mem_besselLink_iff_besselLinkIsometry`). It is
the identity when the form of `X₀ ⊥ E z⁺` is isotropic. -/
noncomputable def besselLinkIsometry (N : K)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    (besselLinkForm K κ N).isometryGroup :=
  if hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0 then
    (existsUnique_besselLinkIsometry hN γ.property).exists.choose
  else 1

/-- The link of `γ` is the graph of `Υ_γ`. -/
theorem mem_besselLink_iff_besselLinkIsometry
    (hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
    {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ besselLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) ↔
      ((besselLinkIsometry N γ : (besselLinkForm K κ N).isometryGroup) :
        ((κ → K) × K) ≃ₗ[K] ((κ → K) × K)) (besselLinkSource K κ p) = besselLinkTarget K κ p := by
  unfold besselLinkIsometry
  split_ifs with h
  · exact (existsUnique_besselLinkIsometry h γ.property).exists.choose_spec p
  · exact absurd hN h

/-- Two isometries with the same link have the same link isometry. -/
theorem besselLinkIsometry_eq_of_besselLink_eq
    (hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0)
    {γ γ' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (h : besselLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) =
      besselLink (middleGram N) (γ' : GL (BesselIndex ϱ κ) K)) :
    besselLinkIsometry N γ = besselLinkIsometry N γ' :=
  (existsUnique_besselLinkIsometry hN γ.property).unique
    (fun _ ↦ mem_besselLink_iff_besselLinkIsometry hN γ)
    (fun _ ↦ h ▸ mem_besselLink_iff_besselLinkIsometry hN γ')

/-- **The link isometry is stable under `U`**: for `u`, `u'` in the unipotent Bessel group,
`Υ_{u⁻¹ γ u'} = Υ_γ`. -/
theorem besselLinkIsometry_inv_mul_mul_of_mem_besselU
    (hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0)
    {γ u u' : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hu : u ∈ besselU ϱ (middleGram N)) (hu' : u' ∈ besselU ϱ (middleGram N)) :
    besselLinkIsometry N (u⁻¹ * γ * u') = besselLinkIsometry N γ :=
  besselLinkIsometry_eq_of_besselLink_eq hN (besselLink_inv_mul_mul_of_mem_besselU hu hu')

variable (K κ) in
/-- The pair `(y₀ + λ' z_N, y₀' + λ z_N)` with classes `a = (y₀, λ)` and `b = (y₀', λ')`. -/
def besselLinkPair (a b : (κ → K) × K) : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K :=
  Sum.elim (Sum.elim a.1 fun _ ↦ b.2) (Sum.elim b.1 fun _ ↦ a.2)

omit [Field K] [StarRing K] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem besselLinkSource_besselLinkPair (a b : (κ → K) × K) :
    besselLinkSource K κ (besselLinkPair K κ a b) = a :=
  (rfl)

omit [Field K] [StarRing K] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem besselLinkTarget_besselLinkPair (a b : (κ → K) × K) :
    besselLinkTarget K κ (besselLinkPair K κ a b) = b :=
  (rfl)

omit [Field K] [StarRing K] [Fintype κ] [DecidableEq κ] in
@[simp]
theorem besselLinkPair_besselLinkSource_besselLinkTarget (p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K) :
    besselLinkPair K κ (besselLinkSource K κ p) (besselLinkTarget K κ p) = p := by
  ext ((j | ⟨⟩) | (j | ⟨⟩)) <;> rfl

variable (hN : ∀ x : (κ → K) × K, besselLinkForm K κ N x x = 0 → x = 0)
  (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))
include hN

/-- Every class `a` of `X₀ ⊥ E z⁺` is `besselLinkSource p` for a pair `p` in the link. -/
theorem besselLinkPair_mem_besselLink (a : (κ → K) × K) :
    besselLinkPair K κ a
        (((besselLinkIsometry N γ : (besselLinkForm K κ N).isometryGroup) :
          ((κ → K) × K) ≃ₗ[K] ((κ → K) × K)) a) ∈
      besselLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) := by
  rw [mem_besselLink_iff_besselLinkIsometry hN, besselLinkSource_besselLinkPair,
    besselLinkTarget_besselLinkPair]

/-- For pairs `p`, `q` in the link, the products of their sources and of their targets agree. -/
theorem besselLinkForm_besselLinkSource_eq {p q : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K}
    (hp : p ∈ besselLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K))
    (hq : q ∈ besselLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K)) :
    besselLinkForm K κ N (besselLinkSource K κ p) (besselLinkSource K κ q) =
      besselLinkForm K κ N (besselLinkTarget K κ p) (besselLinkTarget K κ q) := by
  rw [← (mem_besselLink_iff_besselLinkIsometry hN γ).1 hp,
    ← (mem_besselLink_iff_besselLinkIsometry hN γ).1 hq, LinearMap.isometryGroup_map_app]

/-- A pair in the link with vanishing source vanishes. -/
theorem eq_zero_of_mem_besselLink_of_besselLinkSource_eq_zero {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K}
    (hp : p ∈ besselLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K))
    (h : besselLinkSource K κ p = 0) : p = 0 := by
  have ht := (mem_besselLink_iff_besselLinkIsometry hN γ).1 hp
  rw [h, map_zero] at ht
  rw [← besselLinkPair_besselLinkSource_besselLinkTarget p, h, ← ht]
  ext ((j | ⟨⟩) | (j | ⟨⟩)) <;> rfl

/-- A pair in the link with vanishing target vanishes. -/
theorem eq_zero_of_mem_besselLink_of_besselLinkTarget_eq_zero {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K}
    (hp : p ∈ besselLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K))
    (h : besselLinkTarget K κ p = 0) : p = 0 := by
  refine eq_zero_of_mem_besselLink_of_besselLinkSource_eq_zero hN γ hp ?_
  have ht := (mem_besselLink_iff_besselLinkIsometry hN γ).1 hp
  rw [h, LinearEquiv.map_eq_zero_iff] at ht
  exact ht

/-- **The link is a Lagrangian.** A pair `p` lies in the link if and only if it is orthogonal to the
link for the form `(p, q) ↦ C(source p, source q) - C(target p, target q)`, where `C` is the form
of `X₀ ⊥ E z⁺`. -/
theorem mem_besselLink_iff_forall_besselLinkForm_eq {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → K} :
    p ∈ besselLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K) ↔
      ∀ q ∈ besselLink (middleGram N) (γ : GL (BesselIndex ϱ κ) K),
        besselLinkForm K κ N (besselLinkSource K κ q) (besselLinkSource K κ p) =
          besselLinkForm K κ N (besselLinkTarget K κ q) (besselLinkTarget K κ p) := by
  set u : ((κ → K) × K) ≃ₗ[K] ((κ → K) × K) :=
    ((besselLinkIsometry N γ : (besselLinkForm K κ N).isometryGroup) :
      ((κ → K) × K) ≃ₗ[K] ((κ → K) × K))
  refine ⟨fun hp q hq ↦ besselLinkForm_besselLinkSource_eq hN γ hq hp, fun h ↦ ?_⟩
  rw [mem_besselLink_iff_besselLinkIsometry hN, ← sub_eq_zero]
  set d := u (besselLinkSource K κ p) - besselLinkTarget K κ p
  -- `d` is the target of a pair `q` in the link, and the hypothesis at `q` says `C(d, d) = 0`.
  have hq := besselLinkPair_mem_besselLink hN γ (u.symm d)
  have h_eq := h _ hq
  simp only [besselLinkSource_besselLinkPair, besselLinkTarget_besselLinkPair] at h_eq
  refine hN d ?_
  have h_map := LinearMap.isometryGroup_map_app _ (besselLinkIsometry N γ) (u.symm d)
    (besselLinkSource K κ p)
  change besselLinkForm K κ N (u (u.symm d)) (u (besselLinkSource K κ p)) = _ at h_map
  rw [LinearEquiv.apply_symm_apply] at h_map h_eq
  rw [← h_map] at h_eq
  calc besselLinkForm K κ N d d
    _ = besselLinkForm K κ N d (u (besselLinkSource K κ p)) -
        besselLinkForm K κ N d (besselLinkTarget K κ p) := by rw [map_sub]
    _ = 0 := by rw [← h_eq, sub_self]

end Link

end TauCeti
