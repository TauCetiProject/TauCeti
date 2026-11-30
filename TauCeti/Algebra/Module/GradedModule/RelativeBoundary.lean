/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Relative boundaries through a composite of relative quasi-isomorphisms

Let `Φ : M → P` and `π : P → N` be maps of graded modules with differentials `dM`, `dP`, `dN` of
degree `1`, and let `A ⊆ P` and `S ⊆ T ⊆ N` be homogeneous submodules with `π A ⊆ S`, `π P ⊆ T`
and `π` a chain map. Suppose that

* `Φ` is a chain map modulo `A` on homogeneous elements, and is a quasi-isomorphism from `M` onto
  `P ⧸ A`, on homogeneous elements: a cycle `y` whose image `Φ y` bounds modulo `A` is a boundary,
  and every relative cycle of `(P, A)` is `Φ z` for a cycle `z` up to a relative boundary;
* `π` is a quasi-isomorphism from `P ⧸ A` onto `T ⧸ S`: every relative cycle `(x, w)` of `π`, with
  `d x ∈ A`, `w ∈ T` and `π x - d w ∈ S`, is a relative boundary.

Then every homogeneous relative cycle `(y, w)` of the composite `π ∘ Φ`, with `d y = 0`, `w ∈ T`
and `π (Φ y) - d w ∈ S`, is a relative boundary `(d y', π (Φ y') + d w')` modulo `S`, with
`w' ∈ T` (`TauCeti.exists_relative_boundary_comp_of_homogeneous`). The relative boundary that `π`
provides need not be homogeneous; its components of the degrees of `y` and `w` are.

This is how a free module on the cells of a CW complex, mapped to the chains of a pullback over
the cells relative to their boundary spheres, is compared with a quotient of consecutive stages of
the skeletal filtration of the chains of a total space. Together with
`TauCeti.exists_relative_boundary_of_forall_homogeneous` it gives the comparison on all elements.
-/

public section

namespace TauCeti

open DirectSum

variable {R : Type*} [Ring R] {M P N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P]
  [Module R P] [AddCommGroup N] [Module R N] {𝒢 : ℤ → Submodule R M} {𝒦 : ℤ → Submodule R P}
  {𝒩 : ℤ → Submodule R N} [Decomposition 𝒦] [Decomposition 𝒩]

/-- **Homogeneous relative cycles of a composite of relative quasi-isomorphisms are relative
boundaries.** Let `Φ : M → P`, of degree `0`, be a chain map modulo a homogeneous submodule `A` on
homogeneous elements, injective and surjective in homology from `M` to `P ⧸ A` on homogeneous
elements, and let `π : P → N`, of degree `0`, be a chain map sending `P` into `T` and `A` into `S`
for which every relative cycle of `(P, A)` against `(T, S)` is a relative boundary. Then every
homogeneous relative cycle `(y, w)` of `π ∘ Φ` is a relative boundary modulo `S`. -/
theorem exists_relative_boundary_comp_of_homogeneous {dM : M →ₗ[R] M} {dP : P →ₗ[R] P}
    {dN : N →ₗ[R] N} {Φ : M →ₗ[R] P} {π : P →ₗ[R] N} (hdP : LinearMap.IsHomogeneous dP 𝒦 𝒦 1)
    (hdN : LinearMap.IsHomogeneous dN 𝒩 𝒩 1) (hπ : LinearMap.IsHomogeneous π 𝒦 𝒩 0)
    (hΦ : ∀ i, ∀ y ∈ 𝒢 i, Φ y ∈ 𝒦 i) {A : Submodule R P} {S T : Submodule R N}
    (hA : SetLike.IsHomogeneous 𝒦 A) (hS : SetLike.IsHomogeneous 𝒩 S)
    (hT : SetLike.IsHomogeneous 𝒩 T) (hπA : ∀ x ∈ A, π x ∈ S) (hπT : ∀ x, π x ∈ T)
    (hπd : ∀ x, dN (π x) = π (dP x)) (hΦd : ∀ i, ∀ y ∈ 𝒢 i, dP (Φ y) - Φ (dM y) ∈ A)
    (hπqi : ∀ x w, dP x ∈ A → w ∈ T → π x - dN w ∈ S →
      ∃ u v, v ∈ T ∧ dP u - x ∈ A ∧ π u + dN v - w ∈ S)
    (hinj : ∀ i, ∀ y ∈ 𝒢 i, ∀ u ∈ 𝒦 (i - 1), dM y = 0 → Φ y - dP u ∈ A →
      ∃ y' ∈ 𝒢 (i - 1), dM y' = y)
    (hsurj : ∀ i, ∀ r ∈ 𝒦 i, dP r ∈ A → ∃ z v, dM z = 0 ∧ r - Φ z - dP v ∈ A)
    {i : ℤ} {y : M} (hy : y ∈ 𝒢 i) (hdy : dM y = 0) {w : N} (hwi : w ∈ 𝒩 (i - 1))
    (hw : w ∈ T) (hyw : π (Φ y) - dN w ∈ S) :
    ∃ y' w', w' ∈ T ∧ dM y' = y ∧ π (Φ y') + dN w' - w ∈ S := by
  classical
  have hdP' (x : P) (j : ℤ) : (decompose 𝒦 (dP x) j : P) = dP (decompose 𝒦 x (j - 1)) := by
    rw [hdP.map_decompose, sub_add_cancel]
  have hdN' (x : N) (j : ℤ) : (decompose 𝒩 (dN x) j : N) = dN (decompose 𝒩 x (j - 1)) := by
    rw [hdN.map_decompose, sub_add_cancel]
  have hπ' (x : P) (j : ℤ) : (decompose 𝒩 (π x) j : N) = π (decompose 𝒦 x j) := by
    rw [hπ.map_decompose, add_zero]
  -- `Φ y` is a relative cycle, and `π` gives `u` bounding it modulo `A`, with `π u + d v ≡ w`.
  have hx := hΦd i y hy
  rw [hdy, map_zero, sub_zero] at hx
  obtain ⟨u, v, hv, hu, huv⟩ := hπqi _ w hx hw hyw
  -- Keep the components `u₀` of `u` and `v₀` of `v` of the degrees of `y` and `w`.
  set u₀ : P := (decompose 𝒦 u (i - 1) : P)
  have hu₀ : Φ y - dP u₀ ∈ A := by
    have h := neg_mem (hA i hu)
    rwa [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
      decompose_of_mem_same _ (hΦ i y hy), hdP', neg_sub] at h
  have huv₀ : π u₀ + dN (decompose 𝒩 v (i - 1 - 1) : N) - w ∈ S := by
    have h := hS (i - 1) huv
    rwa [decompose_sub, decompose_add, DirectSum.sub_apply, DirectSum.add_apply,
      AddSubgroupClass.coe_sub, AddMemClass.coe_add, decompose_of_mem_same _ hwi, hπ', hdN'] at h
  -- `y` is a boundary `d y'`, and `u₀ - Φ y'` is a relative cycle of `(P, A)`.
  obtain ⟨y', hy'i, hy'⟩ := hinj i y hy u₀ (SetLike.coe_mem _) hdy hu₀
  have hr : dP (u₀ - Φ y') ∈ A := by
    have h := add_mem (hΦd _ y' hy'i) hu₀
    rw [hy'] at h
    convert neg_mem h using 1
    rw [map_sub]
    abel
  -- That relative cycle is `Φ z` for a cycle `z`, up to a relative boundary `d u''`.
  obtain ⟨z, u'', hz, hzu⟩ := hsurj (i - 1) _ (sub_mem (SetLike.coe_mem _) (hΦ _ y' hy'i)) hr
  refine ⟨y' + z, π u'' + decompose 𝒩 v (i - 1 - 1), add_mem (hπT _) (hT _ hv),
    by rw [map_add, hy', hz, add_zero], ?_⟩
  have key : π (Φ (y' + z)) + dN (π u'' + decompose 𝒩 v (i - 1 - 1)) - w =
      (π u₀ + dN (decompose 𝒩 v (i - 1 - 1) : N) - w) - π (u₀ - Φ y' - Φ z - dP u'') := by
    simp only [map_add, map_sub, hπd]
    abel
  rw [key]
  exact sub_mem huv₀ (hπA _ hzu)

end TauCeti
