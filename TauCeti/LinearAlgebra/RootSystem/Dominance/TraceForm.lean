/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Defs
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.LinearAlgebra.Dual.AddMonoidHom
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The trace form of a family of weights and the cone of the simple coroots

Let `P` be a root pairing over `ℤ` with weight lattice `X`, and let `ω` be a finite family of
weights which the reflections of `P` permute, such as the weights of a representation, with
multiplicity. The **trace form** of `ω` is the symmetric bilinear form
`B(μ, y) = ∑ j, μ (ω j) * y (ω j)` on the additive maps `X →+ K`, where `K` is an ordered field. For
`K = ℚ` these are the rational cocharacters.

If `ω` generates `X`, then `B` is positive definite, and every linear form on `X →+ K` is `B(μ, ·)`
for some `μ` (`AddMonoidHom.exists_forall_sum_mul_apply_eq`). Since `B` is invariant under the
reflections, `2 B(μ, α^∨) = μ(α) B(α^∨, α^∨)` for a root `α`
(`RootPairing.two_mul_sum_mul_coroot'_apply`), so `B` identifies the functionals that are
nonnegative on the simple coroots with the dominant `μ`. By the duality of polyhedral cones, `δ` is
then a nonnegative combination of the simple coroots exactly when `B(μ, δ) ≥ 0` for every dominant
regular `μ` (`RootPairing.exists_nonneg_eq_sum_coroot'_iff`).

## Main results

* `RootPairing.two_mul_sum_mul_coroot'_apply`: the trace form of a cocharacter and a coroot.
* `RootPairing.exists_nonneg_eq_sum_coroot'_iff`: the trace form detects the cone of the coroots of
  a finite set of roots.
* `RootPairing.exists_nsmul_eq_sum_apply_zsmul_of_forall_coroot'_nonneg`: a nonzero multiple of a
  dominant weight is `∑ j, ξ (ω j) • ω j` for a dominant cocharacter `ξ`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter VI, §1.1, for the invariant form
  `∑ j, ⟨ω j, x⟩ ⟨ω j, y⟩`.
-/

public section

namespace RootPairing

variable {ι K X Y J : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype J]
  (P : RootPairing ι ℤ X Y) {ω : J → X}

section CommRing

variable [CommRing K]

/-- **The trace form pairs a cocharacter with a coroot through the root.** Let `ω` be a finite
family of weights that the reflection in the root `α = P.root i` permutes, and write
`B(μ, y) = ∑ j, μ (ω j) * y (ω j)`. Then `2 B(μ, α^∨) = μ(α) B(α^∨, α^∨)`. -/
theorem two_mul_sum_mul_coroot'_apply {i : ι}
    (hω : ∃ e : Equiv.Perm J, ∀ j, ω (e j) = P.reflection i (ω j)) (μ : X →+ K) :
    2 * ∑ j, μ (ω j) * (P.coroot' i (ω j) : K) =
      μ (P.root i) * ∑ j, (P.coroot' i (ω j) : K) ^ 2 := by
  obtain ⟨e, he⟩ := hω
  have h : ∑ j, μ (ω j) * (P.coroot' i (ω j) : K) =
      ∑ j, (μ (ω j) - (P.coroot' i (ω j) : K) * μ (P.root i)) * -(P.coroot' i (ω j) : K) := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [he, coroot'_reflection_self, reflection_apply, map_sub, map_zsmul, zsmul_eq_mul,
      Int.cast_neg]
  rw [two_mul]
  nth_rw 2 [h]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The trace form of a finite family of weights that generates the weight lattice is positive on
every coroot. -/
theorem sum_coroot'_apply_sq_pos (hω : AddSubgroup.closure (Set.range ω) = ⊤) (i : ι) :
    0 < ∑ j, (P.coroot' i (ω j) : K) ^ 2 := by
  refine (Finset.sum_nonneg fun j _ ↦ sq_nonneg _).lt_of_ne' fun h ↦ P.coroot'_ne_zero i ?_
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h
  refine LinearMap.toAddMonoidHom_injective (AddMonoidHom.eq_of_eqOn_dense hω ?_)
  rintro _ ⟨j, rfl⟩
  simpa using h0 j (Finset.mem_univ j)

end CommRing

/-- **A multiple of a dominant weight comes from a dominant cocharacter.** Let `ω` be a finite
family of weights that generates the weight lattice, and `s` a set of roots, such as the simple
roots of a base, whose reflections permute `ω`. If `x` is nonnegative on the coroots of `s`, then
some nonzero multiple of `x` is `∑ j, ξ (ω j) • ω j` for an additive map `ξ : X →+ ℤ` that is
nonnegative on `s`. -/
theorem exists_nsmul_eq_sum_apply_zsmul_of_forall_coroot'_nonneg
    (hω : AddSubgroup.closure (Set.range ω) = ⊤) {s : Set ι}
    (hrefl : ∀ i ∈ s, ∃ e : Equiv.Perm J, ∀ j, ω (e j) = P.reflection i (ω j)) {x : X}
    (hx : ∀ i ∈ s, 0 ≤ P.coroot' i x) :
    ∃ (n : ℕ) (ξ : X →+ ℤ), n ≠ 0 ∧ (∀ i ∈ s, 0 ≤ ξ (P.root i)) ∧
      n • x = ∑ j, ξ (ω j) • ω j := by
  obtain ⟨n, ξ, hn, h⟩ := AddMonoidHom.exists_nsmul_eq_sum_apply_zsmul hω x
  refine ⟨n, ξ, hn, fun i hi ↦ ?_, h⟩
  -- The trace form of `ξ` and the coroot of `i` is the value of this coroot at `n • x`.
  have h₁ := P.two_mul_sum_mul_coroot'_apply (hrefl i hi) ξ
  have h₂ : ∑ j, ξ (ω j) * P.coroot' i (ω j) = n * P.coroot' i x := by
    simpa using (congrArg (P.coroot' i) h).symm
  simp only [Int.cast_id] at h₁
  rw [h₂] at h₁
  refine nonneg_of_mul_nonneg_left (h₁ ▸ ?_) (P.sum_coroot'_apply_sq_pos hω i)
  have := hx i hi
  positivity

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The cone of the coroots is detected by the trace form.** Let `ω` be a finite family of weights
that generates the weight lattice, and `s` a finite set of roots, such as the simple roots of a
base, whose reflections permute `ω`. Suppose that some `μ : X →+ K` is positive on `s`. Then
`δ : X →+ K` is a nonnegative combination of the coroots of `s` exactly when
`∑ j, μ (ω j) * δ (ω j) ≥ 0` for every `μ` that is positive on `s`. -/
theorem exists_nonneg_eq_sum_coroot'_iff (hω : AddSubgroup.closure (Set.range ω) = ⊤)
    {s : Finset ι} (hrefl : ∀ i ∈ s, ∃ e : Equiv.Perm J, ∀ j, ω (e j) = P.reflection i (ω j))
    (hs : ∃ μ : X →+ K, ∀ i ∈ s, 0 < μ (P.root i)) {δ : X →+ K} :
    (∃ c : ι → K, (∀ i ∈ s, 0 ≤ c i) ∧ ∀ x, δ x = ∑ i ∈ s, P.coroot' i x • c i) ↔
      ∀ μ : X →+ K, (∀ i ∈ s, 0 < μ (P.root i)) → 0 ≤ ∑ j, μ (ω j) * δ (ω j) := by
  have hpos (i : ι) := P.sum_coroot'_apply_sq_pos (K := K) hω i
  constructor
  · rintro ⟨c, hc, h⟩ μ hμ
    have h1 : ∑ j, μ (ω j) * δ (ω j) =
        ∑ i ∈ s, c i * ∑ j, μ (ω j) * (P.coroot' i (ω j) : K) := by
      simp only [h, Finset.mul_sum, zsmul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc i hi) ?_
    have h2 := P.two_mul_sum_mul_coroot'_apply (hrefl i hi) μ
    have h3 := mul_pos (hμ i hi) (hpos i)
    linarith
  · intro h
    let a (i : ι) : X →+ K := (Int.castAddHom K).comp (P.coroot' i).toAddMonoidHom
    have ha (i : ι) (x : X) : a i x = (P.coroot' i x : K) := by simp [a]
    suffices hδ : δ ∈ PointedCone.hull K (a '' s) by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).mp hδ
      refine ⟨fun i ↦ c i, fun i _ ↦ (c i).val_nonneg, fun x ↦ ?_⟩
      rw [← hc, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Nonneg.coe_smul, AddMonoidHom.smul_apply, ha, smul_eq_mul, zsmul_eq_mul, mul_comm]
    by_contra hδ
    obtain ⟨f, hf, hlt⟩ := Submodule.FG.exists_cone_dual_nonneg_and_lt_zero
      (Submodule.fg_span (s.finite_toSet.image a)) hδ
    obtain ⟨μ, hμ⟩ := AddMonoidHom.exists_forall_sum_mul_apply_eq hω f
    -- `μ` is nonnegative on the roots `α i` with `i ∈ s`.
    have hμ' (i : ι) (hi : i ∈ s) : 0 ≤ μ (P.root i) := by
      have h1 := P.two_mul_sum_mul_coroot'_apply (hrefl i hi) μ
      have h2 : 0 ≤ ∑ j, μ (ω j) * (P.coroot' i (ω j) : K) := by
        simp only [← ha, hμ]
        exact hf _ (PointedCone.subset_hull (Set.mem_image_of_mem a hi))
      exact nonneg_of_mul_nonneg_left (h1 ▸ mul_nonneg zero_le_two h2) (hpos i)
    obtain ⟨μ₀, hμ₀⟩ := hs
    -- Move `μ` slightly in the direction of `μ₀`.
    have hlt' : ∑ j, μ (ω j) * δ (ω j) < 0 := (hμ δ).trans_lt hlt
    obtain ⟨ε, hε, hεlt⟩ : ∃ ε : K, 0 < ε ∧
        ∑ j, μ (ω j) * δ (ω j) + ε * ∑ j, μ₀ (ω j) * δ (ω j) < 0 := by
      obtain ⟨ε, hε, h1⟩ := exists_pos_mul_lt (neg_pos.mpr hlt') (∑ j, μ₀ (ω j) * δ (ω j))
      exact ⟨ε, hε, by linarith⟩
    refine (h (μ + ε • μ₀) fun i hi ↦ ?_).not_gt ?_
    · rw [add_apply, AddMonoidHom.smul_apply, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (hμ' i hi) (mul_pos hε (hμ₀ i hi))
    · refine lt_of_eq_of_lt ?_ hεlt
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_apply, AddMonoidHom.smul_apply, smul_eq_mul]
      ring

end RootPairing
