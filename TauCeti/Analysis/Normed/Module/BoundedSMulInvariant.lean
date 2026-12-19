/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Bounded sets that a scalar of norm not one maps onto themselves

Let `𝕜` be a normed field and `V` a normed space over `𝕜`. A bounded subset of `V` that a scalar
`p` with `‖p‖ ≠ 1` maps onto itself consists of zero only. Hence a bounded submodule on which
multiplication by `p` is bijective is trivial, and so no bounded lattice spans a nontrivial space
over `𝕜`. The statements need no scalar tower, so they hold for any module structure on `V`.

## Main results

* `Bornology.IsBounded.subset_zero_of_one_lt_norm_of_smul_subset`: a bounded set `S` with
  `q • S ⊆ S` and `1 < ‖q‖` is contained in `{0}`.
* `Bornology.IsBounded.subset_zero_of_smul_set_eq`: a bounded set `S` with `p • S = S` and
  `‖p‖ ≠ 1` is contained in `{0}`.
* `Submodule.eq_bot_of_isBounded_of_smul_set_eq`: a bounded submodule `N` with `p • N = N` and
  `‖p‖ ≠ 1` is `⊥`.
* `Submodule.subsingleton_of_span_eq_top_of_isBounded`: if such an `N` spans `V` over `𝕜`, then
  `V` has at most one element.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section 7.3.
-/

public section

open scoped Pointwise

namespace Bornology.IsBounded

variable {𝕜 V : Type*} [NormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] {S : Set V}

/-- A bounded set `S` with `q • S ⊆ S` for a scalar `q` of norm greater than one is contained in
`{0}`. -/
theorem subset_zero_of_one_lt_norm_of_smul_subset (hS : IsBounded S) {q : 𝕜} (hq : 1 < ‖q‖)
    (h : q • S ⊆ S) : S ⊆ {0} := by
  obtain ⟨C, hC⟩ := hS.exists_norm_le
  intro x hx
  by_contra hx0
  have hx0' : x ≠ 0 := by simpa using hx0
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0'
  have hmem : ∀ n : ℕ, q ^ n • x ∈ S := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact h (Set.smul_mem_smul_set ih)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖x‖) hq
  have hle := hC _ (hmem n)
  rw [norm_smul, norm_pow] at hle
  have hlt : C < ‖q‖ ^ n * ‖x‖ := (div_lt_iff₀ hpos).1 hn
  linarith

/-- A bounded set `S` with `p • S = S` for a scalar `p` of norm not one is contained in `{0}`.
The case `p = 0` is included. -/
theorem subset_zero_of_smul_set_eq (hS : IsBounded S) {p : 𝕜} (hp : ‖p‖ ≠ 1) (h : p • S = S) :
    S ⊆ {0} := by
  rcases eq_or_ne p 0 with rfl | hp0
  · intro x hx
    have hx' : x ∈ (0 : 𝕜) • S := by rw [h]; exact hx
    obtain ⟨y, -, rfl⟩ := Set.mem_smul_set.1 hx'
    simp
  · rcases hp.lt_or_gt with hlt | hgt
    · have hq : 1 < ‖p⁻¹‖ := by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hp0)).2 hlt
      refine hS.subset_zero_of_one_lt_norm_of_smul_subset hq ?_
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.1 hy
      have hx' : x ∈ p • S := by rw [h]; exact hx
      obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.1 hx'
      rwa [inv_smul_smul₀ hp0]
    · exact hS.subset_zero_of_one_lt_norm_of_smul_subset hgt (fun y hy => by rwa [h] at hy)

end Bornology.IsBounded

namespace Submodule

variable {R 𝕜 V : Type*} [Semiring R] [NormedField 𝕜] [NormedAddCommGroup V] [Module R V]
  [NormedSpace 𝕜 V]

/-- A bounded submodule `N` that a scalar `p` of norm not one maps onto itself is `⊥`. -/
theorem eq_bot_of_isBounded_of_smul_set_eq (N : Submodule R V)
    (hN : Bornology.IsBounded (N : Set V)) {p : 𝕜} (hp : ‖p‖ ≠ 1) (h : p • (N : Set V) = N) :
    N = ⊥ := by
  rw [Submodule.eq_bot_iff]
  exact fun x hx => Set.mem_singleton_iff.1 (hN.subset_zero_of_smul_set_eq hp h hx)

/-- If a bounded submodule `N` that a scalar `p` of norm not one maps onto itself spans `V`
over `𝕜`, then `V` has at most one element. -/
theorem subsingleton_of_span_eq_top_of_isBounded (N : Submodule R V)
    (hN : Bornology.IsBounded (N : Set V)) {p : 𝕜} (hp : ‖p‖ ≠ 1) (h : p • (N : Set V) = N)
    (hspan : Submodule.span 𝕜 (N : Set V) = ⊤) : Subsingleton V := by
  have hN0 : N = ⊥ := N.eq_bot_of_isBounded_of_smul_set_eq hN hp h
  have hbot : Submodule.span 𝕜 (N : Set V) = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro x hx
    have hx' : x ∈ N := hx
    rw [hN0] at hx'
    exact (Submodule.mem_bot R).1 hx'
  have key : ∀ z : V, z = 0 := by
    intro z
    have hz : z ∈ Submodule.span 𝕜 (N : Set V) := by
      rw [hspan]
      exact Submodule.mem_top
    rw [hbot] at hz
    exact (Submodule.mem_bot 𝕜).1 hz
  exact ⟨fun x y => by rw [key x, key y]⟩

end Submodule
