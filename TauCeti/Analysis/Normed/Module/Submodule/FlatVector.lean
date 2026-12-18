/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Flat vectors in subspaces of `𝕜^ι`

Every subspace `M` of `ι → 𝕜`, over `ℝ` or `ℂ` and for a finite index type `ι`, contains a
*flat* vector: one whose coordinates all have modulus at most `1` and at least `dim M` of which
have modulus exactly `1` (`Submodule.exists_mem_forall_norm_le_one_and_finrank_le_card`).

Comparing the sup norm of such a vector with any other norm of `𝕜^ι` bounds the gain of the
identity map on `M`. This is how the Bernstein numbers of the identity from `ℓ₂^N` to `ℓ∞^N` are
estimated, and how the approximation numbers of diagonal operators from `ℓ_q^m` to `ℓ_p^m` are
bounded from below.

The proof enlarges the set `J` of coordinates of modulus `1` one step at a time. If `x ∈ M` is
flat with `|J| < dim M`, then some nonzero `y ∈ M` vanishes on `J`. Along the ray `x + t y`,
`t ≥ 0`, the coordinates in `J` do not move, and by the intermediate value theorem there is a
first `t` at which a coordinate outside `J` reaches modulus `1`.

## References

* A. Pietsch, *s-Numbers of operators in Banach spaces*, Studia Math. 51 (1974), Lemma 7.1.
-/

public section

open Finset Module

namespace Submodule

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- A subspace of `ι → 𝕜` of dimension larger than `#J` contains a nonzero vector vanishing on
`J`. -/
private theorem exists_mem_ne_zero_forall_mem_eq_zero (M : Submodule 𝕜 (ι → 𝕜)) {J : Finset ι}
    (hJ : #J < finrank 𝕜 M) : ∃ y ∈ M, y ≠ 0 ∧ ∀ i ∈ J, y i = 0 := by
  let R : M →ₗ[𝕜] J → 𝕜 := (LinearMap.pi fun j : J ↦ LinearMap.proj (j : ι)) ∘ₗ M.subtype
  have hR : ¬ Function.Injective R := fun h ↦ by
    have := LinearMap.finrank_le_finrank_of_injective h
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    omega
  obtain ⟨y, hRy, hy⟩ : ∃ y, R y = 0 ∧ y ≠ 0 := by
    simpa [injective_iff_map_eq_zero] using hR
  refine ⟨y, y.property, by simpa using hy, fun i hi ↦ ?_⟩
  simpa [R] using congr_fun hRy ⟨i, hi⟩

variable [Fintype ι]

/-- One step of the construction: a flat vector of `M` with fewer than `dim M` coordinates of
modulus `1` can be replaced by a flat vector of `M` with more of them. -/
private theorem exists_mem_card_lt (M : Submodule 𝕜 (ι → 𝕜)) {x : ι → 𝕜} (hxM : x ∈ M)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hcard : #{i | ‖x i‖ = 1} < finrank 𝕜 M) :
    ∃ z ∈ M, (∀ i, ‖z i‖ ≤ 1) ∧ #{i | ‖x i‖ = 1} < #{i | ‖z i‖ = 1} := by
  classical
  set J : Finset ι := {i | ‖x i‖ = 1} with hJ
  obtain ⟨y, hyM, hy0, hyJ⟩ := M.exists_mem_ne_zero_forall_mem_eq_zero hcard
  -- `u` is `x` with its coordinates in `J` set to zero; it has sup norm `< 1`.
  let u : ι → 𝕜 := fun i ↦ if i ∈ J then 0 else x i
  have hu : ‖u‖ < 1 := (pi_norm_lt_iff one_pos).mpr fun i ↦ by
    by_cases hi : i ∈ J
    · simp [u, hi]
    · have h1 : ‖x i‖ ≠ 1 := by simpa [hJ] using hi
      simp only [u, ite_eq_right hi]
      exact lt_of_le_of_ne (hx i) h1
  -- Along `t ↦ u + t • y` the sup norm passes through `1`.
  let f : ℝ → ℝ := fun t ↦ ‖u + (t : 𝕜) • y‖
  have hf : Continuous f := by fun_prop
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set T : ℝ := 2 / ‖y‖
  have hT : 0 ≤ T := by positivity
  have hfT : 1 ≤ f T := by
    have h2 : ‖(T : 𝕜) • y‖ = 2 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hT, div_mul_cancel₀ _ hy.ne']
    have := norm_sub_le (u + (T : 𝕜) • y) u
    rw [add_sub_cancel_left, h2] at this
    simp only [f]
    linarith
  obtain ⟨t, -, ht⟩ : 1 ∈ f '' Set.Icc 0 T :=
    intermediate_value_Icc hT hf.continuousOn ⟨by simpa [f] using hu.le, hfT⟩
  have hz (i : ι) : (x + (t : 𝕜) • y) i = if i ∈ J then x i else (u + (t : 𝕜) • y) i := by
    by_cases hi : i ∈ J <;> simp [u, hi, hyJ]
  have hzu (i : ι) : ‖(u + (t : 𝕜) • y) i‖ ≤ 1 := (norm_le_pi_norm _ i).trans ht.le
  have : Nonempty ι := ⟨(Function.ne_iff.mp hy0).choose⟩
  obtain ⟨i₀, hi₀⟩ := Pi.exists_norm_apply_eq_norm (u + (t : 𝕜) • y)
  -- The coordinate `i₀` at which `u + t • y` attains its sup norm `1` lies outside `J`.
  have hi₀J : i₀ ∉ J := fun h ↦ by simp [u, h, hyJ i₀ h] at hi₀; simp [f] at ht; linarith
  refine ⟨x + (t : 𝕜) • y, M.add_mem hxM (M.smul_mem _ hyM), fun i ↦ ?_, ?_⟩
  · rw [hz]
    split_ifs
    exacts [hx i, hzu i]
  · refine card_lt_card ((ssubset_iff_of_subset fun i hi ↦ ?_).mpr ⟨i₀, ?_, hi₀J⟩)
    · simp only [mem_filter, mem_univ, true_and]
      rw [hz, ite_eq_left hi]
      exact (mem_filter.mp hi).2
    · simp only [mem_filter, mem_univ, true_and, hz, hi₀J, ite_false]
      exact hi₀.trans ht

/-- **Flat vectors.** Every subspace `M` of `ι → 𝕜` contains a vector whose coordinates all have
modulus at most `1`, at least `finrank 𝕜 M` of which have modulus exactly `1`. -/
theorem exists_mem_forall_norm_le_one_and_finrank_le_card (M : Submodule 𝕜 (ι → 𝕜)) :
    ∃ x ∈ M, (∀ i, ‖x i‖ ≤ 1) ∧ finrank 𝕜 M ≤ #{i | ‖x i‖ = 1} := by
  suffices h : ∀ k ≤ finrank 𝕜 M, ∃ x ∈ M, (∀ i, ‖x i‖ ≤ 1) ∧ k ≤ #{i | ‖x i‖ = 1} from
    h _ le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨0, M.zero_mem, by simp, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨x, hxM, hx, hkx⟩ := ih (by omega)
    rcases (Nat.lt_or_ge k #{i | ‖x i‖ = 1}) with h | h
    · exact ⟨x, hxM, hx, h⟩
    · obtain ⟨z, hzM, hz, hxz⟩ := M.exists_mem_card_lt hxM hx (by omega)
      exact ⟨z, hzM, hz, by omega⟩

end Submodule
