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
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Flat vectors in subspaces of `𝕜^ι`

Every subspace `M` of `ι → 𝕜`, over `ℝ` or `ℂ` and for a finite index type `ι`, contains a
*flat* vector: one whose coordinates all have modulus at most `1` and at least `dim M` of which
have modulus exactly `1` (`Submodule.exists_mem_forall_norm_le_one_and_finrank_le_card`).
If instead `M` is a subspace of codimension at most `n` of a space `E` and `f` is a linear map from
`ι → 𝕜` to `E`, then the preimage of `M` contains a vector whose coordinates all have modulus at
most `1`, and all but at most `n` of them modulus exactly `1`
(`Submodule.exists_forall_norm_le_one_and_card_le_of_rank_quotient_le`). For `f e = (wᵢ eᵢ)ᵢ` this
gives flat vectors with weights `w`.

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

variable [Fintype ι]

/-- One step of the construction: a flat vector of `M` with fewer than `dim M` coordinates of
modulus `1` can be replaced by a flat vector of `M` with more of them. -/
private theorem exists_mem_card_lt (M : Submodule 𝕜 (ι → 𝕜)) {x : ι → 𝕜} (hxM : x ∈ M)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hcard : #{i | ‖x i‖ = 1} < finrank 𝕜 M) :
    ∃ z ∈ M, (∀ i, ‖z i‖ ≤ 1) ∧ #{i | ‖x i‖ = 1} < #{i | ‖z i‖ = 1} := by
  classical
  set J : Finset ι := {i | ‖x i‖ = 1} with hJ
  -- Some nonzero `y ∈ M` vanishes on `J`, since `dim M > #J`.
  obtain ⟨y, hyM, hyker, hy0⟩ := exists_mem_ker_ne_zero_of_rank_lt (V := M)
    (f := LinearMap.pi fun j : J ↦ LinearMap.proj (j : ι)) (n := #J)
    (by rw [← finrank_eq_rank]; exact_mod_cast hcard) ((LinearMap.rank_le_range _).trans (by simp))
  have hyJ (i : ι) (hi : i ∈ J) : y i = 0 := by
    simpa using congr_fun (LinearMap.mem_ker.mp hyker) ⟨i, hi⟩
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

/-- **Flat vectors, codimension form.** Let `f` be a linear map from `ι → 𝕜` to `E` and `M` a
subspace of `E` of codimension at most `n`. Then `M` contains the image `f e` of a vector `e` whose
coordinates all have modulus at most `1`, and all but at most `n` of them modulus exactly `1`. -/
theorem exists_forall_norm_le_one_and_card_le_of_rank_quotient_le {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] {M : Submodule 𝕜 E} {n : ℕ} (hM : Module.rank 𝕜 (E ⧸ M) ≤ n)
    (f : (ι → 𝕜) →ₗ[𝕜] E) :
    ∃ e : ι → 𝕜, (∀ i, ‖e i‖ ≤ 1) ∧ #{i | ‖e i‖ ≠ 1} ≤ n ∧ f e ∈ M := by
  obtain ⟨e, heM, he, hcard⟩ := (M.comap f).exists_mem_forall_norm_le_one_and_finrank_le_card
  refine ⟨e, he, ?_, mem_comap.1 heM⟩
  have hquot : finrank 𝕜 ((ι → 𝕜) ⧸ M.comap f) ≤ n :=
    finrank_le_of_rank_le (rank_quotient_comap_le_of_le hM f)
  have h1 := (M.comap f).finrank_quotient_add_finrank
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i ↦ ‖e i‖ = 1)
  simp only [ne_eq]
  rw [finrank_fintype_fun_eq_card] at h1
  rw [Finset.card_univ] at h2
  omega

end Submodule
