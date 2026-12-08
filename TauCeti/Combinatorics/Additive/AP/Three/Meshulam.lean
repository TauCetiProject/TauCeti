/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.AP.Three.DensityIncrement
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Meshulam's theorem

Let `p` be a prime and `V` a finite vector space over `ZMod p` of dimension `n`. A subset `A` of
`V` without nontrivial three-term arithmetic progressions satisfies `|A| · n ≤ 6 |V|`; in
particular a progression-free subset of `𝔽_pⁿ` has at most `6 pⁿ / n` elements. This is
Meshulam's theorem, `|A| = O(pⁿ / n)`, with the explicit constant `6`, for every prime `p`.

The proof is by induction on the dimension. If `|A|² < 2 |V|`, then `A` is already small:
`n ≤ 6 |V| / |A|` follows from `pⁿ = |V|` and `n² ≤ 2ⁿ⁺¹`. Otherwise the hyperplane density
increment `Finset.exists_hyperplane_density_increment` gives a coset `x₀ + ker φ` of a hyperplane
on which `A` has density at least `α + α²/4`, where `α = |A| / |V|`. Translating that part of `A`
into `ker φ`, which has dimension `n - 1`, keeps it progression-free, and the inductive hypothesis
for it gives the bound for `A`, because `1/α - 1/(α + α²/4) ≥ 1/5`.

## Main results

* `Finset.card_mul_finrank_le_six_mul_card_of_threeAPFree`: in a finite vector space `V` over
  `ZMod p`, a progression-free set `A` has `|A| · dim V ≤ 6 |V|`.
* `Finset.card_mul_le_six_mul_of_threeAPFree`: a progression-free set `A ⊆ 𝔽_pⁿ` has
  `|A| · n ≤ 6 pⁿ`.

## References

* R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
  J. Combin. Theory Ser. A 71 (1995), 168–172.
* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Theorem 6.2.1 and Remark 6.2.2.
-/

public section

namespace Finset

/-- The terminal case of Meshulam's iteration: if `a² < 2v` and `2ⁿ ≤ v`, then `a n ≤ 6 v`. -/
private theorem mul_le_six_mul_of_sq_lt_two_mul {a v n : ℕ} (hv : 2 ^ n ≤ v)
    (ha : a ^ 2 < 2 * v) : a * n ≤ 6 * v := by
  have hsq : n ^ 2 ≤ 2 * v := by
    have : ∀ m : ℕ, m ^ 2 ≤ 2 ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have := Nat.lt_two_pow_self (n := m)
        rw [pow_succ 2 (m + 1), pow_succ 2 m] at *
        nlinarith
    calc n ^ 2 ≤ 2 ^ (n + 1) := this n
      _ = 2 * 2 ^ n := by ring
      _ ≤ 2 * v := by gcongr
  by_contra h
  push Not at h
  -- `36 v² < (a n)² = a² n² < 2 v · 2 v`, which is absurd.
  have h1 : (6 * v) ^ 2 < (a * n) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
  have h2 : (a * n) ^ 2 ≤ a ^ 2 * (2 * v) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hsq
  have h3 : a ^ 2 * (2 * v) ≤ 2 * v * (2 * v) := Nat.mul_le_mul_right _ ha.le
  nlinarith

/-- The inductive step of Meshulam's iteration: if the density `β` of the new set is at least
`α + α²/4` and `β n ≤ 6`, then `α (n + 1) ≤ 6`. -/
private theorem mul_add_one_le_six_of_le_density {α β n : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hn : 0 ≤ n) (hβ : α + α ^ 2 / 4 ≤ β) (hβn : β * n ≤ 6) : α * (n + 1) ≤ 6 := by
  -- Multiply by `4 + α`: `(4 + α) α (n + 1) ≤ 4 β n + 4 α + α² ≤ 24 + 6 α`.
  have h : (α + α ^ 2 / 4) * n ≤ 6 := (mul_le_mul_of_nonneg_right hβ hn).trans hβn
  have h4 : 0 < 4 + α := by linarith
  refine le_of_mul_le_mul_left ?_ h4
  nlinarith

/-- The part of `A` on the coset `{φ = φ x₀}`, translated by `-x₀` into `ker φ`. It is free of
nontrivial three-term progressions when `A` is, and it has as many elements as that part of
`A`. -/
private theorem exists_threeAPFree_ker {p : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (φ : Module.Dual (ZMod p) V) [Finite (LinearMap.ker φ)] (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) (x₀ : V) :
    ∃ B : Finset (LinearMap.ker φ), ThreeAPFree (B : Set (LinearMap.ker φ)) ∧
      #B = #{a ∈ A | φ a = φ x₀} := by
  classical
  have := Fintype.ofFinite (LinearMap.ker φ)
  refine ⟨univ.filter fun y : LinearMap.ker φ ↦ (y : V) + x₀ ∈ A, ?_, ?_⟩
  · intro a ha b hb c hc habc
    simp only [coe_filter, mem_univ, true_and] at ha hb hc
    refine Subtype.ext (add_right_cancel (hA ha hb hc ?_))
    have := congrArg Subtype.val habc
    simp only [Submodule.coe_add] at this
    rw [add_add_add_comm, this, add_add_add_comm]
  · refine card_bij' (fun y _ ↦ (y : V) + x₀)
      (fun a ha ↦ ⟨a - x₀, by simp_all [LinearMap.mem_ker]⟩) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      have : φ y = 0 := y.property
      simp [hy, this]
    · intro a ha
      simp [(mem_filter.mp ha).1]
    · intro y _
      simp
    · intro a _
      simp

/-- **Meshulam's theorem** in a finite vector space `V` over `ZMod p`: a set `A ⊆ V` without
nontrivial three-term progressions satisfies `|A| · dim V ≤ 6 |V|`. -/
theorem card_mul_finrank_le_six_mul_card_of_threeAPFree {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) :
    #A * Module.finrank (ZMod p) V ≤ 6 * Fintype.card V := by
  classical
  induction hn : Module.finrank (ZMod p) V generalizing V with
  | zero => simp
  | succ n ih =>
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hcard : Fintype.card V = p ^ (n + 1) := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hn]
    by_cases hsize : 2 * (Fintype.card V : ℝ) ≤ (#A : ℝ) ^ 2
    · -- A denser part of `A` on a hyperplane coset, moved into the hyperplane `ker φ`.
      obtain ⟨φ, hφ, c, hinc⟩ := A.exists_hyperplane_density_increment (p := p) hA hsize
      obtain ⟨x₀, rfl⟩ := LinearMap.surjective hφ c
      obtain ⟨B, hB, hBcard⟩ := exists_threeAPFree_ker φ A hA x₀
      have hK : Module.finrank (ZMod p) (LinearMap.ker φ) = n := by
        have := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
        omega
      have hKcard : Fintype.card (LinearMap.ker φ) = p ^ n := by
        rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hK]
      have hBn := ih B hB hK
      rw [hKcard, hBcard] at hBn
      rw [hcard] at hinc ⊢
      -- Pass to densities `α = |A| / pⁿ⁺¹` and `β = p |A ∩ {φ = c}| / pⁿ⁺¹`.
      have hAV : (#A : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        have := A.card_le_univ
        rw [hcard] at this
        exact_mod_cast this
      have key := mul_add_one_le_six_of_le_density (α := (#A : ℝ) / (p : ℝ) ^ (n + 1))
        (β := p * (#{a ∈ A | φ a = φ x₀} : ℝ) / (p : ℝ) ^ (n + 1)) (n := n) (by positivity)
        ((div_le_one (by positivity)).mpr hAV) (Nat.cast_nonneg n) (by exact_mod_cast hinc)
        (by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), pow_succ]
          have : (#{a ∈ A | φ a = φ x₀} : ℝ) * n ≤ 6 * (p : ℝ) ^ n := by exact_mod_cast hBn
          nlinarith)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at key
      exact_mod_cast key
    · -- `|A|² < 2 |V|`: the iteration stops here.
      push Not at hsize
      refine mul_le_six_mul_of_sq_lt_two_mul ?_ (by exact_mod_cast hsize)
      rw [hcard]
      exact Nat.pow_le_pow_left hp _

/-- **Meshulam's theorem** in `𝔽_pⁿ`: a set `A ⊆ (ZMod p)ⁿ` without nontrivial three-term
progressions satisfies `|A| · n ≤ 6 pⁿ`, that is `|A| ≤ 6 pⁿ / n` for `n ≥ 1`. -/
theorem card_mul_le_six_mul_of_threeAPFree {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A : Finset (Fin n → ZMod p)) (hA : ThreeAPFree (A : Set (Fin n → ZMod p))) :
    #A * n ≤ 6 * p ^ n := by
  simpa [Module.finrank_fin_fun, ZMod.card] using
    A.card_mul_finrank_le_six_mul_card_of_threeAPFree (p := p) hA

end Finset
