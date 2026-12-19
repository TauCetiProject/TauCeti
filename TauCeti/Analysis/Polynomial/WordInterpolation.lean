/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.Exp.Word.PowerFactors
public import TauCeti.Analysis.Polynomial.Compactness
public import TauCeti.Topology.Algebra.Group.WordLength
import TauCeti.Algebra.Group.Pointwise.Set.ListOfFn

/-!
# Polynomial interpolation on word balls

Join the identity to a word of length `n` by a polynomial path sampled
at the natural numbers up to `n`. A bound on the samples on a large
word ball gives a uniform oscillation estimate on a smaller word ball.

In the additional invariance argument, the number of factors must stay
fixed so that the degree bound on the paths also stays fixed. See
Margulis and Tomanov, *Invariant measures for actions of unipotent groups
over local fields on homogeneous spaces* (1994), Basic Lemma 7.5, pp. 372–376.
-/

public section

open Set
open scoped Topology Pointwise

open TauCeti.Polynomial

namespace TauCeti

variable {G J : Type*} [Group G] {U : Subgroup G} {B : Set U} {q : G → J → ℝ}

/-- Products of `k` powers with a common exponent admit polynomial coordinates.
The bound is uniform over all choices of factors and right translates. -/
def PolynomialWordPaths (U : Subgroup G) (q : G → J → ℝ) : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ (x : Fin k → U) (g : G),
    ∃ P : ℝ → J → ℝ, IsPolynomialPath d P ∧ ∀ n : ℕ,
      P n = q ((List.ofFn fun i ↦ x i ^ n).prod.val * g)

theorem polynomialWordPaths_iff :
    PolynomialWordPaths U q ↔ ∀ k : ℕ, ∃ d : ℕ, ∀ (x : Fin k → U) (g : G),
      ∃ P : ℝ → J → ℝ, IsPolynomialPath d P ∧ ∀ n : ℕ,
        P n = q ((List.ofFn fun i ↦ x i ^ n).prod.val * g) :=
  Iff.rfl

/-- A word can be reached at time `n` by a path whose samples at time
`j` have length at most `c * j`. Only the coordinates need to be polynomial. -/
def WordInterpolation (B : Set U) (q : G → J → ℝ) (c d : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ u ∈ B ^ n, ∀ g : G, ∃ P : ℝ → J → ℝ,
    IsPolynomialPath d P ∧ P 0 = q g ∧ P n = q (u.val * g) ∧
    ∀ j : ℕ, ∃ w ∈ B ^ (c * j), P j = q (w.val * g)

theorem wordInterpolation_iff {c d : ℕ} :
    WordInterpolation B q c d ↔
      ∀ n : ℕ, 0 < n → ∀ u ∈ B ^ n, ∀ g : G, ∃ P : ℝ → J → ℝ,
        IsPolynomialPath d P ∧ P 0 = q g ∧ P n = q (u.val * g) ∧
        ∀ j : ℕ, ∃ w ∈ B ^ (c * j), P j = q (w.val * g) :=
  Iff.rfl

/-- A compact identity neighborhood in a connected group with exponential coordinates
admits interpolation with bounds independent of the word length and right translate. -/
theorem PolynomialWordPaths.exists_wordInterpolation
    [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace U]
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R] [FiniteDimensional ℝ R]
    (h : PolynomialWordPaths U q) (hB : B ∈ 𝓝 1) (hb : IsCompact B) (e : ExpCoordinates U R) :
    ∃ c d : ℕ, 0 < c ∧ WordInterpolation B q c d := by
  obtain ⟨k, hk, hfac⟩ := e.exists_power_factors
  obtain ⟨C, hc, hf⟩ := hfac B hb
  obtain ⟨p, hp, hs⟩ := hc.exists_subset_interior_pow_of_mem_nhds_one hB
  obtain ⟨d, hd⟩ := polynomialWordPaths_iff.mp h k
  refine ⟨k * p, d, Nat.mul_pos hk hp, wordInterpolation_iff.mpr fun n hn u hu g ↦ ?_⟩
  obtain ⟨x, hx, he⟩ := hf n hn u hu
  obtain ⟨P, hP, hval⟩ := hd x g
  refine ⟨P, hP, ?_, by rw [hval, he], fun j ↦ ?_⟩
  · have he' : (List.ofFn fun _ : Fin k ↦ (1 : U)).prod = 1 :=
      List.prod_eq_one (by simp)
    simpa [he'] using hval 0
  · exact ⟨_, B.prod_ofFn_pow_mem_pow (x := x) (fun i ↦ interior_subset (hs (hx i))) j, hval j⟩

variable [Fintype J] {c d : ℕ}

/-- Uniform small oscillation on the inner ball at every scale. -/
theorem WordInterpolation.exists_oscillation_bound
    (h : WordInterpolation B q c d) (h1 : 1 ∈ B)
    {K : Set (J → ℝ)} (hk : Bornology.IsBounded K) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, 0 < n → ∀ g : G,
      (∀ v ∈ B ^ (L * n), q (v.val * g) ∈ K) → ∀ u ∈ B ^ n, dist (q (u.val * g)) (q g) < ε := by
  obtain ⟨N, hn, hN⟩ := exists_pos_nat_dist_inv_lt_of_isPolynomialPath d hk hε
  refine ⟨c * N * d + 1, Nat.succ_pos _, fun n hpos g hg u hu ↦ ?_⟩
  obtain ⟨P, hp, h0, he, hj⟩ := wordInterpolation_iff.mp h n hpos u hu g
  have hs (j : ℕ) (hj' : j ≤ d) : P (((n * N : ℕ) : ℝ) * j) ∈ K := by
    rw [← Nat.cast_mul]
    obtain ⟨v, hv, hval⟩ := hj (n * N * j)
    rw [hval]
    apply hg
    apply pow_subset_pow_right h1 _ hv
    calc
      c * (n * N * j) = c * N * j * n := by ac_rfl
      _ ≤ (c * N * d + 1) * n := Nat.mul_le_mul_right _
        (Nat.le_succ_of_le (Nat.mul_le_mul_left _ hj'))
  have hdist := hN _ (hp.rescale (n * N : ℕ)) hs
  simpa only [Nat.cast_mul, mul_assoc, mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hn.ne'),
    mul_one, mul_zero, h0, he] using hdist

end TauCeti
