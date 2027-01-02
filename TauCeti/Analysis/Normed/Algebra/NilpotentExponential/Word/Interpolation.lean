/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.WordInterpolation
public import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Word.PowerFactors
public import TauCeti.Topology.Algebra.Group.Word.Length
import TauCeti.Algebra.Group.Pointwise.Set.ListOfFn

/-!
# Interpolation from exponential coordinates

Factor a word of length `n` into a fixed number of `n`-th powers. Replace the common
exponent by a variable. The number of factors controls the polynomial degree.
Compactness of the set of bases bounds the word length of each sample.

For the additional invariance argument, see Margulis and Tomanov, *Invariant measures
for actions of unipotent groups over local fields on homogeneous spaces* (1994),
Basic Lemma 7.5, pp. 372–376.
-/

public section

open scoped Topology Pointwise

namespace TauCeti

variable {G J : Type*} [Group G] {U : Subgroup G} {B : Set U} {q : G → J → ℝ}

/-- Suppose `q` takes right translates of products of `k` equal powers to polynomial
paths with a degree bound that depends only on `k`. In a connected group with
exponential coordinates, each compact identity neighborhood then admits word
interpolation for `q` with bounds independent of the word length and right translate. -/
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

end TauCeti
