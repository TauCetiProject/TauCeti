/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.NormNum.GCD
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.CongruenceLattice.SmallTuple
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.CongruenceLattice
import TauCeti.RingTheory.DedekindDomain.SInteger.Localization

/-!
# Examples: small tuples in congruence lattices

* Over `ℤ`, the tuple with numerator `2` and denominator `1` lies in the congruence lattice of the
  residue `2` modulo `5`, and the tuple with both entries `1` does not.
* Over `ℚ` the Minkowski threshold is `1`, and the small tuples of length two are Thue's lemma:
  for every residue `c` modulo an ideal of norm `q`, some integers `x` and `y`, not both zero, with
  `|x|, |y| ≤ √q` satisfy `x ≡ c * y`.
* The norm bound for old units has to be strict. If all coordinates of a tuple lie in the prime `v`,
  the tuple is in every congruence lattice of `v`, and none of its coordinates is a unit away from
  the primes of norm smaller than `N(v)`.
* Over `ℚ(√5)`, for every unit residue `c` modulo an ideal of norm at least `3`, some `x ≡ c * y`
  with `x` and `y` units away from the primes of smaller norm.
-/

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Polynomial
open TauCeti.NumberField.mixedEmbedding

namespace TauCeti.Examples.SmallTuple

/-- `2 / 1` has residue `2` modulo `5`. -/
example : (fun o : Option Unit ↦ o.elim 1 fun _ ↦ 2 : Option Unit → ℤ) ∈
    (Ideal.span {(5 : ℤ)}).congruenceLattice fun _ ↦ Ideal.Quotient.mk _ 2 := by
  simp [Ideal.mem_congruenceLattice]

/-- `1 / 1` does not have residue `2` modulo `5`. -/
example : (1 : Option Unit → ℤ) ∉
    (Ideal.span {(5 : ℤ)}).congruenceLattice fun _ ↦ Ideal.Quotient.mk _ 2 := by
  rw [Ideal.mem_congruenceLattice_iff_of_mk_eq fun _ ↦ rfl]
  simp [Ideal.mem_span_singleton]

/-- **Thue's lemma** from Minkowski's theorem: for a residue `c` modulo a nonzero ideal of the
integers of `ℚ`, of norm `q`, some integers `x` and `y` of absolute value at most `√q`, not both
zero, satisfy `x ≡ c * y`. -/
example {v : Ideal (𝓞 ℚ)} (hv : v ≠ ⊥) (c : 𝓞 ℚ ⧸ v) :
    ∃ x ∈ v.congruenceLattice fun _ : Unit ↦ c, x ≠ 0 ∧
      ∀ i, |((x i : ℚ) : ℝ)| ≤ √(Ideal.absNorm v) := by
  obtain ⟨x, hx, hx0, hxB⟩ :=
    Ideal.exists_ne_zero_mem_congruenceLattice_forall_mem_convexBodySumSq hv (fun _ : Unit ↦ c)
      (ξ := 1) (Real.sqrt_nonneg (Ideal.absNorm v)) (by simp)
  refine ⟨x, hx, hx0, fun i ↦ ?_⟩
  simpa [norm_eq_norm, Algebra.norm_self] using
    norm_le_of_mem_convexBodySumSq (fun _ ↦ one_ne_zero) (hxB i)

/-- A tuple with all coordinates in the prime `v` lies in every congruence lattice of `v`, but its
coordinates are not units away from the primes of norm smaller than `N(v)`. -/
example {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {ι : Type*}
    (a : ι → 𝓞 K ⧸ v.asIdeal) {x : Option ι → 𝓞 K} (hx : ∀ i, x i ∈ v.asIdeal) :
    x ∈ v.asIdeal.congruenceLattice a ∧
      ∀ i, ¬ IsUnit (algebraMap (𝓞 K) (Set.integer
        {w : HeightOneSpectrum (𝓞 K) | Ideal.absNorm w.asIdeal < Ideal.absNorm v.asIdeal} K)
        (x i)) := by
  refine ⟨Ideal.mem_congruenceLattice_of_forall_mem hx, fun i hi ↦ ?_⟩
  exact ((Localization.mem_submonoid_iff _).1
    ((Localization.mem_submonoid_iff_isUnit K _).2 hi)).1 v (by simp) (hx i)

/-- Over `ℚ(√5)`, for every unit residue `c` modulo an ideal of norm at least `3`, some integers
`x ≡ c * y` are units away from the primes of smaller norm. -/
example {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} (hmin : minpoly ℤ θ = X ^ 2 - X - 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {v : Ideal (𝓞 K)} (hv : 3 ≤ Ideal.absNorm v)
    {c : 𝓞 K ⧸ v} (hc : IsUnit c) :
    ∃ x y : 𝓞 K, Ideal.Quotient.mk v x = c * Ideal.Quotient.mk v y ∧
      ∀ z ∈ ({x, y} : Set (𝓞 K)), IsUnit (algebraMap (𝓞 K) (Set.integer
        {w : HeightOneSpectrum (𝓞 K) | Ideal.absNorm w.asIdeal < Ideal.absNorm v} K) z) := by
  have hd := convexBodySumSqConst_pos K
  have hd' := NumberField.Sqrt5.convexBodySumSqConst_lt hmin hgen
  have hv' : (3 : ℝ) ≤ Ideal.absNorm v := by exact_mod_cast hv
  obtain ⟨x, y, hxy, ⟨-, hx⟩, -, hy⟩ := Ideal.exists_isUnit_algebraMap_mk_eq_mul_mk (ξ := 1) hc
    (by nlinarith) (by simp)
    (S := {w | Ideal.absNorm w.asIdeal < Ideal.absNorm v}) (fun _ hw ↦ hw)
  exact ⟨x, y, hxy, by simp [hx, hy]⟩

end TauCeti.Examples.SmallTuple
