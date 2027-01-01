/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.PrimeFactors.PolynomialValues
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Reduction
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Localization.Integral
import TauCeti.RingTheory.Polynomial.Specialization

/-!
# Common prime divisors of integer-valued polynomials

A finite family of nonconstant integer-valued polynomials has infinitely many common
prime divisors (`Finset.infinite_setOf_forall_mem_primeDivisors`). The arguments of the
polynomials can be chosen separately. For a single polynomial this is Schur's theorem.

Take a common splitting field `K`. For each polynomial, clear its denominators and exclude the
primes dividing the multiplier or the resulting leading coefficient. At every remaining prime
`p`, a map `𝓞 K →+* ZMod p` specializes a root of each polynomial after clearing denominators.
The existence of such maps for infinitely many primes follows from the infinitude of primes of
degree one. For a rational root one can take `K = ℚ`, so only finitely many primes are missed.

## References

* V. V. Prasolov, *Polynomials*, Springer, 2004, Theorem 5.1.6, pp. 190–191. We state the
  intersection conclusion of the proof and use degree-one primes in place of a primitive element.
* G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Springer, 1976, Part VIII,
  Problems 101 and 108, p. 131.
-/

public section

open scoped NumberField nonZeroDivisors

namespace Polynomial

/-- If a nonzero integer-valued polynomial has a root in a field `K` over `ℚ`, only finitely
many primes admitting a map `𝓞 K →+* ZMod p` fail to be prime divisors. -/
theorem finite_setOf_nonempty_ringHom_zmod_notMem_primeDivisors
    {K : Type*} [Field K] [Algebra ℚ K]
    {f : ℚ[X]} (hf : ∀ n : ℤ, ∃ m : ℤ, f.eval (n : ℚ) = m) (hf0 : f ≠ 0)
    {x : K} (hx : aeval x f = 0) :
    {p : ℕ | p.Prime ∧ Nonempty (𝓞 K →+* ZMod p) ∧ p ∉ primeDivisors f}.Finite := by
  let g := IsLocalization.integerNormalization ℤ⁰ f
  have hg : g ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp hf0
  have hgx : aeval x g = 0 := IsLocalization.integerNormalization_aeval_eq_zero ℤ⁰ f hx
  obtain ⟨b, hb, hgb⟩ := IsLocalization.integerNormalization_spec ℤ⁰ f
  have hb0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  refine (b.natAbs.primeFactors.finite_toSet.union
    g.leadingCoeff.natAbs.primeFactors.finite_toSet).subset ?_
  rintro p ⟨hp, ⟨φ⟩, hpf⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases hd : (p : ℤ) ∣ g.leadingCoeff
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hd,
      Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg)⟩)
  have hu : IsUnit (algebraMap ℤ (ZMod p) g.leadingCoeff) := by
    rw [algebraMap_int_eq, eq_intCast, isUnit_iff_ne_zero]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
  obtain ⟨y, hy⟩ := φ.toIntAlgHom.exists_aeval_eq_zero_of_isIntegralClosure hgx hu
  have hpg : p ∈ primeDivisors (g.map (Int.castRingHom ℚ)) := by
    rw [aeval_def, algebraMap_int_eq] at hy
    exact (mem_primeDivisors_map_iff hg).mpr ⟨hp, y, by rwa [IsRoot.def, eval_map]⟩
  rw [algebraMap_int_eq] at hgb
  rw [hgb, primeDivisors_zsmul hf hf0 hb0] at hpg
  exact Or.inl (hpg.resolve_right hpf)

/-- A nonzero integer-valued polynomial with a rational root has all but finitely many
primes as prime divisors (Pólya–Szegő, Part VIII, Problem 101). -/
theorem finite_setOf_notMem_primeDivisors {f : ℚ[X]}
    (hf : ∀ n : ℤ, ∃ m : ℤ, f.eval (n : ℚ) = m) (hf0 : f ≠ 0) {r : ℚ} (hr : f.IsRoot r) :
    {p : ℕ | p.Prime ∧ p ∉ primeDivisors f}.Finite := by
  have h : aeval r f = 0 := by rwa [coe_aeval_eq_eval, ← IsRoot.def]
  refine (finite_setOf_nonempty_ringHom_zmod_notMem_primeDivisors hf hf0 h).subset ?_
  rintro p ⟨hp, hpf⟩
  exact ⟨hp, ⟨(Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom⟩, hpf⟩

/-- **Common prime divisors** (Prasolov, Theorem 5.1.6). For a finite family of nonconstant
integer-valued polynomials, infinitely many primes divide a nonzero value of every member.
The integer at which the value is taken can depend on both the prime and the member. -/
theorem _root_.Finset.infinite_setOf_forall_mem_primeDivisors {ι : Type*}
    (s : Finset ι) (f : ι → ℚ[X])
    (hf : ∀ i ∈ s, ∀ n : ℤ, ∃ m : ℤ, (f i).eval (n : ℚ) = m)
    (hdeg : ∀ i ∈ s, 0 < (f i).natDegree) :
    {p : ℕ | p.Prime ∧ ∀ i ∈ s, p ∈ primeDivisors (f i)}.Infinite := by
  let K := (∏ i ∈ s, f i).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have hne (i) (hi : i ∈ s) : f i ≠ 0 := ne_zero_of_natDegree_gt (hdeg i hi)
  have hs : ∀ i ∈ s, ((f i).map (algebraMap ℚ K)).Splits := by
    have h := SplittingField.splits (∏ i ∈ s, f i)
    rw [Polynomial.map_prod, splits_prod_iff] at h
    · exact h
    · exact fun i hi ↦ Polynomial.map_ne_zero (hne i hi)
  let bad (i : ι) := {p : ℕ | p.Prime ∧ Nonempty (𝓞 K →+* ZMod p) ∧ p ∉ primeDivisors (f i)}
  have hbad (i) (hi : i ∈ s) : (bad i).Finite := by
    obtain ⟨x, hx⟩ := (hs i hi).exists_eval_eq_zero
      (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_map]; exact hdeg i hi)).ne'
    exact finite_setOf_nonempty_ringHom_zmod_notMem_primeDivisors (hf i hi) (hne i hi)
      (x := x) (by rwa [← eval_map_algebraMap])
  refine ((TauCeti.infinite_setOf_nonempty_ringHom_zmod K).sdiff
    (s.finite_toSet.biUnion hbad)).mono ?_
  rintro p ⟨⟨hp, hφ⟩, h⟩
  refine ⟨hp, fun i hi ↦ ?_⟩
  by_contra hpi
  exact h (Set.mem_biUnion hi ⟨hp, hφ, hpi⟩)

/-- **Schur's theorem** (Pólya–Szegő, Part VIII, Problem 108). A nonconstant integer-valued
polynomial has infinitely many prime divisors. -/
theorem infinite_primeDivisors {f : ℚ[X]} (hf : ∀ n : ℤ, ∃ m : ℤ, f.eval (n : ℚ) = m)
    (hdeg : 0 < f.natDegree) : (primeDivisors f).Infinite := by
  refine (Finset.infinite_setOf_forall_mem_primeDivisors {()} (fun _ ↦ f) (fun _ _ ↦ hf)
    (fun _ _ ↦ hdeg)).mono ?_
  exact fun _ hp ↦ hp.2 () (Finset.mem_singleton_self _)

end Polynomial
