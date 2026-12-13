/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Morse.Inequalities
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
import Mathlib.Algebra.Field.ULift
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.Geometry.Manifold.Morse.Generic.Basic

/-!
# Euler characteristics from Morse functions

Let `M` be a compact boundaryless manifold of dimension `m` and `V` a finite-dimensional module
over a division ring `k`. Write `χ(M; V) = ∑ᵢ₌₀ⁿ (-1)ⁱ dim Hᵢ(M; V)` for any `n ≥ m`. Euler's
equality (`TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_eq`) computes
`χ(M; V)` as `dim V` times the signed count `∑ᵢ (-1)ⁱ cᵢ(f)` of the critical points of any Morse
function `f`. This file draws the classical consequences of that identity.

The signed count is the sum of `(-1)^λ` over the critical points, `λ` being the Morse index
(`TauCeti.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum`). Since the indices of `f` and
`-f` at a critical point add up to `m`, the signed counts of `f` and `-f` differ by the factor
`(-1)ᵐ` (`TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_neg`). Applying Euler's
equality to both `f` and `-f`, for a Morse function which exists on every compact manifold
(`TauCeti.exists_isMorse`), gives `χ(M; V) = -χ(M; V)` when `m` is odd:

* a compact boundaryless manifold of odd dimension has Euler characteristic `0`
  (`TauCeti.sum_range_neg_one_pow_mul_finrank_singularHomology_eq_zero_of_odd`), and every Morse
  function on it has signed count `0`
  (`TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_zero`) and an even number of
  critical points (`TauCeti.IsMorse.even_toNat_totalCriticalCount_of_odd_finrank`).

More generally, any two Morse functions on `M` have the same signed count
(`TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq`).

Since `(-1)^λ ≡ 1` modulo `2`, the signed count has the parity of the number of critical points:

* `χ(M; V) ≡ dim V · #Crit(f)` modulo `2` for every Morse function `f`
  (`TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_modEq`), so any two Morse
  functions on `M` have numbers of critical points of the same parity
  (`TauCeti.IsMorse.toNat_totalCriticalCount_modEq`).

On the sphere `Sⁿ` the height function has a minimum and a maximum and no other critical point.
Hence every Morse function on `Sⁿ` has an even number of critical points
(`TauCeti.IsMorse.even_toNat_totalCriticalCount_sphere`).

The homology of `M` vanishes above its dimension, so the alternating sum `∑ᶠ i, (-1)ⁱ dim Hᵢ(M; V)`
is a finite sum, equal to `dim V · ∑ᵢ (-1)ⁱ cᵢ(f)`
(`TauCeti.IsMorse.finsum_neg_one_pow_mul_finrank_singularHomology`). When `M` has finite CW type,
the signed count is therefore the cellular Euler characteristic `TauCeti.eulerChar M`
(`TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar`), so the number of
critical points has the parity of `eulerChar M`
(`TauCeti.IsMorse.toNat_totalCriticalCount_modEq_eulerChar`), and `eulerChar M` vanishes in odd
dimension (`TauCeti.eulerChar_eq_zero_of_odd_finrank`). If all critical points have even index,
`eulerChar M` is the number of critical points
(`TauCeti.IsMorse.eulerChar_eq_ncard_criticalPoints_of_even`), and it is positive when `M` is
nonempty (`TauCeti.IsMorse.eulerChar_pos_of_even`). On `Sⁿ` the
signed count of every Morse function is `1 + (-1) ^ n`
(`TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_sphere`).

The counts are the natural-number values `(criticalCount I f i).toNat`, which are the actual
numbers of critical points whenever the critical set is finite, in particular for a Morse function
on a compact manifold.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
-/

public section

noncomputable section

open Metric Module Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  {f : M → ℝ}

/-! ### Compact manifolds -/

section Compact

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {k : Type u} [DivisionRing k] (V : ModuleCat.{u} k) [Module.Finite k V]

variable (I) in
include I in
/-- **The Euler characteristic of an odd-dimensional manifold vanishes.** For a compact
boundaryless manifold `M` of odd dimension, `∑ᵢ₌₀ⁿ (-1)ⁱ dim Hᵢ(M; V) = 0` for every `n ≥ dim M`
and every finite-dimensional module `V` over a division ring. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_eq_zero_of_odd
    (hodd : Odd (finrank ℝ E)) {n : ℕ} (hn : finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
          (TopCat.of M)) = 0 := by
  obtain ⟨f, hf⟩ := exists_isMorse (I := I) (M := M)
  have h := hf.sum_range_neg_one_pow_mul_finrank_singularHomology_eq V hn
  have h' := hf.neg.sum_range_neg_one_pow_mul_finrank_singularHomology_eq V hn
  rw [hf.sum_range_neg_one_pow_mul_toNat_criticalCount_neg hn, hodd.neg_one_pow] at h'
  linarith

/-- **Parity of the number of critical points.** For a Morse function `f` on a compact boundaryless
manifold `M`, the Euler characteristic `∑ᵢ₌₀ⁿ (-1)ⁱ dim Hᵢ(M; V)`, for any `n ≥ dim M`, is congruent
modulo `2` to `dim V` times the number of critical points of `f`. -/
theorem IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_modEq (hf : IsMorse I f)
    {n : ℕ} (hn : finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
          (TopCat.of M)) ≡
      finrank k V * (totalCriticalCount I f).toNat [ZMOD 2] := by
  rw [hf.sum_range_neg_one_pow_mul_finrank_singularHomology_eq V hn]
  exact (toNat_totalCriticalCount_modEq_sum_range_neg_one_pow_mul_toNat_criticalCount
    hf.finite_criticalPoints hn).symm.mul_left _

/-- Any two Morse functions on a compact boundaryless manifold have numbers of critical points of
the same parity. -/
theorem IsMorse.toNat_totalCriticalCount_modEq {g : M → ℝ} (hf : IsMorse I f) (hg : IsMorse I g) :
    (totalCriticalCount I f).toNat ≡ (totalCriticalCount I g).toNat [MOD 2] := by
  -- Compare both counts with the Euler characteristic with coefficients in a field.
  let K := ULift.{u} ℚ
  have h₁ := hf.sum_range_neg_one_pow_mul_finrank_singularHomology_modEq (ModuleCat.of K K) le_rfl
  have h₂ := hg.sum_range_neg_one_pow_mul_finrank_singularHomology_modEq (ModuleCat.of K K) le_rfl
  rw [ModuleCat.finrank_of_self, Nat.cast_one, one_mul] at h₁ h₂
  exact Int.natCast_modEq_iff.1 (h₁.symm.trans h₂)

/-- Euler's equality with coefficients in `k` itself, with the critical count summed over
`0, …, dim M`. -/
private theorem IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_self_eq
    (hf : IsMorse I f) {n : ℕ} (hn : finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
        finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj
          (ModuleCat.of k k)).obj (TopCat.of M)) =
      ∑ i ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat := by
  rw [hf.sum_range_neg_one_pow_mul_finrank_singularHomology_eq (ModuleCat.of k k) hn,
    sum_range_neg_one_pow_mul_toNat_criticalCount_of_finrank_le hn, ModuleCat.finrank_of_self,
    Nat.cast_one, one_mul]

/-- **The signed critical count is independent of the Morse function.** Any two Morse functions on
a compact boundaryless manifold have the same signed count `∑ᵢ (-1)ⁱ cᵢ`, namely the Euler
characteristic of the manifold. -/
theorem IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq {g : M → ℝ} (hf : IsMorse I f)
    (hg : IsMorse I g) :
    ∑ i ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat =
      ∑ i ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ i * (criticalCount I g i).toNat :=
  (hf.sum_range_neg_one_pow_mul_finrank_singularHomology_self_eq (k := ULift.{u} ℚ)
    le_rfl).symm.trans (hg.sum_range_neg_one_pow_mul_finrank_singularHomology_self_eq le_rfl)

/-- On a compact boundaryless manifold of odd dimension, every Morse function has signed critical
count `∑ᵢ (-1)ⁱ cᵢ = 0`. -/
theorem IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_zero (hf : IsMorse I f)
    (hE : Odd (finrank ℝ E)) :
    ∑ i ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat = 0 := by
  have h := hf.neg.sum_range_neg_one_pow_mul_toNat_criticalCount_eq hf
  rw [hf.sum_range_neg_one_pow_mul_toNat_criticalCount_neg le_rfl, hE.neg_one_pow] at h
  linarith

/-- On a compact boundaryless manifold of odd dimension, every Morse function has an even number of
critical points. -/
theorem IsMorse.even_toNat_totalCriticalCount_of_odd_finrank (hf : IsMorse I f)
    (hE : Odd (finrank ℝ E)) : Even (totalCriticalCount I f).toNat := by
  have h := toNat_totalCriticalCount_modEq_sum_range_neg_one_pow_mul_toNat_criticalCount
    hf.finite_criticalPoints le_rfl
  rw [hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_zero hE] at h
  exact even_iff_two_dvd.2 (by exact_mod_cast Int.modEq_zero_iff_dvd.1 h)

/-- **Euler's equality as a finite sum.** For a Morse function `f` on a compact boundaryless
manifold `M` of dimension `m`, the singular homology `Hᵢ(M; V)` vanishes for `i > m`, and
`∑ᶠ i, (-1)ⁱ dim Hᵢ(M; V) = dim V · ∑ᵢ₌₀ᵐ (-1)ⁱ cᵢ`, where `cᵢ` is the number of critical points of
index `i`. -/
theorem IsMorse.finsum_neg_one_pow_mul_finrank_singularHomology (hf : IsMorse I f) :
    ∑ᶠ i : ℕ, (-1 : ℤ) ^ i *
        finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
          (TopCat.of M)) =
      finrank k V *
        ∑ i ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (finrank ℝ E + 1)) fun i hi ↦ ?_]
  · exact hf.sum_range_neg_one_pow_mul_finrank_singularHomology_eq V le_rfl
  by_contra hlt
  simp [hf.finrank_singularHomology_eq_zero_of_finrank_lt V (by simpa using hlt)] at hi

/-- **The signed critical count is the Euler characteristic.** For a Morse function on a compact
boundaryless manifold `M` of finite CW type, `∑ᵢ (-1)ⁱ cᵢ = χ(M)`, where `cᵢ` is the number of
critical points of index `i`. -/
theorem IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar [FiniteCWType M]
    (hf : IsMorse I f) :
    ∑ i ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat =
      eulerChar M := by
  let K := ULift.{u} ℚ
  have hK : finrank K (ModuleCat.of K K) = 1 := finrank_self K
  rw [eulerChar_eq_finsum_finrank_singularHomology M K,
    hf.finsum_neg_one_pow_mul_finrank_singularHomology (ModuleCat.of K K), hK, Nat.cast_one,
    one_mul]

/-- **Parity of the number of critical points.** Every Morse function on a compact boundaryless
manifold `M` of finite CW type has a number of critical points congruent to the Euler
characteristic of `M` modulo `2`. -/
theorem IsMorse.toNat_totalCriticalCount_modEq_eulerChar [FiniteCWType M] (hf : IsMorse I f) :
    (totalCriticalCount I f).toNat ≡ eulerChar M [ZMOD 2] := by
  rw [← hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar]
  exact toNat_totalCriticalCount_modEq_sum_range_neg_one_pow_mul_toNat_criticalCount
    hf.finite_criticalPoints le_rfl

/-- **With only even indices, the Euler characteristic counts critical points.** For a Morse
function on a compact boundaryless manifold `M` of finite CW type all of whose critical points have
even index, `χ(M)` is the number of critical points: none of them is counted negatively. -/
theorem IsMorse.eulerChar_eq_ncard_criticalPoints_of_even [FiniteCWType M] (hf : IsMorse I f)
    (heven : ∀ x ∈ criticalPoints I f, Even (manifoldMorseIndex I f x)) :
    eulerChar M = (criticalPoints I f).ncard := by
  rw [← hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar,
    sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum hf.finite_criticalPoints le_rfl,
    Finset.sum_congr rfl fun x hx ↦
      (heven x (hf.finite_criticalPoints.mem_toFinset.1 hx)).neg_one_pow,
    Finset.sum_const, ncard_eq_toFinset_card _ hf.finite_criticalPoints, nsmul_one]

/-- **With only even indices, the Euler characteristic is positive.** A nonempty compact
boundaryless manifold `M` of finite CW type which carries a Morse function all of whose critical
points have even index has positive Euler characteristic: it counts the critical points, and the
function has at least one, where it attains its minimum. -/
theorem IsMorse.eulerChar_pos_of_even [FiniteCWType M] [Nonempty M] (hf : IsMorse I f)
    (heven : ∀ x ∈ criticalPoints I f, Even (manifoldMorseIndex I f x)) :
    0 < eulerChar M := by
  rw [hf.eulerChar_eq_ncard_criticalPoints_of_even heven, Nat.cast_pos]
  exact (ncard_pos hf.finite_criticalPoints).2 criticalPoints_nonempty

variable (I M) in
include I in
/-- **A compact boundaryless manifold of odd dimension and finite CW type has Euler
characteristic `0`.** -/
theorem eulerChar_eq_zero_of_odd_finrank [FiniteCWType M] (hE : Odd (finrank ℝ E)) :
    eulerChar M = 0 := by
  obtain ⟨f, hf⟩ := exists_isMorse (I := I) (M := M)
  rw [← hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar,
    hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_zero hE]

end Compact

/-! ### Spheres -/

section Sphere

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- **Morse functions on a sphere have an even number of critical points.** -/
theorem IsMorse.even_toNat_totalCriticalCount_sphere {f : sphere (0 : E) 1 → ℝ}
    (hf : IsMorse (𝓡 n) f) : Even (totalCriticalCount (𝓡 n) f).toNat := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = n + 1)
  obtain ⟨v⟩ := NormedSpace.sphere_nonempty_rclike ℝ (E := E) zero_le_one
  have h := hf.toNat_totalCriticalCount_modEq (isMorse_sphereHeight v)
  rw [totalCriticalCount_sphereHeight] at h
  exact Nat.even_iff.2 h

/-- Every Morse function on the sphere `Sⁿ` has signed critical count
`∑ᵢ (-1)ⁱ cᵢ = 1 + (-1) ^ n`, the Euler characteristic of `Sⁿ`. -/
theorem IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_sphere {f : sphere (0 : E) 1 → ℝ}
    (hf : IsMorse (𝓡 n) f) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount (𝓡 n) f i).toNat =
      1 + (-1) ^ n := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have h := hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar
  rw [finrank_euclideanSpace_fin] at h
  rw [h, eulerChar_sphere (Fact.out : finrank ℝ E = n + 1)]

end Sphere

end TauCeti
