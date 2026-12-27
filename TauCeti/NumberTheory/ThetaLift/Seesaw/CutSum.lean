/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Complex.AutSeminorm
public import TauCeti.GroupTheory.Coset.CoverMultiplicity
public import TauCeti.LinearAlgebra.Finsupp.BoundedCombination
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.NumberTheory.Padics.Complex.IntegralAway
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Inverse-multiplicity sums over products of cuts

In successive unfoldings of theta integrals, each finite cut is weighted by the reciprocal
of its cover multiplicity. On the product of the cuts these weights multiply. The sum
commutes with linear maps and is unchanged by coordinate translations preserving the cuts.
When each multiplicity divides a power of the twist modulus, the coefficients are integral
away from that modulus (both at individual `p`-adic embeddings and in `TauCeti.integralAway`),
and their total norm is bounded by the product of the cut sizes, making the cut sum a bounded
integral linear combination (`TauCeti.ThetaLift.isBoundedCombination_stageCutSum`). Pairing a
vector in an inner product space with the cut sum identifies the vector
(`TauCeti.ThetaLift.eq_smul_of_inner_eq_stageCutSum`).

The normalization is that of `New.Data.cutSum` in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/Cut.lean
-/

public section

open Finset

namespace TauCeti.ThetaLift

variable {ι : Type*} [Fintype ι] {G X : ι → Type*}
  [∀ i, Group (G i)] [∀ i, MulAction (G i) (X i)]

/-- The coefficient of a tuple of cosets is the reciprocal of the product of their cover
multiplicities. Only tuples on the product of the cuts contribute to `stageCutSum`. -/
noncomputable def stageCutCoeff (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (X i))
    (x : ∀ i, X i) : ℂ :=
  ((∏ i, (S i).coverMultiplicity (A i) (T i : Set (X i)) (x i) : ℕ) : ℂ)⁻¹

/-- Compute a cut coefficient by taking the reciprocal of the integer product. -/
theorem stageCutCoeff_def (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (X i))
    (x : ∀ i, X i) :
    stageCutCoeff S A T x =
      ((∏ i, (S i).coverMultiplicity (A i) (T i : Set (X i)) (x i) : ℕ) : ℂ)⁻¹ := (rfl)

section Sum

variable [DecidableEq ι]

/-- The weighted sum of a function over the product of a family of finite cuts. A sum
through a given stage uses just the indices of the stages included in the sum; any later
coordinates are fixed in the function being summed. -/
noncomputable def stageCutSum {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (X i)) : ((∀ i, X i) → V) →ₗ[ℂ] V :=
  ∑ x ∈ Fintype.piFinset T, stageCutCoeff S A T x • LinearMap.proj x

/-- Evaluating the weighted cut sum amounts to summing over the tuples in the cuts. -/
theorem stageCutSum_apply {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (X i)) (f : (∀ i, X i) → V) :
    stageCutSum S A T f = ∑ x ∈ Fintype.piFinset T, stageCutCoeff S A T x • f x := by
  simp [stageCutSum]

/-- A linear map commutes with the weighted cut sum. -/
@[simp]
theorem stageCutSum_comp_linearMap {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (X i))
    (L : V →ₗ[ℂ] W) (f : (∀ i, X i) → V) :
    stageCutSum S A T (L ∘ f) = L (stageCutSum S A T f) := by
  simp [stageCutSum_apply, Function.comp_def]

/-- A coordinate translation by an element of each covering subgroup leaves the cut sum
unchanged when it preserves each cut. In particular this applies to translations from
`S i ⊓ A i` when the `i`th cut is stable under that intersection. -/
theorem stageCutSum_comp_smul {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (X i)) (f : (∀ i, X i) → V)
    (g : ∀ i, G i) (hg : ∀ i, g i ∈ S i)
    (hT : ∀ i x, x ∈ T i → g i • x ∈ T i) :
    stageCutSum S A T (fun x ↦ f (fun i ↦ g i • x i)) = stageCutSum S A T f := by
  simp only [stageCutSum_apply]
  let e := Equiv.piCongrRight (fun i ↦ MulAction.toPerm (g i) : ∀ i, Equiv.Perm (X i))
  have he (x : ∀ i, X i) : e x = fun i ↦ g i • x i := rfl
  have hmaps : Set.MapsTo e (↑(Fintype.piFinset T) : Set (∀ i, X i)) ↑(Fintype.piFinset T) := by
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset, he]
    exact fun i ↦ hT i (x i) (Fintype.mem_piFinset.mp hx i)
  have hbij := ((Fintype.piFinset T).finite_toSet.injOn_iff_bijOn_of_mapsTo hmaps).mp
    e.injective.injOn
  refine Finset.sum_bij (fun x _ ↦ e x) (fun _ hx ↦ hmaps hx) (fun _ hx _ hy ↦ hbij.injOn hx hy)
    (fun _ hy ↦ ?_) (fun x _ ↦ ?_)
  · obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    exact ⟨x, hx, rfl⟩
  · rw [he]
    simp only [stageCutCoeff_def, Subgroup.coverMultiplicity_smul (hg _)]

end Sum

/-- Every complex automorphism fixes the cut coefficients, which are rational. -/
@[simp]
theorem map_stageCutCoeff (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (X i))
    (σ : ℂ ≃+* ℂ) (x : ∀ i, X i) : σ (stageCutCoeff S A T x) = stageCutCoeff S A T x := by
  simp [stageCutCoeff_def]

/-- If every multiplicity on the cuts divides a power of the twist modulus `q`, the cut
coefficients are integral at embeddings over primes not dividing `q`. The tuple need not lie
in the cuts: each nonzero multiplicity can be computed at a point of the cut in the same orbit. -/
theorem stageCutCoeff_mem_integers (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (X i))
    {q : ℕ} (hT : ∀ i t, t ∈ T i → ∃ n : ℕ,
      (S i).coverMultiplicity (A i) (T i : Set (X i)) t ∣ q ^ n)
    (v : PrimePadicIso) (hv : v.prime.Coprime q) (x : ∀ i, X i) :
    stageCutCoeff S A T x ∈ v.integers := by
  let m i := (S i).coverMultiplicity (A i) (T i : Set (X i)) (x i)
  by_cases hm : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := hm
    have hz : ∏ j, (S j).coverMultiplicity (A j) (T j : Set (X j)) (x j) = 0 :=
      prod_eq_zero (mem_univ i) hi
    rw [stageCutCoeff_def, hz]
    simpa only [Nat.cast_zero, inv_zero] using v.integers.zero_mem
  have hprod : v.prime.Coprime (∏ i, m i) := by
    refine Nat.coprime_fintype_prod_right_iff.mpr fun i ↦ ?_
    have hne : (S i).coverMultiplicity (A i) (T i : Set (X i)) (x i) ≠ 0 := not_exists.mp hm i
    rw [Subgroup.coverMultiplicity_eq_ncard_image] at hne
    obtain ⟨_, ⟨g, ⟨hg, hgt⟩, rfl⟩⟩ := Set.nonempty_of_ncard_ne_zero hne
    obtain ⟨n, hn⟩ := hT i (g⁻¹ • x i) hgt
    rw [Subgroup.coverMultiplicity_smul ((S i).inv_mem hg)] at hn
    exact (hv.pow_right n).of_dvd_right hn
  rw [PrimePadicIso.mem_integers, stageCutCoeff_def, map_inv₀, norm_inv,
    v.norm_natCast_eq_one hprod, inv_one]

/-- The sum of the conjugate coefficient norms is at most the number of tuples in the
cuts. Thus if each of `k` cuts has cardinality at most `B`, the size is at most `B ^ k`. -/
theorem sum_norm_stageCutCoeff_le [DecidableEq ι] (S A : ∀ i, Subgroup (G i))
    (T : ∀ i, Finset (X i)) (σ : ℂ ≃+* ℂ) :
    ∑ x ∈ Fintype.piFinset T, ‖σ (stageCutCoeff S A T x)‖ ≤ ∏ i, ((T i).card : ℝ) := by
  rw [← Nat.cast_prod, ← Fintype.card_piFinset]
  calc
    _ ≤ ∑ _ ∈ Fintype.piFinset T, (1 : ℝ) := sum_le_sum fun x _ ↦ by
      rw [map_stageCutCoeff, stageCutCoeff_def, norm_inv, Complex.norm_natCast]
      exact Nat.cast_inv_le_one _
    _ = _ := by simp

/-- If every cover multiplicity on the cuts divides a power of `q`, then every cut coefficient
lies in `TauCeti.integralAway q`. -/
theorem stageCutCoeff_mem_integralAway (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (X i))
    {q : ℕ} (hT : ∀ i t, t ∈ T i → ∃ n : ℕ,
      (S i).coverMultiplicity (A i) (T i : Set (X i)) t ∣ q ^ n)
    (x : ∀ i, X i) :
    stageCutCoeff S A T x ∈ integralAway q := by
  let m i := (S i).coverMultiplicity (A i) (T i : Set (X i)) (x i)
  by_cases hm : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := hm
    have hz : ∏ j, m j = 0 := prod_eq_zero (mem_univ i) hi
    rw [stageCutCoeff_def, hz]
    simpa only [Nat.cast_zero, inv_zero] using (integralAway q).zero_mem
  have hdvd : ∀ i, ∃ n : ℕ, m i ∣ q ^ n := fun i ↦ by
    have hne : (S i).coverMultiplicity (A i) (T i : Set (X i)) (x i) ≠ 0 := not_exists.mp hm i
    rw [Subgroup.coverMultiplicity_eq_ncard_image] at hne
    obtain ⟨_, ⟨g, ⟨hg, hgt⟩, rfl⟩⟩ := Set.nonempty_of_ncard_ne_zero hne
    obtain ⟨n, hn⟩ := hT i (g⁻¹ • x i) hgt
    rw [Subgroup.coverMultiplicity_smul ((S i).inv_mem hg)] at hn
    exact ⟨n, hn⟩
  choose n hn using hdvd
  have hprod : ∏ i, m i ∣ 1 * q ^ ∑ i, n i := by
    rw [one_mul, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hn i
  simpa only [stageCutCoeff_def, Nat.cast_one, one_div] using div_mem_integralAway hprod

/-- If every cover multiplicity on the cuts divides a power of `q`, then `stageCutSum S A T f` is
a bounded integral linear combination of the values of `f` on `Fintype.piFinset T`, with
denominator `1` into `TauCeti.integralAway q` and bound `∏ i, ((T i).card : ℝ)` under any family
`τ` of automorphisms of `ℂ`. Taking an empty index type `κ` drops the size condition. -/
theorem isBoundedCombination_stageCutSum [DecidableEq ι] {V κ : Type*}
    [AddCommMonoid V] [Module ℂ V] (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (X i))
    (τ : κ → ℂ ≃+* ℂ) {q : ℕ}
    (hT : ∀ i t, t ∈ T i → ∃ n : ℕ,
      (S i).coverMultiplicity (A i) (T i : Set (X i)) t ∣ q ^ n)
    (f : (∀ i, X i) → V) :
    IsBoundedCombination (integralAway q) (Complex.autSeminorm ∘ τ) f
      (Fintype.piFinset T : Set (∀ i, X i)) 1 (∏ i, ((T i).card : ℝ))
      (stageCutSum S A T f) := by
  rw [stageCutSum_apply]
  refine IsBoundedCombination.sum_smul
    (fun x _ ↦ by simpa only [one_mul] using stageCutCoeff_mem_integralAway S A T hT x)
    fun k ↦ ?_
  simpa only [Function.comp_apply, Complex.autSeminorm_apply] using
    sum_norm_stageCutCoeff_le S A T (τ k)

/-- If pairing `y` on the left with every `x` in an inner product space equals `c₀` times the cut
sum of `c ↦ ⟪x, f c⟫_ℂ`, then `y = c₀ • stageCutSum S A T f`. -/
theorem eq_smul_of_inner_eq_stageCutSum [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S A : ∀ i, Subgroup (G i)) (T : ∀ i, Finset (X i))
    (f : (∀ i, X i) → H) {c₀ : ℂ} {y : H}
    (h : ∀ x : H, inner ℂ x y = c₀ * stageCutSum S A T fun c ↦ inner ℂ x (f c)) :
    y = c₀ • stageCutSum S A T f := by
  refine ext_inner_left ℂ fun x ↦ ?_
  simp only [h x, stageCutSum_apply, inner_smul_right, inner_sum, smul_eq_mul]

end TauCeti.ThetaLift
