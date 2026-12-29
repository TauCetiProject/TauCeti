/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Kernel
import Mathlib.RingTheory.Ideal.Int
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CongruenceSubgroup
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Completion

/-!
# Congruence kernels over completed rings of integers

Let `R` be a Dedekind domain with fraction field `K` and `w` a height one prime of `R`. The
principal congruence subgroup `1 + ϖ M_n(𝒪_w)` of `GL_n(𝒪_w)`, for the completed ring of integers
`𝒪_w`, is the kernel of reduction to the residue field.

Serre's congruence-kernel lemma gives torsion-freeness of the kernel of reduction on `GL`
at an odd unramified place of a number field: the rational prime generates the maximal ideal
of the completed ring of integers.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.localCongruenceSubgroup K w ι`: the principal congruence
  subgroup of `GL ι 𝒪_w`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isMulTorsionFree_ker_map_residue`: the principal congruence
  subgroup is torsion-free at an odd unramified place.
* `IsDedekindDomain.HeightOneSpectrum.exists_conj_pow_mem_range_map_subtype`: for any
  `g ∈ GL_ι(K_w)` and `q ∈ 𝔪_w`, there exists `n : ℕ` such that
  `(g * u * g⁻¹) ^ (q ^ n) ∈ GL_ι(𝒪_w)` for every `u` in `localCongruenceSubgroup K w ι`.

## Attribution

`IsDedekindDomain.HeightOneSpectrum.exists_conj_pow_mem_range_map_subtype` is adapted from the
local conjugation step of `New.Data.exists_conj_pow_mem_stdLevel` in
`src/New/UpperBound/Seesaw/Cut.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsLocalRing Matrix NumberField

namespace IsDedekindDomain.HeightOneSpectrum

/-- The principal congruence subgroup `1 + ϖ M_n(𝒪_w)` of `GL ι 𝒪_w` at a height one prime `w` of a
Dedekind domain with fraction field `K`, for an index type `ι` with `n` elements. -/
noncomputable abbrev localCongruenceSubgroup {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (w : HeightOneSpectrum R)
    (ι : Type*) [Fintype ι] [DecidableEq ι] : Subgroup (GL ι (w.adicCompletionIntegers K)) :=
  (GeneralLinearGroup.map (n := ι) (residue (w.adicCompletionIntegers K))).ker

/-- At a place `w` above an odd rational prime `p` with ramification index one, the kernel of
reduction from the general linear group over the completed ring of integers to the general
linear group over its residue field is torsion-free. -/
theorem isMulTorsionFree_ker_map_residue {E : Type*} [Field E] [NumberField E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : HeightOneSpectrum (𝓞 E)) {p : ℕ}
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hp : Odd p)
    (hw : w.asIdeal.ramificationIdx ℤ = 1) :
    IsMulTorsionFree
      (GeneralLinearGroup.map (n := ι) (residue (w.adicCompletionIntegers E))).ker := by
  let R := w.adicCompletionIntegers E
  have : NeZero w.asIdeal := ⟨w.ne_bot⟩
  have hprime : p.Prime := by
    simpa [← w.asIdeal.over_def (Ideal.span {(p : ℤ)})] using Nat.absNorm_under_prime w.asIdeal
  have hval : Valued.v (algebraMap R (w.adicCompletion E) (p : R)) =
      WithZero.exp (-(1 : ℤ)) := by
    simpa only [map_natCast, hw, Nat.cast_one] using
      w.valued_natCast_eq_exp_neg_ramificationIdx (K := E) (Nat.cast_ne_zero.mpr hprime.ne_zero)
  have hr : maximalIdeal R = Ideal.span {(p : R)} :=
    ((w.span_singleton_eq_maximalIdeal_pow (e := 1) hval).trans (pow_one _)).symm
  let : IsHausdorff (Ideal.span {(p : R)}) R :=
    hr ▸ inferInstanceAs (IsHausdorff (maximalIdeal R) R)
  exact GeneralLinearGroup.isMulTorsionFree_ker_map (k := 1) hprime
    (by simpa only [pow_one] using hprime.odd_iff.mp hp)
    (.of_ne_zero (Nat.cast_ne_zero.mpr hprime.ne_zero)) inferInstance (residue R)
    (by rw [pow_one, ker_residue, hr])

/-- Under the uniform valuation bound on entries of `g` and `g⁻¹`, conjugating a matrix congruent
to `1` modulo `𝔪_w ^ (n + 1)` by `g` produces a matrix with integral entries. -/
private theorem conj_entry_mem_adicCompletionIntegers {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (w : HeightOneSpectrum R) (g : GL ι (w.adicCompletion K)) {n : ℕ}
    (hn : ∀ i a b j : ι,
      Valued.v ((g : Matrix ι ι (w.adicCompletion K)) i a) *
        Valued.v ((g⁻¹ : Matrix ι ι (w.adicCompletion K)) b j) *
        WithZero.exp (-(n : ℤ)) ≤ 1)
    {v : GL ι (w.adicCompletionIntegers K)}
    (hv : v ∈ (GeneralLinearGroup.map (n := ι)
      (Ideal.Quotient.mk (maximalIdeal (w.adicCompletionIntegers K) ^ (n + 1)))).ker)
    (i j : ι) :
    ((g * GeneralLinearGroup.map (w.adicCompletionIntegers K).subtype v * g⁻¹ :
      GL ι (w.adicCompletion K)) : Matrix ι ι (w.adicCompletion K)) i j ∈
      w.adicCompletionIntegers K := by
  let 𝒪w := w.adicCompletionIntegers K
  have h1 (a b : ι) : (1 : Matrix ι ι (w.adicCompletion K)) a b =
      (((1 : Matrix ι ι 𝒪w) a b : 𝒪w) : w.adicCompletion K) := by
    rw [← ValuationSubring.coe_subtype, ← Matrix.map_apply (f := 𝒪w.subtype),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hsum : ((g * GeneralLinearGroup.map 𝒪w.subtype v * g⁻¹ : GL ι (w.adicCompletion K)) :
      Matrix ι ι (w.adicCompletion K)) i j =
      (1 : Matrix ι ι (w.adicCompletion K)) i j +
        ((g : Matrix ι ι (w.adicCompletion K)) *
          ((GeneralLinearGroup.map 𝒪w.subtype v : Matrix ι ι (w.adicCompletion K)) - 1) *
          (g⁻¹ : Matrix ι ι (w.adicCompletion K))) i j := by
    have hdiff : (g : Matrix ι ι (w.adicCompletion K)) *
        ((GeneralLinearGroup.map 𝒪w.subtype v : Matrix ι ι (w.adicCompletion K)) - 1) *
        (g⁻¹ : Matrix ι ι (w.adicCompletion K)) =
        ((g * GeneralLinearGroup.map 𝒪w.subtype v * g⁻¹ : GL ι (w.adicCompletion K)) :
          Matrix ι ι (w.adicCompletion K)) - 1 := by
      simp [mul_sub, sub_mul, Matrix.mul_assoc]
    rw [hdiff, Matrix.sub_apply, add_sub_cancel]
  rw [hsum]
  refine add_mem (h1 i j ▸ ((1 : Matrix ι ι 𝒪w) i j).property) ?_
  rw [Matrix.mul_mul_apply_eq_sum_kronecker_transpose]
  refine sum_mem fun ⟨a, b⟩ _ ↦ ?_
  have hv_le : Valued.v (((v : Matrix ι ι 𝒪w) a b - (1 : Matrix ι ι 𝒪w) a b : 𝒪w) :
      w.adicCompletion K) ≤ WithZero.exp (-(n : ℤ)) :=
    ((w.mem_maximalIdeal_pow_iff (K := K)).mp
      ((GeneralLinearGroup.mem_ker_map_quotientMk_iff _).mp hv a b)).trans
      (WithZero.exp_le_exp.mpr (by omega))
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.sub_apply,
    GeneralLinearGroup.val_map_apply, Matrix.map_apply, ValuationSubring.coe_subtype, map_mul]
  rw [h1 a b, ← AddSubgroupClass.coe_sub]
  exact le_trans (by gcongr) (hn i a b j)

/-- **Local conjugation power integrality.** At a finite place `w`, if `q : ℕ` lies in the maximal
ideal of `𝒪_w`, then for every `g ∈ GL_ι(K_w)` there exists `n : ℕ` such that
`(g * u * g⁻¹) ^ (q ^ n) ∈ GL_ι(𝒪_w)` for every `u` in the principal congruence subgroup
`localCongruenceSubgroup K w ι`. -/
theorem exists_conj_pow_mem_range_map_subtype {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : HeightOneSpectrum R) (g : GL ι (w.adicCompletion K)) {q : ℕ}
    (hq : (q : w.adicCompletionIntegers K) ∈ maximalIdeal (w.adicCompletionIntegers K)) :
    ∃ n : ℕ, ∀ u ∈ localCongruenceSubgroup K w ι,
      (g * GeneralLinearGroup.map (w.adicCompletionIntegers K).subtype u * g⁻¹) ^ q ^ n ∈
        (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers K).subtype).range := by
  let 𝒪w := w.adicCompletionIntegers K
  obtain ⟨n, hn⟩ := TauCeti.exists_forall_mul_exp_neg_le_one
    (Finset.univ : Finset ((ι × ι) × (ι × ι)))
    fun p ↦ Valued.v ((g : Matrix ι ι (w.adicCompletion K)) p.1.1 p.1.2) *
      Valued.v ((g⁻¹ : Matrix ι ι (w.adicCompletion K)) p.2.1 p.2.2)
  have hn' : ∀ i a b j : ι,
      Valued.v ((g : Matrix ι ι (w.adicCompletion K)) i a) *
        Valued.v ((g⁻¹ : Matrix ι ι (w.adicCompletion K)) b j) *
        WithZero.exp (-(n : ℤ)) ≤ 1 :=
    fun i a b j ↦ hn ((i, a), (b, j)) (Finset.mem_univ _)
  refine ⟨n, fun u hu ↦ ?_⟩
  rw [localCongruenceSubgroup, RingHom.ext IsLocalRing.residue_def] at hu
  have hpow := GeneralLinearGroup.pow_pow_mem_ker_map_quotientMk_pow_succ hq hu n
  have hpow_inv := GeneralLinearGroup.pow_pow_mem_ker_map_quotientMk_pow_succ hq (inv_mem hu) n
  rw [conj_pow, ← map_pow]
  have hrange : (GeneralLinearGroup.map (n := ι) 𝒪w.subtype).range =
      (GeneralLinearGroup.map (n := ι) 𝒪w.toSubring.subtype).range := rfl
  rw [hrange, GeneralLinearGroup.mem_range_map_subtype_iff 𝒪w.toSubring]
  refine ⟨fun i j ↦ w.conj_entry_mem_adicCompletionIntegers g hn' hpow i j, fun i j ↦ ?_⟩
  have hinv_eq : (g * GeneralLinearGroup.map 𝒪w.subtype (u ^ q ^ n) * g⁻¹)⁻¹ =
      g * GeneralLinearGroup.map 𝒪w.subtype (u⁻¹ ^ q ^ n) * g⁻¹ := by
    simp [mul_assoc, inv_pow, map_inv]
  rw [hinv_eq]
  exact w.conj_entry_mem_adicCompletionIntegers g hn' hpow_inv i j

end IsDedekindDomain.HeightOneSpectrum
