/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Kernel
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Int
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CongruenceSubgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Completion
import TauCeti.RingTheory.Localization.IntegerMultiple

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

/-- After clearing the denominators `b g⁻¹ = A` and `c g = B`, a matrix `v` over `𝒪_w` congruent
to `1` modulo `b c` conjugates by `g` into a matrix with integral entries, since
`g v g⁻¹ = 1 + B C A` is the image of a matrix over `𝒪_w`. -/
private theorem conj_mem_adicCompletionIntegers {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : HeightOneSpectrum R) (g : GL ι (w.adicCompletion K)) {b c : w.adicCompletionIntegers K}
    {A B : Matrix ι ι (w.adicCompletionIntegers K)}
    (hA : A.map (algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)) =
      b • (g⁻¹ : Matrix ι ι (w.adicCompletion K)))
    (hB : B.map (algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)) =
      c • (g : Matrix ι ι (w.adicCompletion K)))
    {v : GL ι (w.adicCompletionIntegers K)}
    (hv : v ∈ (GeneralLinearGroup.map (n := ι)
      (Ideal.Quotient.mk (Ideal.span {b * c}))).ker) (i j : ι) :
    ((g * GeneralLinearGroup.map (w.adicCompletionIntegers K).subtype v * g⁻¹ :
      GL ι (w.adicCompletion K)) : Matrix ι ι (w.adicCompletion K)) i j ∈
      w.adicCompletionIntegers K := by
  let 𝒪w := w.adicCompletionIntegers K
  -- the entries of `v - 1` are multiples of `b c`
  choose C hC using fun i j ↦ Ideal.mem_span_singleton'.mp
    ((GeneralLinearGroup.mem_ker_map_quotientMk_iff _).mp hv i j)
  have hvC : (v : Matrix ι ι 𝒪w) = 1 + (b * c) • Matrix.of C := by
    ext i' j'
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      sub_eq_iff_eq_add'.mp (hC i' j').symm, mul_comm (C i' j') (b * c)]
  -- `g v g⁻¹ = 1 + B C A` after clearing denominators
  have hginv : (g : Matrix ι ι (w.adicCompletion K)) *
      ((g : Matrix ι ι (w.adicCompletion K)))⁻¹ = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_inv]; exact g.mul_inv
  have hkey := Matrix.map_one_add_mul_mul_eq hA hB hginv (Matrix.of C)
  have hcoe : (⇑(algebraMap 𝒪w (w.adicCompletion K)) : 𝒪w → w.adicCompletion K) =
      ⇑𝒪w.subtype := rfl
  have hmap : (↑(GeneralLinearGroup.map 𝒪w.subtype v) : Matrix ι ι (w.adicCompletion K)) =
      (v : Matrix ι ι 𝒪w).map (algebraMap 𝒪w (w.adicCompletion K)) := by
    ext i' j'
    rw [Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply, hcoe]
  have hconj : ((g * GeneralLinearGroup.map 𝒪w.subtype v * g⁻¹ : GL ι (w.adicCompletion K)) :
      Matrix ι ι (w.adicCompletion K)) =
      (1 + B * Matrix.of C * A).map (algebraMap 𝒪w (w.adicCompletion K)) := by
    rw [hkey, ← hvC, Units.val_mul, Units.val_mul, hmap, Matrix.GeneralLinearGroup.coe_inv]
  rw [hconj, Matrix.map_apply]
  exact ((1 + B * Matrix.of C * A) i j).property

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
  -- clear the denominators of `g` and `g⁻¹`
  obtain ⟨b, A, hA⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors 𝒪w)
    (g⁻¹ : Matrix ι ι (w.adicCompletion K))
  obtain ⟨c, B, hB⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors 𝒪w)
    (g : Matrix ι ι (w.adicCompletion K))
  -- the product of the two denominators generates a power `𝔪_w ^ m` of the maximal ideal
  obtain ⟨m, hm⟩ := exists_maximalIdeal_pow_eq_of_principal 𝒪w (IsPrincipalIdealRing.principal _)
    (Ideal.span {(b : 𝒪w) * c}) (by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact mul_ne_zero (nonZeroDivisors.ne_zero b.property) (nonZeroDivisors.ne_zero c.property))
  have hle : maximalIdeal 𝒪w ^ (m + 1) ≤ Ideal.span {(b : 𝒪w) * c} :=
    hm ▸ Ideal.pow_le_pow_right m.le_succ
  refine ⟨m, fun u hu ↦ ?_⟩
  rw [localCongruenceSubgroup, RingHom.ext IsLocalRing.residue_def] at hu
  -- deepen the congruence of `u ^ q ^ m` and `u⁻¹ ^ q ^ m` to level `b c`
  have hpow := GeneralLinearGroup.ker_map_quotientMk_mono hle
    (GeneralLinearGroup.pow_pow_mem_ker_map_quotientMk_pow_succ hq hu m)
  have hpow_inv := GeneralLinearGroup.ker_map_quotientMk_mono hle
    (GeneralLinearGroup.pow_pow_mem_ker_map_quotientMk_pow_succ hq (inv_mem hu) m)
  rw [conj_pow, ← map_pow]
  rw [show (GeneralLinearGroup.map (n := ι) 𝒪w.subtype).range =
    (GeneralLinearGroup.map (n := ι) 𝒪w.toSubring.subtype).range from rfl,
    GeneralLinearGroup.mem_range_map_subtype_iff 𝒪w.toSubring]
  refine ⟨fun i j ↦ w.conj_mem_adicCompletionIntegers g hA hB hpow i j, fun i j ↦ ?_⟩
  have hinv_eq : (g * GeneralLinearGroup.map 𝒪w.subtype (u ^ q ^ m) * g⁻¹)⁻¹ =
      g * GeneralLinearGroup.map 𝒪w.subtype (u⁻¹ ^ q ^ m) * g⁻¹ := by
    simp [mul_assoc, inv_pow, map_inv]
  rw [hinv_eq]
  exact w.conj_mem_adicCompletionIntegers g hA hB hpow_inv i j

end IsDedekindDomain.HeightOneSpectrum
