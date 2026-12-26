/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.Diagonal
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.Probability.RandomSums.Duality
import TauCeti.Probability.RandomSums.Norm.Diagonal
import TauCeti.Probability.RandomSums.Norm.Semicontinuity

/-!
# Operator families from unconditional decompositions

Let `u` be a sign-symmetric probability law on the scalars of norm one, such as uniform signs or
phases, and `1 ≤ p`. An unconditional decomposition is described by two sequences of operators.
The coordinate operators `U n : X →L[𝕜] Y` have initial segments that randomize every vector
boundedly,

`lawNorm u p (fun n : Fin N ↦ U n x) ≤ A * ‖x‖` for all `N` and `x`,

and the operators `V n : W →L[𝕜] Z` have bounded unimodular initial sums,
`‖∑ n < N, a n • V n‖ ≤ B` whenever all `‖a n‖ = 1`. This file bounds the families that such a
decomposition produces.

* `TauCeti.RBounded.familyBound_range_le_of_forall_lawNorm_le`: for uniform signs or phases, the
  family of all `U n` has bound at most `A`. The tuple `U i (x i)` is the diagonal of the array
  `U i (x j)`, so its random norm is at most the double random norm of the array
  (`TauCeti.RBounded.lawNorm_apply_le_mul_lawNorm`).
* `TauCeti.RBounded.familyBound_range_sum_comp_le`: for one sequence `T n : Y →L[𝕜] W`, the partial
  sums `∑ n < N, V n ∘ T n ∘ U n` have bound at most `A * B * Δ(Y)` times the bound of the `T n`,
  where `Δ(Y)` is the triangular truncation constant
  `TauCeti.TypeCotype.maskConst Y .lower u p`.
* `TauCeti.RBounded.familyBound_setOf_sum_comp_le`: when the middle factors are chosen in a family
  `S` separately for each sum, the same sums have bound at most `A * B * α⁺(Y) * α⁻(W)` times the
  bound of `S`, with the comparison constants `TauCeti.TypeCotype.alphaPlus` and
  `TauCeti.TypeCotype.alphaMinus`.

Both estimates for partial sums factor a finite test through an array with rows indexed by `n` and
columns indexed by the test. Analysis with the `U n` costs `A`
(`TauCeti.RBounded.doubleNorm_apply_le_mul_lawNorm`), synthesis with the `V n` costs `B`
(`TauCeti.RBounded.lawNorm_sum_apply_le_mul_doubleNorm`), and column `l` is cut off at the length
of the `l`-th sum. If the middle factor depends only on `n`, the cutoffs are a threshold multiplier
on the array in `Y`, which the triangular constant controls. If it also depends on `l`, the cutoffs
are absorbed in the middle factors as zero operators.

The hypothesis on the `V n` tests vectors of `W`, the space on which they act.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemma 8.4.5 and Proposition 8.4.6, pp. 214–216.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.RBounded

section Analysis

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {ν : Measure 𝕜} {p A : ℝ≥0∞}

/-- If the operators `U i` randomize every vector boundedly,
`lawNorm ν p (fun i ↦ U i x) ≤ A * ‖x‖`, then the array with entries `U i (x j)` has double random
norm at most `A` times the random norm of the vectors `x j`. This holds for every σ-finite
coefficient law and at every exponent. -/
theorem doubleNorm_apply_le_mul_lawNorm [SigmaFinite ν] {U : ι → X →L[𝕜] Y}
    (hU : ∀ x, lawNorm ν p (fun i ↦ U i x) ≤ A * ‖x‖ₑ) (x : κ → X) :
    doubleNorm ν p (fun ij : ι × κ ↦ U ij.1 (x ij.2)) ≤ A * lawNorm ν p x := by
  rw [doubleNorm_eq_eLpNorm_lawNorm_left, lawNorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (measurable_lawNorm_apply fun i ↦
    (by fun_prop : Continuous fun w : κ → 𝕜 ↦ ∑ j, w j • U i (x j)).stronglyMeasurable
    ).aestronglyMeasurable (.of_forall fun w ↦ ?_)
  simpa only [eNorm_eq_self, _root_.map_sum, map_smul] using hU (∑ j, w j • x j)

end Analysis

section DiagonalExtraction

variable {𝕜 : Type*} [RCLike 𝕜] {u : Measure 𝕜} [IsProbabilityMeasure u] {p A : ℝ≥0∞}

/-- **Diagonal extraction.** For a unit probability law and `1 ≤ p`, if the operators `U i`
randomize every vector boundedly, `lawNorm u p (fun i ↦ U i x) ≤ A * ‖x‖`, then they satisfy the
finite test with constant `A`: `lawNorm u p (fun i ↦ U i (x i)) ≤ A * lawNorm u p x`. This holds at
every such exponent, including infinity. -/
theorem lawNorm_apply_le_mul_lawNorm {X Y ι : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [Fintype ι] (hu : IsUnitLaw u) (hp : 1 ≤ p)
    {U : ι → X →L[𝕜] Y} (hU : ∀ x, lawNorm u p (fun i ↦ U i x) ≤ A * ‖x‖ₑ) (x : ι → X) :
    lawNorm u p (fun i ↦ U i (x i)) ≤ A * lawNorm u p x :=
  (lawNorm_diag_le_doubleNorm hu hp fun ij : ι × ι ↦ U ij.1 (x ij.2)).trans
    (doubleNorm_apply_le_mul_lawNorm hU x)

/-- **The coordinate operators of an unconditional decomposition.** For a unit probability law and
`1 ≤ p`, if every initial segment of the sequence `U` randomizes every vector boundedly,
`lawNorm u p (fun n : Fin N ↦ U n x) ≤ A * ‖x‖`, then the family of all `U n` has equal-moment
bound at most `A`. -/
theorem familyBound_range_le_of_forall_lawNorm_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (hu : IsUnitLaw u) (hp : 1 ≤ p)
    {U : ℕ → X →L[𝕜] Y} (hU : ∀ (N : ℕ) (x : X), lawNorm u p (fun n : Fin N ↦ U n x) ≤ A * ‖x‖ₑ) :
    familyBound u p p (Set.range U) ≤ A := by
  rw [familyBound_range_eq_iSup hu]
  exact iSup₂_le fun N x ↦ ENNReal.div_le_of_le_mul (lawNorm_apply_le_mul_lawNorm hu hp (hU N) x)

end DiagonalExtraction

section Synthesis

variable {𝕜 : Type*} [RCLike 𝕜] {W Z : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] {u : Measure 𝕜} [IsProbabilityMeasure u]
  [u.IsNegInvariant] {p B : ℝ≥0∞}

/-- **Synthesis.** If all combinations of the operators `V i` with coefficients of norm one have
norm at most `B`, then summing the images `V i (y (i, j))` of an array over its rows costs at most
`B`, from the double random norm of the array to the random norm of the column sums. This holds
for a sign-symmetric unimodular probability law and `1 ≤ p`, including infinity. -/
theorem lawNorm_sum_apply_le_mul_doubleNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hu : ∀ᵐ z ∂u, ‖z‖ = 1) (hp : 1 ≤ p) {V : ι → W →L[𝕜] Z}
    (hV : ∀ a : ι → 𝕜, (∀ i, ‖a i‖ = 1) → ‖∑ i, a i • V i‖ₑ ≤ B) (y : ι × κ → W) :
    lawNorm u p (fun j ↦ ∑ i, V i (y (i, j))) ≤ B * doubleNorm u p y := by
  rw [doubleNorm_eq_eLpNorm_lawNorm_left, lawNorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (by fun_prop : Continuous fun w : κ → 𝕜 ↦
    ∑ j, w j • ∑ i, V i (y (i, j))).aestronglyMeasurable (.of_forall fun w ↦ ?_)
  have hsum : ∑ j, w j • ∑ i, V i (y (i, j)) = ∑ i, V i (∑ j, w j • y (i, j)) := by
    simp only [Finset.smul_sum, _root_.map_sum, map_smul]
    exact Finset.sum_comm
  rw [hsum, eNorm_eq_self]
  exact enorm_sum_apply_le_mul_lawNorm hu hp hV _

/-- Synthesis for initial sums of different lengths `k j ≤ K`: extend each of them by zero to
the common length `K`. -/
private theorem lawNorm_sum_range_apply_le_mul_doubleNorm {κ : Type*} [Fintype κ]
    (hu : ∀ᵐ z ∂u, ‖z‖ = 1) (hp : 1 ≤ p) {V : ℕ → W →L[𝕜] Z}
    (hV : ∀ (N : ℕ) (a : Fin N → 𝕜), (∀ n, ‖a n‖ = 1) → ‖∑ n, a n • V n‖ₑ ≤ B)
    {k : κ → ℕ} {K : ℕ} (hk : ∀ j, k j ≤ K) (y : ℕ → κ → W) :
    lawNorm u p (fun j ↦ ∑ n ∈ Finset.range (k j), V n (y n j)) ≤
      B * doubleNorm u p (fun nj : Fin K × κ ↦ if nj.1 < k nj.2 then y nj.1 nj.2 else 0) := by
  refine le_of_eq_of_le (congrArg (lawNorm u p) (funext fun j ↦ ?_))
    (lawNorm_sum_apply_le_mul_doubleNorm hu hp (hV K) _)
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ V n (if n < k j then y n j else 0)) K]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (hk j)) (fun n hn ↦ ?_) fun n hn ↦ ?_
  · obtain ⟨-, h⟩ : n < K ∧ k j ≤ n := by simpa using hn
    rw [ite_eq_right h.not_gt, map_zero]
  · rw [ite_eq_left (Finset.mem_range.1 hn)]

end Synthesis

section Decomposition

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y W Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {u : Measure 𝕜} [IsProbabilityMeasure u]
  [u.IsNegInvariant] {p q A B : ℝ≥0∞} {U : ℕ → X →L[𝕜] Y} {V : ℕ → W →L[𝕜] Z}

/-- **Partial sums with a fixed sequence of middle factors.** Let the initial segments of `U`
randomize every vector with constant `A`, and let the initial sums of `V` with coefficients of
norm one have norm at most `B`. For every sequence `T`, the family of the partial sums
`∑ n < N, V n ∘ T n ∘ U n` has equal-moment bound at most `A * B` times the triangular truncation
constant of the space `Y` between `U` and `T`, times the bound of the family of all `T n`. This
holds for a sign-symmetric unimodular probability law and `1 ≤ p`, including infinity. -/
theorem familyBound_range_sum_comp_le (hu : ∀ᵐ z ∂u, ‖z‖ = 1) (hp : 1 ≤ p)
    (hU : ∀ (N : ℕ) (x : X), lawNorm u p (fun n : Fin N ↦ U n x) ≤ A * ‖x‖ₑ)
    (hV : ∀ (N : ℕ) (a : Fin N → 𝕜), (∀ n, ‖a n‖ = 1) → ‖∑ n, a n • V n‖ₑ ≤ B)
    (T : ℕ → Y →L[𝕜] W) :
    familyBound u p p (Set.range fun N ↦ ∑ n ∈ Finset.range N, V n ∘L T n ∘L U n) ≤
      A * B * TypeCotype.maskConst Y .lower u p * familyBound u p p (Set.range T) := by
  refine familyBound_le_of_forall fun L F hF x ↦ ?_
  choose k hk using hF
  set K := Finset.univ.sup k
  have hL : MemLp id p u := .of_bound (by fun_prop) 1 (hu.mono fun _ hz ↦ hz.le)
  have h0 : eLpNorm id p u ≠ 0 := by
    simp [eLpNorm_eq_ofReal_of_ae_norm_eq aestronglyMeasurable_id hu (zero_lt_one.trans_le hp).ne'
      (IsProbabilityMeasure.ne_zero u)]
  calc
    lawNorm u p (fun l ↦ F l (x l)) =
        lawNorm u p (fun l ↦ ∑ n ∈ Finset.range (k l), V n (T n (U n (x l)))) := by
      simp [← hk]
    _ ≤ B * doubleNorm u p (fun nl : Fin K × Fin L ↦
          if nl.1 < k nl.2 then T nl.1 (U nl.1 (x nl.2)) else 0) :=
      lawNorm_sum_range_apply_le_mul_doubleNorm hu hp hV
        (fun l ↦ Finset.le_sup (f := k) (Finset.mem_univ l)) fun n l ↦ T n (U n (x l))
    _ = B * doubleNorm u p (fun nl : Fin K × Fin L ↦
          T nl.1 (if nl.1 < k nl.2 then U nl.1 (x nl.2) else 0)) := by
      simp only [apply_ite, map_zero]
    _ ≤ B * (familyBound u p p (Set.range T) * (TypeCotype.maskConst Y .lower u p *
          (A * lawNorm u p x))) := by
      gcongr
      refine (doubleNorm_apply_fst_le hL h0 (T := fun n : Fin K ↦ T n)
        (fun n ↦ Set.mem_range_self _) _).trans ?_
      gcongr
      refine le_trans ?_ (mul_le_mul_right (doubleNorm_apply_le_mul_lawNorm (hU K) x) _)
      -- The entry `(n, l)` is kept when `n + 1 ≤ k l`, a threshold in the reversed order of `ℕ`.
      exact TypeCotype.doubleNorm_ite_le_maskConst_lower_mul hu
        (fun n : Fin K ↦ OrderDual.toDual ((n : ℕ) + 1)) (fun l ↦ OrderDual.toDual (k l)) _
    _ = _ := by ring

/-- **Partial sums with freely chosen middle factors.** Let the initial segments of `U` randomize
every vector with constant `A` at the moment `q ≠ 0`, and let the initial sums of `V` with
coefficients of norm one have norm at most `B`. The family of all sums `∑ n < N, V n ∘ T n ∘ U n`,
with length `N` and middle factors `T n ∈ S` chosen separately for each sum, has bound at most
`A * B * αq⁺(Y) * αp⁻(W)` times the bound of `S`, from the input moment `q` to the output moment
`1 ≤ p`. This holds for a sign-symmetric unimodular probability law, including infinite moments. -/
theorem familyBound_setOf_sum_comp_le (hu : ∀ᵐ z ∂u, ‖z‖ = 1) (hp : 1 ≤ p) (hq : q ≠ 0)
    (hU : ∀ (N : ℕ) (x : X), lawNorm u q (fun n : Fin N ↦ U n x) ≤ A * ‖x‖ₑ)
    (hV : ∀ (N : ℕ) (a : Fin N → 𝕜), (∀ n, ‖a n‖ = 1) → ‖∑ n, a n • V n‖ₑ ≤ B)
    (S : Set (Y →L[𝕜] W)) :
    familyBound u p q {F | ∃ (N : ℕ) (T : ℕ → Y →L[𝕜] W), (∀ n < N, T n ∈ S) ∧
        F = ∑ n ∈ Finset.range N, V n ∘L T n ∘L U n} ≤
      A * B * TypeCotype.alphaPlus Y u q * TypeCotype.alphaMinus W u p * familyBound u p q S := by
  refine familyBound_le_of_forall fun L F hF x ↦ ?_
  choose k T hT hF using hF
  set K := Finset.univ.sup k
  -- Beyond the length of each sum the middle factor is zero.
  let G : Fin K × Fin L → Y →L[𝕜] W := fun nl ↦ if nl.1 < k nl.2 then T nl.2 nl.1 else 0
  have hG (nl : Fin K × Fin L) : G nl ∈ insert 0 S := by
    by_cases h : nl.1 < k nl.2
    · simpa [G, h] using .inr (hT _ _ h)
    · simp [G, h]
  calc
    lawNorm u p (fun l ↦ F l (x l)) =
        lawNorm u p (fun l ↦ ∑ n ∈ Finset.range (k l), V n (T l n (U n (x l)))) := by
      simp [hF]
    _ ≤ B * doubleNorm u p (fun nl : Fin K × Fin L ↦
          if nl.1 < k nl.2 then T nl.2 nl.1 (U nl.1 (x nl.2)) else 0) :=
      lawNorm_sum_range_apply_le_mul_doubleNorm hu hp hV
        (fun l ↦ Finset.le_sup (f := k) (Finset.mem_univ l)) fun n l ↦ T l n (U n (x l))
    _ = B * doubleNorm u p (fun nl : Fin K × Fin L ↦ G nl (U nl.1 (x nl.2))) := by
      congr with nl
      by_cases h : nl.1 < k nl.2 <;> simp [G, h]
    _ ≤ B * (TypeCotype.alphaPlus Y u q * TypeCotype.alphaMinus W u p * familyBound u p q S *
          (A * lawNorm u q x)) := by
      gcongr
      refine (doubleNorm_apply_le hu hq hG _).trans ?_
      rw [familyBound_insert_zero hp]
      gcongr
      exact doubleNorm_apply_le_mul_lawNorm (hU K) x
    _ = _ := by ring

end Decomposition

end TauCeti.RBounded
