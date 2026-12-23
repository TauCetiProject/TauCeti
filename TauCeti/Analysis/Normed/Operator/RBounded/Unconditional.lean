/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Diagonal
public import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
public import TauCeti.Probability.RandomSums.Norm.Diagonal
public import TauCeti.Probability.RandomSums.Duality
import TauCeti.Algebra.BigOperators.Fin

/-!
# R-bounds from unconditional decompositions

Let `u` be a unit probability law, uniform signs over `ℝ` or uniform phases over `ℂ`, and
`1 ≤ p`. Let `Uₙ : X →L[𝕜] Y` be operators whose initial segments randomize every vector
boundedly,

`‖∑ n < N, εₙ • Uₙ x‖_{Lᵖ} ≤ A * ‖x‖` for all `N` and `x`,

and let `Vₙ : Y →L[𝕜] Z` be operators whose initial sums with unimodular coefficients are
bounded, `‖∑ n < N, aₙ • Vₙ‖ ≤ B`. This file proves two of the estimates for such decompositions:

* `TauCeti.RBounded.familyBound_range_le_of_forall_lawNorm_le` (diagonal extraction): the family
  of the `Uₙ` has R-bound at most `A`. Its finite core,
  `TauCeti.RBounded.lawNorm_apply_le_mul_lawNorm`, extracts the diagonal of the array
  `(i, j) ↦ Tᵢ xⱼ` with `MeasureTheory.Measure.lawNorm_diag_le_doubleNorm`; conditioning on the
  column coefficients bounds the array by `A` times the random norm of the `xⱼ`
  (`TauCeti.RBounded.doubleNorm_apply_le_mul_lawNorm`).
* `TauCeti.RBounded.familyBound_sum_comp_le`: the operators `∑ n < N, Vₙ ∘ Tₙ ∘ Uₙ`, with all
  middle factors `Tₙ : Y →L[𝕜] W` chosen freely in a family `S`, separately for each sum, have
  bound at most `A * B * αq⁺(Y) * αp⁻(W) * familyBound u p q S` from moment `q` to moment `p`,
  when the `Uₙ` randomize at moment `q ≠ 0` and the `Vₙ : W →L[𝕜] Z` have bounded unimodular
  sums. The equal-moment R-bound on one middle space is the case `W = Y`, `q = p`. Extend each
  sum by zero maps to a common length, bound the sum over the `Vₙ` by
  `MeasureTheory.Measure.eNorm_sum_apply_le_mul_lawNorm`, and apply the array estimate
  `TauCeti.RBounded.doubleNorm_apply_le` for the middle factors. This estimate needs only a
  sign-symmetric unimodular probability law.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemma 8.4.5 and Proposition 8.4.6, pp. 214–216.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.RBounded

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p A : ℝ≥0∞}

/-- If the operators `Tᵢ` randomize every vector boundedly, `lawNorm ν p (fun i ↦ Tᵢ x) ≤ A * ‖x‖`,
then the array `(i, j) ↦ Tᵢ xⱼ` has double random norm at most `A` times the random norm of the
vectors `xⱼ`. This holds for every σ-finite coefficient law and at every exponent. -/
theorem doubleNorm_apply_le_mul_lawNorm {ν : Measure 𝕜} [SigmaFinite ν] {T : ι → X →L[𝕜] Y}
    (hT : ∀ x, lawNorm ν p (fun i ↦ T i x) ≤ A * ‖x‖ₑ) (x : κ → X) :
    doubleNorm ν p (fun ij : ι × κ ↦ T ij.1 (x ij.2)) ≤ A * lawNorm ν p x := by
  rw [doubleNorm_eq_eLpNorm_lawNorm, lawNorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    (((lowerSemicontinuous_lawNorm ν p).comp
      (by fun_prop : Continuous fun w : κ → 𝕜 ↦
        fun i ↦ ∑ j, w j • T i (x j))).measurable.aestronglyMeasurable)
    (.of_forall fun w ↦ ?_)
  have h : (fun i ↦ ∑ j, w j • T i (x j)) = fun i ↦ T i (∑ j, w j • x j) := by
    simp only [_root_.map_sum, _root_.map_smul]
  rw [eNorm_eq_self, h]
  exact hT _

end NormedField

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y W Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {ι : Type*} [Fintype ι] {p q : ℝ≥0∞} {A B : ℝ≥0∞} {u : Measure 𝕜} [IsProbabilityMeasure u]

/-- **Diagonal extraction.** For a unit probability law and `1 ≤ p`, if the operators `Tᵢ`
randomize every vector boundedly, `lawNorm u p (fun i ↦ Tᵢ x) ≤ A * ‖x‖`, then applying them to
the entries of a tuple costs at most `A`: `lawNorm u p (fun i ↦ Tᵢ xᵢ) ≤ A * lawNorm u p x`. This
holds at every exponent, including `p = ∞`. -/
theorem lawNorm_apply_le_mul_lawNorm (hu : IsUnitLaw u) (hp : 1 ≤ p) {T : ι → X →L[𝕜] Y}
    (hT : ∀ x, lawNorm u p (fun i ↦ T i x) ≤ A * ‖x‖ₑ) (x : ι → X) :
    lawNorm u p (fun i ↦ T i (x i)) ≤ A * lawNorm u p x :=
  (lawNorm_diag_le_doubleNorm hu hp (fun ij : ι × ι ↦ T ij.1 (x ij.2))).trans
    (doubleNorm_apply_le_mul_lawNorm hT x)

/-- **Diagonal extraction for a sequence of operators.** For a unit probability law and `1 ≤ p`,
if every initial segment of the operators `Uₙ` randomizes every vector boundedly,
`lawNorm u p (fun n : Fin N ↦ Uₙ x) ≤ A * ‖x‖`, then the family of the `Uₙ` has equal-moment
bound at most `A`. -/
theorem familyBound_range_le_of_forall_lawNorm_le (hu : IsUnitLaw u) (hp : 1 ≤ p)
    {U : ℕ → X →L[𝕜] Y} (hU : ∀ (N : ℕ) (x : X), lawNorm u p (fun n : Fin N ↦ U n x) ≤ A * ‖x‖ₑ) :
    familyBound u p p (Set.range U) ≤ A := by
  rw [familyBound_range_eq_iSup hu]
  exact iSup₂_le fun N x ↦ ENNReal.div_le_of_le_mul
    (lawNorm_apply_le_mul_lawNorm hu hp (hU N) x)

/-- **Sums with freely chosen middle factors.** Let `u` be a sign-symmetric unimodular probability
law, such as uniform signs or phases, `1 ≤ p` an output moment and `q ≠ 0` an input moment.
Suppose that every initial segment of the operators `Uₙ : X →L[𝕜] Y` randomizes every vector
boundedly at moment `q`, `lawNorm u q (fun n : Fin N ↦ Uₙ x) ≤ A * ‖x‖`, and that every initial
sum of the operators `Vₙ : W →L[𝕜] Z` with coefficients of norm one has norm at most `B`. Then
the operators `∑ n < N, Vₙ ∘ Tₙ ∘ Uₙ`, for all lengths `N` and middle factors `Tₙ : Y →L[𝕜] W`
in a family `S`, have bound at most `A * B * αq⁺(Y) * αp⁻(W) * familyBound u p q S` from moment
`q` to moment `p`. The middle factors may be chosen separately for each sum. The equal-moment
estimate on one middle space is the case `W = Y` and `q = p`. -/
theorem familyBound_sum_comp_le [u.IsNegInvariant] (hu : ∀ᵐ z ∂u, ‖z‖ = 1) (hp : 1 ≤ p)
    (hq : q ≠ 0) {U : ℕ → X →L[𝕜] Y} {V : ℕ → W →L[𝕜] Z}
    (hU : ∀ (N : ℕ) (x : X), lawNorm u q (fun n : Fin N ↦ U n x) ≤ A * ‖x‖ₑ)
    (hV : ∀ (N : ℕ) (a : Fin N → 𝕜), (∀ n, ‖a n‖ = 1) → ‖∑ n, a n • V n‖ₑ ≤ B)
    (S : Set (Y →L[𝕜] W)) :
    familyBound u p q {F | ∃ (N : ℕ) (T : Fin N → Y →L[𝕜] W), (∀ n, T n ∈ S) ∧
        F = ∑ n : Fin N, (V n).comp ((T n).comp (U n))} ≤
      A * B * TypeCotype.alphaPlus Y u q * TypeCotype.alphaMinus W u p * familyBound u p q S := by
  classical
  refine familyBound_le_of_forall fun L F hF x ↦ ?_
  choose k T hT hFT using hF
  -- Extend all sums by zero maps to the common length `K`.
  set K := Finset.univ.sup k
  have hkK (l : Fin L) : k l ≤ K := Finset.le_sup (f := k) (Finset.mem_univ l)
  set G : Fin K × Fin L → Y →L[𝕜] W := fun nl ↦
    if h : (nl.1 : ℕ) < k nl.2 then T nl.2 ⟨nl.1, h⟩ else 0
  have hG (nl : Fin K × Fin L) : G nl ∈ insert 0 S := by
    simp only [G]
    split_ifs
    exacts [Set.mem_insert_of_mem _ (hT _ _), Set.mem_insert _ _]
  have hFG (l : Fin L) (v : X) : F l v = ∑ n : Fin K, V n (G (n, l) (U n v)) := by
    rw [hFT l, _root_.sum_apply, ← Fin.sum_dite_lt_eq_sum (hkK l)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [G]
    split_ifs <;> simp
  -- For fixed coefficients, the unconditional sums over the `Vₙ` are bounded by `B` times the
  -- random norm over the positions `n`.
  have hpt (z : Fin L → 𝕜) : ‖∑ l, z l • F l (x l)‖ₑ ≤
      B * ‖lawNorm u p (fun n : Fin K ↦ ∑ l, z l • G (n, l) (U n (x l)))‖ₑ := by
    have hsum : ∑ l, z l • F l (x l) = ∑ n : Fin K, V n (∑ l, z l • G (n, l) (U n (x l))) := by
      simp only [hFG, Finset.smul_sum, _root_.map_sum, _root_.map_smul]
      exact Finset.sum_comm
    rw [hsum, eNorm_eq_self]
    exact eNorm_sum_apply_le_mul_lawNorm hu hp (hV K) _
  calc
    lawNorm u p (fun l ↦ F l (x l)) ≤
        B * eLpNorm (fun z : Fin L → 𝕜 ↦
          lawNorm u p (fun n : Fin K ↦ ∑ l, z l • G (n, l) (U n (x l)))) p
          (Measure.pi fun _ ↦ u) := by
      rw [lawNorm_def]
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
        (by fun_prop : Continuous fun z : Fin L → 𝕜 ↦ ∑ l, z l • F l (x l)).aestronglyMeasurable
        (.of_forall hpt)
    _ = B * doubleNorm u p (fun nl : Fin K × Fin L ↦ G nl (U nl.1 (x nl.2))) := by
      rw [doubleNorm_eq_eLpNorm_lawNorm]
    _ ≤ B * (TypeCotype.alphaPlus Y u q * TypeCotype.alphaMinus W u p *
          familyBound u p q (insert 0 S) *
          doubleNorm u q (fun nl : Fin K × Fin L ↦ U nl.1 (x nl.2))) := by
      gcongr
      exact doubleNorm_apply_le hu hq hG _
    _ ≤ B * (TypeCotype.alphaPlus Y u q * TypeCotype.alphaMinus W u p *
          familyBound u p q S * (A * lawNorm u q x)) := by
      rw [familyBound_insert_zero hp]
      gcongr
      exact doubleNorm_apply_le_mul_lawNorm (hU K) x
    _ = _ := by ring

end TauCeti.RBounded
