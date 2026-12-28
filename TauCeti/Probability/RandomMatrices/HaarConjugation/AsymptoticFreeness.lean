/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Probability.FreeProbability.Distribution.Convergence
public import TauCeti.Probability.FreeProbability.Variables
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.Trace.Normalized
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Haar.InfinitePi
import TauCeti.Probability.FreeProbability.Distribution.AsymptoticFreeness
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.RandomMatrices.HaarConjugation.Fluctuation
import TauCeti.Probability.RandomMatrices.HaarConjugation.Word
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Asymptotic freeness of Haar conjugated matrices

Conjugating deterministic matrices by independent Haar distributed unitary matrices puts them in
generic position, and generic position is asymptotically free position. Let `s i`, for `i` in a
countable set, be a given freely independent family in an algebra with a unital functional `ψ`, let
`B N i` be `n N × n N` matrices, bounded in operator norm uniformly in `N`, whose normalized trace
moments converge to the moments of `s i` as `N → ∞`, and let `U N i` be independent Haar distributed
unitary matrices. Then almost surely the matrices `U N i * B N i * star (U N i)` converge in
moments, under the normalized traces, to the family `s`. The same holds for a pair
`(A N, U N * B N * star (U N))` in which the first matrix is not conjugated, and a given freely
independent pair `s`.

Convergence in moments (`TauCeti.TendstoInMoments`) concerns words in the matrices themselves, not
in their adjoints; for Hermitian matrices these are all the star-moments. The matrices need not be
Hermitian, but without that assumption the results do not give convergence of the star-moments, and
hence not asymptotic freeness of the star-algebras which the matrices generate.

The sizes `card (n N)` are arbitrary as long as `∑ (card (n N))⁻²` is finite; this includes
`n N = Fin (N + 1)`. The coupling of the unitaries for different `N` is arbitrary.

By `TauCeti.IsFreelyIndependentElements.tendstoInMoments` it is enough that the normalized trace of
every alternating product of centred powers of the conjugates tends to zero. Its mean square is
`O((card (n N))⁻²)` by `TauCeti.exists_integral_norm_sq_normalized_trace_conjWord_le`. This is
summable, so the Borel–Cantelli lemma applies, and there are countably many such products.

## Main results

* `TauCeti.ae_tendstoInMoments_haar_conj_of_iIndepFun`: almost sure asymptotic freeness of a
  countable family of conjugates by independent Haar unitaries.
* `TauCeti.ae_tendstoInMoments_haar_conj`: almost sure asymptotic freeness of a deterministic matrix
  and a Haar conjugate of another one.

## References

* D. V. Voiculescu, *Limit laws for random matrices and free products*, Invent. Math. 104 (1991),
  201–220.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Theorem 5.4.10 and Corollary 5.4.11.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {ι : Type*}

section CentredLetters

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The word of letters `B i ^ k - (tr (B i ^ k) / n) • 1`, for the labels and exponents `(i, k)`
prescribed by `w`. -/
private noncomputable def centredLetters (B : ι → Matrix n n ℂ) (w : List (ι × ℕ)) :
    List (ι × Matrix n n ℂ) :=
  w.map fun x ↦ (x.1, B x.1 ^ x.2 - normalizedTraceCLM (B x.1 ^ x.2) • 1)

private theorem trace_eq_zero_of_mem_centredLetters {B : ι → Matrix n n ℂ}
    {w : List (ι × ℕ)} {x : ι × Matrix n n ℂ} (hx : x ∈ centredLetters B w) :
    x.2.trace = 0 := by
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  exact trace_sub_normalizedTraceCLM_smul_one _

/-- The letters of `centredLetters B w` are bounded by twice the powers of a bound for `B`. -/
private theorem norm_le_of_mem_centredLetters [Nonempty n] {B : ι → Matrix n n ℂ} {D : ι → ℝ}
    (hB : ∀ i, ‖B i‖ ≤ D i) {w : List (ι × ℕ)} {x : ι × Matrix n n ℂ}
    (hx : x ∈ centredLetters B w) : ‖x.2‖ ≤ (w.map fun z ↦ 2 * D z.1 ^ z.2).sum := by
  have hD (i : ι) : 0 ≤ D i := (norm_nonneg _).trans (hB i)
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  refine le_trans ?_ (List.single_le_sum (fun y hy ↦ ?_) _ (List.mem_map_of_mem hz))
  · refine (norm_sub_normalizedTraceCLM_smul_one_le _).trans ?_
    gcongr
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hB z.1) _)
  · obtain ⟨z', -, rfl⟩ := List.mem_map.1 hy
    have := hD z'.1
    positivity

/-- The normalized trace of a power of a conjugate does not depend on the unitary. -/
private theorem normalizedTrace_conj_pow (U : unitaryGroup n ℂ) (B : Matrix n n ℂ) (k : ℕ) :
    ((Fintype.card n : ℂ)⁻¹ • traceLinearMap n ℂ ℂ)
        (((U : Matrix n n ℂ) * B * star (U : Matrix n n ℂ)) ^ k) =
      (Fintype.card n : ℂ)⁻¹ * (B ^ k).trace := by
  rw [← Unitary.conjStarAlgAut_apply (S := ℂ) U B, ← map_pow, LinearMap.smul_apply,
    traceLinearMap_apply, trace_conjStarAlgAut, smul_eq_mul]

/-- The value of a word of centred letters is the product of the centred powers of the
conjugates. -/
private theorem conjWord_centredLetters (U : ι → unitaryGroup n ℂ) (B : ι → Matrix n n ℂ)
    (w : List (ι × ℕ)) :
    conjWord U (centredLetters B w) = (w.map fun x ↦
      ((U x.1 : Matrix n n ℂ) * B x.1 * star (U x.1 : Matrix n n ℂ)) ^ x.2 -
        algebraMap ℂ _ (((Fintype.card n : ℂ)⁻¹ • traceLinearMap n ℂ ℂ)
          (((U x.1 : Matrix n n ℂ) * B x.1 * star (U x.1 : Matrix n n ℂ)) ^ x.2))).prod := by
  simp only [normalizedTrace_conj_pow]
  simp only [← Unitary.conjStarAlgAut_apply (S := ℂ), conjWord_def, centredLetters, List.map_map,
    normalizedTraceCLM_apply, Function.comp_def, map_sub, map_pow, map_smul, map_one,
    Algebra.algebraMap_eq_smul_one]

end CentredLetters

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Countable ι] {n : ℕ → Type*}
  [∀ N, Fintype (n N)] [∀ N, DecidableEq (n N)] [∀ N, Nonempty (n N)]
  {C : Type*} [Ring C] [Algebra ℂ C] {ψ : C →ₗ[ℂ] ℂ} {s : ι → C}

/-- Almost sure asymptotic freeness from a mean-square bound for the normalized traces of centred
alternating words. -/
private theorem ae_tendstoInMoments_conj_of_integral_le
    (hdim : Summable fun N ↦ ((Fintype.card (n N) : ℝ) ^ 2)⁻¹)
    {μ : ∀ N, Measure (ι → unitaryGroup (n N) ℂ)} [∀ N, IsProbabilityMeasure (μ N)]
    (hμ : ∀ (m : ℕ) (D : ℝ), ∃ K : ℝ, ∀ N (w : List (ι × Matrix (n N) (n N) ℂ)),
      w ≠ [] → w.length ≤ m → (w.map Prod.fst).IsChain (· ≠ ·) → (∀ x ∈ w, x.2.trace = 0) →
      (∀ x ∈ w, ‖x.2‖ ≤ D) →
      ∫ V, ‖(Fintype.card (n N) : ℂ)⁻¹ * (conjWord V w).trace‖ ^ 2 ∂μ N ≤
        K / Fintype.card (n N) ^ 2)
    {U : ∀ N, ι → Ω → unitaryGroup (n N) ℂ} (hU : ∀ N, HasLaw (fun ω i ↦ U N i ω) (μ N) P)
    {B : ∀ N, ι → Matrix (n N) (n N) ℂ} {D : ι → ℝ} (hB : ∀ N i, ‖B N i‖ ≤ D i)
    (hfree : IsFreelyIndependentElements ψ s) (hψ : ψ 1 = 1)
    (hlim : ∀ i k, Tendsto (fun N ↦ (Fintype.card (n N) : ℂ)⁻¹ * (B N i ^ k).trace) atTop
      (𝓝 (ψ (s i ^ k)))) :
    ∀ᵐ ω ∂P, TendstoInMoments (A := fun N ↦ Matrix (n N) (n N) ℂ)
      (fun N ↦ (Fintype.card (n N) : ℂ)⁻¹ • traceLinearMap (n N) ℂ ℂ)
      (fun N i ↦ (U N i ω : Matrix (n N) (n N) ℂ) * B N i * star (U N i ω : Matrix (n N) (n N) ℂ))
      atTop ψ s := by
  have hword (w : List (ι × ℕ)) (hne : w ≠ []) (hw : (w.map Prod.fst).IsChain (· ≠ ·)) :
      ∀ᵐ ω ∂P, Tendsto (fun N ↦ (Fintype.card (n N) : ℂ)⁻¹ *
        (conjWord (fun i ↦ U N i ω) (centredLetters (B N) w)).trace) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := hμ w.length (w.map fun z ↦ 2 * D z.1 ^ z.2).sum
    have hcont (N : ℕ) : Continuous fun V : ι → unitaryGroup (n N) ℂ ↦
        ‖(Fintype.card (n N) : ℂ)⁻¹ * (conjWord V (centredLetters (B N) w)).trace‖ ^ 2 :=
      (continuous_const.mul (continuous_conjWord _).matrix_trace).norm.pow 2
    have hint (N : ℕ) : Integrable (fun ω ↦ ‖(Fintype.card (n N) : ℂ)⁻¹ *
        (conjWord (fun i ↦ U N i ω) (centredLetters (B N) w)).trace‖ ^ 2) P :=
      (hU N).integrable_comp (hcont N).integrable_of_compactSpace
    have hle (N : ℕ) : ∫ ω, ‖(Fintype.card (n N) : ℂ)⁻¹ *
        (conjWord (fun i ↦ U N i ω) (centredLetters (B N) w)).trace‖ ^ 2 ∂P ≤
          K * ((Fintype.card (n N) : ℝ) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv]
      refine ((hU N).integral_comp (hcont N).aestronglyMeasurable).trans_le
        (hK N _ (by simpa [centredLetters] using hne) (by simp [centredLetters])
          (by simpa [centredLetters, Function.comp_def] using hw)
          (fun x ↦ trace_eq_zero_of_mem_centredLetters)
          fun x ↦ norm_le_of_mem_centredLetters (hB N))
    filter_upwards [ae_tendsto_div_of_summable_integral_sq_div (b := 1) hint
      (.of_nonneg_of_le (fun N ↦ by positivity) (fun N ↦ by simpa using hle N)
        (hdim.mul_left K))] with ω hω
    exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Pi.one_apply, div_one] using hω)
  filter_upwards [ae_all_iff.2 fun w ↦ ae_all_iff.2 fun hne ↦ ae_all_iff.2 (hword w hne)] with ω hω
  refine hfree.tendstoInMoments hψ ?_ (fun i k ↦ ?_) fun w hne hw ↦ ?_
  · simp
  · simpa only [normalizedTrace_conj_pow] using hlim i k
  · refine (hω w hne hw).congr fun N ↦ ?_
    rw [conjWord_centredLetters, LinearMap.smul_apply, traceLinearMap_apply, smul_eq_mul]

/-- **Independent Haar conjugates are asymptotically free, almost surely**
(Anderson–Guionnet–Zeitouni, Corollary 5.4.11 (i)). For each `N` let `U N i`, `i : ι`, be
independent Haar distributed unitary matrices of size `card (n N)`, where `ι` is countable and
`∑ (card (n N))⁻²` is finite, and let `B N i` be deterministic matrices, bounded in operator norm
uniformly in `N`. If the normalized trace moments of each `B N i` converge to the moments of `s i`,
for a freely independent family `s`, then almost surely the conjugates
`U N i * B N i * star (U N i)` converge in moments to `s` under the normalized traces. Nothing is
assumed about the joint law of the unitaries for different `N`.

The matrices need not be Hermitian. Without that assumption only the moments without adjoints are
shown to converge, not the star-moments, so this is weaker than asymptotic star-freeness. -/
theorem ae_tendstoInMoments_haar_conj_of_iIndepFun
    (hdim : Summable fun N ↦ ((Fintype.card (n N) : ℝ) ^ 2)⁻¹)
    {μ : ∀ N, ι → Measure (unitaryGroup (n N) ℂ)} [∀ N i, IsProbabilityMeasure (μ N i)]
    [∀ N i, (μ N i).IsMulLeftInvariant] {U : ∀ N, ι → Ω → unitaryGroup (n N) ℂ}
    (hindep : ∀ N, iIndepFun (U N) P) (hU : ∀ N i, HasLaw (U N i) (μ N i) P)
    {B : ∀ N, ι → Matrix (n N) (n N) ℂ} {D : ι → ℝ} (hB : ∀ N i, ‖B N i‖ ≤ D i)
    (hfree : IsFreelyIndependentElements ψ s) (hψ : ψ 1 = 1)
    (hlim : ∀ i k, Tendsto (fun N ↦ (Fintype.card (n N) : ℂ)⁻¹ * (B N i ^ k).trace) atTop
      (𝓝 (ψ (s i ^ k)))) :
    ∀ᵐ ω ∂P, TendstoInMoments (A := fun N ↦ Matrix (n N) (n N) ℂ)
      (fun N ↦ (Fintype.card (n N) : ℂ)⁻¹ • traceLinearMap (n N) ℂ ℂ)
      (fun N i ↦ (U N i ω : Matrix (n N) (n N) ℂ) * B N i * star (U N i ω : Matrix (n N) (n N) ℂ))
      atTop ψ s := by
  refine ae_tendstoInMoments_conj_of_integral_le hdim (fun m D ↦ ?_)
    (fun N ↦ (hindep N).hasLaw_infinitePi (hU N) (.of_eval fun i ↦ (hU N i).aemeasurable))
    hB hfree hψ hlim
  obtain ⟨K, hK⟩ := exists_integral_norm_sq_normalized_trace_conjWord_le (ι := ι) m D
  exact ⟨K, fun N ↦ hK _⟩

/-- The trace of a word in `(1, U)` has the same mean square as that of the word in two independent
unitaries: conjugating by the first of them does not change the trace. -/
private theorem integral_norm_sq_trace_conjWord_vecCons_one {n : Type*} [Fintype n]
    [DecidableEq n] (μ : Measure (unitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (c : ℂ) (w : List (Fin 2 × Matrix n n ℂ)) :
    ∫ V, ‖c * (conjWord V w).trace‖ ^ 2 ∂(μ.map fun U ↦ ![1, U]) =
      ∫ V, ‖c * (conjWord V w).trace‖ ^ 2 ∂(Measure.pi fun _ : Fin 2 ↦ μ) := by
  have hcont : Continuous fun V : Fin 2 → unitaryGroup n ℂ ↦ ‖c * (conjWord V w).trace‖ ^ 2 :=
    (continuous_const.mul (continuous_conjWord _).matrix_trace).norm.pow 2
  have hinv (p : unitaryGroup n ℂ × unitaryGroup n ℂ) :
      (conjWord ![p.1, p.1 * p.2] w).trace = (conjWord ![1, p.2] w).trace := by
    rw [← trace_conjWord_mul_left p.1 ![1, p.2]]
    congr! with i
    fin_cases i <;> simp
  rw [integral_map (by fun_prop) hcont.aestronglyMeasurable,
    ← ((measurePreserving_finTwoArrow μ).symm _).integral_comp']
  -- The inverse of `finTwoArrow` sends `p` to `![p.1, p.2]`.
  simp only [MeasurableEquiv.finTwoArrow_symm_apply, Matrix.empty_eq finZeroElim,
    Matrix.Fin.cons_vecEmpty, Matrix.Fin.cons_vecCons]
  refine Eq.trans ?_ ((measurePreserving_prod_mul μ μ).hasLaw.integral_comp
    (f := fun p ↦ ‖c * (conjWord ![p.1, p.2] w).trace‖ ^ 2)
    (hcont.comp (by fun_prop)).aestronglyMeasurable)
  simp only [hinv, Function.comp_def]
  rw [integral_fun_snd (μ := μ) fun U ↦ ‖c * (conjWord ![1, U] w).trace‖ ^ 2, probReal_univ,
    one_smul]

/-- **A deterministic matrix and a Haar conjugate are asymptotically free, almost surely**
(Anderson–Guionnet–Zeitouni, Theorem 5.4.10 and Corollary 5.4.11 (i), for two matrices). Let `U N`
be Haar distributed unitary matrices of size `card (n N)`, where `∑ (card (n N))⁻²` is finite, and
let `A N`, `B N` be deterministic matrices of uniformly bounded operator norm. If the normalized
trace moments of `A N` and of `B N` converge to the moments of `s 0` and `s 1`, for a freely
independent pair `s`, then almost surely the pair `(A N, U N * B N * star (U N))` converges in
moments to `s` under the normalized traces. Nothing is assumed about the joint law of the unitaries
for different `N`.

The matrices need not be Hermitian. Without that assumption only the moments without adjoints are
shown to converge, not the star-moments, so this is weaker than asymptotic star-freeness. -/
theorem ae_tendstoInMoments_haar_conj
    (hdim : Summable fun N ↦ ((Fintype.card (n N) : ℝ) ^ 2)⁻¹)
    {μ : ∀ N, Measure (unitaryGroup (n N) ℂ)} [∀ N, IsProbabilityMeasure (μ N)]
    [∀ N, (μ N).IsMulLeftInvariant]
    {U : ∀ N, Ω → unitaryGroup (n N) ℂ} (hU : ∀ N, HasLaw (U N) (μ N) P)
    {A B : ∀ N, Matrix (n N) (n N) ℂ} {D : ℝ} (hA : ∀ N, ‖A N‖ ≤ D) (hB : ∀ N, ‖B N‖ ≤ D)
    {s : Fin 2 → C} (hfree : IsFreelyIndependentElements ψ s)
    (hlimA : ∀ k, Tendsto (fun N ↦ (Fintype.card (n N) : ℂ)⁻¹ * (A N ^ k).trace) atTop
      (𝓝 (ψ (s 0 ^ k))))
    (hlimB : ∀ k, Tendsto (fun N ↦ (Fintype.card (n N) : ℂ)⁻¹ * (B N ^ k).trace) atTop
      (𝓝 (ψ (s 1 ^ k)))) :
    ∀ᵐ ω ∂P, TendstoInMoments (A := fun N ↦ Matrix (n N) (n N) ℂ)
      (fun N ↦ (Fintype.card (n N) : ℂ)⁻¹ • traceLinearMap (n N) ℂ ℂ)
      (fun N ↦ ![A N, (U N ω : Matrix (n N) (n N) ℂ) * B N * star (U N ω : Matrix (n N) (n N) ℂ)])
      atTop ψ s := by
  -- The zeroth moment of `A N` is `1`, so `ψ` is unital.
  have hψ : ψ 1 = 1 := by
    rw [← pow_zero (s 0)]
    exact tendsto_nhds_unique (hlimA 0) (by simp)
  have hmeas (N : ℕ) : Measurable fun U : unitaryGroup (n N) ℂ ↦ ![1, U] := by fun_prop
  have h := ae_tendstoInMoments_conj_of_integral_le (P := P)
    (μ := fun N ↦ (μ N).map fun U ↦ ![1, U])
    (U := fun N ↦ ![fun _ ↦ 1, U N]) (B := fun N ↦ ![A N, B N]) (D := fun _ ↦ D) hdim
    (fun m D ↦ ?_) (fun N ↦ ?_) (fun N ↦ Fin.forall_fin_two.2 ⟨hA N, hB N⟩) hfree hψ
    (Fin.forall_fin_two.2 ⟨hlimA, hlimB⟩)
  · filter_upwards [h] with ω hω
    convert hω using 4 with N i
    fin_cases i <;> simp
  · obtain ⟨K, hK⟩ := exists_integral_norm_sq_normalized_trace_conjWord_le (ι := Fin 2) m D
    refine ⟨K, fun N w hne hlen hw htrace hnorm ↦ ?_⟩
    rw [integral_norm_sq_trace_conjWord_vecCons_one]
    exact hK _ w hne hlen hw htrace hnorm
  · refine .congr (HasLaw.fun_comp ⟨(hmeas N).aemeasurable, rfl⟩ (hU N)) (.of_forall fun ω ↦ ?_)
    ext1 i
    fin_cases i <;> rfl

end TauCeti
