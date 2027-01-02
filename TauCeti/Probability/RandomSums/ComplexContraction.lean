/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry

import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Distributions.Steinhaus.Affine
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.FinTwo
import TauCeti.Probability.Independence.PhaseContraction
import TauCeti.Probability.IndependentSeries.ExtendedMoment

/-!
# The complex contraction principle at every exponent

Let `Z i` be finitely many independent random vectors in a complex seminormed space whose laws are
invariant under multiplication by every complex number of modulus one
(`TauCeti.SymmetricLaw ℂ`). If `‖a i‖ ≤ ‖b i‖` for all `i`, then

  `‖∑ i, a i • Z i‖ₚ ≤ ‖∑ i, b i • Z i‖ₚ`

for every exponent `p`, including `0 < p < 1`, with constant one. In particular, deleting
complex-symmetric terms from an independent sum does not increase its `Lᵖ` norm, and a random norm
with a complex-symmetric coefficient law is monotone in the modulus of each weight.
The contraction principle also holds for independent series whose partial sums converge in measure.

For `1 ≤ p ≤ ∞` the contraction principle is a convexity statement, and it holds over the real
numbers as well. For `0 < p < 1` it is special to complex scalars. For independent real signs
`r₁, r₂` and such `p`, deleting `r₂` turns `‖r₁ + r₂‖ₚ = 2 ^ (1 - 1 / p) < 1` into `‖r₁‖ₚ = 1`, so
that the constant one fails. For a uniform phase `z` and vectors `x, y`, the function
`c ↦ ‖x + c • y‖ ^ p` is subharmonic for every `p > 0`. Hence its circular means, the
`p`-th moments of `x + (c * z) • y`, are nondecreasing in `‖c‖`. Since a phase can be
inserted in one summand without changing the norm of the sum, integrating this inequality over the
remaining summands
(`MeasureTheory.AEStronglyMeasurable.eLpNorm_add_smul_mono_of_phase_invariant`) changes the
coefficients one at a time.

No moment, completeness or separability is assumed, and both sides may be infinite. Only the
summands whose coefficients change need a symmetric law
(`ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_mono_complex`). Alternatively, one summand may have
any law if all the others are symmetric
(`ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_mono_complex_of_ne`).

## Main results

* `ProbabilityTheory.IndepFun.eLpNorm_add_smul_mono_complex`: for independent `Y` and `N` with `N`
  complex-symmetric, `‖Y + c • N‖ₚ` is nondecreasing in `‖c‖`.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_mono_complex`: the contraction principle for
  finite independent sums.
* `ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_le_of_subset_complex`: deletion of
  complex-symmetric terms from a finite independent sum.
* `ProbabilityTheory.iIndepFun.eLpNorm_le_of_tendstoInMeasure_smul_complex`: the contraction
  principle for independent series whose partial sums converge in measure.
* `ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_le_of_tendstoInMeasure_complex`: if an independent
  series converges in measure, then the `Lᵖ` norm of a finite subsum is at most that of the limit,
  provided that every omitted term is complex-symmetric.
* `MeasureTheory.Measure.lawNorm_smul_mono_complex`: monotonicity of random norms in the moduli of
  the weights.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, Springer, 2017, §6.1, pp. 5–10, for `1 ≤ p ≤ ∞`, and
  the proof of Theorem 6.6.5, pp. 50–51, for the use of subharmonicity.
* The product-law argument for random norms follows
  `MeasureTheory.Measure.lawNorm_smul_le_of_forall_norm_le` in
  `TauCeti.Probability.RandomSums.UnitRandomization`.
* The proofs for series follow the sign-symmetric deletion estimates in
  `TauCeti.Probability.RandomSums.Deletion`: the passage to the limit is that of
  `ProbabilityTheory.iIndepFun.eLpNorm_le_LpAddConst_mul_of_tendstoInMeasure_indicator`, and the
  case of a finite subsum is derived from it as in
  `ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_le_LpAddConst_mul_of_tendstoInMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open TauCeti (SymmetricLaw symmetricLaw_iff)
open TauCeti.Probability (aestronglyMeasurable_partialSum partialSum partialSum_apply
  partialSum_eq_sum_fin_val)
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure Ω}

/-- If multiplying the coefficient at `j` by a phase never changes the norm of a linear combination,
then this norm is nondecreasing in the modulus of that coefficient. -/
private theorem eLpNorm_sum_update_smul_mono [SFinite μ] [Fintype ι] [DecidableEq ι]
    {Z : ι → Ω → E} (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (d : ι → ℂ) (j : ι) {p : ℝ≥0∞}
    (hphase : ∀ c z : ℂ, ‖z‖ = 1 →
      eLpNorm (fun ω ↦ ∑ i, Function.update d j (z * c) i • Z i ω) p μ =
        eLpNorm (fun ω ↦ ∑ i, Function.update d j c i • Z i ω) p μ)
    {a b : ℂ} (hab : ‖a‖ ≤ ‖b‖) :
    eLpNorm (fun ω ↦ ∑ i, Function.update d j a i • Z i ω) p μ ≤
      eLpNorm (fun ω ↦ ∑ i, Function.update d j b i • Z i ω) p μ := by
  have hsplit (c : ℂ) (ω : Ω) : ∑ i, Function.update d j c i • Z i ω =
      ∑ i ∈ Finset.univ \ {j}, d i • Z i ω + c • Z j ω := by
    rw [add_comm, ← Finset.sum_update_of_mem (Finset.mem_univ j)]
    exact Finset.sum_congr rfl fun i _ ↦ Function.apply_update (fun i (c : ℂ) ↦ c • Z i ω) d j c i
  simp only [hsplit] at hphase ⊢
  exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hZ i).const_smul (d i))
    |>.eLpNorm_add_smul_mono_of_phase_invariant (hZ j) hphase hab

variable [MeasurableSpace E] [OpensMeasurableSpace E]

namespace iIndepFun

/-- **The complex contraction principle at every exponent.** Let `Z i` be finitely many independent
random vectors in a complex seminormed space, and let `‖a i‖ ≤ ‖b i‖` for all `i`. If `Z i` has a
law invariant under multiplication by phases whenever `a i ≠ b i`, then
`‖∑ i, a i • Z i‖ₚ ≤ ‖∑ i, b i • Z i‖ₚ` for every `p`, including `0 < p < 1`. -/
theorem eLpNorm_sum_smul_mono_complex [Fintype ι] {Z : ι → Ω → E} (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) {a b : ι → ℂ}
    (hs : ∀ i, a i ≠ b i → SymmetricLaw ℂ (Z i) μ) (hab : ∀ i, ‖a i‖ ≤ ‖b i‖) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ ≤ eLpNorm (fun ω ↦ ∑ i, b i • Z i ω) p μ := by
  classical
  have := hi.isProbabilityMeasure
  -- Replace the coefficients one at a time.
  suffices H : ∀ s : Finset ι, eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ ≤
      eLpNorm (fun ω ↦ ∑ i, s.piecewise b a i • Z i ω) p μ by
    simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    refine ih.trans ?_
    rw [Finset.piecewise_insert]
    set d := s.piecewise b a
    have hself : Function.update d j (a j) = d := by
      rw [← s.piecewise_eq_of_notMem b a hj, Function.update_eq_self]
    rcases eq_or_ne (a j) (b j) with h | h
    · rw [← h, hself]
    -- Only the coefficient at `j` changes, and the law of `Z j` is invariant under phases.
    have hmono := eLpNorm_sum_update_smul_mono hZ d j (p := p) (fun c z hz ↦
      hi.eLpNorm_sum_smul_eq_of_forall_norm_eq hZ
        (fun i hne ↦ by
          have hij : i = j := by_contra fun hij ↦ hne (by simp [hij])
          rw [hij]
          exact symmetricLaw_iff.1 (hs j h))
        (fun i ↦ by by_cases hij : i = j <;> simp [hij, hz]) p) (hab j)
    rwa [hself] at hmono

/-- **The complex contraction principle with one arbitrary summand.** Let `Z i` be finitely many
independent random vectors in a complex seminormed space, all but `Z j` with a law invariant under
multiplication by phases. If `‖a i‖ ≤ ‖b i‖` for all `i`, including `i = j`, then
`‖∑ i, a i • Z i‖ₚ ≤ ‖∑ i, b i • Z i‖ₚ` for every `p`, including `0 < p < 1`. -/
theorem eLpNorm_sum_smul_mono_complex_of_ne [Fintype ι] {Z : ι → Ω → E} (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι) (hs : ∀ i, i ≠ j → SymmetricLaw ℂ (Z i) μ)
    {a b : ι → ℂ} (hab : ∀ i, ‖a i‖ ≤ ‖b i‖) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ ≤ eLpNorm (fun ω ↦ ∑ i, b i • Z i ω) p μ := by
  classical
  have := hi.isProbabilityMeasure
  calc eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ
      = eLpNorm (fun ω ↦ ∑ i, Function.update a j (a j) i • Z i ω) p μ := by
        rw [Function.update_eq_self]
    _ ≤ eLpNorm (fun ω ↦ ∑ i, Function.update a j (b j) i • Z i ω) p μ := by
        refine eLpNorm_sum_update_smul_mono hZ a j (fun c z hz ↦ ?_) (hab j)
        exact hi.eLpNorm_sum_smul_eq_of_phase_invariant_except_one hZ j
          (fun i hij ↦ symmetricLaw_iff.1 (hs i hij))
          (fun i ↦ by by_cases hij : i = j <;> simp [hij, hz]) p
    _ ≤ eLpNorm (fun ω ↦ ∑ i, b i • Z i ω) p μ :=
        hi.eLpNorm_sum_smul_mono_complex hZ
          (fun i h ↦ hs i fun hij ↦ h (by rw [hij, Function.update_self]))
          (fun i ↦ by rcases eq_or_ne i j with rfl | hij <;> simp [*]) p

/-- Deleting terms with a law invariant under multiplication by phases from a finite independent sum
does not increase its `Lᵖ` norm, for every exponent `p`. The retained terms may have any law, and
the larger sum may have infinite norm. -/
theorem eLpNorm_finsetSum_le_of_subset_complex {Z : ι → Ω → E} {s t : Finset ι}
    (hi : iIndepFun (t.restrict Z) μ) (hZ : ∀ i ∈ t, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i ∈ t, i ∉ s → SymmetricLaw ℂ (Z i) μ) (hst : s ⊆ t) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ≤ eLpNorm (fun ω ↦ ∑ i ∈ t, Z i ω) p μ := by
  classical
  have h := hi.eLpNorm_sum_smul_mono_complex (fun i ↦ hZ i i.property)
    (a := fun i ↦ if (i : ι) ∈ s then 1 else 0) (b := fun _ ↦ 1)
    (fun i hi ↦ hs i i.property fun h ↦ by simp [h] at hi) (fun i ↦ by split_ifs <;> simp) p
  have hsub (ω : Ω) : ∑ i : t, (if (i : ι) ∈ s then (1 : ℂ) else 0) • t.restrict Z i ω =
      ∑ i ∈ s, Z i ω := by
    simp only [Finset.restrict_def, ite_smul, one_smul, zero_smul]
    exact (Finset.sum_coe_sort t fun i ↦ if i ∈ s then Z i ω else 0).trans
      (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hst])
  have hall (ω : Ω) : ∑ i : t, (1 : ℂ) • t.restrict Z i ω = ∑ i ∈ t, Z i ω := by
    simp only [Finset.restrict_def, one_smul]
    exact Finset.sum_coe_sort t fun i ↦ Z i ω
  simpa only [hsub, hall] using h

/-- **The complex contraction principle for series.** Let `Z i` be independent random vectors in a
complex seminormed space, and let `‖a i‖ ≤ ‖b i‖` for all `i`. Suppose that the partial sums of
`∑ i, a i • Z i` and `∑ i, b i • Z i` converge in measure to `T` and `S`. If `Z i` has a law
invariant under multiplication by phases whenever `a i ≠ b i`, then `‖T‖ₚ ≤ ‖S‖ₚ` for every `p`,
including `0 < p < 1`. -/
theorem eLpNorm_le_of_tendstoInMeasure_smul_complex {Z : ℕ → Ω → E} (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) {a b : ℕ → ℂ}
    (hs : ∀ i, a i ≠ b i → SymmetricLaw ℂ (Z i) μ) (hab : ∀ i, ‖a i‖ ≤ ‖b i‖) {S T : Ω → E}
    (hT : TendstoInMeasure μ (partialSum fun i ω ↦ a i • Z i ω) atTop T)
    (hS : TendstoInMeasure μ (partialSum fun i ω ↦ b i • Z i ω) atTop S) (p : ℝ≥0∞) :
    eLpNorm T p μ ≤ eLpNorm S p μ := by
  have hlim : Tendsto (fun n ↦ eLpNorm (partialSum (fun i ω ↦ b i • Z i ω) n) p μ) atTop
      (𝓝 (eLpNorm S p μ)) := by
    -- Independence passes to the coarser Borel σ-algebra, which then replaces the given one.
    have hborel : @Measurable E E _ (borel E) id := measurable_id'' OpensMeasurableSpace.borel_le
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    have hiE : iIndepFun (fun i ω ↦ b i • Z i ω) μ :=
      hi.comp (fun i z ↦ b i • z) fun i ↦ (continuous_const_smul (b i)).measurable.comp hborel
    exact hiE.tendsto_eLpNorm_partialSum_of_tendstoInMeasure (fun i ↦ (hZ i).const_smul (b i)) hS p
  refine hT.eLpNorm_le_of_tendsto
    (.of_forall fun n ↦ aestronglyMeasurable_partialSum fun i _ ↦ (hZ i).const_smul (a i))
    (.of_forall fun n ↦ ?_) hlim
  simpa only [partialSum_eq_sum_fin_val] using
    (hi.precomp Fin.val_injective).eLpNorm_sum_smul_mono_complex (fun i : Fin n ↦ hZ i)
      (fun i ↦ hs i) (fun i ↦ hab i) p

/-- Let the partial sums of an independent series converge in measure. Every finite subsum that
retains all the terms whose law is not invariant under multiplication by phases has at most the `Lᵖ`
norm of the limit, for every exponent `p`. -/
theorem eLpNorm_finsetSum_le_of_tendstoInMeasure_complex {Z : ℕ → Ω → E} (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) {s : Finset ℕ}
    (hs : ∀ i ∉ s, SymmetricLaw ℂ (Z i) μ) {S : Ω → E}
    (hc : TendstoInMeasure μ (partialSum Z) atTop S) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ≤ eLpNorm S p μ := by
  refine hi.eLpNorm_le_of_tendstoInMeasure_smul_complex hZ
    (a := fun i ↦ if i ∈ s then 1 else 0) (b := fun _ ↦ 1)
    (fun i h ↦ hs i fun his ↦ by simp [his] at h) (fun i ↦ by split_ifs <;> simp)
    ((tendstoInMeasure_const _).congr' ?_ .rfl) (by simpa only [one_smul] using hc) p
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop s)] with n hn
  exact .of_forall fun ω ↦ by
    simp [partialSum_apply, Finset.sum_ite_mem, Finset.inter_eq_right.2 hn]

end iIndepFun

/-- **Contraction of independent complex-symmetric noise.** If `Y` and `N` are independent and the
law of `N` is invariant under multiplication by phases, then the `Lᵖ` norm of `Y + c • N` is
nondecreasing in `‖c‖`, for every exponent `p`. -/
theorem IndepFun.eLpNorm_add_smul_mono_complex [IsFiniteMeasure μ] {Y N : Ω → E}
    (h : IndepFun Y N μ) (hY : AEStronglyMeasurable Y μ) (hN : AEStronglyMeasurable N μ)
    (hs : SymmetricLaw ℂ N μ) {a b : ℂ} (hab : ‖a‖ ≤ ‖b‖) (p : ℝ≥0∞) :
    eLpNorm (Y + a • N) p μ ≤ eLpNorm (Y + b • N) p μ := by
  have := h.isZeroOrProbabilityMeasure
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  have hi : iIndepFun ![Y, N] μ := TauCeti.Probability.iIndepFun_fin_two_iff.2 h
  simpa [Fin.sum_univ_two, Pi.add_def, Pi.smul_def] using
    hi.eLpNorm_sum_smul_mono_complex (a := ![1, a]) (b := ![1, b])
      (by simp [Fin.forall_fin_two, hY, hN]) (by simp [Fin.forall_fin_two, hs])
      (by simp [Fin.forall_fin_two, hab]) p

/-- Deleting independent complex-symmetric noise does not increase the `Lᵖ` norm, for every
exponent `p`. Neither summand is assumed to belong to `Lᵖ`. For noise that is only invariant under
negation, `ProbabilityTheory.IndepFun.eLpNorm_le_eLpNorm_add` needs `1 ≤ p`. -/
theorem IndepFun.eLpNorm_le_eLpNorm_add_complex [IsFiniteMeasure μ] {Y N : Ω → E}
    (h : IndepFun Y N μ) (hY : AEStronglyMeasurable Y μ) (hN : AEStronglyMeasurable N μ)
    (hs : SymmetricLaw ℂ N μ) (p : ℝ≥0∞) :
    eLpNorm Y p μ ≤ eLpNorm (Y + N) p μ := by
  simpa using h.eLpNorm_add_smul_mono_complex hY hN hs (a := 0) (b := 1) (by simp) p

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- For a coefficient law on `ℂ` invariant under multiplication by phases, the random norm of a
weighted tuple is monotone in the modulus of each weight, for every exponent `p`. For a
field-symmetric law on `ℝ` or `ℂ`, `MeasureTheory.Measure.lawNorm_smul_mono` needs `1 ≤ p`. The
product-law argument is that of `MeasureTheory.Measure.lawNorm_smul_le_of_forall_norm_le`. -/
theorem lawNorm_smul_mono_complex {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {g : Measure ℂ} [IsProbabilityMeasure g] (hg : SymmetricLaw ℂ id g)
    {a b : ι → ℂ} (hab : ∀ i, ‖a i‖ ≤ ‖b i‖) (p : ℝ≥0∞) (x : ι → E) :
    lawNorm g p (a • x) ≤ lawNorm g p (b • x) := by
  borelize E
  rw [lawNorm_smul_eq_eLpNorm_sum_smul, lawNorm_smul_eq_eLpNorm_sum_smul]
  exact (iIndepFun_pi (X := fun i (z : ℂ) ↦ z • x i) fun i ↦
      (measurable_smul_const (x i)).aemeasurable)
    |>.eLpNorm_sum_smul_mono_complex
      (fun i ↦ (by fun_prop : Continuous fun z : ι → ℂ ↦ z i • x i).aestronglyMeasurable)
      (fun i _ ↦ (hg.eval_pi i).smul_const (x i)) hab p

end MeasureTheory.Measure
