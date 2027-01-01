/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry

import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.Distributions.Steinhaus.Affine
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.FinTwo
import TauCeti.Probability.Independence.PhaseContraction
import TauCeti.Probability.IndependentSeries.ExtendedMoment

/-!
# The complex contraction principle at every exponent

Let `Z i` be finitely many independent random vectors in a complex normed space whose laws are
invariant under multiplication by every complex number of modulus one
(`TauCeti.SymmetricLaw ℂ`). If `‖a i‖ ≤ ‖b i‖` for all `i`, then

  `‖∑ i, a i • Z i‖ₚ ≤ ‖∑ i, b i • Z i‖ₚ`

for every exponent `p`, including `0 < p < 1`, with constant one. In particular, deleting
complex-symmetric terms from an independent sum does not increase its `Lᵖ` norm, and a random norm
with a complex-symmetric coefficient law is monotone in the modulus of each weight.

For `1 ≤ p ≤ ∞` the contraction principle is a convexity statement, and it holds over the real
numbers as well. Below one it is special to complex scalars. For independent real signs `r₁, r₂`,
deleting `r₂` turns `‖r₁ + r₂‖ₚ = 2 ^ (1 - 1 / p)` into `‖r₁‖ₚ = 1`, so that the constant one fails
for `p < 1`. For a uniform phase `z` and vectors `x, y`, the function
`c ↦ ‖x + c • y‖ ^ p` is subharmonic for every `p > 0`. Hence its circular means, the
`p`-th moments of `x + (c * z) • y`, are nondecreasing in `‖c‖`. Since a phase can be
inserted in one summand without changing the norm of the sum, integrating this inequality over the
remaining summands changes the coefficients one at a time.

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
* `ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_le_of_subset_complex`: deletion of terms from a
  finite independent sum.
* `ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_le_of_tendstoInMeasure_complex`: a finite subsum
  of an independent series is bounded by the limit in measure of the series.
* `MeasureTheory.Measure.lawNorm_smul_mono_complex`: monotonicity of random norms in the moduli of
  the weights.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, Springer, 2017, §6.1, pp. 5–10, for `1 ≤ p ≤ ∞`, and
  the proof of Theorem 6.6.5, pp. 50–51, for the use of subharmonicity.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open TauCeti (SymmetricLaw symmetricLaw_iff)
open TauCeti.Probability (partialSum partialSum_apply phaseLaw ae_norm_eq_one_phaseLaw)
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure Ω}

/-- If multiplying `c` by a phase does not change the norm of `Y + c • N`, then this norm is
nondecreasing in `‖c‖`. No independence is needed. -/
private theorem eLpNorm_add_smul_mono_of_phase_invariant [SFinite μ] {Y N : Ω → E}
    (hY : AEStronglyMeasurable Y μ) (hN : AEStronglyMeasurable N μ) {p : ℝ≥0∞}
    (hphase : ∀ c z : ℂ, ‖z‖ = 1 →
      eLpNorm (fun ω ↦ Y ω + z • c • N ω) p μ = eLpNorm (fun ω ↦ Y ω + c • N ω) p μ)
    {a b : ℂ} (hab : ‖a‖ ≤ ‖b‖) :
    eLpNorm (fun ω ↦ Y ω + a • N ω) p μ ≤ eLpNorm (fun ω ↦ Y ω + b • N ω) p μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hm : AEStronglyMeasurable (fun ω ↦ Y ω + a • N ω) μ := hY.add (hN.const_smul a)
    rw [eLpNorm_exponent_zero hm]
    exact zero_le
  have hF (c : ℂ) : AEStronglyMeasurable (fun q : ℂ × Ω ↦ Y q.2 + q.1 • c • N q.2)
      (phaseLaw.prod μ) :=
    hY.comp_snd.add (measurable_fst.aestronglyMeasurable.smul (hN.const_smul c).comp_snd)
  -- Averaging over the phase of `c` does not change the norm.
  have havg (c : ℂ) : eLpNorm (fun ω ↦ Y ω + c • N ω) p μ =
      eLpNorm (fun ω ↦ eLpNorm (fun z : ℂ ↦ Y ω + z • c • N ω) p phaseLaw) p μ := by
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left (hF c),
      TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (hF c),
      eLpNorm_congr_ae (ae_norm_eq_one_phaseLaw.mono fun z hz ↦ hphase c z hz)]
    simpa using (eLpNorm_const (eLpNorm (fun ω ↦ Y ω + c • N ω) p μ) hp
      (IsProbabilityMeasure.ne_zero phaseLaw)).symm
  obtain ⟨c, hc, rfl⟩ : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * b = a := by
    by_cases hb : b = 0
    · exact ⟨0, by simp, by simpa [hb, eq_comm] using hab⟩
    · exact ⟨a / b, by simpa using div_le_one_of_le₀ hab (norm_nonneg _), div_mul_cancel₀ a hb⟩
  rw [havg, havg]
  refine eLpNorm_mono_eNorm (hF (c * b)).eLpNorm_prod_left fun ω ↦ ?_
  simpa [smul_smul, mul_assoc, mul_left_comm c] using
    TauCeti.Probability.eLpNorm_add_mul_smul_phaseLaw_natCast_mul_le one_ne_zero (c := c)
      (by simpa using pow_le_one₀ (n := 2) (norm_nonneg _) hc) p (Y ω) (b • N ω)

/-- Separate the term at `j` from a linear combination whose coefficient there is `c`. -/
private theorem sum_update_smul [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (j : ι) (c : ℂ)
    (x : ι → E) :
    ∑ i, Function.update d j c i • x i = ∑ i ∈ Finset.univ.erase j, d i • x i + c • x j := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

variable [MeasurableSpace E] [BorelSpace E]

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
  refine eLpNorm_add_smul_mono_of_phase_invariant hY hN (fun c z hz ↦ ?_) hab
  have hi : iIndepFun ![Y, c • N] μ :=
    TauCeti.Probability.iIndepFun_fin_two_iff.2 (h.comp measurable_id (measurable_const_smul c))
  have hsymm (i : Fin 2) (hi0 : i ≠ 0) (w : ℂ) (hw : ‖w‖ = 1) :
      IdentDistrib (fun ω ↦ w • ![Y, c • N] i ω) (![Y, c • N] i) μ μ := by
    obtain rfl := Fin.eq_one_of_ne_zero i hi0
    simpa [Function.comp_def, Pi.smul_def, smul_comm w c] using
      (symmetricLaw_iff.1 hs w hw).comp (measurable_const_smul c)
  simpa [Fin.sum_univ_two] using hi.eLpNorm_sum_smul_eq_of_phase_invariant_except_one
    (by simp [Fin.forall_fin_two, hY, hN.const_smul c]) 0 hsymm (u := ![1, z])
    (by simp [Fin.forall_fin_two, hz]) p

/-- Deleting independent complex-symmetric noise does not increase the `Lᵖ` norm, for every
exponent `p`. Neither summand is assumed to belong to `Lᵖ`. For noise that is only invariant under
negation, `ProbabilityTheory.IndepFun.eLpNorm_le_eLpNorm_add` needs `1 ≤ p`. -/
theorem IndepFun.eLpNorm_le_eLpNorm_add_complex [IsFiniteMeasure μ] {Y N : Ω → E}
    (h : IndepFun Y N μ) (hY : AEStronglyMeasurable Y μ) (hN : AEStronglyMeasurable N μ)
    (hs : SymmetricLaw ℂ N μ) (p : ℝ≥0∞) :
    eLpNorm Y p μ ≤ eLpNorm (Y + N) p μ := by
  simpa using h.eLpNorm_add_smul_mono_complex hY hN hs (a := 0) (b := 1) (by simp) p

namespace iIndepFun

/-- A linear combination of all but one of finitely many independent random vectors is independent
of the remaining one. Addition need not be measurable on the product of the target with itself. -/
private theorem indepFun_sum_erase_smul [Fintype ι] [DecidableEq ι] {Z : ι → Ω → E}
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (d : ι → ℂ) (j : ι) :
    IndepFun (fun ω ↦ ∑ i ∈ Finset.univ.erase j, d i • Z i ω) (Z j) μ := by
  have hm : AEMeasurable (fun ω (i : Finset.univ.erase j) ↦ Z i ω) μ :=
    .of_eval fun i ↦ (hZ i).aemeasurable
  have hu : Measurable fun (z : Finset.univ.erase j → E) (i : Finset.univ.erase j) ↦ d i • z i :=
    .of_eval fun i ↦ (measurable_pi_apply i).const_smul (d i)
  have hsum := ((((hasLaw_map hm).identDistrib HasLaw.id).comp hu).finsetSum Finset.univ
    fun i _ ↦ (hZ i).const_smul (d i)).aemeasurable_snd
  have h := (hi.indepFun_finset_of_aemeasurable (S := Finset.univ.erase j) (T := {j}) (by simp)
    (fun i _ ↦ (hZ i).aemeasurable) fun i _ ↦ (hZ i).aemeasurable).comp₀ hm
      (.of_eval fun i ↦ (hZ i).aemeasurable) hsum
      (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩).aemeasurable
  have heq : (fun ω ↦ ∑ i ∈ Finset.univ.erase j, d i • Z i ω) =
      fun ω ↦ ∑ i : Finset.univ.erase j, d i • Z i ω :=
    funext fun ω ↦ (Finset.sum_coe_sort (Finset.univ.erase j) fun i ↦ d i • Z i ω).symm
  rw [heq]
  exact h

/-- **The complex contraction principle at every exponent.** Let `Z i` be finitely many independent
random vectors in a complex normed space, and let `‖a i‖ ≤ ‖b i‖` for all `i`. If `Z i` has a law
invariant under multiplication by phases whenever `a i ≠ b i`, then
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
    have hmono := (hi.indepFun_sum_erase_smul hZ d j).eLpNorm_add_smul_mono_complex
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hZ i).const_smul (d i)) (hZ j) (hs j h)
      (hab j) p
    have hsplit (c : ℂ) : (fun ω ↦ ∑ i, Function.update d j c i • Z i ω) =
        (fun ω ↦ ∑ i ∈ Finset.univ.erase j, d i • Z i ω) + c • Z j :=
      funext fun ω ↦ sum_update_smul d j c fun i ↦ Z i ω
    rwa [← hsplit, ← hsplit, hself] at hmono

/-- **The complex contraction principle with one arbitrary summand.** Let `Z i` be finitely many
independent random vectors in a complex normed space, all but `Z j` with a law invariant under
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
        simp only [sum_update_smul]
        refine eLpNorm_add_smul_mono_of_phase_invariant
          (Y := fun ω ↦ ∑ i ∈ Finset.univ.erase j, a i • Z i ω)
          (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hZ i).const_smul (a i)) (hZ j)
          (fun c z hz ↦ ?_) (hab j)
        -- A phase at `j` amounts to the inverse phase at all the other summands.
        have h := (hi.comp _ fun i ↦ measurable_const_smul (Function.update a j c i))
          |>.eLpNorm_sum_smul_eq_of_phase_invariant_except_one
            (fun i ↦ (hZ i).const_smul (Function.update a j c i)) j
            (fun i hij w hw ↦ by
              simpa only [Function.comp_def, smul_comm w] using
                (symmetricLaw_iff.1 (hs i hij) w hw).comp
                  (measurable_const_smul (Function.update a j c i)))
            (u := Function.update 1 j z)
            (fun i ↦ by rcases eq_or_ne i j with rfl | hij <;> simp [*]) p
        simpa only [Function.comp_apply, smul_smul, ← Pi.mul_apply, ← Function.update_mul, one_mul,
          sum_update_smul] using h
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

/-- Let the partial sums of an independent series converge in measure. Every finite subsum that
retains all the terms whose law is not invariant under multiplication by phases has at most the `Lᵖ`
norm of the limit, for every exponent `p`. -/
theorem eLpNorm_finsetSum_le_of_tendstoInMeasure_complex {Z : ℕ → Ω → E} (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) {s : Finset ℕ}
    (hs : ∀ i ∉ s, SymmetricLaw ℂ (Z i) μ) {S : Ω → E}
    (hc : TendstoInMeasure μ (partialSum Z) atTop S) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ≤ eLpNorm S p μ := by
  refine ge_of_tendsto (hi.tendsto_eLpNorm_partialSum_of_tendstoInMeasure hZ hc p) ?_
  filter_upwards [eventually_ge_atTop (s.sup id).succ] with n hn
  simpa only [← partialSum_apply Z n] using
    (hi.restrict (Finset.range n)).eLpNorm_finsetSum_le_of_subset_complex (fun i _ ↦ hZ i)
      (fun i _ ↦ hs i) (s.subset_range_sup_succ.trans (Finset.range_mono hn)) p

end iIndepFun

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- For a coefficient law on `ℂ` invariant under multiplication by phases, the random norm of a
weighted tuple is monotone in the modulus of each weight, for every exponent `p`. For a
field-symmetric law on `ℝ` or `ℂ`, `MeasureTheory.Measure.lawNorm_smul_mono` needs `1 ≤ p`. -/
theorem lawNorm_smul_mono_complex {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {g : Measure ℂ} [IsProbabilityMeasure g] (hg : SymmetricLaw ℂ id g)
    {a b : ι → ℂ} (hab : ∀ i, ‖a i‖ ≤ ‖b i‖) (p : ℝ≥0∞) (x : ι → E) :
    lawNorm g p (a • x) ≤ lawNorm g p (b • x) := by
  borelize E
  have hi : iIndepFun (fun i (z : ι → ℂ) ↦ z i • x i) (Measure.pi fun _ : ι ↦ g) :=
    (iIndepFun_pi (X := fun _ (z : ℂ) ↦ z) fun _ ↦ aemeasurable_id).comp
      (fun i (c : ℂ) ↦ c • x i) fun _ ↦ by fun_prop
  have hs (i : ι) : SymmetricLaw ℂ (fun z : ι → ℂ ↦ z i • x i) (Measure.pi fun _ : ι ↦ g) := by
    refine symmetricLaw_iff.2 fun c hc ↦ ?_
    have h := symmetricLaw_iff.1 (SymmetricLaw.of_identDistrib
      ((measurePreserving_eval (fun _ : ι ↦ g) i).hasLaw.identDistrib
        (MeasurePreserving.id g).hasLaw) hg) c hc
    simpa only [Function.comp_def, smul_assoc] using h.comp (measurable_smul_const (x i))
  have heq (c : ι → ℂ) : (fun z : ι → ℂ ↦ ∑ i, z i • (c • x) i) =
      fun z ↦ ∑ i, c i • z i • x i :=
    funext fun z ↦ Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply', smul_comm]
  rw [lawNorm_def, lawNorm_def, heq, heq]
  exact hi.eLpNorm_sum_smul_mono_complex
    (fun i ↦ (by fun_prop : Continuous fun z : ι → ℂ ↦ z i • x i).aestronglyMeasurable)
    (fun i _ ↦ hs i) hab p

end MeasureTheory.Measure
