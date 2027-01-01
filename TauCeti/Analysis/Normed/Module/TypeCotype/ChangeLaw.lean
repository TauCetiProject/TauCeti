/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Coefficients
import TauCeti.Probability.Process.JohnNirenberg.UnitSum
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Changing a symmetric coefficient law at finite cotype

Let `u` be the unit probability law (signs or phases), and suppose that `E` has `u`-cotype
`q`. A symmetric coefficient law `ν` with a finite moment of order `r > q` gives a random
norm bounded by the unit random norm at every moment `0 < p ≤ r`. The bound is uniform
over all finite tuples. Applied to a space and its dual at conjugate moments, this gives
the two comparisons needed to change the law of the first-order projection.

The estimate uses the function-coefficient inequality
`TauCeti.TypeCotype.eLpNorm_lawNorm_smul_le` on the coordinate functions of the product
law. Only the unit sums need moment comparison, so the estimate also applies when the
higher moments of `ν` are infinite. For the reverse comparison at `p ≥ 1` see
`MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le`.

If `ν` has finite moments of all orders, some finite cotype suffices, and the exponents on the two
sides are arbitrary: `p ≠ ∞` for `ν` and `s ≠ 0` for the unit law
(`TauCeti.TypeCotype.exists_lawNorm_le_mul_lawNorm`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§7.2 and 7.4, pp. 79–84 and 121–123.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν u : Measure 𝕜} [IsProbabilityMeasure ν] [IsProbabilityMeasure u]

/-- At unit cotype `q ≥ 1` with constant `C`, a symmetric law of finite `r`-moment,
`q < r`, is dominated at each moment `p ≤ r` by the unit law at moment `q`. The multiplier
uses only a change of unit moments from `q` to `p`, the Lorentz embedding constant and
the `r`-norm of the scalar coefficient. The inequality also holds for infinite `r`-norm. -/
theorem lawNorm_le_mul_of_cot_le_of_momentBound {ι : Type*} [Fintype ι]
    (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u) {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r)
    {C : ℝ≥0} (hC : cot E u (.ofReal q) (.ofReal q) ≤ C)
    {p : ℝ≥0∞} (hp : p ≤ .ofReal r) {K : ℝ≥0} (hK : MomentBound u E p (.ofReal q) K)
    (x : ι → E) :
    lawNorm ν p x ≤ K * ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) *
      C * eLpNorm id (.ofReal r) ν * lawNorm u (.ofReal q) x := by
  let P := Measure.pi fun _ : ι ↦ ν
  have heval (i : ι) : eLpNorm (fun z : ι → 𝕜 ↦ z i) (.ofReal r) P = eLpNorm id (.ofReal r) ν :=
    eLpNorm_comp_measurePreserving aestronglyMeasurable_id (measurePreserving_eval _ i)
  rw [lawNorm_eq_eLpNorm_lawNorm_smul hν hu.ae_norm_eq_one x]
  calc
    _ ≤ K * eLpNorm (fun z : ι → 𝕜 ↦ lawNorm u (.ofReal q) (fun i ↦ z i • x i)) p P := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (measurable_lawNorm_smul x).aestronglyMeasurable
        (.of_forall fun z ↦ ?_) _
      simpa only [eNorm_eq_self, lawNorm_def] using hK.eLpNorm_sum_smul_le (fun i ↦ z i • x i)
    _ ≤ K * (ENNReal.ofReal (q ^ (1 / q) * lorentzEmbeddingConstant q r) * C *
        lawNorm u (.ofReal q) x * eLpNorm id (.ofReal r) ν) := by
      refine mul_le_mul' le_rfl ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans ?_)
      refine (eLpNorm_lawNorm_smul_le hu.symmetricLaw (hu.ae_norm_eq_one.mono fun _ h ↦ h.le)
        hq hqr hC (fun i (z : ι → 𝕜) ↦ z i) x).trans ?_
      exact mul_le_mul' le_rfl (iSup_le fun i ↦ (heval i).le)
    _ = _ := by ac_rfl

/-- **Uniform change of law at finite cotype.** If the unit cotype constant at `q ≥ 1`
is finite, a single finite scalar moment `r > q` of a symmetric law suffices to compare its
random sums to unit sums at any fixed moment `p ≤ r`. The multiplier is independent of
the length and of the vectors. No normalization or nondegeneracy of the law is required. -/
theorem exists_lawNorm_le_mul_of_cot_lt_top (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hC : cot E u q q < ∞) {r : ℝ} (hqr : q < .ofReal r)
    (hr : MemLp id (.ofReal r) ν) {p : ℝ≥0∞} (hpr : p ≤ .ofReal r) :
    ∃ A : ℝ≥0, ∀ {ι : Type*} [Fintype ι] (x : ι → E), lawNorm ν p x ≤ A * lawNorm u p x := by
  rcases eq_or_ne p 0 with rfl | hp
  · refine ⟨0, ?_⟩
    intro ι _ x
    rw [lawNorm_def ν, eLpNorm_exponent_zero (aestronglyMeasurable_id.sum_smul_pi x)]
    exact zero_le
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, q = .ofReal a :=
    ⟨q.toReal, (ENNReal.ofReal_toReal (hqr.trans ENNReal.ofReal_lt_top).ne).symm⟩
  have ha := ENNReal.one_le_ofReal.mp hq
  have har := (ENNReal.ofReal_lt_ofReal_iff'.mp hqr).1
  have hp' := (hpr.trans_lt ENNReal.ofReal_lt_top).ne
  have hK := hu.momentBound_mul_div (E := E) ha har.le
  let B := ENNReal.ofReal (4 * Real.exp 1 * (r / a)) *
    ENNReal.ofReal (a ^ (1 / a) * lorentzEmbeddingConstant a r) *
    cot E u (.ofReal a) (.ofReal a) * eLpNorm id (.ofReal r) ν
  let D := ENNReal.LpAddConst p * ENNReal.ofReal (johnNirenbergFactor a p.toReal)
  have hBD : B * D ≠ ∞ := by
    have hadd := ENNReal.LpAddConst_lt_top p
    have hm := hr.eLpNorm_ne_top
    unfold B D
    finiteness
  refine ⟨(B * D).toNNReal, ?_⟩
  intro ι _ x
  rw [ENNReal.coe_toNNReal hBD, mul_assoc]
  have h₁ : lawNorm ν (.ofReal r) x ≤ B * lawNorm u (.ofReal a) x := by
    simpa only [B, ENNReal.ofNNReal_toNNReal, ENNReal.coe_toNNReal hC.ne] using
      lawNorm_le_mul_of_cot_le_of_momentBound hν hu ha har (ENNReal.coe_toNNReal hC.ne).ge
        le_rfl hK x
  refine (lawNorm_mono_exponent hpr x).trans (h₁.trans (mul_le_mul' le_rfl ?_))
  simpa only [D, ENNReal.ofReal_toReal hp'] using
    hu.lawNorm_le_LpAddConst_mul_johnNirenbergFactor_mul (zero_lt_one.trans_le ha)
      (ENNReal.toReal_pos hp hp') x

/-- At finite cotype, random sums with a symmetric law with all moments are dominated by unit sums,
at exponents `p ≠ ∞` for the symmetric law and `s ≠ 0` for the unit law. -/
theorem exists_lawNorm_le_mul_lawNorm (hν : SymmetricLaw 𝕜 id ν)
    (hm : ∀ r : ℝ≥0∞, r ≠ ∞ → MemLp id r ν) (hu : IsUnitLaw u)
    (hE : ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E u q q < ∞) {p s : ℝ≥0∞} (hp : p ≠ ∞) (hs : s ≠ 0) :
    ∃ A : ℝ≥0, ∀ {ι : Type*} [Fintype ι] (x : ι → E), lawNorm ν p x ≤ A * lawNorm u s x := by
  obtain ⟨q, hq₂, hq, hC⟩ := hE
  obtain ⟨r, -, hr, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 (max_lt hq hp.lt_top)
  obtain ⟨A, hA⟩ := exists_lawNorm_le_mul_of_cot_lt_top hν hu (one_le_two.trans hq₂) hC
    ((le_max_left q p).trans_lt hr) (hm _ ENNReal.ofReal_ne_top) ((le_max_right q p).trans hr.le)
  obtain ⟨K, hK⟩ := hu.exists_momentBound (E := E) hp hs
  refine ⟨A * K, fun {_} _ x ↦ (hA x).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  simpa only [lawNorm_def] using hK.eLpNorm_sum_smul_le x

end TauCeti.TypeCotype
