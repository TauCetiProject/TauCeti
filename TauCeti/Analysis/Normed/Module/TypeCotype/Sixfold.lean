/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
import TauCeti.Analysis.Normed.Module.TypeCotype.Coefficients
import TauCeti.Analysis.Normed.Module.TypeCotype.LargerCotype
import TauCeti.Analysis.Normed.Module.TypeCotype.Symmetric
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Comparing a symmetric coefficient law with units at the same cotype exponent

Let `1 ≤ q`, let `ν` be a symmetric probability law with finite `6q`-moment `M`, and let `u` be
the unit probability law. If the `ν`-cotype constant at exponent and moment `q` is at most `C`,
then `lawNorm ν q x ≤ 24 C M² lawNorm u q x` for every finite tuple
(`TauCeti.TypeCotype.lawNorm_le_twentyFour_mul_of_sixfold`). Taking `C` optimal bounds the unit
cotype constant at `q` by `24 M²` times the square of the `ν`-cotype constant
(`TauCeti.TypeCotype.cot_le_twentyFour_mul_cot_sq_of_sixfold`). Thus, if moreover `M ≠ 0`, then
`ν`-cotype and unit cotype at this exponent and moment `q` are finite together
(`TauCeti.TypeCotype.cot_lt_top_iff_of_sixfold`). The implication from unit cotype to `ν`-cotype
uses only the `q`-th moment of `ν`, through `TauCeti.TypeCotype.eLpNorm_mul_cot_le_cot`.

The comparison is the case `t = 0` of `TauCeti.TypeCotype.lawNorm_le_add_excess_mul_of_sixfold`,
which charges the part of each coefficient modulus below a threshold `t` at cost `t` and only the
excess at the cotype cost. The intermediate estimate
`TauCeti.TypeCotype.eLpNorm_lawNorm_smul_le_of_sixfold` applies to arbitrary function
coefficients. It uses the Bochner space `L^q(u; E)`. Its coordinate generators absorb fresh unit
rotations without changing their norm, so the larger cotype exponent `2q` does not incur a
change-of-moment multiplier.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.2.8, pp. 82–83.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

private theorem sixfold_coefficient_factor_le {q : ℝ} (hq : 1 ≤ q) :
    (2 * q) ^ (1 / (2 * q)) * lorentzEmbeddingConstant (2 * q) (6 * q) ≤ 6 := by
  have hpow : (2 * q) ^ (1 / (2 * q)) ≤ 3 := by
    rw [Real.rpow_def_of_pos (by positivity)]
    refine (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
    rw [mul_one_div, div_le_one (by positivity)]
    exact Real.log_le_self (by positivity)
  have hL : lorentzEmbeddingConstant (2 * q) (6 * q) ≤ 2 := by
    refine (lorentzEmbeddingConstant_le (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * q) (1 / (2 * q))]

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν u : Measure 𝕜} [IsProbabilityMeasure ν] [IsProbabilityMeasure u] {q : ℝ}

/-- **Function coefficients under symmetric cotype.** Let `1 ≤ q`, let `ν` be a symmetric law
with finite `6q`-moment `M`, and let `C < ∞` bound the `ν`-cotype constant at exponent and moment
`q`. For functions `fᵢ` on any measure space, the outer `L^{6q}` norm of
`w ↦ lawNorm u q (fᵢ(w) xᵢ)ᵢ` is at most `24 C M · lawNorm u q x · supᵢ ‖fᵢ‖_{6q}`. The functions
need not be independent. -/
theorem eLpNorm_lawNorm_smul_le_of_sixfold {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u) (hq : 1 ≤ q)
    (hmem : MemLp id (.ofReal (6 * q)) ν)
    {C : ℝ≥0} (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) (f : ι → Ω → 𝕜) (x : ι → E) :
    eLpNorm (fun w ↦ lawNorm u (.ofReal q) (fun i ↦ f i w • x i)) (.ofReal (6 * q)) μ ≤
      24 * C * eLpNorm id (.ofReal (6 * q)) ν * lawNorm u (.ofReal q) x *
        ⨆ i, eLpNorm (f i) (.ofReal (6 * q)) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hx (y : ι → E) : y = 0 := Subsingleton.elim _ _
    simp [hx]
  have h0 : eLpNorm id (.ofReal (6 * q)) ν ≠ 0 := by
    have hq₀ : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have h := (inv_eLpNorm_le_cot hq₀).trans hC
    refine ne_of_gt (lt_of_lt_of_le ?_ (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal (by linarith : q ≤ 6 * q))))
    exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_top.mp (ne_top_of_le_ne_top ENNReal.coe_ne_top h))
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have h2 : ENNReal.ofReal (2 * q) = 2 * .ofReal q := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have h6 : ENNReal.ofReal (6 * q) = 6 * .ofReal q := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  let M := eLpNorm id (.ofReal (6 * q)) ν
  let K : ℝ≥0 := 4 * M.toNNReal * C
  have hKcoe : (K : ℝ≥0∞) = 4 * M * C := by
    simp only [K, ENNReal.coe_mul, ENNReal.coe_ofNat]
    rw [ENNReal.coe_toNNReal (show M ≠ ∞ from hmem.eLpNorm_ne_top)]
  have hmemq := hmem.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith : q ≤ 6 * q))
  have hBochner : cot (Lp E (.ofReal q) (Measure.pi fun _ : ι ↦ u)) ν
      (.ofReal q) (.ofReal q) ≤ C := by
    simpa only [max_self] using (hmemq.cot_Lp_le ENNReal.ofReal_ne_top le_rfl).trans hC
  have hK : cot (Lp E (.ofReal q) (Measure.pi fun _ : ι ↦ u)) u
      (.ofReal (2 * q)) (.ofReal (2 * q)) ≤ K := by
    rw [hKcoe]
    refine le_trans ?_ (mul_le_mul' le_rfl hBochner)
    simpa only [M, h2, h6] using cot_two_mul_le_four_mul_eLpNorm_mul_cot hν hu Fact.out
      ENNReal.ofReal_ne_top (h6 ▸ hmem) (h6 ▸ h0)
  have hfactor : ENNReal.ofReal
      ((2 * q) ^ (1 / (2 * q)) * lorentzEmbeddingConstant (2 * q) (6 * q)) ≤ 6 := by
    exact_mod_cast ENNReal.ofReal_le_ofReal (sixfold_coefficient_factor_le hq)
  refine (eLpNorm_lawNorm_smul_le_of_cot_Lp (r := 6 * q) hu.symmetricLaw (hu.memLp_id _) hu
    (by linarith) (by linarith) hK f x).trans ?_
  rw [hKcoe]
  refine le_trans (mul_le_mul' (mul_le_mul' (mul_le_mul' hfactor le_rfl) le_rfl) le_rfl) ?_
  exact le_of_eq (by ring)

/-- **Threshold comparison at finite cotype.** Let `1 ≤ q`, let `ν` be a symmetric law with finite
`6q`-moment `M`, and let `C < ∞` bound the `ν`-cotype constant at exponent and moment `q`. For
every threshold `t ≥ 0`, the `ν`-random norm at moment `q` is at most
`t + 24 C M ‖(|ξ| - t)⁺‖_{6q}` times the unit random norm at that same moment, where `ξ` has law
`ν`. This is useful when the excess of `ν` over `t` has much smaller moments than `ν` itself. -/
theorem lawNorm_le_add_excess_mul_of_sixfold {ι : Type*} [Fintype ι]
    (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u) (hq : 1 ≤ q)
    (hmem : MemLp id (.ofReal (6 * q)) ν)
    {C : ℝ≥0} (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) (x : ι → E) {t : ℝ} (ht : 0 ≤ t) :
    lawNorm ν (.ofReal q) x ≤
      (ENNReal.ofReal t + 24 * C * eLpNorm id (.ofReal (6 * q)) ν *
        eLpNorm (fun z ↦ max (‖z‖ - t) 0) (.ofReal (6 * q)) ν) * lawNorm u (.ofReal q) x := by
  let f (z : 𝕜) : 𝕜 := (max (‖z‖ - t) 0 : ℝ)
  have hf : Continuous f := by unfold f; fun_prop
  have he (i : ι) : eLpNorm (fun z : ι → 𝕜 ↦ f (z i)) (.ofReal (6 * q))
      (Measure.pi fun _ ↦ ν) = eLpNorm (fun z ↦ max (‖z‖ - t) 0) (.ofReal (6 * q)) ν :=
    (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_eval _ i)).trans
      (eLpNorm_congr_norm_ae hf.aestronglyMeasurable (by fun_prop)
        (.of_forall fun z ↦ by simp [f, Real.norm_eq_abs]))
  rw [add_mul]
  refine (lawNorm_le_add_excess hu hν (ENNReal.one_le_ofReal.mpr hq) x ht).trans
    (add_le_add le_rfl ?_)
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans
    ((eLpNorm_lawNorm_smul_le_of_sixfold hν hu hq hmem hC (fun i (z : ι → 𝕜) ↦ f (z i)) x).trans
      ?_)
  exact (mul_le_mul' le_rfl (iSup_le fun i ↦ (he i).le)).trans_eq (by ring)

/-- **Sixfold-moment comparison.** Let `1 ≤ q`, let `ν` be a symmetric law with finite
`6q`-moment `M`, and let `C < ∞` bound the `ν`-cotype constant at exponent and moment `q`. Then the
`ν`-random norm at moment `q` is at most `24 C M²` times the unit random norm at that same moment.
This holds over both scalar fields and includes the zero vector space and the law concentrated
at zero. -/
theorem lawNorm_le_twentyFour_mul_of_sixfold {ι : Type*} [Fintype ι]
    (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u) (hq : 1 ≤ q)
    (hmem : MemLp id (.ofReal (6 * q)) ν)
    {C : ℝ≥0} (hC : cot E ν (.ofReal q) (.ofReal q) ≤ C) (x : ι → E) :
    lawNorm ν (.ofReal q) x ≤
      24 * C * eLpNorm id (.ofReal (6 * q)) ν ^ 2 * lawNorm u (.ofReal q) x := by
  refine (lawNorm_le_add_excess_mul_of_sixfold hν hu hq hmem hC x le_rfl).trans_eq ?_
  have h0 : eLpNorm (fun z : 𝕜 ↦ max (‖z‖ - 0) 0) (.ofReal (6 * q)) ν =
      eLpNorm id (.ofReal (6 * q)) ν := by
    simpa only [sub_zero, norm_nonneg, sup_of_le_left, id_eq] using
      eLpNorm_norm (id : 𝕜 → 𝕜) aestronglyMeasurable_id
  rw [h0, ENNReal.ofReal_zero, zero_add]
  ring

/-- Let `1 ≤ q` and let `ν` be a symmetric law with finite `6q`-moment `M`. The unit cotype
constant at exponent and moment `q` is at most `24 M²` times the square of the `ν`-cotype constant
there, provided that `M ≠ 0` or that the latter constant is finite. The proviso only excludes the
indeterminate product `0 * ∞`: a law concentrated at zero has infinite cotype constants on every
nonzero space. -/
theorem cot_le_twentyFour_mul_cot_sq_of_sixfold (hν : SymmetricLaw 𝕜 id ν)
    (hu : IsUnitLaw u) (hq : 1 ≤ q) (hmem : MemLp id (.ofReal (6 * q)) ν)
    (h : eLpNorm id (.ofReal (6 * q)) ν ≠ 0 ∨ cot E ν (.ofReal q) (.ofReal q) ≠ ∞) :
    cot E u (.ofReal q) (.ofReal q) ≤
      24 * eLpNorm id (.ofReal (6 * q)) ν ^ 2 * cot E ν (.ofReal q) (.ofReal q) ^ 2 := by
  rcases eq_or_ne (cot E ν (.ofReal q) (.ofReal q)) ∞ with htop | hfinite
  · have h0 := h.resolve_right (not_not.mpr htop)
    rw [htop, ENNReal.top_pow two_ne_zero,
      ENNReal.mul_top (mul_ne_zero (by norm_num) (pow_ne_zero 2 h0))]
    exact le_top
  have hmemq := hmem.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith : q ≤ 6 * q))
  have hK : 24 * eLpNorm id (.ofReal (6 * q)) ν ^ 2 *
      cot E ν (.ofReal q) (.ofReal q) ^ 2 ≠ ∞ := by finiteness
  refine ((hu.memLp_id _).cot_le_iff hK).2 fun n x ↦ ?_
  have hx := lawNorm_le_twentyFour_mul_of_sixfold hν hu hq hmem
    (ENNReal.coe_toNNReal hfinite).ge x
  rw [ENNReal.coe_toNNReal hfinite] at hx
  calc
    _ ≤ cot E ν (.ofReal q) (.ofReal q) * lawNorm ν (.ofReal q) x :=
      hmemq.ofReal_norm_toLp_le_cot_mul hfinite x
    _ ≤ _ := mul_le_mul' le_rfl hx
    _ = _ := by ring

/-- For `1 ≤ q` and a symmetric law with finite nonzero `6q`-moment, cotype at exponent and moment
`q` is finite exactly when unit cotype is finite at that same exponent and moment. -/
theorem cot_lt_top_iff_of_sixfold (hν : SymmetricLaw 𝕜 id ν) (hu : IsUnitLaw u)
    (hq : 1 ≤ q) (hmem : MemLp id (.ofReal (6 * q)) ν)
    (h0 : eLpNorm id (.ofReal (6 * q)) ν ≠ 0) :
    cot E ν (.ofReal q) (.ofReal q) < ∞ ↔ cot E u (.ofReal q) (.ofReal q) < ∞ := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  constructor
  · intro h
    exact (cot_le_twentyFour_mul_cot_sq_of_sixfold hν hu hq hmem (.inl h0)).trans_lt
      (by finiteness)
  · intro h
    have hm : eLpNorm id (.ofReal q) ν ≠ 0 := by
      intro hz
      exact h0 ((eLpNorm_eq_zero_iff (by positivity)).mpr ((eLpNorm_eq_zero_iff hq0).mp hz))
    have hb := (eLpNorm_mul_cot_le_cot (E := E) hν hu.ae_norm_eq_one
      (ENNReal.one_le_ofReal.mpr hq)).trans_lt h
    exact ENNReal.lt_top_of_mul_ne_top_right hb.ne hm

end TauCeti.TypeCotype
