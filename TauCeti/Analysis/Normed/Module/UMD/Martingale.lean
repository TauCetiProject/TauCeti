/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
public import TauCeti.Probability.Martingale.Difference.OnCover
public import TauCeti.Probability.Martingale.Transform.Basic
import TauCeti.Probability.Martingale.OnCover.SimpleApproximation
import TauCeti.Probability.Martingale.Burkholder.Simple
import TauCeti.Probability.Martingale.Transform.Simple
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction

/-!
# Deterministic UMD bounds on general filtrations

A finite cube bound controls deterministic phase transforms of Banach-valued martingales
on a cover, with the same constant, for every finite exponent at least one. The initial
value is included, and only the initial conditioning level needs to be sigma-finite.
The terminal value alone is assumed to belong to Lᵖ.

The finite-tree Burkholder envelope and conditional Jensen give the estimate for simple
martingales with arbitrary atom masses. Simple martingale approximation then gives the
estimate on general filtrations, including infinite measure spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 4.5, pp. 281–285 and 332–336.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- A cube bound controls a deterministic phase transform of any finite-range martingale
on a finite measure space. The initial value is transformed too, and only the coefficients
through the terminal time need have unit norm. -/
theorem CubeBound.eLpNorm_scalarTransform_le_of_simple [IsFiniteMeasure μ]
    (hC : CubeBound 𝕜 E p C) (hp' : p ≠ ∞)
    {f : ℕ → Ω → E} (hf : Martingale f F μ)
    (hfin : ∀ j, (range (f j)).Finite) (n : ℕ)
    (c : ℕ → 𝕜) (hc : ∀ j ≤ n, ‖c j‖ = 1) :
    eLpNorm (scalarTransform (fun j _ ↦ c j) f n) p μ ≤ C * eLpNorm (f n) p μ := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let φ (j : ℕ) : @SimpleFunc Ω (F j) E :=
    @SimpleFunc.mk Ω (F j) E (f j)
      (fun x ↦ (hf.stronglyAdapted j).measurable (measurableSet_singleton x)) (hfin j)
  let a (j : ℕ) : @SimpleFunc Ω (F j) 𝕜 := @SimpleFunc.const Ω 𝕜 (F j) (c (j + 1))
  let a₀ : @SimpleFunc Ω (F 0) 𝕜 := @SimpleFunc.const Ω 𝕜 (F 0) (c 0)
  let ψ := SimpleFunc.predictableTransform
    (@SimpleFunc.map Ω (𝕜 × E) E (F 0) (fun z ↦ z.1 • z.2)
      (@SimpleFunc.pair Ω 𝕜 E (F 0) a₀ (φ 0))) φ a
  have hcoe (j : ℕ) : ⇑(ψ j) = scalarTransform (fun k _ ↦ c k) f j := by
    dsimp only [ψ]
    rw [SimpleFunc.coe_predictableTransform]
    congr 1
    funext k
    cases k <;> rfl
  by_cases hp : p = 0
  · subst p
    have hψ := ((ψ n).stronglyMeasurable.mono (F.le n)).aestronglyMeasurable (μ := μ)
    rw [hcoe] at hψ
    simp only [eLpNorm_exponent_zero hψ,
      eLpNorm_exponent_zero ((hf.stronglyAdapted n).mono (F.le n)).aestronglyMeasurable,
      mul_zero, le_refl]
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hCp : CubeBound 𝕜 E (.ofReal p.toReal) C := by
    simpa only [ENNReal.ofReal_toReal hp'] using hC
  have hU := hCp.zigzagConcave_burkholderEnvelope hp0
  have hbound := hU.eLpNorm_simple_martingale_transform_restrict_le hp' C
    (hCp.le_burkholderEnvelope hp0) (a := 0) (b := n) (Nat.zero_le n)
    (f := φ) (g := ψ) (c := a) (fun j _ _ A hA _ ↦ by
      simp only [φ, SimpleFunc.coe_mk]
      rw [integral_sub (hf.integrable (j + 1)).integrableOn (hf.integrable j).integrableOn,
        hf.setIntegral_eq j.le_succ hA, sub_self])
    MeasurableSet.univ (measure_lt_top μ univ)
    (fun j _ hj ↦ .of_forall fun _ ↦ by simpa [a] using hc (j + 1) (by omega))
    (fun j _ _ ↦ .of_forall fun ω ↦ SimpleFunc.predictableTransform_succ_apply _ φ a j ω)
    (integral_nonpos_of_ae (.of_forall fun ω ↦
      by simpa [ψ, a₀, φ] using
        hCp.burkholderEnvelope_smul_le_zero hp0 (f 0 ω) (hc 0 (Nat.zero_le n))))
  simpa only [Measure.restrict_univ, hcoe, φ, SimpleFunc.coe_mk] using hbound

/-- A cube bound controls every deterministic phase transform of a martingale on a cover,
with the same constant, including the initial value. The terminal value must lie in Lᵖ,
where `1 ≤ p < ∞`, and the initial conditioning level must be sigma-finite. -/
theorem CubeBound.eLpNorm_scalarTransform_le
    (hC : CubeBound 𝕜 E p C) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {f : ℕ → Ω → E} (hf : MartingaleOnCover f F μ)
    [SigmaFinite (μ.trim (F.le 0))] {n : ℕ} (hL : MemLp (f n) p μ)
    (c : ℕ → 𝕜) (hc : ∀ j ≤ n, ‖c j‖ = 1) :
    eLpNorm (scalarTransform (fun j _ ↦ c j) f n) p μ ≤ C * eLpNorm (f n) p μ := by
  have hlevels (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ := by
    have : SigmaFinite (μ.trim (F.le j)) :=
      sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
    exact hf.memLp_of_le hj hp hL
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_mul_lt
    (a := (C : ℝ≥0∞) + (1 + 2 * n)) (by finiteness) (ENNReal.coe_pos.2 hε).ne'
  obtain ⟨s, G, g, hs, hμs, hg, -, -, -, hfin, herr, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt hp hp' hlevels hδ.ne'
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs⟩
  have hnorm (u : Ω → E) (hu : ∀ ω ∉ s, u ω = 0) :
      eLpNorm u p μ = eLpNorm u p (μ.restrict s) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (F.le 0 _ hs).nullMeasurableSet,
      indicator_eq_self.2 (fun ω hω ↦ by_contra fun h ↦ hω (hu ω h))]
  have htest := hC.eLpNorm_scalarTransform_le_of_simple hp' hg (fun j ↦ (hfin j).1) n c hc
  rw [← hnorm _ (fun ω hω ↦ scalarTransform_apply_eq_zero _ (fun j ↦ (hfin j).2 ω hω) n),
    ← hnorm _ (hfin n).2] at htest
  have hT := eLpNorm_scalarTransform_sub_le_of_norm_le_one hp n c
    (fun j hj ↦ (hc j hj).le) (fun j hj ↦ (herr j hj).le)
  calc
    _ ≤ eLpNorm (scalarTransform (fun j _ ↦ c j) f n -
          scalarTransform (fun j _ ↦ c j) g n) p μ +
        eLpNorm (scalarTransform (fun j _ ↦ c j) g n) p μ := by
      simpa only [sub_add_cancel] using eLpNorm_add_le
        (f := scalarTransform (fun j _ ↦ c j) f n -
          scalarTransform (fun j _ ↦ c j) g n)
        (g := scalarTransform (fun j _ ↦ c j) g n) (μ := μ) hp
    _ ≤ (1 + 2 * n) * δ + C * (eLpNorm (f n) p μ + δ) := by
      apply add_le_add hT
      apply htest.trans
      gcongr
      have htri := eLpNorm_sub_le (f := f n) (g := f n - g n) (μ := μ) hp
      simp only [sub_sub_cancel] at htri
      exact htri.trans (add_le_add le_rfl (herr n le_rfl).le)
    _ = C * eLpNorm (f n) p μ + δ * (C + (1 + 2 * n)) := by ring
    _ ≤ C * eLpNorm (f n) p μ + ε := add_le_add le_rfl hδε.le

/-- A cube bound controls every finite Lᵖ martingale difference sequence on a
sigma-finite filtration, with the same constant. This includes differences which are
only locally integrable on finite-measure past events. -/
theorem CubeBound.eLpNorm_sum_smul_le (hC : CubeBound 𝕜 E p C)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {n : ℕ} {d : Fin n → Ω → E}
    (hd : LpDifferences μ F p d) (c : Fin n → 𝕜) (hc : ∀ i, ‖c i‖ = 1) :
    eLpNorm (fun ω ↦ ∑ i, c i • d i ω) p μ ≤
      C * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  obtain ⟨f, hf, hzero, hmem, -, hdiff⟩ := hd.exists_martingaleOnCover hp
  let coeff (a : Fin n → 𝕜) (j : ℕ) : 𝕜 :=
    match j with
    | 0 => 1
    | k + 1 => if hk : k < n then a ⟨k, hk⟩ else 1
  have hsum (a : Fin n → 𝕜) : scalarTransform (fun j _ ↦ coeff a j) f n =ᵐ[μ]
      fun ω ↦ ∑ i, a i • d i ω := by
    filter_upwards [ae_all_iff.2 hdiff] with ω hω
    simp only [scalarTransform_apply, hzero, Pi.zero_apply, smul_zero, zero_add,
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa only [coeff, dite_eq_left i.isLt, Pi.sub_apply] using
        congrArg (fun x ↦ a i • x) (hω i)
  have htest := hC.eLpNorm_scalarTransform_le hp hp' hf (hmem n) (coeff c) (fun j _ ↦ by
    cases j with
    | zero => simp [coeff]
    | succ k => simp only [coeff]; split_ifs <;> simp [hc])
  have hplain : f n =ᵐ[μ] fun ω ↦ ∑ i, d i ω := by
    have hcoeff : (fun j (_ : Ω) ↦ coeff (fun _ ↦ 1) j) = (fun _ _ ↦ (1 : 𝕜)) := by
      funext j _
      cases j <;> simp [coeff]
    simpa only [hcoeff, scalarTransform_one, one_smul] using hsum (fun _ ↦ 1)
  rwa [eLpNorm_congr_ae (hsum c), eLpNorm_congr_ae hplain] at htest

end TauCeti.UMD

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- Deterministic coefficients in the closed scalar unit disk, including suppression of
the initial value or any differences, obey the same cube bound on a general filtration. -/
theorem CubeBound.eLpNorm_scalarTransform_le_of_norm_le_one
    (hC : CubeBound 𝕜 E p C) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {f : ℕ → Ω → E} (hf : MartingaleOnCover f F μ)
    [SigmaFinite (μ.trim (F.le 0))] {n : ℕ} (hL : MemLp (f n) p μ)
    (c : ℕ → 𝕜) (hc : ∀ j ≤ n, ‖c j‖ ≤ 1) :
    eLpNorm (scalarTransform (fun j _ ↦ c j) f n) p μ ≤ C * eLpNorm (f n) p μ := by
  have hmem (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ := by
    have : SigmaFinite (μ.trim (F.le j)) :=
      sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
    exact hf.memLp_of_le hj hp hL
  have hd (j : ℕ) (hj : j ∈ Finset.range (n + 1)) : MemLp (jumpDiff f j) p μ := by
    cases j with
    | zero =>
      have hz : jumpDiff f 0 = f 0 := funext (jumpDiff_zero f)
      rw [hz]
      exact hmem 0 (Nat.zero_le n)
    | succ j =>
      have hs : jumpDiff f (j + 1) = f (j + 1) - f j := funext (jumpDiff_succ f j)
      rw [hs]
      exact (hmem (j + 1) (by simpa using hj)).sub
        (hmem j (by have := Finset.mem_range.mp hj; omega))
  have hsum (a : ℕ → 𝕜) : (∑ j ∈ Finset.range (n + 1), a j • jumpDiff f j) =
      scalarTransform (fun j _ ↦ a j) f n := by
    ext ω
    simp only [Finset.sum_apply, Pi.smul_apply, scalarTransform_eq_sum_jumpDiff]
  have htest := eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp hd
    (fun a ha ↦ by
      rw [hsum]
      exact hC.eLpNorm_scalarTransform_le hp hp' hf hL a (fun j _ ↦ ha j))
    (t := 1) (a := c) (fun j hj ↦ hc j (by simpa using hj))
  simpa only [ENNReal.coe_one, one_mul, hsum] using htest

end TauCeti.UMD
