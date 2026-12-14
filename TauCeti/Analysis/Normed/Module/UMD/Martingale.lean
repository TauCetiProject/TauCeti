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
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction

/-!
# Deterministic UMD bounds on general filtrations

A finite cube bound controls deterministic phase transforms of Banach-valued martingales
on a cover, with the same constant, for every finite exponent at least one. The initial
value is included, and only the initial conditioning level needs to be sigma-finite.
The bounds also hold when the terminal Lᵖ seminorm is infinite.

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

/-- A cube bound controls a simple predictable phase transform of any finite-range
martingale on a cover, with sigma-finiteness only at time zero. Only the levels through
the terminal time need have finite range. The initial phase is simple at time zero; each
subsequent phase is simple at the preceding time. All phases through the horizon have
a.e. unit norm. -/
theorem CubeBound.eLpNorm_scalarTransform_le_of_simple [SigmaFinite (μ.trim (F.le 0))]
    (hC : CubeBound 𝕜 E p C) (hp' : p ≠ ∞)
    {f : ℕ → Ω → E} (hf : MartingaleOnCover f F μ)
    (n : ℕ) (hfin : ∀ j ≤ n, (range (f j)).Finite)
    (a₀ : @SimpleFunc Ω (F 0) 𝕜) (a : (j : ℕ) → @SimpleFunc Ω (F j) 𝕜)
    (ha₀ : ∀ᵐ ω ∂μ, ‖a₀ ω‖ = 1) (ha : ∀ j < n, ∀ᵐ ω ∂μ, ‖a j ω‖ = 1) :
    eLpNorm (scalarTransform (fun j ↦ Nat.casesOn j (⇑a₀) (fun k ↦ ⇑(a k))) f n) p μ ≤
      C * eLpNorm (f n) p μ := by
  classical
  let φ (j : ℕ) : @SimpleFunc Ω (F j) E :=
    @StronglyMeasurable.toSimpleFunc Ω E (F j) _ _ _
      ((hf.stronglyAdapted (min j n)).mono (F.mono (min_le_left j n)))
      (hfin _ (min_le_right j n))
  let ψ := SimpleFunc.predictableTransform
    (@SimpleFunc.map Ω (𝕜 × E) E (F 0) (fun z ↦ z.1 • z.2)
      (@SimpleFunc.pair Ω 𝕜 E (F 0) a₀ (φ 0))) φ a
  have hcoe : ⇑(ψ n) =ᵐ[μ]
      scalarTransform (fun j ↦ Nat.casesOn j (⇑a₀) (fun k ↦ ⇑(a k))) f n := by
    dsimp only [ψ]
    rw [SimpleFunc.coe_predictableTransform]
    apply scalarTransform_congr_ae
    intro j hj
    exact .of_forall fun _ ↦ by
      simp only [φ, StronglyMeasurable.coe_toSimpleFunc, min_eq_left hj]
  rw [← eLpNorm_congr_ae hcoe]
  by_cases hp : p = 0
  · subst p
    simp only [eLpNorm_exponent_zero
        (((ψ n).stronglyMeasurable.mono (F.le n)).aestronglyMeasurable (μ := μ)),
      eLpNorm_exponent_zero ((hf.stronglyAdapted n).mono (F.le n)).aestronglyMeasurable,
      mul_zero, le_refl]
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hCp : CubeBound 𝕜 E (.ofReal p.toReal) C := by
    simpa only [ENNReal.ofReal_toReal hp'] using hC
  have hU := hCp.zigzagConcave_burkholderEnvelope hp0
  have hbound := hU.eLpNorm_simple_martingale_transform_le hp' C
    (hCp.le_burkholderEnvelope hp0) (a := 0) (b := n) (Nat.zero_le n)
    (f := φ) (g := ψ) (c := a) (fun j _ hj A hA hμA ↦ by
      simp only [φ, StronglyMeasurable.coe_toSimpleFunc, min_eq_left (Nat.succ_le_of_lt hj),
        min_eq_left (Nat.le_of_lt hj)]
      have : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hμA⟩
      have hi (k : ℕ) (hk : k ≤ n) : IntegrableOn (f k) A μ := by
        simpa only [IntegrableOn, φ, SimpleFunc.coe_toLargerSpace_eq,
          StronglyMeasurable.coe_toSimpleFunc,
          min_eq_left hk] using
          ((φ k).toLargerSpace (F.le k)).integrable_of_isFiniteMeasure (μ := μ.restrict A)
      simpa only [Pi.sub_def, Pi.zero_apply, integral_zero] using
        ((hf.isRelativeCondExp_sub j.le_succ).setIntegral_eq_of_integrableOn hA
          ((hi _ (by omega)).sub (hi _ (by omega)))).symm)
    (fun j _ hj ↦ ha j hj)
    (fun j _ _ ↦ .of_forall fun ω ↦ SimpleFunc.predictableTransform_succ_apply _ φ a j ω)
    (ha₀.mono fun ω hω ↦ by simpa [ψ, φ, StronglyMeasurable.coe_toSimpleFunc] using
      hCp.burkholderEnvelope_smul_nonpos hp0 (f 0 ω) hω)
  simpa only [φ, StronglyMeasurable.coe_toSimpleFunc, min_self] using hbound

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem CubeBound.eLpNorm_le_of_not_memLp (hC : CubeBound 𝕜 E p C)
    (hp : p ≠ 0) {u v : Ω → E} (hu : ¬ MemLp u p μ) :
    eLpNorm v p μ ≤ C * eLpNorm u p μ := by
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp fun hE ↦ by
    have := hE
    apply hu
    simpa only [Subsingleton.elim u 0] using (MemLp.zero : MemLp (0 : Ω → E) p μ)
  have htop : eLpNorm u p μ = ∞ := by
    simpa only [memLp_iff_eLpNorm_of_ne_zero hp, not_lt, top_le_iff] using hu
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (hC.one_le hp)).ne'
  simp only [htop, ENNReal.mul_top hC0, le_top]

/-- A cube bound controls every deterministic phase transform of a martingale on a cover,
with the same constant, including the initial value, for `1 ≤ p < ∞`. The initial
conditioning level must be sigma-finite; the terminal Lᵖ seminorm may be infinite. -/
theorem CubeBound.eLpNorm_scalarTransform_le
    (hC : CubeBound 𝕜 E p C) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {f : ℕ → Ω → E} (hf : MartingaleOnCover f F μ)
    [SigmaFinite (μ.trim (F.le 0))] {n : ℕ}
    (c : ℕ → 𝕜) (hc : ∀ j ≤ n, ‖c j‖ = 1) :
    eLpNorm (scalarTransform (fun j _ ↦ c j) f n) p μ ≤ C * eLpNorm (f n) p μ := by
  by_cases hL : MemLp (f n) p μ
  swap
  · exact hC.eLpNorm_le_of_not_memLp (zero_lt_one.trans_le hp).ne' hL
  have hlevels := fun j hj ↦ hf.memLp_of_le_of_sigmaFinite_bot (i := j) hj hp hL
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_mul_lt
    (a := (C : ℝ≥0∞) + (1 + 2 * n)) (by finiteness) (ENNReal.coe_pos.2 hε).ne'
  obtain ⟨s, G, g, -, hμs, hg, -, -, -, hfin, herr, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt hp hp' hlevels hδ.ne'
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs⟩
  have hnorm (u : Ω → E) (hu : ∀ ω ∉ s, u ω = 0) :
      eLpNorm u p μ = eLpNorm u p (μ.restrict s) := by
    exact (eLpNorm_restrict_eq_of_ae_compl_eq_zero (.of_forall hu)).symm
  have htest := hC.eLpNorm_scalarTransform_le_of_simple hp' hg.martingaleOnCover n
    (fun j _ ↦ (hfin j).1)
    (@SimpleFunc.const Ω 𝕜 (G 0) (c 0))
    (fun j ↦ @SimpleFunc.const Ω 𝕜 (G j) (c (j + 1)))
    (.of_forall fun _ ↦ by simpa only [SimpleFunc.const_apply] using hc 0 (Nat.zero_le n))
    (fun j hj ↦ .of_forall fun _ ↦ by
      simpa only [SimpleFunc.const_apply] using hc (j + 1) (Nat.succ_le_of_lt hj))
  have hcoeff : (fun j ↦ Nat.casesOn j
      (⇑(@SimpleFunc.const Ω 𝕜 (G 0) (c 0)))
      (fun k ↦ ⇑(@SimpleFunc.const Ω 𝕜 (G k) (c (k + 1))))) = (fun j _ ↦ c j) := by
    funext j ω
    cases j <;> simp [SimpleFunc.coe_const]
  rw [hcoeff] at htest
  rw [← hnorm _ (fun ω hω ↦ scalarTransform_apply_eq_zero _ (fun j ↦ (hfin j).2 ω hω) n),
    ← hnorm _ (hfin n).2] at htest
  have hT := eLpNorm_scalarTransform_sub_le_of_ae_norm_le hp n (fun j _ ↦ c j)
    (fun _ _ ↦ aestronglyMeasurable_const) (fun j hj ↦ .of_forall fun _ ↦ (hc j hj).le)
    (fun j hj ↦ (herr j hj).le)
  simp only [ENNReal.ofReal_one, one_mul] at hT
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
  obtain ⟨f, hf, hzero, -, -, hdiff⟩ := hd.exists_martingaleOnCover hp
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
  have htest := hC.eLpNorm_scalarTransform_le hp hp' hf (n := n) (coeff c) (fun j _ ↦ by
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
    [SigmaFinite (μ.trim (F.le 0))] {n : ℕ}
    (c : ℕ → 𝕜) (hc : ∀ j ≤ n, ‖c j‖ ≤ 1) :
    eLpNorm (scalarTransform (fun j _ ↦ c j) f n) p μ ≤ C * eLpNorm (f n) p μ := by
  by_cases hL : MemLp (f n) p μ
  swap
  · exact hC.eLpNorm_le_of_not_memLp (zero_lt_one.trans_le hp).ne' hL
  have hmem (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ :=
    hf.memLp_of_le_of_sigmaFinite_bot hj hp hL
  have hd (j : ℕ) (hj : j ∈ Finset.range (n + 1)) : MemLp (jumpDiff f j) p μ :=
    memLp_jumpDiff (hmem j (by simpa using hj)) (hmem (j - 1) (by
      have := Finset.mem_range.mp hj
      omega))
  have hsum (a : ℕ → 𝕜) : (∑ j ∈ Finset.range (n + 1), a j • jumpDiff f j) =
      scalarTransform (fun j _ ↦ a j) f n := by
    ext ω
    simp only [Finset.sum_apply, Pi.smul_apply, scalarTransform_eq_sum_jumpDiff]
  have htest := eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp hd
    (fun a ha ↦ by
      rw [hsum]
      exact hC.eLpNorm_scalarTransform_le hp hp' hf a (fun j _ ↦ ha j))
    (t := 1) (a := c) (fun j hj ↦ by
      simpa only [NNReal.coe_one] using hc j (by simpa using hj))
  simpa only [ENNReal.coe_one, one_mul, hsum] using htest

end TauCeti.UMD
