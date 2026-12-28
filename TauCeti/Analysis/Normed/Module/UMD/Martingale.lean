/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
public import TauCeti.Probability.Martingale.Difference.OnCover
import TauCeti.Analysis.Normed.Module.UMD.Predictable.FiniteRange
import TauCeti.Analysis.Normed.Module.UMD.Predictable.Martingale
public import TauCeti.Probability.Martingale.Transform.Simple
import TauCeti.Probability.Martingale.OnCover.SimpleApproximation
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Topology.Instances.ENNReal
import TauCeti.Algebra.BigOperators.Intervals

/-!
# UMD cube bounds on general filtrations

A finite Paley–Walsh cube bound controls deterministic phase transforms of martingales
on general filtrations with the same constant. The initial value is transformed as well.
The measure may be infinite and the path need only be a martingale on a cover; only the
initial conditioning level is required to be sigma-finite.

The Burkholder envelope and conditional Jensen give the estimate for finite-range paths.
Simple martingale approximation then preserves the constant. In particular the estimate
applies to locally centered Lᵖ differences, even when they are not globally integrable.
Shifting time gives the same phase bound on every finite integer-time window.

For the bound with an initial value, we realize the differences using
`LpDifferences.exists_martingaleOnCover`. Adding a time-constant martingale and
applying `CubeBound.eLpNorm_scalarTransform_predictable_le_of_martingaleOnCover`
allows a random initial value without any global integrability requirement.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 4.5, pp. 281–285 and 329–336.
* The Tau Ceti contributors, [Earlier general-filtration transfer]
  (https://github.com/TauCetiProject/TauCeti/pull/59738), source of the envelope and
  simple-approximation proof strategy.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {f : ℕ → Ω → E} {p : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}

/-- A cube bound controls deterministic phase transforms of finite-range martingales
with a sigma-finite initial conditioning level; the ambient measure may be infinite.
Only ranges and coefficients through the terminal time are constrained; the exponent
may be any finite extended exponent, including zero. -/
theorem CubeBound.eLpNorm_scalarTransform_le_of_finite_range
    [SigmaFinite (μ.trim (F.le 0))]
    (hC : CubeBound 𝕜 E p C) (hf : Martingale f F μ) (hp : p ≠ ∞)
    (hfin : ∀ j ≤ n, (range (f j)).Finite) (c : ℕ → 𝕜) (hc : ∀ j ≤ n, ‖c j‖ = 1) :
    eLpNorm (scalarTransform (fun j _ ↦ c j) f n) p μ ≤ C * eLpNorm (f n) p μ := by
  let : SigmaFiniteFiltration μ F :=
    ⟨fun j ↦ sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))⟩
  exact hC.eLpNorm_scalarTransform_predictable_phase_le_of_finite_range
    (fun j _ ↦ hf.stronglyAdapted j) (fun j _ A hA _ ↦ by
      rw [integral_sub (hf.integrable _).integrableOn (hf.integrable _).integrableOn,
        hf.setIntegral_eq j.le_succ hA, sub_self]) hp hfin
    (fun j _ ↦ c j) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ Set.finite_range_const) (fun j hj ↦ .of_forall fun _ ↦ hc j hj)

private theorem CubeBound.approx_bound [SigmaFinite (μ.trim (F.le 0))]
    (hC : CubeBound 𝕜 E p C) (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hL : ∀ j ≤ n, MemLp (f j) p μ) (c : ℕ → 𝕜) (hc : ∀ j ≤ n, ‖c j‖ = 1)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    eLpNorm (scalarTransform (fun j _ ↦ c j) f n) p μ ≤
      C * eLpNorm (f n) p μ + ((C : ℝ≥0∞) + (1 + 2 * n)) * δ := by
  obtain ⟨A, G, g, -, hμA, hg, -, -, -, hgfin, hfg, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt hp hptop hL hδ
  let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hμA.ne
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) μ :=
    ((hg.stronglyAdapted j).mono (G.le j)).aestronglyMeasurable
  have htest := hC.eLpNorm_scalarTransform_le_of_finite_range hg hptop
    (fun j _ ↦ (hgfin j).1) c hc
  rw [eLpNorm_restrict_eq_of_support_subset (hgm n) (fun ω hω ↦ by
    by_contra hωA; exact hω ((hgfin n).2 ω hωA)),
    eLpNorm_restrict_eq_of_support_subset
      (aestronglyMeasurable_scalarTransform c (fun j _ ↦ hgm j))
      (fun ω hω ↦ by
        by_contra hωA
        exact hω (scalarTransform_apply_eq_zero _ (fun j ↦ (hgfin j).2 ω hωA) n))] at htest
  have herror : eLpNorm (scalarTransform (fun j _ ↦ c j) f n -
      scalarTransform (fun j _ ↦ c j) g n) p μ ≤ (1 + 2 * n) * δ := by
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_scalarTransform_sub_le_of_uniform_bound hp c f g n
        (B := 1) (fun j hj ↦ (hc j hj).le) (fun j hj ↦ (hfg j hj).le)
  exact (eLpNorm_le_mul_add_of_approx hp (hfg n le_rfl).le herror htest).trans_eq (by ring)

/-- Every cube bound controls deterministic phase transforms on a sigma-finite initial
conditioning level, with the initial value transformed too. The path may be a martingale
on a cover on an infinite measure space; no Lᵖ membership assumption is needed. -/
theorem CubeBound.eLpNorm_scalarTransform_le_of_martingaleOnCover
    [SigmaFinite (μ.trim (F.le 0))] (hC : CubeBound 𝕜 E p C)
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (c : ℕ → 𝕜) (hc : ∀ j ≤ n, ‖c j‖ = 1) :
    eLpNorm (scalarTransform (fun j _ ↦ c j) f n) p μ ≤ C * eLpNorm (f n) p μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (scalarTransform (fun j _ ↦ c j) f n) 0]
  have hCpos : C ≠ 0 := ne_of_gt (zero_lt_one.trans_le (hC.one_le (zero_lt_one.trans_le hp).ne'))
  by_cases htop : eLpNorm (f n) p μ = ∞
  · simp [htop, hCpos]
  have hfn : MemLp (f n) p μ := (memLp_iff_eLpNorm_of_ne_zero
    (zero_lt_one.trans_le hp).ne').2 (lt_top_iff_ne_top.2 htop)
  have hL (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ := by
    have : SigmaFinite (μ.trim (F.le j)) := sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
    exact hf.memLp_of_le hj hp hfn
  refine ENNReal.le_of_forall_pos_le_add_ofReal_mul (C := (C : ℝ≥0∞) + (1 + 2 * n))
    (by finiteness) fun ε hε ↦ ?_
  rw [mul_comm (ENNReal.ofReal ε)]
  exact hC.approx_bound hf hp hptop hL c hc (ENNReal.ofReal_pos.2 hε).ne'

/-- A cube bound controls every finite locally centered Lᵖ difference sequence on a
sigma-finite filtration, with the same constant. The differences need not be globally
integrable. Coefficients are deterministic scalar phases. -/
theorem CubeBound.eLpNorm_sum_smul_le_of_lpDifferences (hC : CubeBound 𝕜 E p C)
    {d : Fin n → Ω → E} (hd : LpDifferences μ F p d) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (c : Fin n → 𝕜) (hc : ∀ i, ‖c i‖ = 1) :
    eLpNorm (fun ω ↦ ∑ i, c i • d i ω) p μ ≤ C * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  obtain ⟨f, hf, hf0, -, -, hdf, hplain⟩ := hd.exists_martingaleOnCover hp
  let a (j : ℕ) : 𝕜 := if hj : j < n then c ⟨j, hj⟩ else 1
  have ha (j : ℕ) : ‖a j‖ = 1 := by
    dsimp only [a]
    split_ifs with hj
    · exact hc _
    · exact norm_one
  have ht := hC.eLpNorm_scalarTransform_le_of_martingaleOnCover hf hp hptop
    (fun j ↦ a (j - 1)) (fun j _ ↦ ha (j - 1)) (n := n)
  have heq : scalarTransform (fun j _ ↦ a (j - 1)) f n =ᵐ[μ]
      fun ω ↦ ∑ i, c i • d i ω := by
    filter_upwards [ae_all_iff.2 hdf] with ω hω
    rw [scalarTransform_apply, hf0]
    simp only [Pi.zero_apply, smul_zero, zero_add, Nat.add_sub_cancel]
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ ↦ by
      simpa only [a, dite_eq_left i.isLt, Pi.sub_apply] using congrArg (c i • ·) (hω i)
  rwa [eLpNorm_congr_ae heq, eLpNorm_congr_ae hplain] at ht

/-- A cube bound controls deterministic phase transforms on every finite integer-time
window, including its initial value, with the same constant. Only phases within the
window are constrained. The path may be a martingale on a cover, and only the
initial conditioning level must be sigma-finite. -/
theorem CubeBound.eLpNorm_add_sum_Ioc_smul_le {F : Filtration ℤ m} {a b : ℤ}
    [SigmaFinite (μ.trim (F.le a))] (hC : CubeBound 𝕜 E p C)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hab : a ≤ b) (c : ℤ → 𝕜) (hc : ∀ j ∈ Finset.Icc a b, ‖c j‖ = 1) :
    eLpNorm (fun ω ↦ c a • f a ω + ∑ j ∈ Ioc a b, c j • (f j ω - f (j - 1) ω)) p μ ≤
      C * eLpNorm (f b) p μ := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  have hg := hf.comp (Nat.mono_cast.const_add a)
  let : SigmaFiniteFiltration μ (F.comp (Nat.mono_cast.const_add a)) :=
    Filtration.sigmaFiniteFiltration_comp_of_le _
      (fun j ↦ le_add_of_nonneg_right (Int.natCast_nonneg j))
  have ht := hC.eLpNorm_scalarTransform_le_of_martingaleOnCover hg hp hptop
    (fun j ↦ c (a + j)) (fun j hj ↦ hc _ (by simp; omega)) (n := N)
  have heq : scalarTransform (fun j _ ↦ c (a + j)) (fun j : ℕ ↦ f (a + j)) N =
      (fun ω ↦ c a • f a ω + ∑ j ∈ Ioc a (a + N), c j • (f j ω - f (j - 1) ω)) := by
    ext ω
    rw [scalarTransform_apply, sum_Ioc_add_eq_sum_range]
    simp only [Nat.cast_zero, add_zero]
    congr 1
    apply sum_congr rfl
    intro j _
    simp [Nat.cast_add, ← add_assoc]
  rwa [heq] at ht

end TauCeti.UMD

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {p : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}

/-- Deterministic coefficients in the closed scalar unit disk have the same cube bound
on every finite Lᵖ difference sequence, over either real or complex scalars. In particular
arbitrary differences may be suppressed without changing the constant. -/
theorem CubeBound.eLpNorm_sum_smul_le_of_lpDifferences_of_norm_le_one
    (hC : CubeBound 𝕜 E p C) {d : Fin n → Ω → E} (hd : LpDifferences μ F p d)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (c : Fin n → 𝕜) (hc : ∀ i, ‖c i‖ ≤ 1) :
    eLpNorm (fun ω ↦ ∑ i, c i • d i ω) p μ ≤ C * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  have h := eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp
    (s := Finset.univ) (f := d) (fun i _ ↦ (lpDifferences_iff.mp hd i).2.1)
    (fun ε hε ↦ by
      simpa only [Finset.sum_fn, Pi.smul_apply] using
        hC.eLpNorm_sum_smul_le_of_lpDifferences hd hp hptop ε hε)
    (t := 1) (a := c) (fun i _ ↦ hc i)
  simpa only [Finset.sum_fn, Pi.smul_apply, ENNReal.coe_one, one_mul] using h

/-- A cube bound controls contractions of the increments and of an arbitrary
initially measurable value. The latter need not belong to Lᵖ. -/
theorem CubeBound.eLpNorm_smul_add_sum_smul_le_of_lpDifferences
    {d : Fin n → Ω → E}
    (hC : CubeBound 𝕜 E p C) (hd : LpDifferences μ F p d) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    {x : Ω → E} (hx : AEStronglyMeasurable[F 0] x μ) (a : 𝕜) (ha : ‖a‖ ≤ 1)
    (c : Fin n → 𝕜) (hc : ∀ i, ‖c i‖ ≤ 1) :
    eLpNorm (fun ω ↦ a • x ω + ∑ i, c i • d i ω) p μ ≤
      C * eLpNorm (fun ω ↦ x ω + ∑ i, d i ω) p μ := by
  let := hd.sigmaFiniteFiltration
  obtain ⟨f, hf, hf0, -, -, hdf, hplain⟩ := hd.exists_martingaleOnCover hp
  obtain ⟨g, hg, hxg⟩ := hx
  have hgm (j : ℕ) := hg.mono (F.mono (Nat.zero_le j))
  have hg' : MartingaleOnCover (fun _ ↦ g) F μ :=
    martingaleOnCover_const_fun hgm (fun j ↦
      (hgm j).aestronglyMeasurable.sigmaIntegrable (F.le j))
  let b : ℕ → 𝕜
    | 0 => a
    | j + 1 => if hj : j < n then c ⟨j, hj⟩ else 0
  have hb (j : ℕ) : ‖b j‖ ≤ 1 := by
    cases j with
    | zero => exact ha
    | succ j =>
      dsimp only [b]
      split
      · exact hc _
      · simp
  have ht := hC.eLpNorm_scalarTransform_predictable_le_of_martingaleOnCover (hg'.add hf)
    hp hptop (fun j _ ↦ b j) (fun _ _ ↦ aestronglyMeasurable_const) (fun j _ ↦ by
      rw [eLpNorm_exponent_top aestronglyMeasurable_const]
      exact (eLpNormEssSup_le_of_ae_bound (.of_forall fun _ ↦ hb j)).trans_eq
        ENNReal.ofReal_one) (n := n)
  have heq : scalarTransform (fun j _ ↦ b j) ((fun _ ↦ g) + f) n =ᵐ[μ]
      fun ω ↦ a • x ω + ∑ i, c i • d i ω := by
    filter_upwards [ae_all_iff.2 hdf, hxg] with ω hω hxω
    rw [scalarTransform_apply, ← Fin.sum_univ_eq_sum_range]
    simp only [Pi.add_apply, hf0, Pi.zero_apply, add_zero, add_sub_add_left_eq_sub, hxω]
    exact congrArg (a • g ω + ·) (sum_congr rfl fun i _ ↦ by
      simpa only [b, dite_eq_left i.isLt, Pi.sub_apply] using congrArg (c i • ·) (hω i))
  rwa [eLpNorm_congr_ae heq, Pi.add_apply, eLpNorm_congr_ae (hxg.symm.add hplain)] at ht

end TauCeti.UMD
