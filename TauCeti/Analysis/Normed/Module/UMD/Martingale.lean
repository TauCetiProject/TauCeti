/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
public import TauCeti.Probability.Martingale.Difference.OnCover
import TauCeti.Probability.Martingale.Burkholder.Simple
public import TauCeti.Probability.Martingale.Transform.Simple
import TauCeti.Probability.Martingale.OnCover.SimpleApproximation
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction

/-!
# UMD cube bounds on general filtrations

A finite Paley–Walsh cube bound controls deterministic phase transforms of martingales
on general filtrations with the same constant. The initial value is transformed as well.
The measure may be infinite and the path need only be a martingale on a cover; only the
initial conditioning level is required to be sigma-finite.

The Burkholder envelope and conditional Jensen give the estimate for finite-range paths.
Simple martingale approximation then preserves the constant. In particular the estimate
applies to locally centered Lᵖ differences, even when they are not globally integrable.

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
on finite measure spaces. Only ranges and coefficients through the terminal time are
constrained; the exponent may be any finite extended exponent, including zero. -/
theorem CubeBound.eLpNorm_scalarTransform_le_of_finite_range [IsFiniteMeasure μ]
    (hC : CubeBound 𝕜 E p C) (hf : Martingale f F μ) (hp : p ≠ ∞)
    (hfin : ∀ j ≤ n, (range (f j)).Finite) (c : ℕ → 𝕜) (hc : ∀ j ≤ n, ‖c j‖ = 1) :
    eLpNorm (scalarTransform (fun j _ ↦ c j) f n) p μ ≤ C * eLpNorm (f n) p μ := by
  by_cases hp0 : p = 0
  · subst p
    have hm (j : ℕ) : AEStronglyMeasurable (f j) μ :=
      ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable
    have ht : AEStronglyMeasurable (scalarTransform (fun j _ ↦ c j) f n) μ := by
      have hm' : AEStronglyMeasurable (fun ω ↦ c 0 • f 0 ω +
          ∑ j ∈ range n, c (j + 1) • (f (j + 1) ω - f j ω)) μ := by fun_prop
      exact hm'.congr (.of_forall fun ω ↦
        (scalarTransform_apply (fun j _ ↦ c j) f n ω).symm)
    simp [eLpNorm_exponent_zero ht]
  have hpos := ENNReal.toReal_pos hp0 hp
  have hC' : CubeBound 𝕜 E (.ofReal p.toReal) C := by
    rwa [ENNReal.ofReal_toReal hp]
  let X (j : ℕ) : @SimpleFunc Ω (F j) E :=
    @StronglyMeasurable.toSimpleFunc Ω E (F j) _ _ _
      ((hf.stronglyAdapted (min j n)).mono (F.mono (min_le_left j n)))
      (hfin _ (min_le_right j n))
  have hX (j : ℕ) (hj : j ≤ n) : ⇑(X j) = f j := by
    simp only [X, StronglyMeasurable.coe_toSimpleFunc, min_eq_left hj]
  let a (j : ℕ) : @SimpleFunc Ω (F j) 𝕜 := @SimpleFunc.const Ω 𝕜 (F j) (c (j + 1))
  let a₀ : @SimpleFunc Ω (F 0) 𝕜 := @SimpleFunc.const Ω 𝕜 (F 0) (c 0)
  let Y := SimpleFunc.predictableTransform
    (@SimpleFunc.map Ω (𝕜 × E) E (F 0) (fun z ↦ z.1 • z.2)
      (@SimpleFunc.pair Ω 𝕜 E (F 0) a₀ (X 0))) X a
  -- The bundled transform indexes the coefficient of the next jump by its preceding time.
  have hY (j : ℕ) : ⇑(Y j) = scalarTransform (fun k _ ↦ c k) (fun k ↦ ⇑(X k)) j := by
    rw [SimpleFunc.coe_predictableTransform]
    congr 1
    funext k
    cases k <;> rfl
  have hU := hC'.zigzagConcave_burkholderEnvelope hpos
  have hbound := hU.eLpNorm_simple_martingale_transform_restrict_le hp C
      (hC'.le_burkholderEnvelope hpos)
      (a := 0) (b := n) (Nat.zero_le n)
      (f := X) (g := Y) (c := a) (fun j _ hj A hA _ ↦ by
        simp only [hX j (by omega), hX (j + 1) (by omega)]
        rw [integral_sub (hf.integrable _).integrableOn (hf.integrable _).integrableOn,
          hf.setIntegral_eq j.le_succ hA, sub_self])
      MeasurableSet.univ (measure_lt_top μ univ)
      (fun j _ hj ↦ .of_forall fun _ ↦ hc (j + 1) (by omega))
      (fun j _ _ ↦ .of_forall fun ω ↦ SimpleFunc.predictableTransform_succ_apply _ _ _ j ω)
      (integral_nonpos fun ω ↦ by
        simp only [Y, SimpleFunc.predictableTransform_zero, SimpleFunc.map_apply,
          SimpleFunc.pair_apply, a₀, SimpleFunc.const_apply]
        exact hC'.burkholderEnvelope_nonpos_of_norm_eq_one hpos _ (hc 0 (Nat.zero_le n)))
  rw [Measure.restrict_univ, hY, hX n le_rfl] at hbound
  exact (eLpNorm_congr_ae (scalarTransform_congr_ae _
    (fun j hj ↦ .of_forall fun ω ↦ congrFun (hX j hj) ω))).symm.trans_le hbound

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
      (by
        have hm : AEStronglyMeasurable (fun ω ↦ c 0 • g 0 ω +
            ∑ j ∈ range n, c (j + 1) • (g (j + 1) ω - g j ω)) μ := by fun_prop
        exact hm.congr (.of_forall fun ω ↦
          (scalarTransform_apply (fun j _ ↦ c j) g n ω).symm) :
        AEStronglyMeasurable (scalarTransform (fun j _ ↦ c j) g n) μ)
      (fun ω hω ↦ by
        by_contra hωA
        exact hω (scalarTransform_apply_eq_zero _ (fun j ↦ (hgfin j).2 ω hωA) n))] at htest
  have herror : eLpNorm (scalarTransform (fun j _ ↦ c j) f n -
      scalarTransform (fun j _ ↦ c j) g n) p μ ≤ (1 + 2 * n) * δ := by
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_scalarTransform_sub_le_of_uniform_bound hp c f g n
        (B := 1) (fun j hj ↦ (hc j hj).le) (fun j hj ↦ (hfg j hj).le)
  have hterminal := (eLpNorm_sub_le (f := f n) (g := f n - g n) (μ := μ) hp)
  simp only [sub_sub_cancel] at hterminal
  have htri := eLpNorm_add_le (f := scalarTransform (fun j _ ↦ c j) f n -
    scalarTransform (fun j _ ↦ c j) g n) (g := scalarTransform (fun j _ ↦ c j) g n) (μ := μ) hp
  rw [sub_add_cancel] at htri
  calc
    _ ≤ (1 + 2 * n) * δ + C * eLpNorm (g n) p μ :=
      htri.trans (add_le_add herror htest)
    _ ≤ (1 + 2 * n) * δ + C * (eLpNorm (f n) p μ + δ) :=
      add_le_add le_rfl (mul_le_mul' le_rfl
        (hterminal.trans (add_le_add le_rfl (hfg n le_rfl).le)))
    _ = _ := by ring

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
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_mul_lt
    (a := (C : ℝ≥0∞) + (1 + 2 * n)) (by finiteness) (ENNReal.coe_pos.2 hε).ne'
  exact (hC.approx_bound hf hp hptop hL c hc hδ.ne').trans
    (add_le_add le_rfl (by rw [mul_comm]; exact hδε.le))

/-- A cube bound controls every finite locally centered Lᵖ difference sequence on a
sigma-finite filtration, with the same constant. The differences need not be globally
integrable. Coefficients are deterministic scalar phases. -/
theorem CubeBound.eLpNorm_sum_smul_le_of_lpDifferences (hC : CubeBound 𝕜 E p C)
    {d : Fin n → Ω → E} (hd : LpDifferences μ F p d) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (c : Fin n → 𝕜) (hc : ∀ i, ‖c i‖ = 1) :
    eLpNorm (fun ω ↦ ∑ i, c i • d i ω) p μ ≤ C * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  obtain ⟨f, hf, hf0, -, -, hdf⟩ := hd.exists_martingaleOnCover hp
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
  have hsum : (fun ω ↦ ∑ i : Fin n, (f (i + 1) - f i) ω) = f n := by
    rw [← Finset.sum_fn, Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1) - f i),
      sum_range_sub, hf0, sub_zero]
  have hplain : f n =ᵐ[μ] fun ω ↦ ∑ i, d i ω := by
    rw [← hsum]
    simpa only [Finset.sum_fn] using eventuallyEq_sum (s := univ) fun i _ ↦ hdf i
  rwa [eLpNorm_congr_ae heq, eLpNorm_congr_ae hplain] at ht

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

end TauCeti.UMD
