/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
public import TauCeti.Probability.Martingale.Transform.Simple
import TauCeti.Probability.Martingale.Burkholder.Simple
import TauCeti.Probability.Martingale.Difference.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic

/-!
# Predictable phase bounds for finite-range martingales

A UMD cube bound controls predictable phase transforms of finite-range martingales
with the same constant. The initial coefficient may be measurable at the initial
level, and each later coefficient is measurable at the preceding level. Coefficients
have finite ranges through the horizon; their phase condition holds almost everywhere.
This includes all finite probability models with arbitrary atom masses.

The measure may be infinite, provided its restriction to the initial sigma-algebra is
sigma-finite. Adaptation, local centering, finite ranges and coefficient conditions
are required only through the terminal time; global integrability is unnecessary.
The phase exponent may be any finite extended exponent, including zero. For real or complex
scalars, the finite-measure contraction estimate also permits coefficients in the closed unit
disk, for `1 ≤ p < ∞`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 4.5, pp. 300–301 and 329–336.
* The Tau Ceti contributors, [General-filtration deterministic transfer]
  (https://github.com/TauCetiProject/TauCeti/pull/59912), source of the finite-range
  envelope argument generalized here to predictable coefficients.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {p : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}

/-- A cube bound controls predictable phase transforms of adapted simple paths whose
increments are centered on finite-measure events through the horizon. The initial phase
is measurable at time zero; subsequent phases are measurable at the preceding time.
The initial conditioning measure is sigma-finite, and phases need only hold almost everywhere. -/
theorem CubeBound.eLpNorm_predictableTransform_phase_le [SigmaFinite (μ.trim (F.le 0))]
    (hC : CubeBound 𝕜 E p C) (hp : p ≠ ∞)
    (X : (j : ℕ) → @SimpleFunc Ω (F j) E)
    (a₀ : @SimpleFunc Ω (F 0) 𝕜) (a : (j : ℕ) → @SimpleFunc Ω (F j) 𝕜)
    (hX : ∀ j < n, ∀ A, MeasurableSet[F j] A → μ A < ∞ →
      ∫ ω in A, (X (j + 1) ω - X j ω) ∂μ = 0)
    (ha₀ : ∀ᵐ ω ∂μ, ‖a₀ ω‖ = 1) (ha : ∀ j < n, ∀ᵐ ω ∂μ, ‖a j ω‖ = 1) :
    eLpNorm (SimpleFunc.predictableTransform
      (@SimpleFunc.map Ω (𝕜 × E) E (F 0) (fun z ↦ z.1 • z.2)
        (@SimpleFunc.pair Ω 𝕜 E (F 0) a₀ (X 0))) X a n) p μ ≤ C * eLpNorm (X n) p μ := by
  let Y := SimpleFunc.predictableTransform
    (@SimpleFunc.map Ω (𝕜 × E) E (F 0) (fun z ↦ z.1 • z.2)
      (@SimpleFunc.pair Ω 𝕜 E (F 0) a₀ (X 0))) X a
  by_cases hp0 : p = 0
  · subst p
    exact (eLpNorm_exponent_zero
      ((Y n).stronglyMeasurable.mono (F.le n)).aestronglyMeasurable).le.trans zero_le
  have hpos := ENNReal.toReal_pos hp0 hp
  have hC' : CubeBound 𝕜 E (.ofReal p.toReal) C := by
    rwa [ENNReal.ofReal_toReal hp]
  exact (hC'.zigzagConcave_burkholderEnvelope hpos).eLpNorm_simple_martingale_transform_le
    hp C (hC'.le_burkholderEnvelope hpos) (Nat.zero_le n)
    (fun j _ hj ↦ hX j hj) (fun j _ hj ↦ ha j hj)
    (fun j _ _ ↦ .of_forall fun ω ↦ SimpleFunc.predictableTransform_succ_apply _ _ _ j ω)
    (ha₀.mono fun ω hω ↦ by
      simpa only [Y, SimpleFunc.coe_predictableTransform, scalarTransform_zero, Nat.rec_zero]
        using hC'.burkholderEnvelope_nonpos_of_norm_eq_one hpos (X 0 ω) hω)

/-- A cube bound controls finite-range predictable phase transforms of adapted finite-range
paths with locally centered increments, including a measurable initial phase. The initial
conditioning measure is sigma-finite; the ambient measure need not be finite. All path and
coefficient conditions apply only through `n`, and phases need only hold almost everywhere. -/
theorem CubeBound.eLpNorm_scalarTransform_predictable_phase_le_of_finite_range
    [SigmaFinite (μ.trim (F.le 0))]
    (hC : CubeBound 𝕜 E p C) {f : ℕ → Ω → E}
    (hf : ∀ j ≤ n, StronglyMeasurable[F j] (f j))
    (hcenter : ∀ j < n, ∀ A, MeasurableSet[F j] A → μ A < ∞ →
      ∫ ω in A, (f (j + 1) ω - f j ω) ∂μ = 0) (hp : p ≠ ∞)
    (hfin : ∀ j ≤ n, (range (f j)).Finite) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, StronglyMeasurable[F (j - 1)] (v j))
    (hvfin : ∀ j ≤ n, (range (v j)).Finite)
    (hvphase : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖v j ω‖ = 1) :
    eLpNorm (scalarTransform v f n) p μ ≤ C * eLpNorm (f n) p μ := by
  -- Freeze the data at the horizon to construct bundled simple paths at every time.
  let X (j : ℕ) : @SimpleFunc Ω (F j) E :=
    @StronglyMeasurable.toSimpleFunc Ω E (F j) _ _ _
      ((hf (min j n) (min_le_right j n)).mono (F.mono (min_le_left j n)))
      (hfin _ (min_le_right j n))
  have hX (j : ℕ) (hj : j ≤ n) : ⇑(X j) = f j := by
    simp only [X, StronglyMeasurable.coe_toSimpleFunc, min_eq_left hj]
  let a₀ : @SimpleFunc Ω (F 0) 𝕜 :=
    @StronglyMeasurable.toSimpleFunc Ω 𝕜 (F 0) _ _ _ (hv 0 (Nat.zero_le n))
      (hvfin 0 (Nat.zero_le n))
  let a (j : ℕ) : @SimpleFunc Ω (F j) 𝕜 :=
    @StronglyMeasurable.toSimpleFunc Ω 𝕜 (F j) _ _ _
      ((hv (min (j + 1) n) (min_le_right _ _)).mono (F.mono (by omega)))
      (hvfin _ (min_le_right _ _))
  have ha (j : ℕ) (hj : j < n) : ⇑(a j) = v (j + 1) := by
    simp only [a, StronglyMeasurable.coe_toSimpleFunc, min_eq_left (by omega : j + 1 ≤ n)]
  have hbound := hC.eLpNorm_predictableTransform_phase_le (n := n) hp X a₀ a
    (fun j hj A hA hμA ↦ by
      simpa only [hX j (by omega), hX (j + 1) (by omega)] using hcenter j hj A hA hμA)
    (by simpa only [a₀, StronglyMeasurable.coe_toSimpleFunc] using hvphase 0 (Nat.zero_le n))
    (fun j hj ↦ by simpa only [ha j hj] using hvphase (j + 1) (by omega))
  rw [SimpleFunc.coe_predictableTransform,
    scalarTransform_congr_coeff _ (w := v) (by
      intro j hj
      cases j with
      | zero => simp only [Nat.rec_zero, a₀, StronglyMeasurable.coe_toSimpleFunc]
      | succ j => exact ha j (by omega)),
    eLpNorm_congr_ae (scalarTransform_congr_ae v
      (fun j hj ↦ .of_forall fun ω ↦ congrFun (hX j hj) ω)), hX n le_rfl] at hbound
  exact hbound

end TauCeti.UMD

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {f : ℕ → Ω → E} {p : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}

private theorem CubeBound.eLpNorm_scalarTransform_predictable_phase_map_le_of_finite_range
    [IsFiniteMeasure μ]
    (hC : CubeBound 𝕜 E p C) (hf : Martingale f F μ) (hptop : p ≠ ∞)
    (hfin : ∀ j ≤ n, (range (f j)).Finite) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, StronglyMeasurable[F (j - 1)] (v j))
    (hvfin : ∀ j ≤ n, (range (v j)).Finite) (b : ℕ → 𝕜 → 𝕜)
    (hb : ∀ j ≤ n, ∀ z, ‖b j z‖ = 1) :
    eLpNorm (scalarTransform (fun j ω ↦ b j (v j ω)) f n) p μ ≤ C * eLpNorm (f n) p μ := by
  let w (j : ℕ) (hj : j ≤ n) : @SimpleFunc Ω (F (j - 1)) 𝕜 :=
    @SimpleFunc.map Ω 𝕜 𝕜 (F (j - 1)) (b j)
      (@StronglyMeasurable.toSimpleFunc Ω 𝕜 (F (j - 1)) _ _ _ (hv j hj) (hvfin j hj))
  have heq (j : ℕ) (hj : j ≤ n) : ⇑(w j hj) = fun ω ↦ b j (v j ω) := by
    simp only [w, SimpleFunc.coe_map, StronglyMeasurable.coe_toSimpleFunc, Function.comp_def]
  exact hC.eLpNorm_scalarTransform_predictable_phase_le_of_finite_range
    (fun j _ ↦ hf.stronglyAdapted j) (fun j _ A hA _ ↦ by
      rw [integral_sub (hf.integrable _).integrableOn (hf.integrable _).integrableOn,
        hf.setIntegral_eq j.le_succ hA, sub_self]) hptop hfin _
    (fun j hj ↦ heq j hj ▸ (w j hj).stronglyMeasurable)
    (fun j hj ↦ heq j hj ▸ @SimpleFunc.finite_range Ω 𝕜 (F (j - 1)) (w j hj))
    (fun j hj ↦ .of_forall fun ω ↦ hb j hj (v j ω))

/-- For `1 ≤ p < ∞`, a cube bound controls predictable scalar contractions of finite-range
martingales on a finite measure space. Both path and coefficient ranges need only be finite
through the horizon, and the initial coefficient is measurable at time zero. -/
theorem CubeBound.eLpNorm_scalarTransform_predictable_le_of_finite_range [IsFiniteMeasure μ]
    (hC : CubeBound 𝕜 E p C) (hf : Martingale f F μ) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hfin : ∀ j ≤ n, (range (f j)).Finite) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, StronglyMeasurable[F (j - 1)] (v j))
    (hvfin : ∀ j ≤ n, (range (v j)).Finite) (hvbound : ∀ j ≤ n, ∀ ω, ‖v j ω‖ ≤ 1) :
    eLpNorm (scalarTransform v f n) p μ ≤ C * eLpNorm (f n) p μ := by
  classical
  -- Each value of each predictable coefficient is one coordinate for phase contraction.
  let u (j : Fin (n + 1)) : SimpleFunc Ω 𝕜 :=
    ((hv j (by omega)).mono (F.le _)).toSimpleFunc (hvfin j (by omega))
  have hu (j : Fin (n + 1)) : ⇑(u j) = v j := StronglyMeasurable.coe_toSimpleFunc _ _
  let V (j : Fin (n + 1)) := (u j).range
  let I := Σ j : Fin (n + 1), ↥(V j)
  let b (ε : I → 𝕜) (j : ℕ) (z : 𝕜) : 𝕜 :=
    if hj : j ≤ n then if hz : z ∈ V ⟨j, by omega⟩ then ε ⟨⟨j, by omega⟩, ⟨z, hz⟩⟩ else 1 else 1
  let w (ε : I → 𝕜) (j : ℕ) := fun ω ↦ b ε j (v j ω)
  let d (i : I) := (v i.1 ⁻¹' {i.2.val}).indicator (jumpDiff f i.1)
  have hsum (ε : I → 𝕜) : scalarTransform (w ε) f n = ∑ i : I, ε i • d i := by
    ext ω
    rw [scalarTransform_eq_sum_jumpDiff, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    simp only [Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hj : v j ω ∈ V j := hu j ▸ (u j).mem_range_self ω
    have hexp := (u j).map_apply_eq_sum_restrict_const
      (fun z ↦ b ε j z • jumpDiff f j ω) ω
    simp_rw [SimpleFunc.restrict_apply _ ((u j).measurableSet_fiber _)] at hexp
    rw [SimpleFunc.map_apply, hu, ← Finset.sum_coe_sort] at hexp
    simpa [w, d, b, Nat.le_of_lt_succ j.isLt, hj, hu, Set.indicator, smul_ite] using hexp
  have hm (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ :=
    (((hf.stronglyAdapted j).mono (F.le j)).memLp_iff_eq_top_or_integrable (hfin j hj)).2
      (Or.inr (hf.integrable j))
  have hd (i : I) : MemLp (d i) p μ :=
    (memLp_jumpDiff hm (by omega : i.1.val ≤ n)).indicator
      ((((hv i.1 (by omega)).mono
        (F.le (i.1.val - 1))).measurable (measurableSet_singleton _)).nullMeasurableSet)
  have hphase (ε : I → 𝕜) (hε : ∀ i, ‖ε i‖ = 1) :=
    hC.eLpNorm_scalarTransform_predictable_phase_map_le_of_finite_range
      hf hptop hfin v hv hvfin (b ε)
      (fun j hj z ↦ by dsimp only [b]; split_ifs <;> simp [hε])
  have h := eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp
    (s := Finset.univ) (fun i _ ↦ hd i)
    (fun ε hε ↦ by rw [← hsum]; exact hphase ε hε)
    (t := 1) (a := fun i : I ↦ i.2.val) (fun i _ ↦ by
      obtain ⟨ω, hω⟩ := (u i.1).mem_range.mp i.2.property
      simpa [hu, ← hω] using hvbound i.1 (by omega) ω)
  rw [← hsum] at h
  have heq : scalarTransform (w (fun i : I ↦ i.2.val)) f n = scalarTransform v f n :=
    scalarTransform_congr_coeff f (fun j hj ↦ by
      funext ω
      have hmem : v j ω ∈ V ⟨j, by omega⟩ :=
        hu ⟨j, by omega⟩ ▸ (u ⟨j, by omega⟩).mem_range_self ω
      simp [w, b, hj, hmem])
  simpa only [ENNReal.coe_one, one_mul, heq] using h

end TauCeti.UMD
