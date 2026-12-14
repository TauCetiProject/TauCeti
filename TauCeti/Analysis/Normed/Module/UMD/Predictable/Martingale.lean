/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Predictable.FiniteRange
public import TauCeti.Probability.Martingale.OnCover.SimpleApproximation
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Predictable contractions on general martingales

A UMD cube bound controls predictable scalar contractions with the same constant,
including a coefficient measurable at the initial level acting on the initial value.
The path may be a martingale on a cover, the measure may be infinite, and only the
initial conditioning measure must be sigma-finite. No terminal Lᵖ assumption is needed.

Finite-range predictable phase estimates extend to contractions by grouping the
increments according to the finitely many values of their coefficients. Joint simple
approximation of the path and its multiplied increments then preserves the constant.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 4.4, pp. 300–301 and 324–328.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {f : ℕ → Ω → E} {p : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}

private theorem CubeBound.predictable_finite_range_phase_map [IsFiniteMeasure μ]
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

private theorem CubeBound.predictable_finite_range [IsFiniteMeasure μ]
    (hC : CubeBound 𝕜 E p C) (hf : Martingale f F μ) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hfin : ∀ j ≤ n, (range (f j)).Finite) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, StronglyMeasurable[F (j - 1)] (v j))
    (hvfin : ∀ j ≤ n, (range (v j)).Finite) (hvbound : ∀ j ≤ n, ∀ ω, ‖v j ω‖ ≤ 1) :
    eLpNorm (scalarTransform v f n) p μ ≤ C * eLpNorm (f n) p μ := by
  classical
  -- Each value of each predictable coefficient is one coordinate for phase contraction.
  let V (j : Fin (n + 1)) := (hvfin j (by omega)).toFinset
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
    have hj : v j ω ∈ V j := (hvfin j (by omega)).mem_toFinset.mpr (mem_range_self ω)
    simp only [w, b, dite_eq_left (Nat.le_of_lt_succ j.isLt), dite_eq_left hj]
    symm
    rw [Finset.sum_eq_single (⟨v j ω, hj⟩ : V j)]
    · simp [d]
    · intro z _ hz
      have hne : v j ω ≠ z.val := fun h ↦ hz (Subtype.ext h.symm)
      simp [d, hne]
    · simp
  have hm (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ :=
    (((hf.stronglyAdapted j).mono (F.le j)).memLp_iff_eq_top_or_integrable (hfin j hj)).2
      (Or.inr (hf.integrable j))
  have hd (i : I) : MemLp (d i) p μ := by
    have hj : MemLp (jumpDiff f i.1) p μ := by
      cases h : i.1.val with
      | zero => exact (hm 0 (by omega)).ae_eq (.of_forall fun ω ↦ (jumpDiff_zero f ω).symm)
      | succ j =>
        exact ((hm (j + 1) (by omega)).sub (hm j (by omega))).ae_eq
          (.of_forall fun ω ↦ (jumpDiff_succ f j ω).symm)
    exact hj.indicator ((((hv i.1 (by omega)).mono
      (F.le (i.1.val - 1))).measurable (measurableSet_singleton _)).nullMeasurableSet)
  have hphase (ε : I → 𝕜) (hε : ∀ i, ‖ε i‖ = 1) :=
    hC.predictable_finite_range_phase_map hf hptop hfin v hv hvfin (b ε)
      (fun j hj z ↦ by dsimp only [b]; split_ifs <;> simp [hε])
  have h := eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp
    (s := Finset.univ) (fun i _ ↦ hd i)
    (fun ε hε ↦ by rw [← hsum]; exact hphase ε hε)
    (t := 1) (a := fun i : I ↦ i.2.val) (fun i _ ↦ by
      obtain ⟨ω, hω⟩ := (hvfin i.1 (by omega)).mem_toFinset.mp i.2.property
      simpa [← hω] using hvbound i.1 (by omega) ω)
  rw [← hsum] at h
  have heq : scalarTransform (w (fun i : I ↦ i.2.val)) f n = scalarTransform v f n :=
    scalarTransform_congr_coeff f (fun j hj ↦ by funext ω; simp [w, b, hj, V])
  simpa only [ENNReal.coe_one, one_mul, heq] using h

private theorem CubeBound.predictable_approx_bound [SigmaFinite (μ.trim (F.le 0))]
    (hC : CubeBound 𝕜 E p C) (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hL : ∀ j ≤ n, MemLp (f j) p μ) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, StronglyMeasurable[F (j - 1)] (v j))
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    eLpNorm (scalarTransform v f n) p μ ≤
      C * eLpNorm (f n) p μ + ((C : ℝ≥0∞) + (n + 1)) * δ := by
  obtain ⟨s, G, g, w, hs, hμs, hg, -, -, hGfin, hgfin, hw0, hw, -, hwB,
      hfg, hinit, hincr, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt_and_eLpNorm_smul_increment_sub_lt hp hptop hL
      (hv 0 (Nat.zero_le n)) (fun j hj ↦ by simpa using hv (j + 1) (by omega))
      (fun j hj ↦ ((hB j hj).trans_lt (by simp)).ne) hδ
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  have hwm (j : ℕ) (hj : j ≤ n) : StronglyMeasurable[G (j - 1)] (w j) := by
    cases j with
    | zero => exact hw0
    | succ j => simpa only [Nat.add_sub_cancel] using hw j (by omega)
  have htest := hC.predictable_finite_range hg hp hptop (fun j _ ↦ (hgfin j).1) w hwm
    (fun j hj ↦ (hwm j hj).finite_range_of_finite_measurableSet (hGfin _))
    (fun j hj ω ↦ by
      have h := (hwB j hj ω).trans (hB j hj)
      rw [eNorm_eq_nnNorm] at h
      exact_mod_cast h)
  have hnorm (u : Ω → E) (hu : ∀ ω ∉ s, u ω = 0) :
      eLpNorm u p (μ.restrict s) = eLpNorm u p μ := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (F.le 0 _ hs).nullMeasurableSet]
    congr 1
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω, hu]
  rw [hnorm (g n) (hgfin n).2, hnorm _ (fun ω hω ↦
    scalarTransform_apply_eq_zero w (fun j ↦ (hgfin j).2 ω hω) n)] at htest
  have herr : eLpNorm (scalarTransform v f n - scalarTransform w g n) p μ ≤ (n + 1) * δ := by
    refine (eLpNorm_scalarTransform_sub_le hp v w f g n).trans ?_
    calc
      _ ≤ δ + ∑ _j ∈ Finset.range n, δ :=
        add_le_add hinit.le (Finset.sum_le_sum fun j hj ↦ (hincr j (Finset.mem_range.mp hj)).le)
      _ = _ := by simp [add_mul, add_comm]
  have hterminal := eLpNorm_sub_le (f := f n) (g := f n - g n) (μ := μ) hp
  rw [sub_sub_cancel] at hterminal
  have htri := eLpNorm_add_le (f := scalarTransform v f n - scalarTransform w g n)
    (g := scalarTransform w g n) (μ := μ) hp
  rw [sub_add_cancel] at htri
  calc
    _ ≤ (n + 1) * δ + C * eLpNorm (g n) p μ := htri.trans (add_le_add herr htest)
    _ ≤ (n + 1) * δ + C * (eLpNorm (f n) p μ + δ) :=
      add_le_add le_rfl (mul_le_mul' le_rfl (hterminal.trans
        (add_le_add le_rfl (hfg n le_rfl).le)))
    _ = _ := by ring

/-- A UMD cube bound controls every predictable scalar contraction with the same
constant, including its initial coefficient. The path may be a martingale on a cover
on an infinite measure space; only the initial conditioning measure must be sigma-finite.
No Lᵖ membership assumption is needed. Almost-everywhere predictability and essential
coefficient bounds are required only through the terminal time. -/
theorem CubeBound.eLpNorm_scalarTransform_predictable_le_of_martingaleOnCover
    [SigmaFinite (μ.trim (F.le 0))] (hC : CubeBound 𝕜 E p C)
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (v : ℕ → Ω → 𝕜) (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) :
    eLpNorm (scalarTransform v f n) p μ ≤ C * eLpNorm (f n) p μ := by
  let w (j : ℕ) := if hj : j ≤ n then (hv j hj).mk (v j) else 0
  have hw (j : ℕ) (hj : j ≤ n) : StronglyMeasurable[F (j - 1)] (w j) := by
    simpa only [w, dite_eq_left hj] using (hv j hj).stronglyMeasurable_mk
  have heq (j : ℕ) (hj : j ≤ n) : v j =ᵐ[μ] w j := by
    simpa only [w, dite_eq_left hj] using (hv j hj).ae_eq_mk
  have hT : scalarTransform v f n =ᵐ[μ] scalarTransform w f n := by
    filter_upwards [ae_all_iff.2 fun j : Fin (n + 1) ↦ heq j (by omega)] with ω hω
    simp only [scalarTransform_apply, hω ⟨0, by omega⟩]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hω ⟨j + 1, by simpa using Finset.mem_range.mp hj⟩]
  rw [eLpNorm_congr_ae hT]
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (scalarTransform w f n) 0]
  have hCpos : C ≠ 0 := ne_of_gt
    (zero_lt_one.trans_le (hC.one_le (zero_lt_one.trans_le hp).ne'))
  by_cases htop : eLpNorm (f n) p μ = ∞
  · simp [htop, hCpos]
  have hfn : MemLp (f n) p μ := (memLp_iff_eLpNorm_of_ne_zero
    (zero_lt_one.trans_le hp).ne').2 (lt_top_iff_ne_top.2 htop)
  have hL (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ := by
    have : SigmaFinite (μ.trim (F.le j)) := sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
    exact hf.memLp_of_le hj hp hfn
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_mul_lt
    (a := (C : ℝ≥0∞) + (n + 1)) (by finiteness) (ENNReal.coe_pos.2 hε).ne'
  exact (hC.predictable_approx_bound hf hp hptop hL w hw
    (fun j hj ↦ (eLpNorm_congr_ae (heq j hj)).symm.le.trans (hB j hj)) hδ.ne').trans
    (add_le_add le_rfl (by rw [mul_comm]; exact hδε.le))

end TauCeti.UMD
