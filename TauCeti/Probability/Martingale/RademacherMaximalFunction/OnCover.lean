/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.RademacherMaximalFunction
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.OnCover.SimpleApproximation

/-!
# The RMF property on general filtrations

The predicate `TauCeti.RMFBound` tests the Rademacher maximal function `R_N f` only on martingales
on finite probability spaces. This file shows that the same constant works for every martingale
on a cover (`TauCeti.MartingaleOnCover`) indexed by `ℕ` whose levels up to the horizon lie in
`Lᵖ`, `1 ≤ p < ∞`, on any measure space whose initial filtration level is σ-finite. The measure
may be infinite and the terminal value need not be integrable.

Taking increasing horizons gives the formulation by the supremum over all times: for a
martingale on a cover with levels in `Lᵖ`, `‖sup_N R_N f‖_p ≤ C sup_N ‖f_N‖_p`. For a two-sided
path indexed by `ℤ`, taking increasing windows `[a, a + N]` gives the same bound for the supremum
of the Rademacher maximal functions of all windows. Conversely, the two-sided bound for all
martingales on a cover restricts to the finite tests, so the two formulations of the RMF property
have the same admissible constants.

The proof of the extension has two steps, as for martingale type and cotype in
`TauCeti.Probability.Martingale.TypeCotype.OnCover`.

* A martingale for a finite nonzero measure whose levels up to time `n` take finitely many values
  factors, up to time `n`, through a martingale on a finite probability space
  (`MeasureTheory.Martingale.exists_fin_probability_factor_of_finite_range`). The `Lᵖ` norms of
  the terminal value and of the Rademacher maximal function change by the same constant factor.
* A martingale on a cover with `Lᵖ` levels is approximated within `δ` in `Lᵖ` up to time `n` by a
  finitely-valued martingale for the measure restricted to a set of finite measure
  (`TauCeti.MartingaleOnCover.exists_simple_martingale_eLpNorm_sub_lt`). The `Lᵖ` norms of the
  Rademacher maximal functions of the two processes differ by at most `(n + 1) δ`
  (`TauCeti.eLpNorm_rademacherMaximalFunction_le_add`). Letting `δ → 0` gives the bound.

## Main results

* `TauCeti.RMFBound.eLpNorm_le_of_finite_range`: an RMF bound tested on finite probability spaces
  holds with the same constant for finitely-valued martingales on finite measure spaces.
* `TauCeti.RMFBound.eLpNorm_le_of_martingaleOnCover`: an RMF bound tested on finite probability
  spaces holds with the same constant for martingales on a cover with `Lᵖ` levels.
* `TauCeti.RMFBound.eLpNorm_iSup_le_of_martingaleOnCover`: the bound for the supremum over all
  horizons.
* `TauCeti.RMFBound.eLpNorm_iSup_window_le_of_martingaleOnCover`: the bound for the supremum over
  all windows of a two-sided path.
* `TauCeti.rmfBound_iff_forall_martingaleOnCover_int`: the finite tests and the two-sided paths
  have the same admissible constants.

## References

* M. Kemppainen, *On the Rademacher maximal function*, Studia Math. 203 (2011), 1–31.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.6, pp. 249–253.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X] [CompleteSpace X] {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {p : ℝ} {C : ℝ≥0}

/-- An RMF bound holds with the same constant for every martingale on a finite measure space whose
levels up to the horizon take finitely many values. -/
theorem RMFBound.eLpNorm_le_of_finite_range (h : RMFBound 𝕜 X p C) [IsFiniteMeasure μ]
    {G : Filtration ℕ m} {g : ℕ → Ω → X} (hg : Martingale g G μ) {n : ℕ}
    (hfin : ∀ j ≤ n, (range (g j)).Finite) :
    eLpNorm (rademacherMaximalFunction 𝕜 g n) (.ofReal p) μ ≤ C * eLpNorm (g n) (.ofReal p) μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  obtain ⟨N, π, ν, F, f, hν, hf, hfg, k, hk0, hk, hX, hE⟩ :=
    hg.exists_fin_probability_factor_of_finite_range hμ hfin (.ofReal p)
  have hR : (fun x ↦ ‖rademacherMaximalFunction 𝕜 f n x‖ₑ) ∘ π =
      fun ω ↦ ‖rademacherMaximalFunction 𝕜 g n ω‖ₑ := by
    funext ω
    exact congrArg (‖·‖ₑ) (rademacherMaximalFunction_congr fun j hj ↦ congrFun (hfg j hj) ω)
  have hRf : AEStronglyMeasurable (rademacherMaximalFunction 𝕜 f n) ν :=
    aestronglyMeasurable_rademacherMaximalFunction fun j _ ↦
      ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable
  have hRg : AEStronglyMeasurable (rademacherMaximalFunction 𝕜 g n) μ :=
    aestronglyMeasurable_rademacherMaximalFunction fun j _ ↦
      ((hg.stronglyAdapted j).mono (G.le j)).aestronglyMeasurable
  have hb := h.eLpNorm_le hf n
  rw [← eLpNorm_eNorm _ hRf, hE, hR, eLpNorm_eNorm _ hRg, hX, hfg n le_rfl, mul_left_comm,
    ENNReal.mul_le_mul_iff_right hk0 hk] at hb
  exact hb

variable {ℱ : Filtration ℕ m} {f : ℕ → Ω → X}

/-- **The RMF property on general filtrations.** An RMF bound with exponent `p ≥ 1` and constant
`C`, tested on finite probability spaces, holds for every martingale on a cover whose levels up to
time `n` lie in `Lᵖ`, on a filtration whose initial level is σ-finite. -/
theorem RMFBound.eLpNorm_le_of_martingaleOnCover (h : RMFBound 𝕜 X p C) (hp : 1 ≤ p)
    [SigmaFinite (μ.trim (ℱ.le 0))] (hf : MartingaleOnCover f ℱ μ) {n : ℕ}
    (hL : ∀ j ≤ n, MemLp (f j) (.ofReal p) μ) :
    eLpNorm (rademacherMaximalFunction 𝕜 f n) (.ofReal p) μ ≤ C * eLpNorm (f n) (.ofReal p) μ := by
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- Approximate within `δ`, where `(C + n + 1) δ < ε`.
  have hK : (C : ℝ≥0∞) + (n + 1) ≠ ∞ := by finiteness
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hK (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨s, G, g, -, hμs, hg, -, -, -, hgfin, hfg, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt hp' ENNReal.ofReal_ne_top hL
      (ENNReal.coe_ne_zero.2 hδ.ne')
  have := isFiniteMeasure_restrict.2 hμs.ne
  have hgm (j : ℕ) : AEStronglyMeasurable (g j) μ :=
    ((hg.stronglyAdapted j).mono (G.le j)).aestronglyMeasurable
  -- Off `s` the approximant and its Rademacher maximal function vanish.
  have hgn : eLpNorm (g n) (.ofReal p) (μ.restrict s) = eLpNorm (g n) (.ofReal p) μ :=
    eLpNorm_restrict_eq_of_support_subset (hgm n) fun ω hω ↦
      not_not.1 fun hωs ↦ hω ((hgfin n).2 ω hωs)
  have hRs : eLpNorm (rademacherMaximalFunction 𝕜 g n) (.ofReal p) (μ.restrict s) =
      eLpNorm (rademacherMaximalFunction 𝕜 g n) (.ofReal p) μ :=
    eLpNorm_restrict_eq_of_support_subset
      (aestronglyMeasurable_rademacherMaximalFunction fun j _ ↦ hgm j) fun ω hω ↦
        not_not.1 fun hωs ↦ hω <| by
          have h0 : (fun j : Fin (n + 1) ↦ g j ω) = 0 := funext fun j ↦ (hgfin j).2 ω hωs
          rw [rademacherMaximalFunction_def, h0, rademacherMaximalNorm_zero]
  calc eLpNorm (rademacherMaximalFunction 𝕜 f n) (.ofReal p) μ
      ≤ eLpNorm (rademacherMaximalFunction 𝕜 g n) (.ofReal p) μ + (n + 1) * δ :=
        eLpNorm_rademacherMaximalFunction_le_add hp' (fun j hj ↦ (hL j hj).aestronglyMeasurable)
          (fun j _ ↦ hgm j) fun j hj ↦ (hfg j hj).le
    _ ≤ C * eLpNorm (g n) (.ofReal p) μ + (n + 1) * δ := by
        rw [← hRs, ← hgn]
        gcongr
        exact h.eLpNorm_le_of_finite_range hg fun j _ ↦ (hgfin j).1
    _ ≤ C * (eLpNorm (f n) (.ofReal p) μ + δ) + (n + 1) * δ := by
        gcongr
        calc eLpNorm (g n) (.ofReal p) μ
            ≤ eLpNorm (f n) (.ofReal p) μ + eLpNorm (g n - f n) (.ofReal p) μ := by
              simpa using eLpNorm_add_le (f := f n) (g := g n - f n) hp'
          _ ≤ eLpNorm (f n) (.ofReal p) μ + δ := by
              rw [eLpNorm_sub_comm]
              exact add_le_add le_rfl (hfg n le_rfl).le
    _ = C * eLpNorm (f n) (.ofReal p) μ + (C + (n + 1)) * δ := by ring
    _ ≤ C * eLpNorm (f n) (.ofReal p) μ + ε := by
        gcongr
        rw [mul_comm]
        exact hδε.le

/-- **The RMF property over all horizons.** An RMF bound with exponent `p ≥ 1` and constant `C`
bounds the `Lᵖ` norm of the supremum over all horizons of the Rademacher maximal function of a
martingale on a cover with levels in `Lᵖ` by `C sup_N ‖f N‖_p`, on a filtration whose initial
level is σ-finite. -/
theorem RMFBound.eLpNorm_iSup_le_of_martingaleOnCover (h : RMFBound 𝕜 X p C) (hp : 1 ≤ p)
    [SigmaFinite (μ.trim (ℱ.le 0))] (hf : MartingaleOnCover f ℱ μ)
    (hL : ∀ j, MemLp (f j) (.ofReal p) μ) :
    eLpNorm (fun ω ↦ ⨆ N, ‖rademacherMaximalFunction 𝕜 f N ω‖ₑ) (.ofReal p) μ ≤
      C * ⨆ N, eLpNorm (f N) (.ofReal p) μ := by
  have hR (N : ℕ) : AEStronglyMeasurable (rademacherMaximalFunction 𝕜 f N) μ :=
    aestronglyMeasurable_rademacherMaximalFunction fun j _ ↦ (hL j).aestronglyMeasurable
  rw [eLpNorm_iSup_eq_iSup_eLpNorm (fun N ↦ (hR N).eNorm) (.of_forall fun ω M N hMN ↦ ?_)]
  · refine iSup_le fun N ↦ ?_
    rw [eLpNorm_eNorm _ (hR N)]
    exact (h.eLpNorm_le_of_martingaleOnCover hp hf fun j _ ↦ hL j).trans
      (mul_le_mul' le_rfl (le_iSup (fun N ↦ eLpNorm (f N) (.ofReal p) μ) N))
  · simp only [Real.eNorm_of_nonneg (rademacherMaximalFunction_nonneg f _ ω)]
    exact ENNReal.ofReal_le_ofReal (rademacherMaximalFunction_monotone f ω hMN)

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- Moving the start of a window one step back and lengthening it by one step does not decrease
the Rademacher maximal function. -/
private theorem rademacherMaximalFunction_window_succ_le (f : ℤ → Ω → X) (a : ℤ) (N : ℕ)
    (ω : Ω) :
    ‖rademacherMaximalFunction 𝕜 (fun j : ℕ ↦ f (a + 1 + j)) N ω‖ₑ ≤
      ‖rademacherMaximalFunction 𝕜 (fun j : ℕ ↦ f (a + j)) (N + 1) ω‖ₑ := by
  simp only [Real.eNorm_of_nonneg (rademacherMaximalFunction_nonneg _ _ ω)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx : ((fun j : Fin (N + 2) ↦ f (a + (j : ℕ)) ω) ∘ Fin.succ) =
      fun j : Fin (N + 1) ↦ f (a + 1 + (j : ℕ)) ω := by
    funext j
    simp only [Function.comp_apply, Fin.val_succ]
    congr 1
    push_cast
    ring
  rw [rademacherMaximalFunction_def, rademacherMaximalFunction_def, ← hx]
  exact (Fin.succ_injective _).rademacherMaximalNorm_comp_le _

/-- **The RMF property on two-sided paths.** An RMF bound with exponent `p ≥ 1` and constant `C`
bounds the `Lᵖ` norm of the supremum of the Rademacher maximal functions over all windows
`[a, a + N]` of a martingale on a cover indexed by `ℤ` with levels in `Lᵖ` by
`C sup_n ‖f n‖_p`, on a σ-finite filtration. -/
theorem RMFBound.eLpNorm_iSup_window_le_of_martingaleOnCover (h : RMFBound 𝕜 X p C) (hp : 1 ≤ p)
    {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ] {f : ℤ → Ω → X}
    (hf : MartingaleOnCover f ℱ μ) (hL : ∀ n, MemLp (f n) (.ofReal p) μ) :
    eLpNorm (fun ω ↦ ⨆ (a : ℤ) (N : ℕ),
        ‖rademacherMaximalFunction 𝕜 (fun j : ℕ ↦ f (a + j)) N ω‖ₑ) (.ofReal p) μ ≤
      C * ⨆ n, eLpNorm (f n) (.ofReal p) μ := by
  -- `W a` is the supremum over the windows starting at `a`.
  set W : ℤ → Ω → ℝ≥0∞ := fun a ω ↦
    ⨆ N : ℕ, ‖rademacherMaximalFunction 𝕜 (fun j : ℕ ↦ f (a + j)) N ω‖ₑ
  have hanti (ω : Ω) : Antitone (W · ω) := antitone_int_of_succ_le fun a ↦
    iSup_le fun N ↦ le_iSup_of_le (N + 1) (rademacherMaximalFunction_window_succ_le f a N ω)
  have hWa (a : ℤ) : eLpNorm (W a) (.ofReal p) μ ≤ C * ⨆ n, eLpNorm (f n) (.ofReal p) μ := by
    have hτ : Monotone fun j : ℕ ↦ a + j := fun i j hij ↦ by simpa using hij
    refine (h.eLpNorm_iSup_le_of_martingaleOnCover hp (hf.comp hτ) fun j ↦ hL _).trans ?_
    exact mul_le_mul' le_rfl (iSup_le fun N ↦ le_iSup (fun n ↦ eLpNorm (f n) (.ofReal p) μ) _)
  have hWm (a : ℤ) : AEMeasurable (W a) μ := AEMeasurable.iSup fun N ↦
    (aestronglyMeasurable_rademacherMaximalFunction fun j _ ↦ (hL _).aestronglyMeasurable).eNorm
  -- Every window is contained in one starting at some `-k`, `k : ℕ`.
  have hsup : (fun ω ↦ ⨆ (a : ℤ) (N : ℕ),
      ‖rademacherMaximalFunction 𝕜 (fun j : ℕ ↦ f (a + j)) N ω‖ₑ) =
        fun ω ↦ ⨆ k : ℕ, W (-k) ω := by
    funext ω
    refine le_antisymm (iSup_le fun a ↦ le_iSup_of_le a.natAbs (hanti ω ?_))
      (iSup_le fun k ↦ le_iSup_of_le (-(k : ℤ)) le_rfl)
    omega
  rw [hsup, eLpNorm_iSup_eq_iSup_eLpNorm (fun k ↦ hWm _)
    (.of_forall fun ω k l hkl ↦ hanti ω (neg_le_neg (Nat.cast_le.2 hkl)))]
  exact iSup_le fun k ↦ hWa _

/-- The admissible constants of an RMF bound with exponent `p ≥ 1` are the same on finite
probability spaces as for the windows of all two-sided martingales on a cover with `Lᵖ` levels, on
σ-finite filtrations. -/
theorem rmfBound_iff_forall_martingaleOnCover_int (hp : 1 ≤ p) :
    RMFBound 𝕜 X p C ↔
      ∀ (S : Type) [m : MeasurableSpace S] (μ : Measure S) (ℱ : Filtration ℤ m)
        [SigmaFiniteFiltration μ ℱ] (f : ℤ → S → X), MartingaleOnCover f ℱ μ →
        (∀ n, MemLp (f n) (.ofReal p) μ) →
        eLpNorm (fun ω ↦ ⨆ (a : ℤ) (N : ℕ),
            ‖rademacherMaximalFunction 𝕜 (fun j : ℕ ↦ f (a + j)) N ω‖ₑ) (.ofReal p) μ ≤
          C * ⨆ n, eLpNorm (f n) (.ofReal p) μ := by
  refine ⟨fun h S _ μ ℱ _ f hf hL ↦ h.eLpNorm_iSup_window_le_of_martingaleOnCover hp hf hL,
    fun H ↦ rmfBound_iff.2 fun S _ _ ν _ F f hf N ↦ ?_⟩
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  -- Extend the path to `ℤ`, constant before time `0` and after time `N`.
  set τ : ℤ → ℕ := fun n ↦ min n.toNat N with hτdef
  have hτ : Monotone τ := fun i j hij ↦ min_le_min_right N (Int.toNat_le_toNat hij)
  have hg := (hf.comp hτ).martingaleOnCover
  have hfm (j : ℕ) : AEStronglyMeasurable (f j) ν :=
    ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable
  have hL (n : ℤ) : MemLp (f (τ n)) (.ofReal p) ν :=
    MemLp.of_bound (hfm _) (∑ x, ‖f (τ n) x‖) (.of_forall fun x ↦
      Finset.single_le_sum (f := fun x ↦ ‖f (τ n) x‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ x))
  have hb := H S ν (F.comp hτ) (fun n ↦ f (τ n)) hg hL
  -- The window `[0, N]` of the extended path is the original path up to time `N`.
  have hR (ω : S) : ‖rademacherMaximalFunction 𝕜 f N ω‖ₑ ≤
      ⨆ (a : ℤ) (M : ℕ), ‖rademacherMaximalFunction 𝕜 (fun j : ℕ ↦ f (τ (a + j))) M ω‖ₑ := by
    refine le_iSup_of_le 0 (le_iSup_of_le N (le_of_eq ?_))
    exact congrArg (‖·‖ₑ) (rademacherMaximalFunction_congr fun j hj ↦ by simp [hτdef, hj])
  have hfN : ⨆ n, eLpNorm (f (τ n)) (.ofReal p) ν ≤ eLpNorm (f N) (.ofReal p) ν :=
    iSup_le fun n ↦ hf.martingaleOnCover.eLpNorm_le (min_le_right _ _) hp'
  calc eLpNorm (rademacherMaximalFunction 𝕜 f N) (.ofReal p) ν
      ≤ eLpNorm (fun ω ↦ ⨆ (a : ℤ) (M : ℕ),
          ‖rademacherMaximalFunction 𝕜 (fun j : ℕ ↦ f (τ (a + j))) M ω‖ₑ) (.ofReal p) ν :=
        eLpNorm_mono_eNorm (aestronglyMeasurable_rademacherMaximalFunction fun j _ ↦ hfm j)
          fun ω ↦ (hR ω).trans_eq (eNorm_eq_self _).symm
    _ ≤ C * ⨆ n, eLpNorm (f (τ n)) (.ofReal p) ν := hb
    _ ≤ C * eLpNorm (f N) (.ofReal p) ν := by gcongr

end TauCeti
