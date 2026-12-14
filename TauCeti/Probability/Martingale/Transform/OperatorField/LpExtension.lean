/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Probability.Martingale.Convergence.Generated
import TauCeti.Probability.Martingale.OnCover.Stopping

/-!
# Extending martingale transforms from finite tests to `Lᵖ`

Let `ℱ` be a filtration indexed by `ℤ` on whose levels the measure is σ-finite, and let
`z : Ω → E →L[ℝ] Y` and `v : ℤ → Ω → E →L[ℝ] Y` be coefficient fields. A *finite test* on the
window `[a, b]` is a martingale on a cover (`TauCeti.MartingaleOnCover`) that is constant up to
time `a` and from time `b` on. Its martingale transform (`TauCeti.martingaleTransform`) is

`T g = z (g a) + ∑_{a < j ≤ b} v j (g j - g (j - 1))`.

Suppose that `T` is bounded on finite tests in `Lᵖ`, `1 < p < ∞`, that is
`‖T g‖_p ≤ K ‖g b‖_p` for every finite test `g` with `g b ∈ Lᵖ`. This file extends `T` to a
bounded operator on all of `Lᵖ`.

* `TauCeti.exists_Lp_extension_martingaleTransform`: if the filtration generates the
  σ-algebra of `Ω`, there is a unique continuous linear operator `T` on `Lᵖ` that agrees with the
  martingale transform on finite tests. Its norm is at most `K`. For every `u ∈ Lᵖ`, every
  family `f` of relative conditional expectations of `u` with respect to the levels `ℱ j` and
  every almost everywhere backward limit `c` of `f`, the truncations
  `z c + ∑_{a < j ≤ b} v j (f j - f (j - 1))` converge to `T u` in `Lᵖ` as `a → -∞` and
  `b → ∞` independently.

No measurability of the coefficients is assumed: a function with finite `Lᵖ` seminorm is almost
everywhere strongly measurable, so the bound on finite tests forces the transforms to be
measurable. The constant `K` and the coefficients are fixed; bounds on the coefficients themselves
are neither assumed nor concluded.

## Implementation notes

The truncation of the transform of `u` to a window `[a, b]` is the transform of the finite test
`n ↦ c + (f (min n b) - f (min n a))` (`TauCeti.MartingaleOnCover.add_sub_min`,
`TauCeti.martingaleTransform_add_sub_min`), whose terminal value `c + (f b - f a)` tends to `u` in
`Lᵖ` (`MeasureTheory.MemLp.exists_martingaleOnCover_tendsto_eLpNorm_add_sub_sub`). Uniqueness
follows from the density of the terminal values of finite tests
(`MeasureTheory.MemLp.exists_martingaleOnCover_eLpNorm_sub_lt`). The difference
of two such tests is a finite test on a window containing both, so the bound on finite tests
makes the truncations a Cauchy net in `Lᵖ`. Their limit does not depend on the choice of `f` and
`c`, which are unique almost everywhere, and it is additive and homogeneous in `u` because the
truncations are.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5.a, 3.5.4–3.5.5 and 3.5.9, pp. 223–226 (the extension of martingale
  transforms from finite martingales).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Filtration ℤ m} {p : ℝ≥0∞}

/-! ### The extension -/

section Extension

variable {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {K : ℝ≥0}

/-- The truncation of the transform with initial value `c` to the window `(t.1, t.2]`. -/
private def truncation (z : Ω → E →L[ℝ] Y) (v : ℤ → Ω → E →L[ℝ] Y) (c : Ω → E)
    (f : ℤ → Ω → E) (t : ℤ × ℤ) (ω : Ω) : Y :=
  z ω (c ω) + ∑ j ∈ Ioc t.1 t.2, v j ω (f j ω - f (j - 1) ω)

omit [CompleteSpace E] in
private theorem truncation_add (c c' : Ω → E) (f f' : ℤ → Ω → E) (t : ℤ × ℤ) :
    truncation z v (c + c') (f + f') t = truncation z v c f t + truncation z v c' f' t := by
  ext ω
  simp only [truncation, Pi.add_apply, map_add, add_sub_add_comm, sum_add_distrib]
  abel

omit [CompleteSpace E] in
private theorem truncation_smul (r : ℝ) (c : Ω → E) (f : ℤ → Ω → E) (t : ℤ × ℤ) :
    truncation z v (r • c) (r • f) t = r • truncation z v c f t := by
  ext ω
  simp only [truncation, Pi.smul_apply, ← smul_sub, map_smul, smul_add, smul_sum]

/-- The truncation as an element of `Lᵖ`, and `0` when it is not in `Lᵖ`. -/
private noncomputable def truncationLp (z : Ω → E →L[ℝ] Y) (v : ℤ → Ω → E →L[ℝ] Y)
    (p : ℝ≥0∞) (μ : Measure Ω) (c : Ω → E) (f : ℤ → Ω → E) (t : ℤ × ℤ) : Lp Y p μ :=
  open scoped Classical in
  if h : MemLp (truncation z v c f t) p μ then h.toLp _ else 0

omit [CompleteSpace E] in
private theorem coeFn_truncationLp {c : Ω → E} {f : ℤ → Ω → E} {t : ℤ × ℤ}
    (h : MemLp (truncation z v c f t) p μ) :
    truncationLp z v p μ c f t =ᵐ[μ] truncation z v c f t := by
  simp only [truncationLp, h, ↓reduceDIte]
  exact h.coeFn_toLp

omit [CompleteSpace E] in
/-- On a window `t.1 ≤ t.2` the truncation is the transform of a finite test with terminal value
`c' + (g t.2 - g t.1)`. -/
private theorem truncation_ae_eq {c c' : Ω → E} {f g : ℤ → Ω → E}
    (h : ∀ᵐ ω ∂μ, c ω = c' ω ∧ ∀ j, f j ω = g j ω) (t : ℤ × ℤ) (ht : t.1 ≤ t.2) :
    truncation z v c f t =ᵐ[μ]
      martingaleTransform z v t.1 (fun n ↦ c' + (g (min n t.2) - g (min n t.1))) t.2 := by
  filter_upwards [h] with ω hω
  rw [martingaleTransform_add_sub_min z v _ ht, truncation, hω.1]
  simp only [hω.2]

/-- The difference of two finite tests is a finite test on the union of their windows. -/
private theorem eLpNorm_martingaleTransform_sub_le
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      eLpNorm (martingaleTransform z v a g b) p μ ≤ K * eLpNorm (g b) p μ)
    {a b a' b' : ℤ} (hab : a ≤ b) {g g' : ℤ → Ω → E}
    (hg : MartingaleOnCover g ℱ μ) (hga : ∀ j ≤ a, g j = g a) (hgb : ∀ j, b ≤ j → g j = g b)
    (hg' : MartingaleOnCover g' ℱ μ) (hga' : ∀ j ≤ a', g' j = g' a')
    (hgb' : ∀ j, b' ≤ j → g' j = g' b') (hgp : MemLp (g b) p μ) (hgp' : MemLp (g' b') p μ) :
    eLpNorm (martingaleTransform z v a g b - martingaleTransform z v a' g' b') p μ ≤
      K * eLpNorm (g b - g' b') p μ := by
  set A := min a a'
  set B := max b b'
  have hgB : g B = g b := hgb B (le_max_left _ _)
  have hgB' : g' B = g' b' := hgb' B (le_max_right _ _)
  -- Pad both transforms to the window `[A, B]`.
  have hpad {a b : ℤ} (hAa : A ≤ a) (hbB : b ≤ B) {g : ℤ → Ω → E}
      (hga : ∀ j ≤ a, g j = g a) (hgb : ∀ j, b ≤ j → g j = g b) :
      martingaleTransform z v A g B = martingaleTransform z v a g b := by
    ext ω
    rw [martingaleTransform_eq_of_constant_before hAa fun j hj ↦ by rw [hga j (mem_Icc.1 hj).2],
      martingaleTransform_eq_of_constant_after hbB fun j hj ↦ by rw [hgb j (mem_Icc.1 hj).1]]
  have h := hK (a := A) (b := B) ((min_le_left _ _).trans (hab.trans (le_max_left _ _)))
    (hg.sub hg')
    (fun j hj ↦ by
      rw [Pi.sub_apply, Pi.sub_apply, hga j (hj.trans (min_le_left _ _)),
        hga' j (hj.trans (min_le_right _ _)), hga A (min_le_left _ _),
        hga' A (min_le_right _ _)])
    (fun j hj ↦ by
      rw [Pi.sub_apply, Pi.sub_apply, hgb j ((le_max_left _ _).trans hj),
        hgb' j ((le_max_right _ _).trans hj), hgB, hgB'])
    (by rw [Pi.sub_apply, hgB, hgB']; exact hgp.sub hgp')
  rwa [martingaleTransform_sub, hpad (min_le_left _ _) (le_max_left _ _) hga hgb,
    hpad (min_le_right _ _) (le_max_right _ _) hga' hgb', Pi.sub_apply, hgB, hgB'] at h

omit [CompleteSpace E] in
/-- Almost everywhere equal data give the same truncations in `Lᵖ`. -/
private theorem truncationLp_congr {c c' : Ω → E} {f f' : ℤ → Ω → E} (hc : c =ᵐ[μ] c')
    (hf : ∀ j, f j =ᵐ[μ] f' j) : truncationLp z v p μ c f = truncationLp z v p μ c' f' := by
  funext t
  have h : truncation z v c f t =ᵐ[μ] truncation z v c' f' t := by
    filter_upwards [hc, ae_all_iff.2 hf] with ω hcω hfω
    simp only [truncation, hcω, hfω]
  by_cases hm : MemLp (truncation z v c f t) p μ
  · have hm' := hm.ae_eq h
    simp only [truncationLp, hm, hm', ↓reduceDIte]
    exact (MemLp.toLp_eq_toLp_iff hm hm').2 h
  · have hm' : ¬MemLp (truncation z v c' f' t) p μ := fun hm' ↦ hm (hm'.ae_eq h.symm)
    simp only [truncationLp, hm, hm', ↓reduceDIte]

omit [CompleteSpace E] in
private theorem truncationLp_add {c c' : Ω → E} {f f' : ℤ → Ω → E} {t : ℤ × ℤ}
    (h : MemLp (truncation z v c f t) p μ) (h' : MemLp (truncation z v c' f' t) p μ) :
    truncationLp z v p μ (c + c') (f + f') t =
      truncationLp z v p μ c f t + truncationLp z v p μ c' f' t := by
  have hs := h.add h'
  rw [← truncation_add] at hs
  simp only [truncationLp, h, h', hs, ↓reduceDIte, ← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq (truncation_add _ _ _ _ _))

omit [CompleteSpace E] in
private theorem truncationLp_smul (r : ℝ) {c : Ω → E} {f : ℤ → Ω → E} {t : ℤ × ℤ}
    (h : MemLp (truncation z v c f t) p μ) :
    truncationLp z v p μ (r • c) (r • f) t = r • truncationLp z v p μ c f t := by
  have hs := h.const_smul r
  rw [← truncation_smul] at hs
  simp only [truncationLp, h, hs, ↓reduceDIte, ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (.of_eq (truncation_smul _ _ _ _))

/-- Let `f` be a family of relative conditional expectations of `u ∈ Lᵖ` with backward limit
`c`. If the transform is bounded by `K` on finite tests, the truncations are bounded by `K` times
functions `W t` tending to `u` in `Lᵖ`, and so are their differences. -/
private theorem exists_truncation_bounds [SigmaFiniteFiltration μ ℱ] (hp : 1 < p)
    (hp_top : p ≠ ∞)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      eLpNorm (martingaleTransform z v a g b) p μ ≤ K * eLpNorm (g b) p μ)
    {u : Ω → E} (hu : MemLp u p μ) (hum : AEStronglyMeasurable[⨆ j, ℱ j] u μ)
    {f : ℤ → Ω → E} (hf : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) {c : Ω → E}
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
    ∃ W : ℤ × ℤ → Ω → E, (∀ t, MemLp (W t) p μ) ∧
      Tendsto (fun t ↦ eLpNorm (W t - u) p μ) (atBot ×ˢ atTop) (𝓝 0) ∧
      (∀ t : ℤ × ℤ, t.1 ≤ t.2 → eLpNorm (truncation z v c f t) p μ ≤ K * eLpNorm (W t) p μ) ∧
      ∀ t s : ℤ × ℤ, t.1 ≤ t.2 → s.1 ≤ s.2 →
        eLpNorm (truncation z v c f t - truncation z v c f s) p μ ≤
          K * eLpNorm (W t - W s) p μ := by
  obtain ⟨g, c', hg, hc'm, hc'p, hgp, hae, hW⟩ :=
    hu.exists_martingaleOnCover_tendsto_eLpNorm_add_sub_sub hp hp_top hum hf
  have hcc : ∀ᵐ ω ∂μ, c ω = c' ω ∧ ∀ j, f j ω = g j ω := by
    filter_upwards [hc, hae] with ω hcω hω using ⟨tendsto_nhds_unique hcω hω.1, hω.2⟩
  -- The window test on `t` has terminal value `c' + (g t.2 - g t.1)`.
  have hGW (t : ℤ × ℤ) (ht : t.1 ≤ t.2) :
      c' + (g (min t.2 t.2) - g (min t.2 t.1)) = c' + (g t.2 - g t.1) := by
    rw [min_self, min_eq_right ht]
  have hWp (t : ℤ × ℤ) : MemLp (c' + (g t.2 - g t.1)) p μ := hc'p.add ((hgp t.2).sub (hgp t.1))
  have hGp (t : ℤ × ℤ) (ht : t.1 ≤ t.2) :
      MemLp (c' + (g (min t.2 t.2) - g (min t.2 t.1))) p μ := by
    rw [hGW t ht]
    exact hWp t
  have hGm (t : ℤ × ℤ) (ht : t.1 ≤ t.2) :=
    hg.add_sub_min ht hc'm fun j ↦ hc'p.sigmaIntegrable (ℱ.le j) hp.le
  refine ⟨fun t ↦ c' + (g t.2 - g t.1), hWp, hW, fun t ht ↦ ?_, fun t s ht hs ↦ ?_⟩
  · dsimp only
    rw [eLpNorm_congr_ae (truncation_ae_eq hcc t ht), ← hGW t ht]
    exact hK ht (hGm t ht) (fun j hj ↦ add_sub_min_eq_of_le ht hj)
      (fun j hj ↦ add_sub_min_eq_of_ge ht hj) (hGp t ht)
  · dsimp only
    rw [eLpNorm_congr_ae ((truncation_ae_eq hcc t ht).sub (truncation_ae_eq hcc s hs)),
      ← hGW t ht, ← hGW s hs]
    exact eLpNorm_martingaleTransform_sub_le hK ht (hGm t ht)
      (fun j hj ↦ add_sub_min_eq_of_le ht hj) (fun j hj ↦ add_sub_min_eq_of_ge ht hj) (hGm s hs)
      (fun j hj ↦ add_sub_min_eq_of_le hs hj) (fun j hj ↦ add_sub_min_eq_of_ge hs hj) (hGp t ht)
      (hGp s hs)

/-- Let `f` be a family of relative conditional expectations of `u ∈ Lᵖ` with backward limit
`c`. If the transform is bounded by `K` on finite tests, its truncations eventually lie in `Lᵖ`
and converge in `Lᵖ` to a limit of norm at most `K ‖u‖`. -/
private theorem exists_tendsto_truncationLp [SigmaFiniteFiltration μ ℱ] [CompleteSpace Y]
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      eLpNorm (martingaleTransform z v a g b) p μ ≤ K * eLpNorm (g b) p μ)
    (u : Lp E p μ) (hum : AEStronglyMeasurable[⨆ j, ℱ j] u μ) {f : ℤ → Ω → E}
    (hf : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) {c : Ω → E}
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
    ∃ L : Lp Y p μ, Tendsto (truncationLp z v p μ c f) (atBot ×ˢ atTop) (𝓝 L) ∧
      ‖L‖ ≤ K * ‖u‖ ∧ ∀ᶠ t in atBot ×ˢ atTop, MemLp (truncation z v c f t) p μ := by
  set l : Filter (ℤ × ℤ) := atBot ×ˢ atTop
  obtain ⟨W, hWp, hW, hbound, hsub⟩ :=
    exists_truncation_bounds hp hp_top hK (Lp.memLp u) hum hf hc
  have hmem (t : ℤ × ℤ) (ht : t.1 ≤ t.2) : MemLp (truncation z v c f t) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2 ((hbound t ht).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (hWp t).eLpNorm_lt_top))
  have hl : ∀ᶠ t in l, t.1 ≤ t.2 :=
    ((eventually_le_atBot 0).prod_mk (eventually_ge_atTop 0)).mono fun t ht ↦ ht.1.trans ht.2
  -- The functions `W t` converge to `u` in `Lᵖ`, so they form a Cauchy net.
  set WLp : ℤ × ℤ → Lp E p μ := fun t ↦ (hWp t).toLp _
  have hWLp : Tendsto WLp l (𝓝 u) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' WLp u).2
      (hW.congr fun t ↦ eLpNorm_congr_ae (((hWp t).coeFn_toLp).sub .rfl).symm)
  -- The truncations are dominated by `K` times the functions `W t`, so they are Cauchy too.
  set F := truncationLp z v p μ c f
  have hF (t : ℤ × ℤ) (ht : t.1 ≤ t.2) : F t =ᵐ[μ] truncation z v c f t :=
    coeFn_truncationLp (hmem t ht)
  have hdist : ∀ᶠ q in l ×ˢ l, dist (F q.1) (F q.2) ≤ K * dist (WLp q.1) (WLp q.2) := by
    filter_upwards [hl.prod_mk hl] with q hq
    rw [Lp.dist_def, Lp.dist_def, eLpNorm_congr_ae ((hF q.1 hq.1).sub (hF q.2 hq.2)),
      eLpNorm_congr_ae (((hWp q.1).coeFn_toLp).sub (hWp q.2).coeFn_toLp), ← ENNReal.coe_toReal,
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      ((hWp q.1).sub (hWp q.2)).eLpNorm_ne_top) (hsub q.1 q.2 hq.1 hq.2)
  have hWc := cauchy_map_iff'.1 hWLp.cauchy_map
  rw [tendsto_uniformity_iff_dist_tendsto_zero] at hWc
  have hFc : Cauchy (map F l) := by
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) hdist
      (by simpa using hWc.const_mul (K : ℝ))
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.1 hFc
  refine ⟨L, hL, le_of_tendsto_of_tendsto hL.norm (hWLp.norm.const_mul (K : ℝ)) ?_, hl.mono hmem⟩
  filter_upwards [hl] with t ht
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hF t ht), eLpNorm_congr_ae (hWp t).coeFn_toLp,
    ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (hWp t).eLpNorm_ne_top)
    (hbound t ht)

/-- If the transform is bounded by `K` on finite tests and the filtration generates the
σ-algebra, there is a linear operator `L` on `Lᵖ` of norm at most `K` such that the truncations
of every family generated by `u` converge to `L u`. -/
private theorem exists_linearMap_tendsto_truncationLp [SigmaFiniteFiltration μ ℱ]
    [CompleteSpace Y] [Fact (1 ≤ p)] (hgen : ⨆ j, ℱ j = m) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      eLpNorm (martingaleTransform z v a g b) p μ ≤ K * eLpNorm (g b) p μ) :
    ∃ L : Lp E p μ →ₗ[ℝ] Lp Y p μ, (∀ u, ‖L u‖ ≤ K * ‖u‖) ∧
      ∀ (u : Lp E p μ) (f : ℤ → Ω → E), (∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) →
        ∀ c : Ω → E, (∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) →
          Tendsto (truncationLp z v p μ c f) (atBot ×ˢ atTop) (𝓝 (L u)) := by
  have hum (u : Lp E p μ) : AEStronglyMeasurable[⨆ j, ℱ j] u μ := by
    rw [hgen]
    exact Lp.aestronglyMeasurable u
  have hσ (u : Lp E p μ) (j : ℤ) : SigmaIntegrable (ℱ j) u μ :=
    (Lp.memLp u).sigmaIntegrable (ℱ.le j) hp.le
  -- Every `u ∈ Lᵖ` generates a martingale with an almost everywhere backward limit.
  have hfam (u : Lp E p μ) : ∃ (f : ℤ → Ω → E) (c : Ω → E),
      (∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) ∧
        ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω)) := by
    choose f hf using fun j ↦ (hσ u j).exists_isRelativeCondExp (ℱ.le j)
    obtain ⟨_, c, -, -, -, -, hae, -⟩ :=
      (Lp.memLp u).exists_martingaleOnCover_tendsto_eLpNorm_add_sub_sub hp hp_top (hum u) hf
    exact ⟨f, c, hf, by filter_upwards [hae] with ω hω using hω.1⟩
  choose F C hF hC using hfam
  choose L hL hLnorm using fun u ↦ exists_tendsto_truncationLp hp hp_top hK u (hum u) (hF u) (hC u)
  -- The limit does not depend on the generated family and its backward limit.
  have hconv (u : Lp E p μ) (f : ℤ → Ω → E) (hf : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j))
      (c : Ω → E) (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
      Tendsto (truncationLp z v p μ c f) (atBot ×ˢ atTop) (𝓝 (L u)) := by
    have hff (j : ℤ) : f j =ᵐ[μ] F u j := (hf j).ae_eq (hF u j) (hσ u j)
    have hcc : c =ᵐ[μ] C u := by
      filter_upwards [hc, hC u, ae_all_iff.2 hff] with ω hω hω' hfω
      exact tendsto_nhds_unique hω (by simpa only [hfω] using hω')
    rw [truncationLp_congr hcc hff]
    exact hL u
  -- Additivity and homogeneity, from those of the truncations.
  refine ⟨⟨⟨L, fun u u' ↦ ?_⟩, fun r u ↦ ?_⟩, fun u ↦ (hLnorm u).1, hconv⟩
  · refine tendsto_nhds_unique (hconv (u + u') (F u + F u') (fun j ↦ ?_) (C u + C u') ?_)
      (((hL u).add (hL u')).congr' ?_)
    · rw [Pi.add_apply]
      exact ((hF u j).add (hF u' j) (hσ u j) (hσ u' j)).congr_left (Lp.coeFn_add u u').symm
    · filter_upwards [hC u, hC u'] with ω hω hω' using hω.add hω'
    · filter_upwards [(hLnorm u).2, (hLnorm u').2] with t ht ht'
      exact (truncationLp_add ht ht').symm
  · refine tendsto_nhds_unique (hconv (r • u) (r • F u) (fun j ↦ ?_) (r • C u) ?_)
      (((hL u).const_smul r).congr' ?_)
    · rw [Pi.smul_apply]
      exact ((hF u j).smul r).congr_left (Lp.coeFn_smul r u).symm
    · filter_upwards [hC u] with ω hω using hω.const_smul r
    · filter_upwards [(hLnorm u).2] with t ht
      exact (truncationLp_smul r ht).symm

omit [CompleteSpace E] in
/-- A finite test `g` on `[a, b]` with terminal value `u` generates `u`, with backward limit
`g a`, and its truncations to windows containing `[a, b]` are its transform. -/
private theorem finiteTest_truncation_ae_eq {a b : ℤ} {g : ℤ → Ω → E}
    (hg : MartingaleOnCover g ℱ μ) (hga : ∀ j ≤ a, g j =ᵐ[μ] g a)
    (hgb : ∀ j, b ≤ j → g j =ᵐ[μ] g b) {u : Ω → E} (hu : u =ᵐ[μ] g b) :
    (∀ j, IsRelativeCondExp (ℱ.le j) μ u (g j)) ∧ (∀ᵐ ω ∂μ, Tendsto (g · ω) atBot (𝓝 (g a ω))) ∧
      ∀ᶠ t in atBot ×ˢ atTop, truncation z v (g a) g t =ᵐ[μ] martingaleTransform z v a g b := by
  refine ⟨fun j ↦ (hg.isRelativeCondExp (le_max_left j b)).congr_left
    ((hgb _ (le_max_right j b)).trans hu.symm), ?_, ?_⟩
  · have hflat : ∀ᵐ ω ∂μ, ∀ j ≤ a, g j ω = g a ω := by
      refine ae_all_iff.2 fun j ↦ ?_
      by_cases hj : j ≤ a
      · filter_upwards [hga j hj] with ω hω using fun _ ↦ hω
      · exact .of_forall fun _ h ↦ absurd h hj
    filter_upwards [hflat] with ω hω
    exact tendsto_const_nhds.congr' ((eventually_le_atBot a).mono fun j hj ↦ (hω j hj).symm)
  · filter_upwards [(eventually_le_atBot a).prod_mk (eventually_ge_atTop b)] with t ht
    have h₀ : truncation z v (g a) g t =ᵐ[μ] martingaleTransform z v t.1 g t.2 := by
      filter_upwards [hga t.1 ht.1] with ω hω
      rw [truncation, martingaleTransform_apply, hω]
    exact h₀.trans ((martingaleTransform_ae_eq_of_constant_before ht.1
      fun j hj ↦ hga j (mem_Icc.1 hj).2).trans
        (martingaleTransform_ae_eq_of_constant_after (n := t.2) ht.2
          fun j hj ↦ hgb j (mem_Icc.1 hj).1))

/-- The terminal values of finite tests are dense in `Lᵖ` for a generating filtration. -/
private theorem dense_finiteTest [SigmaFiniteFiltration μ ℱ] [Fact (1 ≤ p)]
    (hgen : ⨆ j, ℱ j = m) (hp : 1 < p) (hp_top : p ≠ ∞) :
    Dense {w : Lp E p μ | ∃ a b : ℤ, a ≤ b ∧ ∃ g : ℤ → Ω → E, MartingaleOnCover g ℱ μ ∧
      (∀ j ≤ a, g j = g a) ∧ (∀ j, b ≤ j → g j = g b) ∧ w =ᵐ[μ] g b} := by
  refine Metric.dense_iff.2 fun u r hr ↦ ?_
  have hum : AEStronglyMeasurable[⨆ j, ℱ j] u μ := by
    rw [hgen]
    exact Lp.aestronglyMeasurable u
  obtain ⟨a, b, hab, g, hg, hga, hgb, hgp, hlt⟩ :=
    (Lp.memLp u).exists_martingaleOnCover_eLpNorm_sub_lt hp hp_top hum (ENNReal.ofReal_pos.2 hr)
  refine ⟨hgp.toLp _, ?_, a, b, hab, g, hg, hga, hgb, hgp.coeFn_toLp⟩
  rw [Metric.mem_ball, dist_comm, Lp.dist_def,
    eLpNorm_congr_ae (EventuallyEq.rfl.sub hgp.coeFn_toLp)]
  exact ENNReal.toReal_lt_of_lt_ofReal hlt

/-- **Extension of a martingale transform to `Lᵖ`.** Let the measure be σ-finite on every level
of a filtration `ℱ` indexed by `ℤ` that generates the σ-algebra of `Ω`, let `1 < p < ∞`, and let
`z`, `v` be coefficient fields whose martingale transform satisfies `‖T g‖_p ≤ K ‖g b‖_p` on every
finite test `g` on a window `[a, b]`: a martingale on a cover, constant up to time `a` and from
time `b` on, with `g b ∈ Lᵖ`. Then there is a continuous linear operator `T` on `Lᵖ` such that

* `T` agrees with the martingale transform on every finite test, even one that is only almost
  everywhere constant outside its window;
* `T` is the only continuous linear operator that agrees with the martingale transform on finite
  tests;
* `‖T‖ ≤ K`;
* for every `u ∈ Lᵖ`, every family `f` of relative conditional expectations of `u` with respect to
  the levels `ℱ j`, and every almost everywhere limit `c` of `f j` as `j → -∞`, the truncations
  `z c + ∑_{a < j ≤ b} v j (f j - f (j - 1))` converge to `T u` in `Lᵖ` as `a → -∞` and `b → ∞`
  independently. -/
theorem exists_Lp_extension_martingaleTransform [SigmaFiniteFiltration μ ℱ] [CompleteSpace Y]
    [Fact (1 ≤ p)] (hgen : ⨆ j, ℱ j = m) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      eLpNorm (martingaleTransform z v a g b) p μ ≤ K * eLpNorm (g b) p μ) :
    ∃ T : Lp E p μ →L[ℝ] Lp Y p μ,
      (∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
        (∀ j ≤ a, g j =ᵐ[μ] g a) → (∀ j, b ≤ j → g j =ᵐ[μ] g b) → ∀ u : Lp E p μ,
        u =ᵐ[μ] g b → T u =ᵐ[μ] martingaleTransform z v a g b) ∧
      (∀ S : Lp E p μ →L[ℝ] Lp Y p μ, (∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄,
        MartingaleOnCover g ℱ μ → (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) →
        ∀ u : Lp E p μ, u =ᵐ[μ] g b → S u =ᵐ[μ] martingaleTransform z v a g b) → S = T) ∧
      ‖T‖ ≤ K ∧
      ∀ (u : Lp E p μ) (f : ℤ → Ω → E), (∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) →
        ∀ c : Ω → E, (∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) →
        Tendsto (fun t : ℤ × ℤ ↦ eLpNorm (fun ω ↦ z ω (c ω) +
          ∑ j ∈ Ioc t.1 t.2, v j ω (f j ω - f (j - 1) ω) - T u ω) p μ)
          (atBot ×ˢ atTop) (𝓝 0) := by
  have hum (u : Lp E p μ) : AEStronglyMeasurable[⨆ j, ℱ j] u μ := by
    rw [hgen]
    exact Lp.aestronglyMeasurable u
  have hmem (u : Lp E p μ) {f : ℤ → Ω → E} (hf : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j))
      {c : Ω → E} (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
      ∀ᶠ t in atBot ×ˢ atTop, MemLp (truncation z v c f t) p μ := by
    obtain ⟨_, -, -, h⟩ := exists_tendsto_truncationLp hp hp_top hK u (hum u) hf hc
    exact h
  obtain ⟨L, hLnorm, hconv⟩ := exists_linearMap_tendsto_truncationLp hgen hp hp_top hK
  set T : Lp E p μ →L[ℝ] Lp Y p μ := L.mkContinuous K hLnorm
  -- Agreement with the transform on finite tests: the truncations are eventually constant.
  have hagree : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j =ᵐ[μ] g a) → (∀ j, b ≤ j → g j =ᵐ[μ] g b) → ∀ u : Lp E p μ,
      u =ᵐ[μ] g b → T u =ᵐ[μ] martingaleTransform z v a g b := by
    intro a b _ g hg hga hgb u hu
    obtain ⟨hf, hc, heq⟩ := finiteTest_truncation_ae_eq (z := z) (v := v) hg hga hgb hu
    obtain ⟨t, ht, htm⟩ := (heq.and (hmem u hf hc)).exists
    have hM : MemLp (martingaleTransform z v a g b) p μ := htm.ae_eq ht
    have hconst : ∀ᶠ t in atBot ×ˢ atTop, truncationLp z v p μ (g a) g t = hM.toLp _ := by
      filter_upwards [heq, hmem u hf hc] with t ht htm
      simp only [truncationLp, htm, ↓reduceDIte]
      exact MemLp.toLp_congr _ _ ht
    rw [LinearMap.mkContinuous_apply, tendsto_nhds_unique (hconv u g hf (g a) hc)
      (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))]
    exact hM.coeFn_toLp
  refine ⟨T, hagree, fun S hS ↦ ?_, LinearMap.mkContinuous_norm_le _ K.coe_nonneg _,
    fun u f hf c hc ↦ ?_⟩
  · -- Uniqueness: finite tests are dense in `Lᵖ`.
    refine DFunLike.coe_injective (S.continuous.ext_on (dense_finiteTest hgen hp hp_top)
      T.continuous ?_)
    rintro w ⟨a, b, hab, g, hg, hga, hgb, hw⟩
    exact Lp.ext ((hS hab hg hga hgb w hw).trans (hagree hab hg (fun j hj ↦ .of_eq (hga j hj))
      (fun j hj ↦ .of_eq (hgb j hj)) w hw).symm)
  · -- The ordered limits.
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hconv u f hf c hc)
    refine h.congr' ?_
    filter_upwards [hmem u hf hc] with t ht
    exact eLpNorm_congr_ae ((coeFn_truncationLp ht).sub .rfl)

end Extension

end TauCeti
