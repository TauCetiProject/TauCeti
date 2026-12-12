/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Gluing.Compactification
import TauCeti.Analysis.Calculus.Morse.Gluing.Bott
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth gluing through a split hyperbolic box

For smooth entrance and exit graphs, the equation `w = k (r • g (r • w))` has a smooth
branch across `r = 0`, with `w 0 = k 0`. The derivative in `w` of its residual is the
identity there. The Banach implicit function theorem therefore also proves local
exhaustiveness: every solution near `(0, k 0)` belongs to this branch.

The entrance and exit pairs of this branch are smooth through the broken pair. The
expanding entrance coordinate has derivative `k 0`, so the parameter is nondegenerate
when the broken exit is nonzero. These are local assertions in the split box; no global
trajectory compactification or compatibility between corner charts is asserted.

The branch is the case of trivial parameter and centre spaces of the Morse–Bott gluing theorem
`TauCeti.exists_contDiffOn_isBottGluing`, whose central analytic input is Mathlib's
`ContDiffAt.implicitFunction`, together with `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`
for one common smooth neighbourhood.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing with a pseudo-gradient linear near critical points).
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology NNReal

namespace TauCeti

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
  {g : Eᵤ → Eₛ} {k : Eₛ → Eᵤ} {s : Set Eᵤ} {t : Set Eₛ} {n : ℕ∞ω}

/-- Smooth local solutions of the split-box matching equation, including all solutions
near the broken exit coordinate. Smoothness holds on one open neighbourhood, also at
infinite regularity. Only the expanding factor needs to be complete. This is the case of
trivial parameter and centre spaces of the Morse–Bott theorem
`TauCeti.exists_contDiffOn_isBottGluing`. -/
theorem exists_contDiffOn_splitGluing_fixedPoint
    (hg : ContDiffOn ℝ n g s) (hs : IsOpen s) (hₛ : (0 : Eᵤ) ∈ s)
    (hk : ContDiffOn ℝ n k t) (ht : IsOpen t) (hₜ : (0 : Eₛ) ∈ t) (hn : n ≠ 0) :
    ∃ (U : Set ℝ) (w : ℝ → Eᵤ), IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ n w U ∧
      w 0 = k 0 ∧ (∀ r ∈ U, k (r • g (r • w r)) = w r) ∧
      (∀ᶠ q : ℝ × Eᵤ in 𝓝 (0, k 0),
        k (q.1 • g (q.1 • q.2)) = q.2 ↔ w q.1 = q.2) := by
  -- The parameter, transverse and centre spaces are all `Unit`, with zero centres.
  obtain ⟨V, φ, hV, hV₀, hφ, hφ₀, hsol, huniq, -⟩ :=
    exists_contDiffOn_isBottGluing (Λ := Unit) (U := Unit) (Z := Unit) (a₀ := ()) (u₀ := ())
      (g := fun q ↦ g q.2) (c := 0) (k := fun q ↦ k q.2) (κ := 0)
      (hg.comp contDiffOn_snd fun _ h ↦ h) contDiffOn_const (hs.preimage continuous_snd) hₛ
      (hk.comp contDiffOn_snd fun _ h ↦ h) contDiffOn_const (ht.preimage continuous_snd) hₜ hn
      rfl ⟨ContinuousLinearEquiv.refl ℝ Unit, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  have hι : ContDiff ℝ n fun r : ℝ ↦ (r, ()) := by fun_prop
  refine ⟨(fun r ↦ (r, ())) ⁻¹' V, fun r ↦ (φ (r, ())).2, hV.preimage hι.continuous, hV₀,
    contDiff_snd.comp_contDiffOn (hφ.comp hι.contDiffOn fun _ h ↦ h), by simp [hφ₀],
    fun r hr ↦ (isBottGluing_iff.1 (hsol _ hr)).1, ?_⟩
  have hmap : Tendsto (fun q : ℝ × Eᵤ ↦ ((q.1, ()), ((), q.2))) (𝓝 (0, k 0))
      (𝓝 ((0, ()), ((), k 0))) :=
    (by fun_prop : Continuous fun q : ℝ × Eᵤ ↦ ((q.1, ()), ((), q.2))).tendsto _
  filter_upwards [hmap.eventually huniq] with q hq
  simpa [isBottGluing_iff, Prod.ext_iff] using hq

variable {ε r₀ : ℝ} {Kg Kk : ℝ≥0}

/-- The exhaustive Lipschitz split-box gluing family has a smooth extension through its
broken endpoint. On a smaller positive parameter interval its entrance/exit pairs are
exactly `splitGluingPairs`. The extension is smooth on an open neighbourhood of zero,
and its expanding entrance coordinate has the nonzero derivative `k 0`.

The local smoothness assumptions concern the graph maps near zero; the Lipschitz and
sphere assumptions are those of the existing exhaustive split-passage construction. -/
theorem exists_contDiffOn_splitGluingPairs
    (hg : LipschitzOnWith Kg g (closedBall 0 (r₀ * ε)))
    (hgε : ∀ y ∈ closedBall 0 (r₀ * ε), ‖g y‖ = ε)
    (hk : LipschitzOnWith Kk k (closedBall 0 (r₀ * ε)))
    (hkε : ∀ x ∈ closedBall 0 (r₀ * ε), ‖k x‖ = ε)
    (hε : 0 < ε) (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ 1) (hK : Kk * Kg * r₀ ^ 2 < 1)
    (hgs : ContDiffOn ℝ n g s) (hs : IsOpen s) (hₛ : (0 : Eᵤ) ∈ s)
    (hkt : ContDiffOn ℝ n k t) (ht : IsOpen t) (hₜ : (0 : Eₛ) ∈ t) (hn : n ≠ 0) :
    ∃ (U : Set ℝ) (δ : ℝ) (w : ℝ → Eᵤ),
      IsOpen U ∧ 0 ∈ U ∧ 0 < δ ∧ δ ≤ r₀ ∧ Icc 0 δ ⊆ U ∧
      ContDiffOn ℝ n w U ∧ w 0 = k 0 ∧
      ContDiffOn ℝ n (fun r ↦
        (WithLp.toLp 2 (g (r • w r), r • w r),
          WithLp.toLp 2 (r • g (r • w r), w r))) U ∧
      (fun r ↦ (WithLp.toLp 2 (g (r • w r), r • w r),
        WithLp.toLp 2 (r • g (r • w r), w r))) '' Ioc 0 δ = splitGluingPairs ε δ g k ∧
      (∀ᶠ q : ℝ × Eᵤ in 𝓝 (0, k 0),
        k (q.1 • g (q.1 • q.2)) = q.2 ↔ w q.1 = q.2) ∧
      HasDerivAt (fun r ↦ r • w r) (k 0) 0 ∧ k 0 ≠ 0 := by
  obtain ⟨V, v, hV, hV₀, hv, hv₀, -, hunique⟩ :=
    exists_contDiffOn_splitGluing_fixedPoint hgs hs hₛ hkt ht hₜ hn
  obtain ⟨w, hw, hw₀, hwnorm, hwfixed, himage⟩ :=
    exists_setOf_mem_splitPassage_source_graph_eq_image hg hgε hk hkε hε hr₀₁ hK
  -- The old exhaustive family converges to the same base point, so local IFT uniqueness
  -- identifies it with the smooth branch for small nonnegative parameters.
  have hwtend : Tendsto (fun r ↦ (r, w r)) (𝓝[Icc 0 r₀] 0) (𝓝 (0, k 0)) := by
    simpa only [hw₀, id_eq] using continuousWithinAt_id.tendsto.prodMk_nhds
      (hw.continuousOn.continuousWithinAt (left_mem_Icc.mpr hr₀.le)).tendsto
  have heq : ∀ᶠ r in 𝓝[Icc 0 r₀] 0, w r = v r := by
    filter_upwards [hwtend.eventually hunique, self_mem_nhdsWithin] with r hr hrr
    exact ((hr.mp (hwfixed r hrr))).symm
  obtain ⟨W, hW, hWsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp heq
  -- Shrink the open smooth neighbourhood so that the entrance graph is evaluated in `s`.
  let U : Set ℝ := V ∩ (fun r ↦ r • v r) ⁻¹' s
  have hvscale : ContDiffOn ℝ n (fun r ↦ r • v r) V := contDiffOn_id.smul hv
  have hU : IsOpen U := hvscale.continuousOn.isOpen_inter_preimage hV hs
  have hU₀ : 0 ∈ U := by simp [U, hV₀, hₛ]
  have hUv : ContDiffOn ℝ n v U := hv.mono inter_subset_left
  have hUscale : ContDiffOn ℝ n (fun r ↦ r • v r) U := hvscale.mono inter_subset_left
  have hUg : ContDiffOn ℝ n (fun r ↦ g (r • v r)) U :=
    hgs.comp hUscale fun _ hr ↦ hr.2
  let F : ℝ → WithLp 2 (Eₛ × Eᵤ) × WithLp 2 (Eₛ × Eᵤ) := fun r ↦
    (WithLp.toLp 2 (g (r • v r), r • v r), WithLp.toLp 2 (r • g (r • v r), v r))
  have hF : ContDiffOn ℝ n F U :=
    (WithLp.contDiff_toLp.comp_contDiffOn (hUg.prodMk hUscale)).prodMk
      (WithLp.contDiff_toLp.comp_contDiffOn ((contDiffOn_id.smul hUg).prodMk hUv))
  obtain ⟨d, hd, hdsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hU₀) hW)
  let δ := min r₀ (d / 2)
  have hδ : 0 < δ := lt_min hr₀ (half_pos hd)
  have hδr : δ ≤ r₀ := min_le_left _ _
  have hsmall {r : ℝ} (hr : r ∈ Icc 0 δ) : r ∈ U ∩ W := by
    apply hdsub
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hr.1]
    exact hr.2.trans_lt ((min_le_right r₀ (d / 2)).trans_lt (half_lt_self hd))
  have heqδ {r : ℝ} (hr : r ∈ Icc 0 δ) : w r = v r :=
    hWsub ⟨(hsmall hr).2, ⟨hr.1, hr.2.trans hδr⟩⟩
  have himageδ : F '' Ioc 0 δ = splitGluingPairs ε δ g k := by
    rw [← image_pairs_eq_splitGluingPairs hδr
      (fun r hr ↦ hwnorm r (Ioc_subset_Icc_self hr)) himage]
    exact image_congr fun r hr ↦ by simp only [F, heqδ (Ioc_subset_Icc_self hr)]
  -- The derivative is the isolated case of the Morse–Bott collar derivative.
  have hderiv : HasDerivAt (fun r ↦ r • v r) (k 0) 0 :=
    IsBottGluing.hasDerivAt_smul (g := fun q : (Unit × Unit) × Eᵤ ↦ g q.2) (c := fun _ ↦ ())
      (k := fun q : (Unit × Unit) × Eₛ ↦ k q.2) (κ := fun _ ↦ ()) (a := ()) (u := ())
      (isBottGluing_zero_iff.2 ⟨hv₀.symm, rfl⟩)
      ((hUv.contDiffAt (hU.mem_nhds hU₀)).differentiableAt hn)
  have hk₀norm : ‖k 0‖ = ε := hkε 0 (mem_closedBall_zero_iff.mpr
    (by simpa using mul_nonneg hr₀.le hε.le))
  exact ⟨U, δ, v, hU, hU₀, hδ, hδr, fun _ hr ↦ (hsmall hr).1,
    hUv, hv₀, hF, himageδ, hunique, hderiv, norm_pos_iff.mp (hk₀norm.symm ▸ hε)⟩

end TauCeti
