/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation

/-!
# Interpolation error of Lagrange elements on the whole mesh domain

Let `Ω` be the open region covered by a simplicial mesh of `ℝᵈ` of mesh size `h` whose cells satisfy
`h_K ≤ σ ρ_K`, and let `v` be the Lagrange interpolant of degree `k` of a function
`u ∈ W^{s+1,p}(Ω)`, `s ≤ k`, with a representative continuous on the closed region. This file sums
the cellwise estimates of `TauCeti.exists_globalInterpolation_error_le` over the mesh:

`‖u - v‖_{Lᵖ(Ω)} ≤ C h ^ (s + 1) |u|_{s+1,p}` and `‖∇(u - v)‖_{Lᵖ(Ω)} ≤ C h ^ s |u|_{s+1,p}`

(`TauCeti.exists_norm_value_sub_le_and_norm_gradient_sub_le_of_eqOn_globalNodes`), where
`d < (s + 1) p`, or `p = 1` and `d ≤ s + 1`, and `C` depends only on `d, k, s, p` and `σ`. Only the
orders `0` and `1` can be summed in this way, since a Lagrange function is in general not in
`W^{2,p}(Ω)`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Corollary 19.8.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Theorem 4.4.20.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {d : ℕ} [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- Bounds between two `Lᵖ` classes on the cells of a mesh, with one constant, give the bound on the
open mesh domain. -/
private theorem norm_le_mul_norm_of_forall_cellOpen (M : SimplicialMesh d) {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Lp E p (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {g : Lp F p (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))} {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i, eLpNorm f p (volume.restrict ((M.cell i).cellOpen : Set _)) ≤
      ENNReal.ofReal c * eLpNorm g p (volume.restrict ((M.cell i).cellOpen : Set _))) :
    ‖f‖ ≤ c * ‖g‖ := by
  have hbound : eLpNorm f p (volume.restrict M.domainOpens) ≤
      ENNReal.ofReal c * eLpNorm g p (volume.restrict M.domainOpens) := by
    have hm := M.restrict_domainOpens.trans M.restrict_domain
    -- Rewrite only the measure of each seminorm, keeping the representatives fixed.
    simp only [hm]
    refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun i => ?_
    rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
      ← (M.cell i).coe_cellOpen]
    exact h i
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hbound

/-- A norm bound `‖f'‖ ≤ c ‖g'‖` between `Lᵖ` classes on a smaller set, read off for the functions
`f` and `g` they restrict. -/
private theorem eLpNorm_le_of_norm_le_of_ae_eq {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure α} {f : α → E} {g : α → F}
    {f' : Lp E p μ} {g' : Lp F p μ} (hf : f' =ᵐ[μ] f) (hg : g' =ᵐ[μ] g) {c : ℝ} (hc : 0 ≤ c)
    (h : ‖f'‖ ≤ c * ‖g'‖) : eLpNorm f p μ ≤ ENNReal.ofReal c * eLpNorm g p μ := by
  rw [← eLpNorm_congr_ae hf, ← eLpNorm_congr_ae hg, ← Lp.eNorm_def, ← Lp.eNorm_def,
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

/-- **Interpolation error on the mesh domain.** Let `1 ≤ k`, `s ≤ k`, `1 ≤ p ≤ ∞`, and let
`d < (s + 1) p`, or `p = 1` and `d ≤ s + 1`. For every real `σ` there is `C ≥ 0` such that for every
mesh of mesh size `h` whose cells satisfy `h_K ≤ σ ρ_K`, every `u ∈ W^{s+1,p}` of the open mesh
domain represented by a function `f` continuous on the mesh region, and every `V ∈ W^{1,p}`
represented by the function of the Lagrange space of degree `k` that agrees with `f` at the global
nodes, `‖u - V‖_{Lᵖ} ≤ C h ^ (s + 1) |u|_{s+1,p}` and `‖∇(u - V)‖_{Lᵖ} ≤ C h ^ s |u|_{s+1,p}`. -/
theorem exists_norm_value_sub_le_and_norm_gradient_sub_le_of_eqOn_globalNodes (σ : ℝ) {k s : ℕ}
    (hk : 1 ≤ k) (hs : s ≤ k) (hsob : (d : ℝ≥0∞) < (s + 1 : ℕ) * p ∨ (p = 1 ∧ d ≤ s + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (u : Wkp volume M.domainOpens p (s + 1)) (f v : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f M.domain →
        ⇑(Wkp.value (s + 1) u) =ᵐ[volume.restrict M.domainOpens] f →
        v ∈ M.lagrangeSpace k → EqOn v f (M.globalNodes k) →
        ∀ V : W1p volume M.domainOpens p, W1p.value V =ᵐ[volume.restrict M.domainOpens] v →
          ‖W1p.value (Wkp.firstOrder s u - V)‖ ≤
              C * M.meshSize ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl u ∧
            ‖W1p.gradient (Wkp.firstOrder s u - V)‖ ≤
              C * M.meshSize ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl u := by
  obtain ⟨C₀, hC₀, hC₀M⟩ := exists_globalInterpolation_error_le (d := d) (p := p) σ (k := k)
    (r := s + 1) (m := 0) hk (by omega) (by omega) hsob
  obtain ⟨C₁, -, hC₁M⟩ := exists_globalInterpolation_error_le (d := d) (p := p) σ (k := k)
    (r := s + 1) (m := 1) hk (by omega) (by omega) hsob
  refine ⟨max C₀ C₁, hC₀.trans (le_max_left _ _), fun M hM u f v hf hu hv hvf V hV => ?_⟩
  have hh := M.meshSize_nonneg
  have hdiam (i : Fin M.numCells) : (M.cell i).cellDiam ≤ M.meshSize :=
    (M.cell i).cellDiam_def ▸ M.diam_le_meshSize i
  set D := Wkp.firstOrder s u - V
  -- On a cell, a representative of the local error is the restriction of `D`.
  have hrep (i : Fin M.numCells) {e : Wkp volume (M.cell i).cellOpen p (s + 1)}
      (he : ⇑(Wkp.value (s + 1) e) =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f - v) :
      Wkp.firstOrder s e = W1p.restrictL (M.cellOpen_le_domainOpens i) D := by
    refine W1p.ext_value_ae ?_
    have hDv : W1p.value D =ᵐ[volume.restrict M.domainOpens] f - v := by
      refine (W1p.value_sub_ae _ _).trans (Filter.EventuallyEq.sub ?_ hV)
      rwa [Wkp.value_firstOrder]
    rw [Wkp.value_firstOrder]
    exact he.trans ((W1p.value_restrictL_ae _ D).trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 (M.cellOpen_le_domainOpens i)) hDv)).symm
  rw [Wkp.seminorm_succ_self_apply]
  constructor
  · refine norm_le_mul_norm_of_forall_cellOpen M (by positivity) fun i => ?_
    obtain ⟨e, he, heb⟩ := hC₀M M hM u f v hf hu hv hvf i
    rw [Wkp.seminorm_zero_apply, ← Wkp.value_firstOrder, hrep i he, Wkp.seminorm_succ_self_apply,
      Nat.sub_zero] at heb
    refine eLpNorm_le_of_norm_le_of_ae_eq (W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) D)
      (Wkp.iteratedGradient_restrictL_ae (M.cellOpen_le_domainOpens i) s u) (by positivity)
      (heb.trans ?_)
    gcongr
    exacts [pow_nonneg (M.cell i).cellDiam_nonneg _, le_max_left _ _, (M.cell i).cellDiam_nonneg,
      hdiam i]
  · refine norm_le_mul_norm_of_forall_cellOpen M (by positivity) fun i => ?_
    obtain ⟨e, he, heb⟩ := hC₁M M hM u f v hf hu hv hvf i
    rw [Wkp.seminorm_one_apply, hrep i he, Wkp.seminorm_succ_self_apply, Nat.add_sub_cancel] at heb
    refine eLpNorm_le_of_norm_le_of_ae_eq
      (W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) D)
      (Wkp.iteratedGradient_restrictL_ae (M.cellOpen_le_domainOpens i) s u) (by positivity)
      (heb.trans ?_)
    gcongr
    exacts [pow_nonneg (M.cell i).cellDiam_nonneg _, le_max_right _ _, (M.cell i).cellDiam_nonneg,
      hdiam i]

end TauCeti
