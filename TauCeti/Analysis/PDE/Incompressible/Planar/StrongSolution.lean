/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.StrongSolution
import TauCeti.Analysis.Calculus.BumpFunction.LpNorm
import TauCeti.Analysis.PDE.HeatKernel.WeakHessian
import TauCeti.Analysis.PDE.Incompressible.LerayExistence
import TauCeti.Analysis.PDE.Incompressible.LerayRegularization.Strong
import TauCeti.Analysis.PDE.Incompressible.WeakCompactness

/-!
# Strong solutions of the Navier–Stokes equations in the plane

Let `E` be a real inner product space of dimension two with Lebesgue measure, let `ν > 0` and
`a < b`, and let the force `f` lie in `L²(a, b; L²(E; E))`. For an initial value `u₀ ∈ H¹_σ(E)` the
Navier–Stokes equations have a strong solution on `(a, b)`
(`TauCeti.exists_isNavierStokesStrongSolution_of_finrank_eq_two`): a weak solution whose gradient
lies in `L^∞(a, b; L²)` and whose Laplacian lies in `L²(a, b; L²)`. Since weak solutions are unique
in the plane, every weak solution with these data is strong
(`TauCeti.IsNavierStokesWeakSolution.isNavierStokesStrongSolution_of_finrank_eq_two`).

## The construction

The solution is the limit of Leray's regularized solutions `uₙ`
(`TauCeti.IsLerayRegularizedSolution`) built in `TauCeti.exists_subseq_isLerayHopfSolution`. In
the plane their gradients in `L^∞(a, b; L²)` and Laplacians in `L²(a, b; L²)` are bounded
independently of the mollifier
(`TauCeti.IsLerayRegularizedSolution.exists_bound_of_finrank_eq_two`). At almost every time a
subsequence converges in `L²(E; E)`. There the gradient bound passes to the limit by weak
compactness in `H¹_σ` (`TauCeti.SolenoidalW1p.norm_weakFDerivL_le_of_tendsto`), and the Laplacian
of the limit exists, with `‖Δv(t)‖₂² ≤ liminf ‖Δuₙ(t)‖₂²`, because the graph of the Laplacian is
weakly closed (`TauCeti.exists_mem_graph_weakLaplacianLp_ofReal_norm_sq_le_liminf`). Fatou's
lemma then bounds `∫ ‖Δv‖₂²`.

## Main statements

* `TauCeti.exists_isNavierStokesStrongSolution_of_finrank_eq_two`: existence of strong solutions
  in the plane for initial values in `H¹_σ` and forces in `L²(a, b; L²)`.
* `TauCeti.IsNavierStokesWeakSolution.isNavierStokesStrongSolution_of_finrank_eq_two`: in the
  plane, a weak solution with such data is strong.

## References

* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, 2nd ed., Gordon
  and Breach, 1969, Chapter 6, §4.
* J. C. Robinson, J. L. Rodrigo, W. Sadowski, *The Three-Dimensional Navier–Stokes Equations*,
  Cambridge University Press, 2016, §6.1.
-/

public section

noncomputable section

open MeasureTheory Module Set Filter Topology ContinuousLinearMap
open scoped ENNReal

namespace TauCeti

open SolenoidalW1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Planar

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}

/-- **The Laplacian of the limit.** Let `uₙ(t) → v(t)` in `L²(E; E)` for almost every time, and
let `Lₙ ∈ L²(a, b; L²)` be Laplacians of `uₙ` with `∫ ‖Lₙ‖₂² ≤ K`. Then `v` has a Laplacian in
`L²(a, b; L²)`: at almost every time `liminf ‖Lₙ(t)‖₂² < ∞` by Fatou's lemma, and there the
Laplacian of `v(t)` exists with `‖Δv(t)‖₂² ≤ liminf ‖Lₙ(t)‖₂²`. -/
private theorem exists_memLp_laplacian_of_tendsto {u : ℕ → ℝ → SolenoidalW1p E 2 volume}
    {v : ℝ → SolenoidalW1p E 2 volume} {L : ℕ → ℝ → Lp E 2 (volume : Measure E)} {K : ℝ}
    (hv : AEStronglyMeasurable (fun t ↦ (toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)))
      (volume.restrict (Ioo a b)))
    (hconv : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦
      (toLpL E 2 volume (u n t) : Lp E 2 (volume : Measure E))) atTop
        (𝓝 (toLpL E 2 volume (v t))))
    (hL : ∀ n, MemLp (L n) 2 (volume.restrict (Ioo a b)))
    (hLg : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u n t) : Lp E 2 (volume : Measure E)), L n t) ∈
        (weakLaplacianLp E E 2).graph)
    (hLK : ∀ n, ∫ t in Ioo a b, ‖L n t‖ ^ 2 ≤ K) :
    ∃ ℓ : ℝ → Lp E 2 (volume : Measure E), MemLp ℓ 2 (volume.restrict (Ioo a b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        ((toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)), ℓ t) ∈
          (weakLaplacianLp E E 2).graph := by
  set g : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ENNReal.ofReal (‖L n t‖ ^ 2)
  have hgm (n) : AEMeasurable (g n) (volume.restrict (Ioo a b)) :=
    ((hL n).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
  have hgK (n) : ∫⁻ t in Ioo a b, g n t ≤ ENNReal.ofReal K := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (hL n).aestronglyMeasurable).1 (hL n))
      (ae_of_all _ fun t ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hLK n)
  -- Fatou's lemma.
  have hfatou : ∫⁻ t in Ioo a b, liminf (fun n ↦ g n t) atTop ≤ ENNReal.ofReal K :=
    (lintegral_liminf_le' hgm).trans (liminf_le_of_frequently_le' (.of_forall hgK))
  -- The good times: the fields converge, the `Lₙ` are their Laplacians, and the lower limit of
  -- `‖Lₙ‖₂²` is finite.
  set good : ℝ → Prop := fun t ↦ Tendsto (fun n ↦
      (toLpL E 2 volume (u n t) : Lp E 2 (volume : Measure E))) atTop
        (𝓝 (toLpL E 2 volume (v t))) ∧
      (∀ n, ((toLpL E 2 volume (u n t) : Lp E 2 (volume : Measure E)), L n t) ∈
        (weakLaplacianLp E E 2).graph) ∧ liminf (fun n ↦ g n t) atTop < ∞
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo a b), good t := by
    filter_upwards [hconv, ae_all_iff.2 hLg, ae_lt_top' (AEMeasurable.liminf hgm)
      (hfatou.trans_lt ENNReal.ofReal_lt_top).ne] with t h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
  have hex (t : ℝ) : ∃ y : Lp E 2 (volume : Measure E), good t →
      ((toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)), y) ∈
        (weakLaplacianLp E E 2).graph ∧
      ENNReal.ofReal (‖y‖ ^ 2) ≤ liminf (fun n ↦ g n t) atTop := by
    by_cases ht : good t
    · obtain ⟨y, hy⟩ :=
        exists_mem_graph_weakLaplacianLp_ofReal_norm_sq_le_liminf ht.1 ht.2.1 ht.2.2.ne
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose ℓ hℓ using hex
  have hgraph : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)), ℓ t) ∈
        (weakLaplacianLp E E 2).graph :=
    hgood.mono fun t ht ↦ (hℓ t ht).1
  have hmeas : AEStronglyMeasurable ℓ (volume.restrict (Ioo a b)) :=
    aestronglyMeasurable_of_ae_mem_graph_weakLaplacianLp ENNReal.ofNat_ne_top hv hgraph
  refine ⟨ℓ, (memLp_two_iff_integrable_sq_norm hmeas).2 ⟨hmeas.norm.pow 2, ?_⟩, hgraph⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t ↦ sq_nonneg _)]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hfatou.trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [hgood] with t ht using (hℓ t ht).2

/-- **Strong solutions in the plane.** In dimension two, for `ν > 0`, `a < b`, a force
`f ∈ L²(a, b; L²(E; E))` and an initial value `v₀ ∈ H¹_σ(E)`, the Navier–Stokes equations have a
strong solution on `(a, b)` with initial value `v₀`: a weak solution with
`∇v ∈ L^∞(a, b; L²)` and `Δv ∈ L²(a, b; L²)`. It is the limit of solutions of Leray's
regularized equations, whose strong bounds are uniform in the plane. -/
theorem exists_isNavierStokesStrongSolution_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (hν : 0 < ν) (hab : a < b) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (v₀ : SolenoidalW1p E 2 (volume : Measure E)) :
    ∃ v : ℝ → SolenoidalW1p E 2 volume,
      IsNavierStokesStrongSolution ν f (toLpL E 2 volume v₀) a b v := by
  obtain ⟨phi, ρ, hphi, hρ⟩ :=
    TauCeti.ContDiffBump.exists_seq_tendsto_rOut_zero_ae_eq_normed (0 : E) 2 volume
  choose u w hu hw hae hw₀ using fun n ↦
    exists_isLerayRegularizedSolution hν hab.le (ρ n) hf (toLpL E 2 volume v₀)
  obtain ⟨φ, v, -, -, hv, -, -, -, hconv, -⟩ := exists_subseq_isLerayHopfSolution
    (by rw [hE]; norm_num) hν hab hf hphi hρ hu hw hae hw₀
  -- The strong bounds of the regularized solutions, uniform in the kernel.
  obtain ⟨K, hK⟩ := IsLerayRegularizedSolution.exists_bound_of_finrank_eq_two hE hν hab.le hf v₀
  have hb (n) := hK (ρ n) (u n) (w n)
    ((eLpNorm_congr_ae (hρ n)).trans ((phi n).eLpNorm_one_normed volume)).le (hu n) (hw n)
    (hae n) (hw₀ n)
  choose L hL hLg hLK using fun n ↦ (hb n).2
  have hgrad : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖weakFDerivL E 2 volume (v t)‖ ≤ √K := by
    filter_upwards [hconv, ae_all_iff.2 fun n ↦ (hb (φ n)).1] with t h₁ h₂
    exact norm_weakFDerivL_le_of_tendsto h₁ (.of_forall fun n ↦ Real.le_sqrt_of_sq_le
      ((norm_weakFDerivL_sq_le_gradientForm _).trans (h₂ n)))
  exact ⟨v, hv.toIsNavierStokesWeakSolution,
    memLp_top_of_bound ((weakFDerivL E 2 volume).continuous.comp_aestronglyMeasurable
      hv.memLp.aestronglyMeasurable) √K hgrad,
    exists_memLp_laplacian_of_tendsto hv.memLp_top.aestronglyMeasurable hconv
      (fun n ↦ hL (φ n)) (fun n ↦ hLg (φ n)) (fun n ↦ hLK (φ n))⟩

/-- **Weak solutions in the plane are strong.** In dimension two, for `ν > 0`, `a < b`, a force
`f ∈ L²(a, b; L²(E; E))` and an initial value in `H¹_σ(E)`, every weak solution of the
Navier–Stokes equations on `(a, b)` is strong: its gradient lies in `L^∞(a, b; L²)` and its
Laplacian in `L²(a, b; L²)`. It agrees almost everywhere with the strong solution of
`TauCeti.exists_isNavierStokesStrongSolution_of_finrank_eq_two`, by uniqueness of weak solutions in
the plane. -/
theorem IsNavierStokesWeakSolution.isNavierStokesStrongSolution_of_finrank_eq_two
    (hE : finrank ℝ E = 2) (hν : 0 < ν) (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) {v₀ : SolenoidalW1p E 2 (volume : Measure E)}
    {u : ℝ → SolenoidalW1p E 2 volume}
    (h : IsNavierStokesWeakSolution ν f (toLpL E 2 volume v₀) a b u) :
    IsNavierStokesStrongSolution ν f (toLpL E 2 volume v₀) a b u := by
  obtain ⟨v, hv⟩ := exists_isNavierStokesStrongSolution_of_finrank_eq_two hE hν hab hf v₀
  have huv := h.ae_eq_of_finrank_eq_two hE hν hv.toIsNavierStokesWeakSolution
    (hf.integrable one_le_two)
  obtain ⟨L, hL, hLg⟩ := hv.exists_memLp_laplacian
  refine ⟨h, hv.memLp_weakFDerivL_top.ae_eq ?_, L, hL, ?_⟩
  · filter_upwards [huv] with t ht
    rw [ht]
  · filter_upwards [hLg, huv] with t ht hut
    rwa [hut]

end Planar

end TauCeti
