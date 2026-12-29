/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Bounds along a Floer cylinder between two orbits

Let `v(s, t)` be a map from the cylinder to a symplectic vector space, of period one in `t`, whose
loops converge in `C¹`, on one period, to one-periodic orbits of `X_{H_t}`. The gluing theorems
assume that the derivative of `v` and the coefficient field on jets of the linearized Floer operator
along `v` are bounded. This file derives these bounds from the convergence at the ends.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_forall_norm_fderiv_le_of_orbit`: the derivative is bounded near an end at which
  the loops converge to an orbit.
* `exists_forall_norm_fderiv_le_and_norm_floerJetCoeff_le`: if the loops converge to orbits at both
  ends, the derivative and the coefficient field are bounded on the whole cylinder.

## References

* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9, on the
  gluing of Floer trajectories.
-/

public section

open Filter Set Function ContinuousLinearMap Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ℝ → V → ℝ}

/-- **Bounded derivatives near an orbit.** If the loops of a map `w` of period one in `t` converge
in `C¹` on one period to an orbit `x` of `X_{H_t}`, along a filter `l` of `s`, then the derivative
of `w` is eventually bounded along `l`, uniformly in `t`. -/
theorem exists_eventually_forall_norm_fderiv_le_of_orbit (ω : SymplecticForm V)
    (hH : ContDiff ℝ 1 (uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) {w : ℝ × ℝ → V}
    (hw : ∀ s, Periodic (fun t ↦ w (s, t)) 1) {l : Filter ℝ} {c : ℝ → ℝ} (hc : Tendsto c l (𝓝 0))
    (h : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖w (s, t) - x t‖ +
      ‖fderiv ℝ w (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ c s) :
    ∃ C, ∀ᶠ s in l, ∀ t, ‖fderiv ℝ w (s, t)‖ ≤ C := by
  have hX : Continuous fun t ↦ ω.hamiltonianVectorField (H t) (x t) := by
    simpa only [funext fun t ↦ (hx t).deriv] using
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField hH hx).continuous_deriv le_rfl
  exact exists_eventually_forall_norm_fderiv_le one_pos (fun s t ↦ hw s t)
    ((smulRightL ℝ ℝ ℝ (ℝ × ℝ) V (snd ℝ ℝ ℝ)).continuous.comp hX).continuousOn hc
    (h.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))

/-- **A cylinder between two orbits has bounded derivative and coefficients.** Let `J_t` be a `C¹`
family of endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`. If the loops of a
`C¹` map `v` of period one in `t` converge in `C¹` on one period to orbits `x` and `x₊` of `X_{H_t}`
at `∓∞`, then the derivative of `v` and the coefficient field on jets of the linearized Floer
operator of the datum `H_t dt` along `v` are bounded. -/
theorem exists_forall_norm_fderiv_le_and_norm_floerJetCoeff_le (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} (hJ : ContDiff ℝ 1 (uncurry J)) (hJper : Periodic J 1)
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {c c' : ℝ → ℝ} (hc : Tendsto c atBot (𝓝 0)) (hc' : Tendsto c' atTop (𝓝 0))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ c s)
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
        c' s) :
    ∃ B, ∀ z, ‖fderiv ℝ v z‖ ≤ B ∧
      ‖ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z‖ ≤ B := by
  -- At each end the pair of the two fields converges, uniformly on one period.
  have hend {l : Filter ℝ} {y : ℝ → V} {c : ℝ → ℝ} (hc : Tendsto c l (𝓝 0))
      (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
      (h : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - y t‖ + ‖fderiv ℝ v (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤ c s) :=
    have hd : TendstoUniformlyOn (fun s t ↦ fderiv ℝ v (s, t))
        (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))) l (Icc 0 1) :=
      tendstoUniformlyOn_of_dist_le hc (h.mono fun s hs t ht ↦ by
        rw [dist_eq_norm]
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))
    hd.prodMk_same (ω.tendstoUniformlyOn_curry_floerJetCoeff hJ hH hy
      (tendstoUniformlyOn_of_dist_le hc (h.mono fun s hs t ht ↦ by
        rw [dist_eq_norm]
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))) hd)
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn
    ((hv.continuous_fderiv one_ne_zero).prodMk (ω.continuous_floerJetCoeff_snd hJ hH hv))
    (fun s t ↦ Prod.ext (fderiv_add_snd_of_periodic_snd (𝕜 := ℝ) (fun s t ↦ hvp s t) s t)
      (ω.floerJetCoeff_add_snd_of_periodic hJper hHper hvp s t))
    (hend hc hx hvx) (hend hc' hxp hvxp)
  exact ⟨B, fun z ↦ norm_prod_le_iff.1 (hB z)⟩

end TauCeti.SymplecticForm
