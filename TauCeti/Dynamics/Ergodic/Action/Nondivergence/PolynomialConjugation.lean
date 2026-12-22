/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Nondivergence.Logarithms
public import TauCeti.Topology.Algebra.GroupAction.ThickPart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Polynomial.CentralBound

import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Topology.Algebra.GroupAction.Stabilizer

/-!
# Quantitative nondivergence for discrete stabilizers

Assume that conjugation acts by polynomials of bounded degree in a
topological embedding into a group of units. If a trajectory meets a fixed thick part,
then the time it spends in a sufficiently thin part is small.

## References

Small commuting logarithms give the short vectors used to estimate the thin part.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Filter Topology MeasureTheory Module Polynomial
open scoped ENNReal

open MulAction MonoidHom Subgroup Polynomial TauCeti.Polynomial

namespace TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal

local instance {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E] :
    CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

variable {G R : Type*} [Group G] [TopologicalSpace G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {ρ : G →* Rˣ} {ε : ℝ}

omit [TopologicalSpace G] in
private theorem le_norm_transport_conjLinear_of_notMem_thinPart {ι X : Type*}
    [Fintype ι] [MulAction G X]
    (ρ : G →* Rˣ) (e : R ≃ₗ[ℝ] (ι → ℝ)) {V : Set G} {g : G} {y : X} {r : ℝ}
    (hthick : g • y ∉ thinPart X V)
    (hU : ∀ Γ : Subgroup G, (∀ a ∈ Γ, a ∈ V → a = 1) →
      ∀ x ∈ logSet ρ Γ, ‖e x‖ < r → x = 0) :
    ∀ x ∈ (logFamily ρ (MulAction.stabilizer G y) e).vectors, x ≠ 0 →
      r ≤ ‖Representation.transport ((Units.conjLinear ℝ).comp ρ) e g x‖ := by
  intro x hx hne
  by_contra! hsmall
  have hstab (a) (ha : a ∈ MulAction.stabilizer G (g • y)) (hav : a ∈ V) : a = 1 :=
    mem_compl_thinPart_iff.mp hthick a hav ha
  have hm : e.symm (Representation.transport ((Units.conjLinear ℝ).comp ρ) e g x) ∈
      logSet ρ (MulAction.stabilizer G (g • y)) :=
    (mem_logFamily_vectors _ _ _).mp (transport_conjLinear_mem_logFamily_vectors ρ e g y hx)
  have hz := hU _ hstab _ hm (by rwa [LinearEquiv.apply_symm_apply])
  apply hne
  apply (Representation.apply_bijective
    (Representation.transport ((Units.conjLinear ℝ).comp ρ) e) g).injective
  rw [map_zero]
  exact e.symm.injective (hz.trans (map_zero e.symm).symm)

/-- Let `ρ` embed the group into the units of a finite-dimensional real algebra.
For each `d` and `ε > 0` there is an open identity neighborhood `W` with the following
property. Suppose conjugation along `u` through `ρ` has polynomial matrix coefficients
of degree at most `d`. If the orbit lies outside the `V`-thin part at some time in `[a, b]`,
it spends at most a fraction `ε` of this interval in the `W`-thin part. -/
theorem exists_volume_thinPart_bound_of_polynomial_conjugation (hρ : IsEmbedding ρ)
    (d : ℕ) {V : Set G} (hV : V ∈ 𝓝 1) (hε : 0 < ε) :
    ∃ W : Set G, IsOpen W ∧ 1 ∈ W ∧ ∀ {X : Type*} [MulAction G X],
      ∀ (y : X) (u : ℝ → G),
      (∀ (z : R) (ℓ : R →ₗ[ℝ] ℝ), ∃ p : ℝ[X], p.natDegree ≤ d ∧
        ∀ t, p.eval t = ℓ (Units.conjLinear ℝ (ρ (u t)) z)) →
      ∀ {a b : ℝ}, (∃ s ∈ Icc a b, u s • y ∉ thinPart X V) →
      volume {t ∈ Icc a b | u t • y ∈ thinPart X W} ≤ ENNReal.ofReal (ε * (b - a)) := by
  let e := (Module.finBasis ℝ R).equivFun
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he' : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have h0 := he.tendsto 0
  have h0' := he'.tendsto 0
  rw [map_zero] at h0 h0'
  obtain ⟨U, hu, hU⟩ := ρ.exists_logSet_isolating_nhds hρ.isInducing hV
  obtain ⟨D, hd, hD⟩ := ρ.exists_small_commuting_log hρ
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (h0' hu)
  obtain ⟨r', hrp, hrp'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h0' hd)
  obtain ⟨α, ha, hh⟩ :=
    TauCeti.Polynomial.LocalLattice.Family.exists_central_bound
      (Fin (finrank ℝ R)) d hε hr hrp
  obtain ⟨B, hb, hB⟩ := hD _ (h0 (Metric.ball_mem_nhds 0 ha))
  obtain ⟨W, hw, ho, h1⟩ := mem_nhds_iff.mp hb
  refine ⟨W, ho, h1, ?_⟩
  rintro X inst y u hp a b ⟨s, hs, hthick⟩
  by_cases hba : b ≤ a
  · exact (measure_mono (sep_subset (Icc a b) _)).trans (by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hba)]
      exact bot_le)
  have hab := lt_of_not_ge hba
  let A := logFamily ρ (MulAction.stabilizer G y) e
  let Q (t : ℝ) := Representation.transport ((Units.conjLinear ℝ).comp ρ) e (u t)
  have hQ (x) : IsPolynomialPath d (fun t ↦ Q t x) := by
    refine ⟨fun i ↦ ?_⟩
    simp only [Q, Representation.transport_apply, MonoidHom.comp_apply]
    exact hp (e.symm x) (LinearMap.proj i ∘ₗ e.toLinearMap)
  have hinit := le_norm_transport_conjLinear_of_notMem_thinPart ρ e (r := r) hthick
    (fun Γ hΓ x hx hnorm ↦ hU Γ hΓ _ hx (by simpa using hr' (mem_ball_zero_iff.mpr hnorm)))
  have := hρ.isInducing.isTopologicalGroup ρ
  have := discreteTopology_stabilizer_of_notMem_thinPart hV hthick
  have hi (t : ℝ) : Function.Injective (Q t) :=
    (Representation.apply_bijective (Representation.transport _ e) (u t)).injective
  apply (measure_mono _).trans (hh A Q hi hQ hab ⟨s, hs, hinit⟩)
  rintro t ⟨ht, hthin⟩
  obtain ⟨g, hg, hne, hfix⟩ := mem_thinPart_iff.mp hthin
  have := discreteTopology_stabilizer_of_mem_orbit (G := G) (x := u s • y) (y := u t • y)
    ⟨u t * (u s)⁻¹, by simp [mul_smul]⟩
  obtain ⟨x, hx, hn, hs, hc⟩ := hB (MulAction.stabilizer G (u t • y)) g hfix hne (hw hg)
  refine ⟨ht, exists_short_central_vector ρ e (u t) y hx hn (mem_ball_zero_iff.mp hs) ?_⟩
  intro z hz hz'
  apply hc z hz
  have hmem : e.symm (e z) ∈ D := hrp' (mem_closedBall_zero_iff.mpr hz')
  rwa [LinearEquiv.symm_apply_apply] at hmem

end TauCeti
