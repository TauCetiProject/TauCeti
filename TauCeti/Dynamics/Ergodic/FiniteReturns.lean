/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exponential.Variation
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Rigidity from a finite set of return displacements

Suppose that a family of orbit coordinates has first variation `A` at a linear map `B`.
At a late return to a coordinate `z`, its projected variation differs from that at
`z` by the transport of one of finitely many displacements. Polynomial conjugation
along the returning line then forces the transverse component of `A` to vanish.

This is the infinitesimal step in isolating tangent spaces of finite volume orbits
in the countability argument for homogeneous subgroups.
-/

public section

open Set Filter Topology Metric NormedSpace Polynomial

namespace TauCeti

variable {E V I : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]

private theorem eventually_zero_of_finite_shifts {f : E → V} (hf : Continuous f) (hf0 : f 0 = 0)
    {S : Set I} (hs : S.Finite) (F : E → I → V) (hc : ∀ i ∈ S, Continuous (F · i))
    (hi : ∀ i ∈ S, F 0 i = 0 → ∀ z, F z i = 0)
    (hd : ∀ᶠ z in 𝓝 (0 : E), z ∈ closure {w | ∃ i ∈ S, F w i + f w = 0}) :
    ∀ᶠ z in 𝓝 (0 : E), f z = 0 := by
  have hclosed : IsClosed {w | ∃ i ∈ S, F w i + f w = 0} := by
    rw [show {w | ∃ i ∈ S, F w i + f w = 0} = ⋃ i ∈ S, {w | F w i + f w = 0} by ext; simp]
    exact hs.isClosed_biUnion fun i h ↦ isClosed_eq ((hc i h).add hf) continuous_const
  have h : ∀ᶠ z in 𝓝 (0 : E), ∀ i ∈ S, F z i + f z = 0 → f z = 0 := by
    refine hs.eventually_all.mpr fun i h ↦ ?_
    by_cases he : F 0 i = 0
    · exact Eventually.of_forall fun z hz ↦ by simpa only [hi i h he z, zero_add] using hz
    have hne : F 0 i + f 0 ≠ 0 := by rwa [hf0, add_zero]
    exact (((hc i h).add hf).continuousAt.eventually_ne hne).mono
      fun _ hne he ↦ (hne he).elim
  filter_upwards [hd, h] with z hz h
  obtain ⟨i, hi, he⟩ := hclosed.closure_subset hz
  exact h i hi he

variable [NormedSpace ℝ E] [NormedSpace ℝ V]
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- For a line with polynomial conjugation, a finite set of possible first-order
return shifts forces the projected frame variation to vanish. The map `J` records the
transverse component. A shift that vanishes at the origin must vanish in every coordinate. -/
theorem apply_eq_zero_of_finite_return_shifts [ProperSpace E] [TopologicalSpace I]
    (B A : E →L[ℝ] R) (J : R →L[ℝ] V) (c : E)
    (hp : ∀ L : V →L[ℝ] ℝ, ∃ p : ℝ[X],
      ∀ t, p.eval t = L (J (exp (t • B c) * A c * exp (-(t • B c)))))
    {S : Set I} (hs : S.Finite) (F : E → I → V)
    (hc : Continuous (fun p : E × I ↦ F p.1 p.2))
    (hi : ∀ i ∈ S, F 0 i = 0 → ∀ z, F z i = 0)
    (hd : ∀ᶠ z in 𝓝 (0 : E), ∀ T : ℝ, z ∈ closure {w | ∃ t ≥ T, ∃ i ∈ S,
      J (expDiff (t • B c) (t • A c)) = F w i + J (expDiff (B w) (A w))})
    (z : E) : J (A z) = 0 := by
  let f (w : E) := J (expDiff (B w) (A w))
  have hf : Continuous f := J.continuous.comp (continuous_expDiff.comp
    (B.continuous.prodMk A.continuous))
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall (0 : E) 1).prod hs.isCompact).exists_bound_of_continuousOn
      (hc.add (hf.comp continuous_fst)).continuousOn
  have hb : ∃ᶠ t : ℝ in atTop, ‖J (expDiff (t • B c) (t • A c))‖ ≤ M := by
    refine frequently_atTop.mpr fun T ↦ ?_
    obtain ⟨w, hw, t, ht, i, h, he⟩ :=
      mem_closure_iff_nhds.mp (hd.self_of_nhds T) _ (closedBall_mem_nhds _ one_pos)
    refine ⟨t, ht, ?_⟩
    rw [he]
    exact hM (w, i) ⟨hw, h⟩
  have he := expDiff_eq_zero_of_frequently_bounded (B c) (A c) J hp hb
  have hz : ∀ᶠ w in 𝓝 (0 : E), f w = 0 := by
    refine eventually_zero_of_finite_shifts hf (by simp [f]) hs F
      (fun i _ ↦ hc.comp (continuous_id.prodMk continuous_const)) hi ?_
    filter_upwards [hd] with w hw
    refine closure_mono ?_ (hw 0)
    rintro u ⟨t, _, i, h, hu⟩
    exact ⟨i, h, hu.symm.trans (he t)⟩
  have ht : Tendsto (fun t : ℝ ↦ t • z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const z
  have h : (fun t : ℝ ↦ J (expDiff (t • B z) (t • A z))) =ᶠ[𝓝 0] fun _ ↦ (0 : V) := by
    filter_upwards [ht.eventually hz] with t h
    simpa only [f, map_smul] using h
  have h0 : HasDerivAt (fun t : ℝ ↦ J (expDiff (t • B z) (t • A z))) (J (A z)) 0 :=
    J.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_expDiff_zero _ _)
  exact (h0.congr_of_eventuallyEq h.symm).unique (hasDerivAt_const (0 : ℝ) (0 : V))

end TauCeti
