/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Model
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Locally constant Heisenberg orbits

For a locally constant bicharacter and a locally constant vector of compact support,
Heisenberg translation is locally constant as a map into the space of vectors, not just
at each evaluation point. Compactness makes the phase comparison uniform on the support.
This is the local constancy input to the rational-translation step of
`New.Parameters.exists_rational_translate_eq` in
[lsernau/grh-lean, `New/Derivatives/Vacuum/IntegralVacuum.lean`][short-proof]. The
formalization is adapted from [TauCeti#50322](https://github.com/TauCetiProject/TauCeti/pull/50322)
by sqrt-of-2.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean
-/

public section

open Filter MeasureTheory Topology

namespace TauCeti.ReproducingModel

/-- The orbit map of a compactly supported locally constant vector is locally constant when
the Heisenberg bicharacter is jointly locally constant. The conclusion compares whole
vectors, so a single neighbourhood works for all evaluation points. -/
theorem isLocallyConstant_heisenbergRep {W : Type*} [AddCommGroup W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    {β : HeisenbergDatum W} {μ : Measure W} [μ.IsAddLeftInvariant] {e : W → ℂ}
    [β.IsVacuum μ e] (v : ReproducingModel β μ e) (hv : IsLocallyConstant (v : W → ℂ))
    (hc : HasCompactSupport (v : W → ℂ))
    (hβ : IsLocallyConstant fun p : W × W ↦ β p.1 p.2) :
    IsLocallyConstant fun y : W ↦ heisenbergRep y v := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ ?_
  have hsub : Tendsto (y - ·) (𝓝 y) (𝓝 (0 : W)) := by
    have h : Continuous (y - ·) := continuous_const.sub continuous_id
    simpa only [ContinuousAt, sub_self] using h.continuousAt (x := y)
  have htrans := hsub.eventually (eventually_forall_add_left_eq_of_hasCompactSupport hv hc)
  have hswap : Continuous (fun p : W × W ↦ (p.2, p.1 + y)) :=
    continuous_snd.prodMk (continuous_fst.add continuous_const)
  have hphase := hβ.comp_continuous hswap
  obtain ⟨U, hU, hy, hUeq⟩ := hphase.exists_isOpen_forall_mem_eq hc.isCompact y
  filter_upwards [htrans, hU.mem_nhds hy] with z hz hzU
  apply ReproducingModel.ext
  intro x
  have harg : x - z = (y - z) + (x - y) := by abel
  rw [heisenbergRep_apply, heisenbergRep_apply, harg, hz]
  by_cases hx : x - y ∈ tsupport (v : W → ℂ)
  · have hp : β z x = β y x := by
      simpa only [Function.comp_apply, sub_add_cancel] using hUeq z hzU (x - y) hx
    rw [hp]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

end TauCeti.ReproducingModel
