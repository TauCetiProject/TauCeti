/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Terminal

/-!
# Smooth terminal values from spatial derivatives

Uniform time-Lipschitz bounds on the spatial Fréchet derivatives on each
compact spatial set give locally uniform convergence of every spatial jet.
The limiting Taylor series constructs a smooth value at the terminal time.

## References

* John Morgan and Gang Tian, *Ricci Flow and the Poincaré Conjecture*,
  Clay Mathematics Monographs 3, 2007.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter Set
open scoped ContDiff NNReal ENNReal Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Compact-local time control of every spatial jet constructs a smooth terminal value. -/
theorem _root_.IsOpen.exists_contDiffOn_of_lipschitzOnWith_iteratedFDeriv
    {U : Set E} (hU : IsOpen U)
    {a T : ℝ} (haT : a < T)
    (f : ℝ → E → F)
    (hf : ∀ s ∈ Ico a T, ContDiffOn 𝕜 ∞ (f s) U)
    (hjet : ∀ q : ℕ, ∀ K : Set E,
      IsCompact K → K ⊆ U → ∃ L : ℝ≥0, ∀ x ∈ K,
        LipschitzOnWith L (fun s ↦ iteratedFDeriv 𝕜 q (f s) x) (Ico a T)) :
    ∃ fT : E → F,
      ContDiffOn 𝕜 ∞ fT U ∧
      ∀ q : ℕ, ∀ K : Set E,
        IsCompact K → K ⊆ U →
          (∃ L : ℝ≥0, ∀ s ∈ Ico a T, ∀ x ∈ K,
            ‖iteratedFDeriv 𝕜 q (f s) x - iteratedFDeriv 𝕜 q fT x‖ ≤
              L * (T - s)) ∧
          TendstoUniformlyOn (fun s x ↦ iteratedFDeriv 𝕜 q (f s) x)
            (iteratedFDeriv 𝕜 q fT) (𝓝[<] T) K := by
  let l : Filter ℝ := 𝓝[<] T
  let Jq := fun (q : ℕ) (s : ℝ) (x : E) ↦ iteratedFDeriv 𝕜 q (f s) x
  -- Construct the pointwise limits using completeness of the multilinear-map spaces.
  have hlim (q : ℕ) (x : E) (hx : x ∈ U) :
      ∃ p : ContinuousMultilinearMap 𝕜 (fun _ : Fin q ↦ E) F,
        Tendsto (fun s ↦ Jq q s x) l (𝓝 p) := by
    obtain ⟨L, hb⟩ := hjet q {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    have hl : LipschitzOnWith L (fun s ↦ Jq q s x) (Ico a T) := hb x (mem_singleton x)
    exact hl.exists_tendsto_nhdsLT haT
  let P := fun (q : ℕ) (x : E) ↦ limUnder l (fun s ↦ Jq q s x)
  have hP (q : ℕ) (x : E) (hx : x ∈ U) :
      Tendsto (fun s ↦ Jq q s x) l (𝓝 (P q x)) := tendsto_nhds_limUnder (hlim q x hx)
  -- A common Lipschitz constant on each compact set supplies uniform convergence there.
  have hcontrol (q : ℕ) (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
      (∃ L : ℝ≥0, ∀ s ∈ Ico a T, ∀ x ∈ K,
        ‖Jq q s x - P q x‖ ≤ L * (T - s)) ∧
      TendstoUniformlyOn (fun s x ↦ Jq q s x) (P q) l K := by
    obtain ⟨L, hb⟩ := hjet q K hK hKU
    have hu := tendstoUniformlyOn_nhdsLT_of_lipschitzOnWith haT hb
      (fun x hx ↦ hP q x (hKU hx))
    refine ⟨⟨L, fun s hs x hx ↦ ?_⟩, hu⟩
    simpa only [dist_eq_norm] using
      (hb x hx).dist_le_mul_sub_of_tendsto_nhdsLT hs (hP q x (hKU hx))
  -- Restrict the index to times where the family is smooth, then use the jet-limit theorem.
  let l' := Filter.comap (Subtype.val : Ico a T → ℝ) l
  have : l'.NeBot := Filter.NeBot.comap_of_range_mem (by infer_instance)
    (by rw [Subtype.range_coe_subtype]; exact Ico_mem_nhdsLT haT)
  have hval : Tendsto (Subtype.val : Ico a T → ℝ) l' l := tendsto_comap
  have hlocal (q : ℕ) : TendstoLocallyUniformlyOn
      (fun s : Ico a T ↦ Jq q s) (P q) l' U :=
    tendstoLocallyUniformlyOn_of_forall_isCompact fun K hK hKU V hV ↦
      hval.eventually ((hcontrol q K hK hKU).2 V hV)
  obtain ⟨fT, hfT, heq⟩ := hU.exists_smooth_of_locallyUniform_jet_limits
    (fun s : Ico a T ↦ f s) (fun s ↦ hf s s.property) P hlocal
  refine ⟨fT, hfT, ?_⟩
  intro q K hK hKU
  obtain ⟨⟨L, hb⟩, hu⟩ := hcontrol q K hK hKU
  constructor
  · refine ⟨L, ?_⟩
    intro s hs x hx
    simpa only [heq q (hKU hx)] using hb s hs x hx
  · apply hu.congr_right
    intro x hx
    exact (heq q (hKU hx)).symm

end TauCeti
