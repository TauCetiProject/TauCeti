/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SingularSupport
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Smoothness
import TauCeti.Analysis.Sobolev.BesselPotential.Besov

/-!
# Smooth distributions are locally in every Besov space

Let `T` be a complex distribution on an open subset `Ω` of a finite-dimensional real inner product
space `E`. If `T` is a smooth function near a point `x`, that is, `x` lies outside the singular
support of `T` (`Distribution.singularSupport`), then `T` is `B^s_{p,q}` near `x` for every real
`s` and all `1 ≤ p, q ≤ ∞` (`Distribution.isLocallyMemBesovAt_of_notMem_singularSupport`). In
particular a distribution with empty singular support is locally in every Besov and every
Hölder–Zygmund space `𝒞^s = B^s_{∞,∞}`.

Near `x`, a cut-off `χ T` is a smooth compactly supported function: by
`Distribution.exists_contDiff_cutoffTempered_eq_integral` it is given by a smooth function `g`,
and cutting off once more by a test function `ψ` equal to one near `x` gives the Schwartz function
`ψ g`, which lies in every Besov space (`SchwartzMap.toDistr_toBesovSpaceCLM`).
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace TemperedDistribution TestFunction
open scoped ENNReal Topology SchwartzMap Distributions ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {φ : ContDiffBump (0 : E)} {s : ℝ}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {T : 𝓓'(Ω, ℂ)} {x : E}

/-- **Smooth distributions are locally Besov.** A complex distribution that is a smooth function
near a point `x ∈ Ω`, that is, `x` lies outside its singular support, is `B^s_{p,q}` near `x`, for
every real `s` and all `1 ≤ p, q ≤ ∞`. -/
theorem isLocallyMemBesovAt_of_notMem_singularSupport (hx : x ∈ Ω)
    (hxT : x ∉ T.singularSupport) : T.IsLocallyMemBesovAt φ s p q x := by
  -- A cutoff `χ` equal to one on a neighbourhood `V` of `x`, supported where `T` has every
  -- Sobolev order, so that `χ T` is a smooth function `g`.
  obtain ⟨χ, V, hV, hxV, hχ1, hχs⟩ := exists_eqOn_one_tsupport_subset (n := ⊤) (𝕜 := ℂ)
    ((notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt hx).1 hxT) hx
  obtain ⟨g, hg, hχg⟩ := exists_contDiff_cutoffTempered_eq_integral fun s _ hy ↦ hχs hy s
  -- A second cutoff `ψ` equal to one near `x` and supported in `V`: `ψ T = ψ g` is Schwartz.
  obtain ⟨ψ, W, hW, hxW, hψ1, hψV⟩ := exists_eqOn_one_tsupport_subset (n := ⊤) (𝕜 := ℂ)
    (hV.mem_nhds hxV) hx
  let h : 𝓢(E, ℂ) := HasCompactSupport.toSchwartzMap (f := fun y ↦ ψ y * g y)
    (ψ.hasCompactSupport.mul_right) (ψ.contDiff.mul hg)
  have hψT : T.cutoffTempered ψ = (h : 𝓢'(E, ℂ)) := by
    rw [← smulLeftCLM_cutoffTempered T fun y hy ↦ hχ1 (hψV hy)]
    ext f
    rw [smulLeftCLM_apply_apply, hχg,
      SchwartzMap.toTemperedDistributionCLM_apply_apply (volume : Measure E)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [SchwartzMap.smulLeftCLM_apply_apply
      (ψ.hasCompactSupport.hasTemperateGrowth ψ.contDiff), smul_eq_mul, h,
      HasCompactSupport.toSchwartzMap_toFun]
    ring
  refine isLocallyMemBesovAt_iff_exists_memBesov_cutoffTempered.2
    ⟨ψ, eventually_of_mem (hW.mem_nhds hxW) fun y hy ↦ hψ1 hy, ?_⟩
  rw [hψT, ← SchwartzMap.toDistr_toBesovSpaceCLM φ s p q h]
  exact TauCeti.BesovSpace.memBesov_toDistr _

/-- **Distributions with empty singular support are locally Besov.** A complex distribution that
is a smooth function on all of `Ω` is `B^s_{p,q}` near every point of `Ω`, for every real `s` and
all `1 ≤ p, q ≤ ∞`. -/
theorem isLocallyMemBesovAt_of_singularSupport_eq_empty (hT : T.singularSupport = ∅)
    (hx : x ∈ Ω) : T.IsLocallyMemBesovAt φ s p q x :=
  isLocallyMemBesovAt_of_notMem_singularSupport hx (hT ▸ notMem_empty x)

end Distribution
