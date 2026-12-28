/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Products of a bounded map and a `W^{1,r}_loc` map

Let `B : F × G → H` be continuous bilinear, let `f` be a locally bounded map with weak derivative
`Df`, and let `g ∈ W^{1,r}_loc` with weak derivative `Dg`, where `1 < r`. In the Leibniz formula
`B(Df, g) + B(f, Dg)` the second term is locally `Lʳ` since `f` is bounded, and the first one is
locally `Lʳ` by Hölder's inequality when `Df ∈ Lˢ_loc` and `g ∈ Lᵗ_loc` with `1/s + 1/t = 1/r`. In
that case the formula is the weak derivative of `B(f, g)`
(`TauCeti.HasWeakFDerivOn.bilin_of_holderTriple`), and `B(f, g) ∈ W^{1,r}_loc`.

The main instance is the critical one. In dimension `d ≥ 3`, a bounded `f ∈ W^{1,d}_loc` acts by
multiplication on `W^{1,d/2}_loc`: here `r = d/2`, `s = t = d`, and `g ∈ L^d_loc` is the critical
Sobolev embedding `TauCeti.MemW1pLoc.memLpLoc_finrank`. The map `f` need not be continuous.
Boundedness cannot be dropped, since `W^{1,d}_loc` contains unbounded functions. This is the
multiplication by which gauge transformations of class `W^{2,d/2}_loc`, which are bounded because
their values are unitary matrices, act on connections of class `W^{1,d/2}_loc`.

## Main results

* `TauCeti.MemW1pLoc.bilin_of_holderTriple`: the product is in `W^{1,r}_loc`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (Lemma 3.4).
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E F G H : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {μ : Measure E} {Ω : Opens E}
  {f : E → F} {g : E → G}

section NormedSpace

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  {r s t : ℝ≥0∞} [ENNReal.HolderTriple s t r] {Df : E → E →L[ℝ] F} {Dg : E → E →L[ℝ] G}

/-- **Products with a locally bounded factor in `W^{1,r}_loc`.** Let `f` be locally bounded with
weak derivative `Df ∈ Lˢ_loc(Ω)`, and let `g ∈ W^{1,r}_loc(Ω) ∩ Lᵗ_loc(Ω)`, where
`1/s + 1/t = 1/r` and `1 < r`. Then `B(f, g) ∈ W^{1,r}_loc(Ω)`. -/
theorem MemW1pLoc.bilin_of_holderTriple (B : F →L[ℝ] G →L[ℝ] H) (hr : 1 < r)
    (hf : HasWeakFDerivOn μ Ω f Df) (hfi : MemLpLoc ∞ Ω f μ) (hDf : MemLpLoc s Ω Df μ)
    (hg : MemW1pLoc r Ω g μ) (hgt : MemLpLoc t Ω g μ) :
    MemW1pLoc r Ω (fun x => B (f x) (g x)) μ := by
  obtain ⟨Dg, hDg, hDgr⟩ := hg.exists_hasWeakFDerivOn
  have hl : MemLpLoc r Ω (fun x => B.precompL E (Df x) (g x)) μ :=
    (hDf.clm_comp (B.precompL E)).clm_apply hgt
  have hr' : MemLpLoc r Ω (fun x => B.precompR E (f x) (Dg x)) μ :=
    (hfi.clm_comp (B.precompR E)).clm_apply hDgr
  exact memW1pLoc_iff.2 ⟨(hfi.clm_comp B).clm_apply hg.memLpLoc, _,
    hf.bilin_of_holderTriple B hr hDg (fun K hK hKΩ => memLpLoc_iff.1 hfi K hKΩ hK)
      (fun K hK hKΩ => memLpLoc_iff.1 hDf K hKΩ hK) (fun K hK hKΩ => memLpLoc_iff.1 hgt K hKΩ hK)
      (fun K hK hKΩ => memLpLoc_iff.1 hDgr K hKΩ hK), hl.add hr'⟩

end NormedSpace

end TauCeti
