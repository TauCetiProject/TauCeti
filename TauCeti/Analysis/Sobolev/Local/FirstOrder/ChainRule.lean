/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Postcomposition in the first-order local Sobolev class

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `Ω ⊆ E` open,
and `u` a continuous member of `W^{1,p}_loc(Ω; F)` (`TauCeti.MemW1pLoc`). If `g : F → G` is `C¹`
on an open set `W` containing `u '' Ω`, then `g ∘ u` belongs to `W^{1,p}_loc(Ω; G)`
(`TauCeti.MemW1pLoc.contDiffOn_comp`), and for every weak derivative `Du` of `u` the map
`x ↦ Dg(u x) ∘ Du x` is a weak derivative of `g ∘ u` (`TauCeti.HasWeakFDerivOn.contDiffOn_comp`),
so every weak derivative of `g ∘ u` agrees with it almost everywhere
(`TauCeti.HasWeakFDerivOn.ae_eq`). No bound on `Dg` is assumed: on a compact subset `K` of `Ω`
the map `x ↦ Dg(u x)` is continuous, hence bounded, because `u` is continuous, and the local `Lᵖ`
condition on the derivative is `TauCeti.MemLpLoc.continuousOn_clm_comp`. The domain-dependent
composition `x ↦ g(x, u x)` follows by composing with the graph map
(`TauCeti.MemW1pLoc.contDiffOn_comp_graph`).

Without continuity of `u`, the composition can leave the class, as recorded in
`TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule`. A global bound on `Dg` suffices instead
(`TauCeti.MemW1pLoc.contDiff_comp_of_bounded_fderiv`): it makes `g` Lipschitz, so
`TauCeti.HasWeakFDerivOn.contDiff_comp_of_lipschitzWith` gives the same weak derivative formula,
and the bound also controls its local `Lᵖ` norm.

## Main declarations

* `TauCeti.MemW1pLoc.contDiffOn_comp`: continuous members compose with maps `C¹` on an open set
  containing their image.
* `TauCeti.MemW1pLoc.contDiff_comp`: the same for globally `C¹` maps.
* `TauCeti.MemW1pLoc.contDiff_comp_of_bounded_fderiv`: arbitrary members compose with globally
  `C¹` maps with uniformly bounded derivative.
* `TauCeti.MemW1pLoc.contDiffOn_comp_graph`: the domain-dependent composition `x ↦ g(x, u x)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (composition in local Sobolev spaces).
* W. Arendt and M. Kreuter, *Mapping theorems for Sobolev spaces of vector-valued functions*,
  Studia Math. 240 (2018), Theorem 4.2 (composition with Lipschitz maps).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] {p : ℝ≥0∞} {Ω : Opens E} {u : E → F}

/-- **The chain rule for continuous members of `W^{1,p}_loc`.** If `u` is continuous on `Ω` and
belongs to `W^{1,p}_loc(Ω; F)`, and `g` is `C¹` on an open set `W` containing `u '' Ω`, then
`g ∘ u` belongs to `W^{1,p}_loc(Ω; G)`. Its weak derivative is `x ↦ Dg(u x) ∘ Du x`
(`TauCeti.HasWeakFDerivOn.contDiffOn_comp`). -/
theorem MemW1pLoc.contDiffOn_comp {g : F → G} {W : Set F} (hu : MemW1pLoc p Ω u μ)
    (huc : ContinuousOn u Ω) (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W) (huW : MapsTo u Ω W) :
    MemW1pLoc p Ω (fun x ↦ g (u x)) μ := by
  obtain ⟨Du, hDu, hDup⟩ := hu.exists_hasWeakFDerivOn
  have hDgc : ContinuousOn (fderiv ℝ g) W := hg.continuousOn_fderiv_of_isOpen hW le_rfl
  exact memW1pLoc_iff.2 ⟨(hg.continuousOn.comp huc huW).memLpLoc, _,
    hDu.contDiffOn_comp huc hW hg huW, hDup.continuousOn_clm_comp (hDgc.comp huc huW)⟩

/-- **The chain rule for continuous members of `W^{1,p}_loc` and globally `C¹` maps.** -/
theorem MemW1pLoc.contDiff_comp {g : F → G} (hu : MemW1pLoc p Ω u μ) (huc : ContinuousOn u Ω)
    (hg : ContDiff ℝ 1 g) : MemW1pLoc p Ω (fun x ↦ g (u x)) μ :=
  hu.contDiffOn_comp huc isOpen_univ hg.contDiffOn (mapsTo_univ _ _)

/-- A globally `C¹` map with uniformly bounded Fréchet derivative preserves `W^{1,p}_loc`
under postcomposition, even without continuity of `u`. For any weak derivative `Du` of `u`,
the weak derivative of `g ∘ u` is `x ↦ Dg(u x) ∘ Du x` by
`HasWeakFDerivOn.contDiff_comp_of_lipschitzWith`, and is unique almost everywhere. -/
theorem MemW1pLoc.contDiff_comp_of_bounded_fderiv {g : F → G} (hu : MemW1pLoc p Ω u μ)
    (hg : ContDiff ℝ 1 g) {M : ℝ≥0} (hM : ∀ y, ‖fderiv ℝ g y‖₊ ≤ M) :
    MemW1pLoc p Ω (fun x ↦ g (u x)) μ := by
  obtain ⟨Du, hDu, hDup⟩ := hu.exists_hasWeakFDerivOn
  have hgLip : LipschitzWith M g := lipschitzWith_of_nnNorm_fderiv_le
    (hg.differentiable (by simp)) hM
  have hWeak : HasWeakFDerivOn μ Ω (fun x ↦ g (u x))
      (fun x ↦ (fderiv ℝ g (u x)).comp (Du x)) :=
    hDu.contDiff_comp_of_lipschitzWith hg hgLip
  have hValue : MemLpLoc p Ω (fun x ↦ g (u x)) μ := by
    refine memLpLoc_iff.2 fun K hK hKc ↦ ?_
    have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    exact hgLip.comp_memLp_of_isFiniteMeasure (memLpLoc_iff.1 hu.memLpLoc K hK hKc)
  have hDeriv : MemLpLoc p Ω (fun x ↦ (fderiv ℝ g (u x)).comp (Du x)) μ := by
    refine memLpLoc_iff.2 fun K hK hKc ↦ ?_
    have hMeas : AEStronglyMeasurable (fun x ↦ (fderiv ℝ g (u x)).comp (Du x))
        (μ.restrict K) :=
      (hWeak.locallyIntegrableOn_deriv.integrableOn_compact_subset hK hKc).aestronglyMeasurable
    refine (memLpLoc_iff.1 hDup K hK hKc).of_le_mul (c := (M : ℝ)) hMeas
      (.of_forall fun x ↦ ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM (u x)) (norm_nonneg _))
  exact memW1pLoc_iff.2 ⟨hValue, _, hWeak, hDeriv⟩

variable [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] in
omit [CompleteSpace G] in
/-- **The chain rule with domain dependence.** If `u` is continuous on `Ω` and belongs to
`W^{1,p}_loc(Ω; F)`, and `g` is `C¹` on an open set `W` containing the graph of `u` over `Ω`,
then `x ↦ g (x, u x)` belongs to `W^{1,p}_loc(Ω; H)`. Its weak derivative is
`x ↦ Dg(x, u x) ∘ (id, Du x)` (`TauCeti.HasWeakFDerivOn.contDiffOn_comp_graph`). -/
theorem MemW1pLoc.contDiffOn_comp_graph {g : E × F → H} {W : Set (E × F)}
    (hu : MemW1pLoc p Ω u μ) (huc : ContinuousOn u Ω) (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W)
    (huW : ∀ x ∈ (Ω : Set E), (x, u x) ∈ W) : MemW1pLoc p Ω (fun x ↦ g (x, u x)) μ := by
  have hid : MemW1pLoc p Ω (fun x : E ↦ x) μ := contDiff_id.memW1pLoc
  exact (hid.prodMk hu).contDiffOn_comp (continuousOn_id.prodMk huc) hW hg huW

end TauCeti
