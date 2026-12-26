/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Topology.Semicontinuity.Regularization
import TauCeti.Topology.Semicontinuity.EpiConvergence

/-!
# The biconjugate of a convex function is its lower semicontinuous regularization

The lower semicontinuous regularization `lscRegularization f` of `f : E → EReal` has the same
Legendre–Fenchel conjugate as `f`. By the Fenchel–Moreau theorem it is therefore the biconjugate
`f⋆⋆` when it is convex, in particular when `f` is convex, and `f⋆` is not identically `⊤`: no
lower semicontinuity of `f` is assumed.

Together with the conjugate of an infimum this computes the limit of the conjugates of an increasing
sequence of functions: the regularization of the infimum of a decreasing sequence of convex
functions is convex by `Antitone.epiTendsto` and `TauCeti.EpiTendsto.convex_epigraph`.

## Main results

* `Convex.convex_epigraph_lscRegularization`: the regularization of a convex function is convex.
* `TauCeti.fenchelConjugate_lscRegularization`: the regularization has the same conjugate.
* `TauCeti.fenchelConjugate_iInf`: the conjugate of an infimum is the supremum of the conjugates.
* `TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_lscRegularization`: the biconjugate of a
  function with convex regularization is that regularization.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Theorem 12.2.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]

/-- **The lower semicontinuous regularization of a convex function is convex.** -/
theorem _root_.Convex.convex_epigraph_lscRegularization [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousConstSMul ℝ E] {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    Convex ℝ {p : E × ℝ | lscRegularization f p.1 ≤ p.2} :=
  (epiTendsto_const_iff.2 rfl).convex_epigraph (.of_forall fun _ ↦ hf)

variable [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- **The conjugate of an infimum** is the supremum of the conjugates. -/
theorem fenchelConjugate_iInf {ι : Sort*} (f : ι → E → EReal) (y : F) :
    fenchelConjugate B (fun x ↦ ⨅ i, f i x) y = ⨆ i, fenchelConjugate B (f i) y := by
  refine le_antisymm (fenchelConjugate_le B fun x ↦ ?_) (iSup_le fun i ↦
    fenchelConjugate_antitone B (fun x ↦ iInf_le (fun i ↦ f i x) i) y)
  rw [EReal.coe_sub_le_comm]
  exact le_iInf fun i ↦ EReal.coe_sub_le_comm.1
    ((sub_le_fenchelConjugate B (f i) x y).trans (le_iSup (fun i ↦ fenchelConjugate B (f i) y) i))

variable [TopologicalSpace E] {B} {f : E → EReal}

/-- **The lower semicontinuous regularization has the same conjugate**, if every functional
`x ↦ B x y` is continuous. -/
theorem fenchelConjugate_lscRegularization (hBc : ∀ y, Continuous fun x ↦ B x y)
    (f : E → EReal) : fenchelConjugate B (lscRegularization f) = fenchelConjugate B f := by
  refine le_antisymm ?_ (fenchelConjugate_antitone B (lscRegularization_le f))
  -- The biconjugate is lower semicontinuous and below `f`, so it is below the regularization.
  rw [fenchelConjugate_le_iff_fenchelConjugate_flip_le]
  exact (isGreatest_lscRegularization f).2 ⟨lowerSemicontinuous_fenchelConjugate B.flip hBc _,
    fenchelConjugate_flip_fenchelConjugate_le B f⟩

/-- **The biconjugate is the lower semicontinuous regularization**, if the latter is convex. Let the
pairing `B` represent every continuous linear functional on the locally convex space `E`, and let
every functional `x ↦ B x y` be continuous. If `lscRegularization f` has a convex real epigraph, as
it does for convex `f` (`Convex.convex_epigraph_lscRegularization`), and the conjugate of `f` is not
identically `⊤`, then `f⋆⋆ = lscRegularization f`. -/
theorem fenchelConjugate_flip_fenchelConjugate_eq_lscRegularization [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x) (hBc : ∀ y, Continuous fun x ↦ B x y)
    (hf : Convex ℝ {p : E × ℝ | lscRegularization f p.1 ≤ p.2})
    (hy : ∃ y, fenchelConjugate B f y ≠ ⊤) :
    fenchelConjugate B.flip (fenchelConjugate B f) = lscRegularization f := by
  rw [← fenchelConjugate_lscRegularization hBc]
  refine fenchelConjugate_flip_fenchelConjugate_eq hB hf
    (lowerSemicontinuous_lscRegularization f) fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := hy
  rw [← fenchelConjugate_lscRegularization hBc] at hy
  exact hy (fenchelConjugate_eq_top_of_eq_bot B hx y)

end TauCeti
