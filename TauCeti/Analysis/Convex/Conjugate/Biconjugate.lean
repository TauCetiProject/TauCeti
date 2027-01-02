/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Topology.Semicontinuity.Regularization

/-!
# The biconjugate of a convex function is its lower semicontinuous regularization

The lower semicontinuous regularization `lscRegularization f` of `f : E → EReal` has the same
Legendre–Fenchel conjugate as `f`. By the Fenchel–Moreau theorem it is therefore the biconjugate
`f⋆⋆` when it is convex, in particular when `f` is convex, and `f⋆` is not identically `⊤`: no
lower semicontinuity of `f` is assumed.

This applies to the conjugates `f_n⋆` of an increasing sequence of functions. They decrease and are
convex. Their epi-limit is the regularization of their pointwise infimum (`Antitone.epiTendsto`),
which can be smaller than the infimum itself, and it is convex by
`TauCeti.EpiTendsto.convex_epigraph`. If the conjugate of the infimum is not identically `⊤`, the
epi-limit is therefore the biconjugate of the infimum, and by `TauCeti.fenchelConjugate_iInf` this
is the conjugate of `sup_n f_n⋆⋆`.

## Main results

* `TauCeti.fenchelConjugate_lscRegularization`: the regularization has the same conjugate, for a
  pairing `B` for which every `x ↦ B x y` is continuous.
* `TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_lscRegularization`: the biconjugate of a
  function with convex regularization is that regularization, if the conjugate is not identically
  `⊤` and the functionals `x ↦ B x y` are exactly the continuous ones on a locally convex space.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Theorem 12.2.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace E] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal}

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
