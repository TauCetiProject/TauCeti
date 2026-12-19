/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Zygmund.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp

/-!
# Schwartz functions in the Hölder–Zygmund identification

For `k : ℕ` and `0 < α < 1`, the Hölder–Zygmund space `𝒞^{k+α} = B^{k+α}_{∞,∞}` and the bounded
Hölder space `C_b^{k,α}` are isomorphic Banach spaces
(`TauCeti.BesovSpace.ckHolderSpaceEquiv`). This file records how a Schwartz function `g`, an
element of every Besov space through `SchwartzMap.toBesovSpaceCLM`, is read under this
isomorphism: the `C_b^{k,α}` representative of `g ∈ 𝒞^{k+α}` is `g` itself
(`TauCeti.BesovSpace.coe_toCkHolderSpace_toBesovSpaceCLM`), and conversely `g ∈ 𝒞^{k+α}` is the
image of any element of `C_b^{k,α}` with the same values
(`TauCeti.BesovSpace.toBesovSpaceCLM_eq_ofCkHolderSpace`).

So the `𝒞^{k+α}` norm of a Schwartz function is controlled by the `C_b^{k,α}` norm of any element
with its values (`TauCeti.BesovSpace.norm_toBesovSpaceCLM_le_norm`), and conversely the
`C_b^{k,α}` norm of its representative by its `𝒞^{k+α}` norm, through the bounded operator
`TauCeti.BesovSpace.toCkHolderSpace`. Estimates proved for Schwartz functions in Hölder–Zygmund
norms, such as the mapping estimates of pseudodifferential operators read in charts, become
Hölder estimates through them.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution BoundedContinuousFunction
open scoped ENNReal NNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti

namespace BesovSpace

variable (φ : ContDiffBump (0 : E)) {k : ℕ} {α : ℝ≥0}

/-- **The Hölder representative of a Schwartz function.** For `0 < α < 1`, the `C_b^{k,α}`
representative of a Schwartz function `g`, seen in `𝒞^{k+α}`, is `g`. -/
@[simp]
theorem coe_toCkHolderSpace_toBesovSpaceCLM (hα0 : 0 < α) (hα1 : α < 1) (g : 𝓢(E, F)) :
    ⇑(toCkHolderSpace F φ k hα0 hα1 (SchwartzMap.toBesovSpaceCLM F φ (k + α) ∞ ∞ g)) = ⇑g := by
  refine coe_toCkHolderSpace_eq_of_toDistr_eq φ hα0 hα1 (f := g.toBoundedContinuousFunction) ?_
  rw [← SchwartzMap.toLp_top_eq_toLpTop, Lp.toTemperedDistribution_toLp_eq,
    SchwartzMap.toDistr_toBesovSpaceCLM]

/-- For `0 < α < 1`, a Schwartz function `g`, seen in `𝒞^{k+α}`, is the image under
`TauCeti.BesovSpace.ofCkHolderSpace` of every element of `C_b^{k,α}` with the same values. -/
theorem toBesovSpaceCLM_eq_ofCkHolderSpace (hα0 : 0 < α) (hα1 : α < 1) {g : 𝓢(E, F)}
    {f : CkHolderSpace k α E F} (hfg : ⇑f = ⇑g) :
    SchwartzMap.toBesovSpaceCLM F φ (k + α) ∞ ∞ g = ofCkHolderSpace F φ k α f := by
  rw [← ofCkHolderSpace_toCkHolderSpace φ k hα0 hα1 (SchwartzMap.toBesovSpaceCLM F φ _ ∞ ∞ g)]
  exact congrArg _ (CkHolderSpace.ext fun x ↦ by
    rw [coe_toCkHolderSpace_toBesovSpaceCLM, hfg])

/-- **The Hölder–Zygmund norm of a Schwartz function is controlled by its Hölder norm.** For
`0 < α < 1`, a Schwartz function `g` has `‖g‖_{𝒞^{k+α}} ≤ C ‖f‖` for every element `f` of
`C_b^{k,α}` with the values of `g`, where `C` is the norm of the inclusion
`TauCeti.BesovSpace.ofCkHolderSpace`. -/
theorem norm_toBesovSpaceCLM_le_norm (hα0 : 0 < α) (hα1 : α < 1) {g : 𝓢(E, F)}
    {f : CkHolderSpace k α E F} (hfg : ⇑f = ⇑g) :
    ‖SchwartzMap.toBesovSpaceCLM F φ (k + α) ∞ ∞ g‖ ≤
      ‖ofCkHolderSpace F φ k α‖ * ‖f‖ := by
  rw [toBesovSpaceCLM_eq_ofCkHolderSpace φ hα0 hα1 hfg]
  exact (ofCkHolderSpace F φ k α).le_opNorm f

end BesovSpace

end TauCeti
