/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.MemLpLoc.ChangeOfVariables

/-!
# Change of variables in first-order local Sobolev classes

Let `E` be a finite-dimensional real normed space carrying an additive Haar measure `μ`, and let
`Φ : E → E` be `C¹` on an open set `Ω'`, with invertible derivative at every point of `Ω'`, mapping
`Ω'` into an open set `Ω`. Precomposition with `Φ` maps the first-order local Sobolev class
`W^{1,p}_loc(Ω; F)` into `W^{1,p}_loc(Ω'; F)`, for every exponent `p` and every complete real normed
codomain `F` (`TauCeti.MemW1pLoc.comp_contDiffOn_diffeo`). If `Du` is a weak derivative of `u` on
`Ω`, then `x ↦ Du(Φ x) ∘ DΦ(x)` is a weak derivative of `u ∘ Φ` on `Ω'`
(`TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo`), and by uniqueness of weak derivatives
(`TauCeti.HasWeakFDerivOn.ae_eq`) every weak derivative of `u ∘ Φ` on `Ω'` agrees with it almost
everywhere.

No bound on `DΦ` or on its inverse is assumed, `Φ` need not be injective, and `E` carries no inner
product. Each ingredient is local: on a compact subset of `Ω'` the derivative of `Φ` is bounded,
its Jacobian is bounded below, and `Φ` is injective near each point by the inverse function
theorem. The local `Lᵖ` conditions on `u ∘ Φ` and on the transformed derivative are
`TauCeti.MemLpLoc.comp_contDiffOn_diffeo` and `TauCeti.MemLpLoc.comp_fderiv_contDiffOn_diffeo`.
Along the same maps, null sets and almost-everywhere strong measurability pull back, since an
invertible derivative is surjective
(`ContDiffOn.addHaar_preimage_inter_eq_zero_of_surjective_fderiv`,
`MeasureTheory.AEStronglyMeasurable.comp_contDiffOn_of_surjective_fderiv`).

Translations and dilations are the special cases `TauCeti.MemW1pLoc.comp_add_right` and
`TauCeti.MemW1pLoc.comp_smul`.

Two examples show that neither bound nor injectivity is needed: the exponential map carries `ℝ`
into `(0, ∞)` with unbounded derivative (`TauCeti.MemW1pLoc.comp_exp`), and `z ↦ z²` is a
two-sheeted covering of `ℂ ∖ {0}` by itself (`TauCeti.MemW1pLoc.comp_sq`).

## References

* W. P. Ziemer, *Weakly Differentiable Functions*, Graduate Texts in Mathematics 120, Springer,
  1989, Theorem 2.2.2 (bi-Lipschitz changes of variables).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.6.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}

/-- **Change of variables in `W^{1,p}_loc`.** If `Φ` is `C¹` on an open set `Ω'`, with invertible
derivative there, and maps `Ω'` into an open set `Ω`, then precomposition with `Φ` maps
`MemW1pLoc p Ω` into `MemW1pLoc p Ω'`. The map `Φ` need not be injective, and neither its derivative
nor the inverse of its derivative need be bounded on `Ω'`. -/
theorem MemW1pLoc.comp_contDiffOn_diffeo {Ω Ω' : Opens E} {u : E → F} {Φ : E → E}
    (hu : MemW1pLoc p Ω u μ) (hΦ : ContDiffOn ℝ 1 Φ Ω')
    (hdet : ∀ x ∈ (Ω' : Set E), (fderiv ℝ Φ x).det ≠ 0) (hmaps : MapsTo Φ Ω' Ω) :
    MemW1pLoc p Ω' (fun x => u (Φ x)) μ := by
  obtain ⟨huLp, Du, hDu, hDuLp⟩ := memW1pLoc_iff.1 hu
  exact memW1pLoc_iff.2 ⟨huLp.comp_contDiffOn_diffeo Ω'.isOpen hΦ hdet subset_rfl hmaps, _,
    hDu.comp_contDiffOn_diffeo hΦ hdet hmaps,
    hDuLp.comp_fderiv_contDiffOn_diffeo Ω'.isOpen hΦ hdet subset_rfl hmaps⟩

/-- **Translations in `W^{1,p}_loc`.** The translate `x ↦ u (x + h)` of a map of class
`W^{1,p}_loc` on `Ω` is of class `W^{1,p}_loc` on every open set `Ω'` with `Ω' + h ⊆ Ω`. Its weak
derivative is given by `TauCeti.HasWeakFDerivOn.comp_add_right`. -/
theorem MemW1pLoc.comp_add_right {Ω Ω' : Opens E} {u : E → F} {h : E}
    (hu : MemW1pLoc p Ω u μ) (hmaps : MapsTo (· + h) (Ω' : Set E) Ω) :
    MemW1pLoc p Ω' (fun x => u (x + h)) μ :=
  hu.comp_contDiffOn_diffeo (contDiff_id.add contDiff_const).contDiffOn
    (fun x _ => by simp [ContinuousLinearMap.det]) hmaps

/-- **Dilations in `W^{1,p}_loc`.** If `u` is of class `W^{1,p}_loc` on `Ω` and `c ≠ 0`, then
`x ↦ u (c x)` is of class `W^{1,p}_loc` on every open set mapped into `Ω` by `x ↦ c x`. Its weak
derivative is given by `TauCeti.HasWeakFDerivOn.comp_smul`. -/
theorem MemW1pLoc.comp_smul {Ω Ω' : Opens E} {u : E → F} {c : ℝ}
    (hu : MemW1pLoc p Ω u μ) (hc : c ≠ 0) (hmaps : MapsTo (c • ·) (Ω' : Set E) Ω) :
    MemW1pLoc p Ω' (fun x => u (c • x)) μ := by
  refine hu.comp_contDiffOn_diffeo (contDiff_const_smul c).contDiffOn (fun x _ => ?_) hmaps
  have h : fderiv ℝ (c • · : E → E) x = c • ContinuousLinearMap.id ℝ E :=
    ((hasFDerivAt_id x).const_smul c).fderiv
  rw [h]
  simp [ContinuousLinearMap.det, hc]

/-- **A change of variables with unbounded derivative.** The exponential map carries `ℝ` into
`(0, ∞)`, so precomposition with it maps `W^{1,p}_loc((0, ∞); F)` into `W^{1,p}_loc(ℝ; F)`, although
its derivative `eˣ` is unbounded on `ℝ`. -/
theorem MemW1pLoc.comp_exp {u : ℝ → F} (hu : MemW1pLoc p ⟨Ioi 0, isOpen_Ioi⟩ u) :
    MemW1pLoc p ⊤ (fun x => u (Real.exp x)) := by
  refine hu.comp_contDiffOn_diffeo Real.contDiff_exp.contDiffOn (fun x _ => ?_)
    fun x _ => Real.exp_pos x
  rw [(Real.hasDerivAt_exp x).hasFDerivAt.fderiv, ContinuousLinearMap.det_toSpanSingleton]
  exact (Real.exp_pos x).ne'

/-- **A non-injective change of variables.** The map `z ↦ z²` of `ℂ ∖ {0}` to itself identifies
`z` and `-z`, and its real derivative has Jacobian `4 ‖z‖² ≠ 0`; precomposition with it preserves
`W^{1,p}_loc(ℂ ∖ {0}; F)`. -/
theorem MemW1pLoc.comp_sq {u : ℂ → F} (hu : MemW1pLoc p ⟨{0}ᶜ, isOpen_compl_singleton⟩ u) :
    MemW1pLoc p ⟨{0}ᶜ, isOpen_compl_singleton⟩ (fun z => u (z ^ 2)) := by
  refine hu.comp_contDiffOn_diffeo (contDiff_id.pow 2).contDiffOn (fun z hz => ?_)
    fun z hz => pow_ne_zero 2 hz
  rw [(differentiableAt_pow 2).det_complexToReal_fderiv, deriv_pow_field]
  simpa using hz

end TauCeti
