/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Comparison
import TauCeti.Analysis.Sobolev.Local.Jump
import TauCeti.MeasureTheory.Function.MemLpLoc.Examples
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Examples

/-!
# Membership and counterexamples for `MemW1pLoc`

This file records explicit membership and non-membership examples for the first-order local
Sobolev class `TauCeti.MemW1pLoc` (for radial sharpness, see
`TauCeti.Analysis.Sobolev.Local.Radial`):

* **Bochner measurability vs. scalar weak differentiability.** Without prior Bochner strong
  measurability, `t ↦ lp.single 2 t 1` into non-separable `ℓ²(ℝ)` composes with every continuous
  linear functional to an almost-everywhere zero function
  (`TauCeti.comp_lpSingle_ae_eq_zero`), hence satisfies scalar `MemW1pLoc p ⊤`, while
  failing Bochner strong measurability on every set of positive measure
  (`TauCeti.not_aestronglyMeasurable_restrict_lpSingle`) and therefore failing `MemLpLoc p U`
  whenever `interior U` is nonempty (`TauCeti.not_memLpLoc_lpSingle`,
  `TauCeti.forall_strongDual_memW1pLoc_and_not_memLpLoc_lpSingle`, cf. Arendt–Kreuter), showing
  that prior `MemLpLoc` hypotheses in `TauCeti.MemLpLoc.memW1pLoc_of_forall_strongDual` cannot be
  omitted in infinite dimensions.
* **Identity and norm.** The identity belongs to `MemW1pLoc p Ω` (`TauCeti.memW1pLoc_id`) without
  belonging to global `Lᵖ` for `p ≠ 0` on a nontrivial space (`TauCeti.not_memLp_id` in
  `TauCeti.MeasureTheory.Integral.NormRpow`); `x ↦ ‖x‖` belongs to `MemW1pLoc p Ω` for all `p` via
  `lipschitzWith_one_norm.memW1pLoc`, with `‖fderiv ℝ (‖·‖) x‖ ≤ 1` from
  `norm_fderiv_le_of_lipschitz ℝ lipschitzWith_one_norm` (`TauCeti.norm_fderiv_norm_le` in
  `TauCeti.Analysis.Calculus.FDeriv.Norm`, while on `ι → ℝ` with the supremum norm its classical
  derivative at points where a single nonzero coordinate strictly dominates is given by
  `TauCeti.hasFDerivAt_pi_norm_of_abs_lt` there).
* **Hyperplane half-space indicators.** For `ℓ ≠ 0`, the indicator of `{x | 0 < ℓ x}` belongs to
  `MemLpLoc p Ω` for all `p` (`StrongDual.memLpLoc_indicator_pos`) but never to `MemW1pLoc p Ω`
  when `Ω` meets `{x | ℓ x = 0}` (`TauCeti.not_memW1pLoc_indicator_pos`).

## References

* W. P. Ziemer, *Weakly Differentiable Functions*, Graduate Texts in Mathematics 120, Springer,
  1989, §2.1–§2.2.
* W. Arendt and M. Kreuter, *Mapping theorems for Sobolev spaces of vector-valued functions*,
  Studia Math. 240 (2018), 275–299.
-/

public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

/-- **Scalar Sobolev regularity does not imply Bochner measurability.** Let
`u : ℝ → lp (fun _ : ℝ => ℝ) 2` send `t` to the basis vector `lp.single 2 t 1` in non-separable
`ℓ²(ℝ)`. Every continuous linear functional `ℓ` vanishes on `u t` outside a countable set, so
`ℓ ∘ u =ᵐ[volume] 0` and `MemW1pLoc p ⊤ (ℓ ∘ u)` holds for every `p : ℝ≥0∞`; yet `u` has discrete
uncountable essential range on `[0, 1]`, so `u` fails `MemLpLoc p Set.univ` (and hence
`MemW1pLoc p ⊤`) for every `p : ℝ≥0∞`. -/
theorem forall_strongDual_memW1pLoc_and_not_memLpLoc_lpSingle (p : ℝ≥0∞) :
    (∀ ℓ : StrongDual ℝ (lp (fun _ : ℝ => ℝ) 2),
      MemW1pLoc p ⊤ (fun t : ℝ => ℓ (lp.single 2 t (1 : ℝ)))) ∧
    ¬ MemLpLoc p (Set.univ : Set ℝ) (fun t : ℝ => lp.single 2 t (1 : ℝ)) :=
  ⟨fun ℓ => (memW1pLoc_zero (p := p) (Ω := (⊤ : Opens ℝ)) (F := ℝ)).congr_ae
      (ae_restrict_of_ae (comp_lpSingle_ae_eq_zero ℓ).symm),
    not_memLpLoc_lpSingle (by simp)⟩

/-- The identity map of a finite-dimensional real normed space belongs to `MemW1pLoc p Ω` on every
open set and for every exponent `p : ℝ≥0∞`. -/
theorem memW1pLoc_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) (Ω : Opens E) :
    MemW1pLoc p Ω (id : E → E) μ := by
  let : MeasureSpace E := ⟨μ⟩
  exact memWkpLoc_one_iff_memW1pLoc.1 memWkpLoc_id

/-- **Jump discontinuities across hyperplanes are not in `MemW1pLoc`.** While the indicator of
`{x : E | 0 < ℓ x}` belongs to `MemLpLoc p Ω` for every `p` (`StrongDual.memLpLoc_indicator_pos`),
it belongs to `MemW1pLoc p Ω` for *no* exponent `p : ℝ≥0∞` whenever `ℓ ≠ 0` and `Ω` meets
`{x | ℓ x = 0}`. -/
theorem not_memW1pLoc_indicator_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {ℓ : StrongDual ℝ E} (hℓ : ℓ ≠ 0) {p : ℝ≥0∞} {Ω : Opens E} {x₀ : E}
    (hx₀ : x₀ ∈ Ω) (hx₀0 : ℓ x₀ = 0) :
    ¬ MemW1pLoc p Ω ({x : E | 0 < ℓ x}.indicator fun _ => (1 : ℝ)) μ := by
  let : MeasureSpace E := ⟨μ⟩
  exact mt memWkpLoc_one_iff_memW1pLoc.2
    (not_memWkpLoc_indicator_pos hℓ (Ω.isOpen.interior_eq.symm ▸ hx₀) hx₀0)

end TauCeti
