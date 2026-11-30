/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Sobolev.Local.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Sobolev.Local.Haar
import TauCeti.Analysis.Sobolev.Local.Lipschitz
import TauCeti.MeasureTheory.Function.MemLpLoc.Examples
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Examples

/-!
# Membership and non-membership examples for Euclidean local Sobolev classes

This file checks `TauCeti.MemLpLoc` and `TauCeti.MemWkpLoc` across non-inner-product normed models,
arbitrary Borel additive Haar measures, and infinite-dimensional Banach targets, illustrating
results from `Local.Basic`, `Local.Lipschitz`, and `Local.Haar`:

* On the non-inner-product model space `ℝ × ℝ` (with the supremum norm), the Fréchet derivative of
  `y ↦ ‖y‖` at `(1, 1 / 2)` vanishes in the second coordinate direction, showing that the
  inner-product gradient formula fails even though `TauCeti.memWkpLoc_one_norm` still places
  `y ↦ ‖y‖` in `MemWkpLoc p U 1`.
* Scaling `volume` by a positive constant (`TauCeti.memWkpLoc_smul_measure_iff`) or switching
  between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ` (supremum norm, product volume) via a continuous
  linear equivalence (`ContinuousLinearEquiv.memWkpLoc_comp_right_iff`) preserves local Sobolev
  classes.
* For infinite-dimensional Banach targets such as `lp (fun _ : ℕ => ℝ) 2`, scalar local Sobolev
  functions produce vector-valued ones (`TauCeti.memWkpLoc_one_norm.smul_const`). On the
  non-separable Hilbert space `lp (fun _ : ℝ => ℝ) 2`, however, the bounded map
  `x ↦ lp.single 2 x 1` (`lp.norm_single`) composes with every continuous linear functional to a
  function equal almost everywhere to zero (`TauCeti.comp_lpSingle_ae_eq_zero`)—hence
  in every `MemWkpLoc p U k`—yet fails `MemLpLoc`
  on every set with nonempty interior (`TauCeti.not_memLpLoc_lpSingle`,
  `TauCeti.forall_strongDual_memWkpLoc_and_not_memLpLoc_lpSingle`), showing that prior `MemLpLoc`
  hypotheses in `TauCeti.MemLpLoc.memWkpLoc_one_of_forall_strongDual` cannot be omitted in infinite
  dimensions.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §4.2.
* W. Arendt and M. Kreuter, *Mapping theorems for Sobolev spaces of vector-valued functions*,
  Studia Math. 240 (2018), §2.
-/

public noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal

namespace TauCeti

/-! ### Non-inner-product norm example -/

-- On the non-inner-product model space `ℝ × ℝ` (equipped with the supremum norm), the Fréchet
-- derivative of the norm at `(1, 1 / 2)` vanishes in the second coordinate direction, illustrating
-- that the inner-product gradient formula does not apply to general normed spaces even though
-- `TauCeti.memWkpLoc_one_norm` still places `y ↦ ‖y‖` in `MemWkpLoc p U 1`.
example : fderiv ℝ (fun y : ℝ × ℝ => ‖y‖) (1, (1 / 2 : ℝ)) (0, 1) = 0 := by
  let e : (ℝ × ℝ) ≃L[ℝ] Fin 2 → ℝ := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hpi : HasFDerivAt (‖·‖ : (Fin 2 → ℝ) → ℝ)
      ((SignType.sign (1 : ℝ) : ℝ) • ContinuousLinearMap.proj (R := ℝ) 0) ![(1 : ℝ), (1 / 2 : ℝ)] :=
    hasFDerivAt_pi_norm_of_abs_lt (x := ![(1 : ℝ), (1 / 2 : ℝ)]) (i := 0) one_ne_zero
      (Fin.forall_fin_two.2 ⟨fun h => (h rfl).elim, fun _ => by norm_num⟩)
  have hnorm : (fun y : ℝ × ℝ => ‖e y‖) = fun y : ℝ × ℝ => ‖y‖ := funext fun y => by
    have heq : ∀ z : ℝ × ℝ, e z = (IsometryEquiv.piFinTwo fun _ : Fin 2 => ℝ).symm z :=
      fun z => by ext i; fin_cases i <;> rfl
    simpa [← heq, dist_zero_right, map_zero] using
      (IsometryEquiv.piFinTwo fun _ : Fin 2 => ℝ).symm.dist_eq y 0
  have he : e (1, (1 / 2 : ℝ)) = ![(1 : ℝ), (1 / 2 : ℝ)] := by
    ext i
    fin_cases i <;> rfl
  have hfd := (he ▸ hpi).comp ((1 : ℝ), (1 / 2 : ℝ)) (e : (ℝ × ℝ) →L[ℝ] Fin 2 → ℝ).hasFDerivAt
  rw [Function.comp_def, hnorm] at hfd
  rw [hfd.fderiv]
  simp [e]

/-! ### Haar-measure independence and model-space comparison checks -/

section HaarAndModelChecks

-- Scaling the ambient Lebesgue measure by `2` yields the exact same local Sobolev classes.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} {U : Set E} {k : ℕ} {f : E → F} :
    @MemWkpLoc E _ _ ⟨(2 : ℝ≥0∞) • (volume : Measure E)⟩ p U k F _ _ f ↔ MemWkpLoc p U k f :=
  memWkpLoc_smul_measure_iff (by norm_num) (by norm_num)

-- Local Sobolev classes on `EuclideanSpace ℝ (Fin 2)` and the non-inner-product model `ℝ × ℝ`
-- (with supremum norm and product measure) agree under any continuous linear equivalence.
example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ENNReal} {U : Set (ℝ × ℝ)} {k : ℕ} {u : ℝ × ℝ → F}
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ) :
    MemWkpLoc p (e ⁻¹' U) k (u ∘ e) ↔ MemWkpLoc p U k u := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact e.memWkpLoc_comp_right_iff

end HaarAndModelChecks

/-! ### Infinite-dimensional Banach targets and non-separable counterexample -/

section BanachTargets

-- On `lp (fun _ : ℕ => ℝ) 2`, scaling a fixed vector by the norm yields a `W^{1,p}_loc` map on any
-- finite-dimensional real normed space for every exponent `p` and every set `U`.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {p : ENNReal} {U : Set E}
    (v : lp (fun _ : ℕ => ℝ) 2) :
    MemWkpLoc p U 1 (fun x : E => ‖x‖ • v) :=
  memWkpLoc_one_norm.smul_const v

-- On the non-separable Hilbert space `lp (fun _ : ℝ => ℝ) 2`, `x ↦ lp.single 2 x 1` has unit
-- norm everywhere.
example (x : ℝ) : ‖lp.single (E := fun _ : ℝ => ℝ) 2 x (1 : ℝ)‖ = 1 := by
  rw [lp.norm_single (by norm_num), norm_one]

/-- **Scalar Sobolev regularity does not imply Bochner measurability.** Let
`u : ℝ → lp (fun _ : ℝ => ℝ) 2` send `t` to the basis vector `lp.single 2 t 1` in non-separable
`ℓ²(ℝ)`. Every continuous linear functional `ℓ` vanishes on `u t` outside a countable set, so
`ℓ ∘ u =ᵐ[volume] 0` and `MemWkpLoc p U k (ℓ ∘ u)` holds for every `p : ℝ≥0∞`, `U : Set ℝ`, and
`k : ℕ`; yet `u` fails `MemLpLoc p U` whenever `interior U` is nonempty (and hence fails
`MemWkpLoc p U k`). -/
theorem forall_strongDual_memWkpLoc_and_not_memLpLoc_lpSingle (p : ℝ≥0∞) {U : Set ℝ}
    (hU : (interior U).Nonempty) (k : ℕ) :
    (∀ ℓ : StrongDual ℝ (lp (fun _ : ℝ => ℝ) 2),
      MemWkpLoc p U k (fun t : ℝ => ℓ (lp.single 2 t (1 : ℝ)))) ∧
    ¬ MemLpLoc p U (fun t : ℝ => lp.single 2 t (1 : ℝ)) :=
  ⟨fun ℓ => (memWkpLoc_zero_fun (p := p) (U := U) (k := k)).congr_ae
      (ae_restrict_of_ae (comp_lpSingle_ae_eq_zero ℓ).symm),
    not_memLpLoc_lpSingle hU⟩

end BanachTargets

end TauCeti
