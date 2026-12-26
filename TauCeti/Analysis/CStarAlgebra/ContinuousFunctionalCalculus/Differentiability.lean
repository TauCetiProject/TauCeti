/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Complex.WeaklyHolomorphic

/-!
# Holomorphic dependence on the symbol in the continuous functional calculus

On a fixed compact spectrum, evaluation at each spectral point detects holomorphy of
a continuous family of symbols. Composing with `cfcL` then gives holomorphy in norm.
-/

open Set

/-- If the symbol is jointly continuous on an open parameter set times the spectrum
and holomorphic in the parameter at each spectral point, its continuous functional
calculus is holomorphic on the parameter set. -/
public theorem TauCeti.differentiableOn_cfc_fun {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] {p : A → Prop} [ContinuousFunctionalCalculus ℂ A p]
    (a : A) {s : Set ℂ} (hs : IsOpen s) (f : ℂ → ℂ → ℂ)
    (hc : ContinuousOn (Function.uncurry f) (s ×ˢ spectrum ℂ a))
    (hd : ∀ x ∈ spectrum ℂ a, DifferentiableOn ℂ (fun z => f z x) s) :
    DifferentiableOn ℂ (fun z => cfc (f z) a) s := by
  by_cases ha : p a
  case neg =>
    simp only [cfc_apply_of_not_predicate a ha]
    exact differentiableOn_const _
  let : CompactSpace (spectrum ℂ a) :=
    isCompact_iff_compactSpace.mp (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) a)
  simp_rw [cfc_eq_cfcL_mkD _ a ha]
  apply (cfcL (R := ℂ) ha).differentiable.comp_differentiableOn
  refine TauCeti.differentiableOn_of_continuousOn_of_forall_comp
    (ContinuousMap.evalCLM ℂ) (fun g h => ContinuousMap.ext h)
    (ContinuousMap.continuousOn_mkD_restrict_of_uncurry f 0 hc) ?_ hs
  intro x
  refine (hd x x.property).congr fun z hz => ?_
  exact ContinuousMap.mkD_apply_of_continuousOn
    (hc.comp (Continuous.prodMk_right z).continuousOn fun _ hy => ⟨hz, hy⟩)
