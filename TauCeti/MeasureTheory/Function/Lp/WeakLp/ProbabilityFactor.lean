/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.WeakLp.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Grothendieck.Basic
import TauCeti.MeasureTheory.Function.Lp.AverageProduct

/-!
# Averaging over a probability factor in weak Lebesgue spaces

Averaging and pullback along the first coordinate commute with the real
interpolation construction. Thus the original weak Lebesgue space is a
continuous linear retract of the weak Lebesgue space on the product.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Lemma 6.6 and Corollary 6.9.
  <https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77>
* Adapted from the author's Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.WeakLp

open CompatibleCouple

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ}

/-- Weak Lebesgue space over the base is a continuous linear retract of the space over its
product with a probability space. -/
theorem exists_leftInverse_prod_probability :
    ∃ (P : WeakLp E p (μ.prod ν) →L[ℝ] WeakLp E p μ)
      (I : WeakLp E p μ →L[ℝ] WeakLp E p (μ.prod ν)), Function.LeftInverse P I := by
  let C := lebesgue ℝ E μ 1 ∞
  let D := lebesgue ℝ E (μ.prod ν) 1 ∞
  let P₀ : Lp E 1 (μ.prod ν) →L[ℝ] Lp E 1 μ := Lp.averageProduct ℝ
  let P₁ : Lp E ∞ (μ.prod ν) →L[ℝ] Lp E ∞ μ := Lp.averageProduct ℝ
  let I₀ : Lp E 1 μ →L[ℝ] Lp E 1 (μ.prod ν) :=
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst (ν := ν))).toContinuousLinearMap
  let I₁ : Lp E ∞ μ →L[ℝ] Lp E ∞ (μ.prod ν) :=
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst (ν := ν))).toContinuousLinearMap
  have hP (x : D.inter) : C.fstToSum (P₀ (D.interFst x)) = C.sndToSum (P₁ (D.interSnd x)) :=
    lebesgue_fstToSum_eq_sndToSum P₀ P₁ (fun f g hfg => Lp.coeFn_averageProduct_ae_eq ℝ f g hfg) x
  have hI (x : C.inter) : D.fstToSum (I₀ (C.interFst x)) = D.sndToSum (I₁ (C.interSnd x)) := by
    refine lebesgue_fstToSum_eq_sndToSum I₀ I₁ (fun f g hfg => ?_) x
    let hfst := measurePreserving_fst (μ := μ) (ν := ν)
    have hfg' : (⇑f ∘ Prod.fst) =ᵐ[μ.prod ν] (⇑g ∘ Prod.fst) :=
      hfst.quasiMeasurePreserving.ae hfg
    exact (Lp.coeFn_compMeasurePreserving f hfst).trans
      (hfg'.trans (Lp.coeFn_compMeasurePreserving g hfst).symm)
  let P := (D.sumLift (C.fstToSum.comp P₀) (C.sndToSum.comp P₁) hP).toLinearMap
  let I := (C.sumLift (D.fstToSum.comp I₀) (D.sndToSum.comp I₁) hI).toLinearMap
  have hp₀ (x : Lp E 1 (μ.prod ν)) : P (D.fstToSum x) = C.fstToSum (P₀ x) :=
    D.sumLift_fstToSum _ _ hP x
  have hp₁ (x : Lp E ∞ (μ.prod ν)) : P (D.sndToSum x) = C.sndToSum (P₁ x) :=
    D.sumLift_sndToSum _ _ hP x
  have hi₀ (x : Lp E 1 μ) : I (C.fstToSum x) = D.fstToSum (I₀ x) :=
    C.sumLift_fstToSum _ _ hI x
  have hi₁ (x : Lp E ∞ μ) : I (C.sndToSum x) = D.sndToSum (I₁ x) :=
    C.sumLift_sndToSum _ _ hI x
  have hPI : Function.LeftInverse P I :=
    leftInverse_sumLift I₀ I₁ hI P₀ P₁ hP
      (Lp.averageProduct_compMeasurePreserving_fst ℝ)
      (Lp.averageProduct_compMeasurePreserving_fst ℝ)
  let PW : WeakLp E p (μ.prod ν) →L[ℝ] WeakLp E p μ := KMethodSpace.map P hp₀ hp₁
  let IW : WeakLp E p μ →L[ℝ] WeakLp E p (μ.prod ν) := KMethodSpace.map I hi₀ hi₁
  exact ⟨PW, IW, KMethodSpace.leftInverse_map I hi₀ hi₁ P hp₀ hp₁ hPI⟩

/-- The Grothendieck property of weak Lebesgue space descends along a probability factor. -/
theorem isGrothendieck_of_prod_probability (h : IsGrothendieck ℝ (WeakLp E p (μ.prod ν))) :
    IsGrothendieck ℝ (WeakLp E p μ) := by
  obtain ⟨P, I, hPI⟩ := exists_leftInverse_prod_probability (E := E) (p := p) (μ := μ) (ν := ν)
  exact h.of_retract P I hPI

end TauCeti.WeakLp
