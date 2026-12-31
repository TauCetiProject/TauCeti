/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.IdentDistrib

/-!
# Random transformations preserving a law

If a random parameter is independent of a random variable, and almost every fixed parameter
acts by a transformation preserving its law, applying the random transformation preserves
the joint law with the parameter. In particular the transformed variable remains independent
of the parameter. No independence between components of the parameter is required.

The basic example is `ProbabilityTheory.IndepFun.indepFun_mul_left_of_ae_eq_one_or_eq_neg_one`:
the product of a random sign, fair or not, and an independent symmetric real variable is
independent of the sign.

This is the product-law argument underlying randomization of symmetric random vectors.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.IndepFun

variable {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
  {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → A} {X : Ω → E}

/-- An independent random transformation preserving the law of `X` preserves its joint law
with the parameter. The invariance assumption is required only almost everywhere under
the parameter law. All random variables may be measurable only up to null sets. -/
theorem identDistrib_prodMk_of_map_eq (hind : IndepFun U X P)
    (hU : AEMeasurable U P) (hX : AEMeasurable X P) {T : A → E → E}
    (hT : Measurable (Function.uncurry T))
    (hinv : ∀ᵐ a ∂P.map U, (P.map X).map (T a) = P.map X) :
    IdentDistrib (fun ω ↦ (U ω, T (U ω) (X ω))) (fun ω ↦ (U ω, X ω)) P P := by
  have hpres := (MeasurePreserving.id (P.map U)).skew_product hT hinv
  have hp := hind.hasLaw_prod (hasLaw_map hU) (hasLaw_map hX)
  exact (hpres.comp_hasLaw hp).identDistrib hp

/-- The product of a random sign `x` and an independent real variable `y` with symmetric law
is independent of `x`. The sign may be biased. -/
theorem indepFun_mul_left_of_ae_eq_one_or_eq_neg_one {x y : Ω → ℝ} (h : IndepFun x y P)
    (hx : AEMeasurable x P) (hpm : ∀ᵐ ω ∂P, x ω = 1 ∨ x ω = -1)
    (hy : AEMeasurable y P) [(P.map y).IsNegInvariant] :
    IndepFun (fun ω ↦ x ω * y ω) x P := by
  have hset : MeasurableSet {a : ℝ | a = 1 ∨ a = -1} :=
    (measurableSet_singleton _).union (measurableSet_singleton _)
  refine (indepFun_of_identDistrib_pair h
    (h.identDistrib_prodMk_of_map_eq hx hy (T := (· * ·)) measurable_mul ?_).symm).symm
  filter_upwards [(ae_map_iff hx hset).2 hpm] with a ha
  rcases ha with rfl | rfl
  · simp
  · simpa only [neg_one_mul] using Measure.map_neg_eq_self (P.map y)

end ProbabilityTheory.IndepFun
