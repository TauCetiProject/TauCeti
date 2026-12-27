/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.LocalEntropy
import TauCeti.Dynamics.Ergodic.MeasureEntropy.BrinKatok
import TauCeti.Dynamics.TopologicalEntropy.AdditiveBowen
import TauCeti.Dynamics.TopologicalEntropy.DynamicalDistance
import TauCeti.InformationTheory.ConditionalLabelEntropy.ExtendedLog

/-!
# Haar measure has maximal entropy for additive endomorphisms

Let `T` be a continuous additive endomorphism of a seminormed commutative group `G`, and `μ` a
translation invariant probability measure on `G`. All Bowen balls of the same radius and horizon
have the same measure, and the growth rates of the reciprocal measures determine the topological
entropy of `T`. So the upper local entropy of `μ` is the topological entropy at every point
(`AddMonoidHom.upperLocalEntropy_eq_coverEntropy`).

If `G` is compact and `T` preserves `μ`, the Brin–Katok formula shows that the measure entropy is
the topological entropy (`AddMonoidHom.measureEntropy_eq_coverEntropy`). So `μ` is a measure of
maximal entropy (`AddMonoidHom.isMeasureOfMaximalEntropy`).

## References

* R. Bowen, *Entropy for group endomorphisms and homogeneous spaces*, Trans. Amer. Math. Soc. 153
  (1971), 401–414.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, §8.4.
* M. Brin and A. Katok, *On local entropy*, Lecture Notes in Math. 1007 (1983), pp. 30–38.
-/

public section

open Dynamics ExpGrowth MeasureTheory MeasureTheory.Measure Set TauCeti

namespace AddMonoidHom

variable {G : Type*} [SeminormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsAddLeftInvariant μ] [IsProbabilityMeasure μ]

/-- For a continuous additive endomorphism of a seminormed commutative group and a translation
invariant probability measure, the upper local entropy at every point is the topological entropy. -/
theorem upperLocalEntropy_eq_coverEntropy (T : G →+ G) (hT : Continuous T) (x : G) :
    (upperLocalEntropy μ T x : EReal) = coverEntropy T univ := by
  have hcont (a : EReal) : ContinuousAt EReal.toENNReal a := EReal.continuous_toENNReal.continuousAt
  have hmono : Monotone EReal.toENNReal := fun _ _ ↦ EReal.toENNReal_le_toENNReal
  rw [← EReal.coe_toENNReal (coverEntropy_nonneg T univ_nonempty),
    coverEntropy_eq_iSup_expGrowthSup_inv_measure_dynEntourage_ball μ T hT,
    hmono.map_iSup_of_continuousAt (hcont _) EReal.toENNReal_bot, upperLocalEntropy_def]
  congr 1
  refine iSup_congr fun r ↦ ?_
  rw [hmono.map_iSup_of_continuousAt (hcont _) EReal.toENNReal_bot]
  refine iSup_congr fun _ ↦ ?_
  simp only [limsup_atomInformation_div_eq, ← ball_dynEntourage_eq_setOf_forall_dist_lt,
    measure_dynEntourage_dist_lt_ball μ T r _ x]
  exact congrArg EReal.toENNReal expGrowthSup_inv.symm

variable [CompactSpace G]

/-- **Haar measure computes the topological entropy.** For a continuous additive endomorphism of a
compact seminormed commutative group that preserves a translation invariant probability measure, the
measure entropy is the topological entropy. -/
theorem measureEntropy_eq_coverEntropy (T : G →+ G) (hT : Continuous T)
    (hμ : MeasurePreserving T μ μ) : (measureEntropy μ T : EReal) = coverEntropy T univ := by
  have hconst (x : G) : upperLocalEntropy μ T x = upperLocalEntropy μ T 0 :=
    EReal.coe_ennreal_injective <| (T.upperLocalEntropy_eq_coverEntropy hT x).trans
      (T.upperLocalEntropy_eq_coverEntropy hT 0).symm
  rw [← hμ.lintegral_upperLocalEntropy, ← T.upperLocalEntropy_eq_coverEntropy (μ := μ) hT 0]
  simp only [hconst, lintegral_const, measure_univ, mul_one]

/-- **Haar measure has maximal entropy.** A translation invariant probability measure on a compact
seminormed commutative group is a measure of maximal entropy for every continuous additive
endomorphism preserving it. -/
theorem isMeasureOfMaximalEntropy (T : G →+ G) (hT : Continuous T)
    (hμ : MeasurePreserving T μ μ) : IsMeasureOfMaximalEntropy T ⟨μ, inferInstance⟩ :=
  .of_mem_invariantProbabilities (mem_invariantProbabilities.2 hμ)
    (T.measureEntropy_eq_coverEntropy (μ := μ) hT hμ)

end AddMonoidHom
