/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.Action
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.Topology
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GL2PlusCover
import TauCeti.Dynamics.Circle.RotationNumber.Displacement

/-!
# Continuity of the actions of `GL2PlusCover` and of `ℂ` on stability conditions

Let `C` be an essentially small pretriangulated category and `v : K₀(C) →+ Λ` a class map. The
universal cover `TauCeti.GL2PlusCover` of `GL⁺(2, ℝ)` acts on the left on the stability conditions
with respect to `v` by `(T, f) · (Z, P) = (T ∘ Z, P')` with `P' (f φ) = P φ`, and `ℂ` acts through
`TauCeti.GL2PlusCover.ofComplex` (`TauCeti.CategoryTheory.Triangulated.StabilityCondition.Action`).
This file proves that both actions are jointly continuous for the topology of
`TauCeti.CategoryTheory.Triangulated.StabilityCondition.Topology`.

The central charge of `g • σ` at a class `x` is `T (Z x)`, jointly continuous in `T` and `Z x`
(`Continuous.toComplexEnd_apply`). For the slicing, the phase map `f` of `g = (T, f)` is a
continuous lift of a circle map, so it is uniformly continuous
(`CircleDeg1Lift.uniformContinuous_of_continuous`), and the phase maps converge uniformly on `ℝ`
as the element converges (`TauCeti.GL2PlusCover.tendstoUniformly_phaseMap`). By Bridgeland's
Lemma 6.1 the distance between `f • s` and `f' • t` is controlled by the distances between
`f (φ^±_s(E))` and `f' (φ^±_t(E))` over the objects `E` (`TauCeti.Slicing.edist_smul_smul_le`),
which these two facts make small.

## Main results

* `TauCeti.Slicing.continuous_phaseMapHom_smul`: relabelling slicings by the phase map of an
  element of `GL2PlusCover` is jointly continuous.
* `TauCeti.StabilityCondition.instContinuousSMulGL2PlusCover`: the action of `GL2PlusCover` on
  stability conditions is jointly continuous.
* `TauCeti.StabilityCondition.instContinuousVAddComplex`: so is the action of `ℂ`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 6.1 and Lemma 8.2.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Proposition 2.3.
-/

public section

namespace TauCeti

open CategoryTheory Limits Topology Filter
open scoped PointwiseTopology ENNReal NNReal

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

/-- **Relabelling by the cover is continuous**: `(g, s) ↦ f • s`, `f` the phase map of `g`, is
jointly continuous on `GL2PlusCover × Slicing C`. Near `(g₀, s₀)`, the phase map of `g` is
uniformly close to that of `g₀`, which is uniformly continuous, and the extreme phases for `s` are
close to those for `s₀`. -/
theorem continuous_phaseMapHom_smul :
    Continuous fun p : GL2PlusCover × Slicing C ↦ GL2PlusCover.phaseMapHom p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g₀, s₀⟩ ↦ EMetric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr' : (0 : ℝ) < r / 2 := half_pos (by exact_mod_cast hr)
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.1
    (g₀.phaseMap.uniformContinuous_of_continuous g₀.continuous_phaseMap) _ hr'
  have hunif := Metric.tendstoUniformly_iff.1 g₀.tendstoUniformly_phaseMap _ hr'
  filter_upwards [(continuous_fst.tendsto (g₀, s₀)).eventually hunif,
    (continuous_snd.tendsto (g₀, s₀)).eventually
      (Metric.eball_mem_nhds s₀ (ENNReal.ofReal_pos.2 hδ))] with ⟨g, s⟩ hg hs
  refine lt_of_le_of_lt ?_ hrε
  rw [← ENNReal.ofReal_coe_nnreal]
  refine edist_smul_smul_le fun E _ ↦ ?_
  simp only [GL2PlusCover.coe_phaseMapHom]
  -- `dist (f a) (f₀ b) ≤ dist (f a) (f₀ a) + dist (f₀ a) (f₀ b)`
  have key {a b : ℝ} (hab : edist a b < ENNReal.ofReal δ) :
      dist (g.phaseMap a) (g₀.phaseMap b) ≤ r := by
    rw [edist_lt_ofReal] at hab
    calc dist (g.phaseMap a) (g₀.phaseMap b)
        ≤ dist (g.phaseMap a) (g₀.phaseMap a) + dist (g₀.phaseMap a) (g₀.phaseMap b) :=
          dist_triangle _ _ _
      _ ≤ r / 2 + r / 2 := by
          rw [dist_comm (g.phaseMap a)]
          exact add_le_add (hg a).le (hcont hab).le
      _ = r := add_halves _
  have hs' : edist s s₀ < ENNReal.ofReal δ := Metric.mem_eball.1 hs
  exact ⟨key ((edist_phiPlus_le_edist s s₀).trans_lt hs'),
    key ((edist_phiMinus_le_edist s s₀).trans_lt hs')⟩

end Slicing

namespace StabilityCondition

variable [EssentiallySmall.{w} C] {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}

/-- **The action of `GL2PlusCover` on stability conditions is continuous** (Bayer, Proposition
2.3; Bridgeland, Lemma 8.2, constructs the action without stating its continuity). -/
instance instContinuousSMulGL2PlusCover : ContinuousSMul GL2PlusCover (StabilityCondition v) where
  continuous_smul := by
    refine continuous_iff.2 ⟨PointwiseTopology.continuous_iff_addMonoidHom.2 fun x ↦ ?_, ?_⟩
    · simp only [toPreStabilityCondition_smul, PreStabilityCondition.Z_smul_apply]
      exact (GL2PlusCover.continuous_proj.comp continuous_fst).toComplexEnd_apply
        ((PointwiseTopology.continuous_eval_addMonoidHom x).comp (continuous_Z.comp continuous_snd))
    · simp only [toPreStabilityCondition_smul, PreStabilityCondition.slicing_smul]
      exact Slicing.continuous_phaseMapHom_smul.comp
        (continuous_fst.prodMk (continuous_slicing.comp continuous_snd))

/-- The action of `ℂ` on stability conditions, through `GL2PlusCover.ofComplex`, is continuous. -/
instance instContinuousVAddComplex : ContinuousVAdd ℂ (StabilityCondition v) where
  continuous_vadd := by
    simp only [vadd_def]
    exact (GL2PlusCover.continuous_ofComplex.comp continuous_fst).smul continuous_snd

end StabilityCondition

end TauCeti
