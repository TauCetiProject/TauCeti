/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.Geometry.Variational.GaugeGenerator.Interval
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Analysis.Calculus.Deriv.Affine
import Mathlib.Tactic.Abel

/-!
# Gauge variation of the Gauss covector

We vary the actual spatial derivative of the momentum. Differentiating the dual action
contributes a parameter derivative which cancels the translation of the connection.
The Gauss expression therefore transforms by the coadjoint action, even off shell.
-/

public section

noncomputable section

open ContinuousLinearMap

namespace TauCeti.GaugeGenerator

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (B : L →L[ℝ] L →L[ℝ] L)

/-- The differential of the Gauss covector along an affine variation of the data. -/
theorem hasDerivAt_gauss (q v : L) (p dp w dw : StrongDual ℝ L) :
    HasDerivAt (fun t : ℝ ↦ gauss B (q + t • v) (p + t • w) (dp + t • dw))
      (dw + (w.comp (B.flip q) + p.comp (B.flip v))) 0 := by
  have h := B.flip.hasFDerivAt.comp_hasDerivAt 0 (TauCeti.hasDerivAt_add_smul q v (0 : ℝ))
  have hg (a : L) (b db : StrongDual ℝ L) : gauss B a b db = db + b.comp (B.flip a) := by
    ext u
    exact gauss_apply _ _ _ _ _
  simpa only [hg, Function.comp_apply, zero_smul, add_zero] using!
    (TauCeti.hasDerivAt_add_smul dp dw (0 : ℝ)).add
      ((TauCeti.hasDerivAt_add_smul p w (0 : ℝ)).clm_comp h)

variable {α dα : C(ℝ, L)} {p : C(ℝ, StrongDual ℝ L)} {dp : StrongDual ℝ L} {x : ℝ}
  (hα : HasDerivAt α (dα x) x) (hp : HasDerivAt p dp x)

include hα hp in
/-- The momentum variation has spatial derivative given by the negative product
rule for composition of momentum with the parameter action. -/
theorem hasDerivAt_variation_snd (q : C(ℝ, L)) :
    HasDerivAt (fun y ↦ (variation B α dα (q.prodMk p) y).2)
      (-(dp.comp (B (α x)) + (p x).comp (B (dα x)))) x := by
  have h := (hp.clm_comp (B.hasFDerivAt.comp_hasDerivAt x hα)).neg
  simp only [Function.comp_apply] at h
  simpa only [variation_snd_eq_neg_comp, ContinuousMap.prod_eval] using! h

variable (hB : ∀ a b, B a b = -B b a)
  (hJ : ∀ a b u, B a (B b u) = B (B a b) u + B b (B a u))

include hB hJ in
private theorem gauss_cancel (q a da : L) (p dp : StrongDual ℝ L) :
    -(dp.comp (B a) + p.comp (B da)) +
        ((-p.comp (B a)).comp (B.flip q) + p.comp (B.flip (B a q - da))) =
      -(gauss B q p dp).comp (B a) := by
  ext u
  simp only [add_apply, neg_apply, comp_apply, flip_apply, map_sub, sub_apply, hJ a u q,
    hB u da, map_add, map_neg, gauss_apply]
  abel

include hα hp hB hJ in
/-- Covariance along the affine path tangent to the gauge variation. The derivative in the
third argument of `gauss` is the spatial derivative of the varied momentum itself. -/
theorem hasDerivAt_gauss_variation (q : C(ℝ, L)) :
    let V := variation B α dα (q.prodMk p)
    HasDerivAt (fun t : ℝ ↦ gauss B (q x + t • (V x).1) (p x + t • (V x).2)
      (deriv (fun y ↦ p y + t • (V y).2) x))
      (-(gauss B (q x) (p x) dp).comp (B (α x))) 0 := by
  intro V
  have hw := hasDerivAt_variation_snd B hα hp q
  have hd (t : ℝ) : deriv (fun y ↦ p y + t • (V y).2) x =
      dp + t • (-(dp.comp (B (α x)) + (p x).comp (B (dα x)))) :=
    (hp.add (hw.const_smul t)).deriv
  simp_rw [hd]
  apply (hasDerivAt_gauss _ _ _ _ _ _ _).congr_deriv
  have hq : (V x).1 = B (α x) (q x) - dα x := variation_fst _ _ _ _ _
  have hw' : (V x).2 = -(p x).comp (B (α x)) := by
    simp only [V, variation_snd_eq_neg_comp, ContinuousMap.prod_eval]
  rw [hq, hw', gauss_cancel B hB hJ]

end TauCeti.GaugeGenerator
