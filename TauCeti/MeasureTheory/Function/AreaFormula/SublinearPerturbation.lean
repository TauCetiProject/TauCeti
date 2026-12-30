/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Degree
public import Mathlib.Analysis.Asymptotics.Defs
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import TauCeti.Topology.Maps.Proper.Metric

/-!
# Change of variables for sublinear perturbations of the identity

Let `E` be a finite-dimensional real inner product space and `f : E → E` a continuous map with
`f x - x = o(‖x‖)` at infinity. Then `f` is proper (`IsProperMap.of_isLittleO_sub`),
and the straight line homotopy to the identity has no zeros far out, so `f` has degree one
(`TauCeti.HomologicalOrientation.degree_eq_of_isLittleO_sub`). The degree formula for
integrals therefore becomes a change of variables formula without any injectivity assumption: if
`f` is `C¹`, then

`∫ det Df(x) • g (f x) dx = ∫ g(y) dy`

for every continuous compactly supported `g`
(`ContDiff.integral_det_fderiv_smul_comp_eq_integral_of_isLittleO_sub_id`).

## References

* K. Deimling, *Nonlinear Functional Analysis*, Springer, 1985, Chapter 1 (the degree of a map
  that is homotopic to the identity without zeros near infinity).
-/

public section

open Set Metric Filter Topology Module MeasureTheory Asymptotics

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Change of variables for a sublinear perturbation of the identity.** Let `f` be a `C¹` self-map
of a finite-dimensional real inner product space with `f x - x = o(‖x‖)` at infinity. Then
`∫ det Df(x) • g (f x) dx = ∫ g(y) dy` for every continuous compactly supported `g`. The map `f`
need not be injective. -/
theorem _root_.ContDiff.integral_det_fderiv_smul_comp_eq_integral_of_isLittleO_sub_id
    {f : E → E} (hf : ContDiff ℝ 1 f) (ho : (fun x ↦ f x - x) =o[cocompact E] fun x ↦ x)
    {g : E → F} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, (fderiv ℝ f x).det • g (f x) = ∫ y, g y := by
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) (E := E) rfl
  have hid : IsProperMap (ContinuousMap.id E) := isProperMap_id
  have ho' : (fun x ↦ f x - ContinuousMap.id E x) =o[cocompact E] ContinuousMap.id E := by
    simpa only [ContinuousMap.coe_id, Function.id_def] using ho
  have h := o.integral_det_fderiv_smul_comp_eq_degree_smul_integral_of_hasCompactSupport rfl
    (f := ⟨f, hf.continuous⟩) hf (hid.of_isLittleO_sub hf.continuous ho') hg hgc
  rwa [o.degree_eq_of_isLittleO_sub o rfl rfl (f := ⟨f, hf.continuous⟩) hid ho', o.degree_id,
    one_smul] at h

end TauCeti
