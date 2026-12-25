/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Exponential.Differential

/-!
# The differential of the Riemannian exponential map and the Levi-Civita connection

The exponential map of a Riemannian metric is that of its Levi-Civita connection. The Riemannian
exponential map is differentiated on the normed space `T_p M`, and the exponential map of a
connection on the model space `E`; this file identifies the two differentials.

## Main results

* `TauCeti.Manifold.mfderiv_riemannianExp_eq_mfderivExp`: the differentials agree.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3.
-/

public section

open Bundle CovariantDerivative Function Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {p : M} {v : TangentSpace I p}

omit [T2Space M] [I.Boundaryless] in
/-- The Riemannian exponential map read on the model space is that of the Levi-Civita
connection. -/
theorem exp_comp_tangentSpaceCastModel_symm :
    (fun w : E ↦ (leviCivitaConnection I M).exp p ((tangentSpaceCastModel I p).symm w)) =
      riemannianExp I M p ∘ (tangentSpaceCastModel I p).symm := by
  rw [riemannianExp_eq_exp_leviCivitaConnection]
  rfl

/-- **The differential of the Riemannian exponential map** is that of the exponential map of the
Levi-Civita connection. -/
theorem mfderiv_riemannianExp_eq_mfderivExp (hv : v ∈ expDomain I M p) (w : TangentSpace I p) :
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w : E) =
      (leviCivitaConnection I M).mfderivExp p v w := by
  let L := tangentSpaceCastModel I p
  rw [expDomain_eq_expDomain_leviCivitaConnection] at hv
  have hcomp := ((leviCivitaConnection I M).mdifferentiableAt_exp hv).hasMFDerivAt.comp v
    (L.hasMFDerivAt (x := v))
  have heq : (fun w : E ↦ (leviCivitaConnection I M).exp p (L.symm w)) ∘ L =
      riemannianExp I M p := by
    rw [exp_comp_tangentSpaceCastModel_symm, comp_assoc, L.symm_comp_self, comp_id]
  rw [heq] at hcomp
  rw [hcomp.mfderiv, CovariantDerivative.mfderivExp_apply]
  -- What remains is `ContinuousLinearMap.comp_apply` for the composite with `L`. It does not apply
  -- as a rewrite rule, because the composite starts from the tangent space to `T_p M` at `v`, which
  -- is `T_p M` only after unfolding `TangentSpace`.
  rfl

end TauCeti.Manifold

end
