/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Normal
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.LeviCivita

/-!
# Riemannian normal domains and normal domains of the Levi-Civita connection

The exponential map of a Riemannian metric is that of its Levi-Civita connection. This file compares
the two notions of normal domain. A normal domain of a Riemannian metric is a set on which the
exponential map is a diffeomorphism, while a normal domain of a connection only asks for a
homeomorphism; so the Riemannian normal domains are the normal domains of the Levi-Civita connection
on which every differential is invertible.

## Main results

* `TauCeti.Manifold.isNormalDomain_iff_leviCivitaConnection`: the comparison of normal domains.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3.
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
  {p : M} {U : Set (TangentSpace I p)}

/-- **Riemannian normal domains** are the normal domains of the Levi-Civita connection on which the
differential of the exponential map is everywhere invertible. -/
theorem isNormalDomain_iff_leviCivitaConnection :
    IsNormalDomain I M p U ↔ (leviCivitaConnection I M).IsNormalDomain p U ∧
      ∀ v ∈ U, ((leviCivitaConnection I M).mfderivExp p v).IsInvertible := by
  let L := tangentSpaceCastModel I p
  have hL (v : TangentSpace I p) :
      IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, E) ∞ L v := by
    simpa only [ContinuousLinearEquiv.coe_toDiffeomorph] using L.toDiffeomorph.isLocalDiffeomorph v
  have hLsymm (e : E) :
      IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p) ∞ L.symm e := by
    simpa only [ContinuousLinearEquiv.coe_toDiffeomorph] using
      L.symm.toDiffeomorph.isLocalDiffeomorph e
  constructor
  · intro h
    have hinv (v : TangentSpace I p) (hv : v ∈ U) :
        ((leviCivitaConnection I M).mfderivExp p v).IsInvertible := by
      refine (leviCivitaConnection I M).isInvertible_mfderivExp_of_isLocalDiffeomorphAt
        (n := ∞) (by simp) ?_
      rw [exp_comp_tangentSpaceCastModel_symm]
      exact IsLocalDiffeomorphAt.comp (hf := hLsymm (L v))
        (hg := by simpa only [L, ContinuousLinearEquiv.symm_apply_apply] using
          h.isLocalDiffeomorphOn ⟨v, hv⟩)
    exact ⟨CovariantDerivative.isNormalDomain_of_isInvertible_mfderivExp h.isOpen h.zero_mem
      h.starConvex (h.subset_expDomain.trans_eq (expDomain_eq_expDomain_leviCivitaConnection p))
      (riemannianExp_eq_exp_leviCivitaConnection (I := I) (M := M) p ▸ h.injOn) hinv, hinv⟩
  · rintro ⟨h, hinv⟩
    refine ⟨h.isOpen, h.zero_mem, h.starConvex, h.subset_expDomain.trans_eq
      (expDomain_eq_expDomain_leviCivitaConnection p).symm,
      riemannianExp_eq_exp_leviCivitaConnection (I := I) (M := M) p ▸ h.injOn, fun v ↦ ?_⟩
    have hloc := (leviCivitaConnection I M).isLocalDiffeomorphAt_exp (n := ⊤) le_top
      (h.subset_expDomain v.property) (hinv v v.property)
    rw [exp_comp_tangentSpaceCastModel_symm] at hloc
    have hcomp := IsLocalDiffeomorphAt.comp (hf := hL v) (hg := hloc)
    rwa [comp_assoc, L.symm_comp_self, comp_id] at hcomp

end TauCeti.Manifold

end
