/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange

/-!
# Points of the image of a base-changed Hopf ideal

Let `J` be a Hopf ideal of a commutative Hopf algebra `H` over `k`, and let `φ : K ⊗[k] H ⟶ H'` be a
morphism of Hopf algebras over a `k`-algebra `K`, for instance an isomorphism identifying the base
change of an affine group scheme with a known one. This file describes the points of `H'` killing
the image under `φ` of the base change of `J` in terms of the points of `H` killing `J`. Together
with `TauCeti.HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq` this computes that image from
points.

## Main results

* `TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_map_baseChangeHopfIdeal_iff`: the description
  of the points.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.CommHopfAlgCat

universe u v w x

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]
  {H : _root_.CommHopfAlgCat.{v} k}

/-- **The points cut out by the image of a base-changed Hopf ideal.** For a morphism
`φ : K ⊗[k] H ⟶ H'` and a `K`-algebra `A`, an `A`-valued point `p` of `H'` lies in the closed
subgroup cut out by the image of `J_K` under `φ` exactly when the point `h ↦ p (φ (1 ⊗ h))` of `H`
lies in the closed subgroup cut out by `J`. -/
theorem mem_quotientPointsSubgroup_map_baseChangeHopfIdeal_iff
    {A : Type x} [CommRing A] [Algebra K A] [Algebra k A] [IsScalarTower k K A]
    {H' : _root_.CommHopfAlgCat.{max w v} K} (J : HopfIdeal k H)
    (φ : baseChange (K := K) H ⟶ H')
    (p : HopfAlgebra.points (R := K) (H := H') (CommAlgCat.of K A)) :
    p ∈ quotientPointsSubgroup H' ((baseChangeHopfIdeal (K := K) J).map φ.hom)
        (CommAlgCat.of K A) ↔
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := A)).symm
          (toConv (p.ofConv.comp (φ.hom : baseChange (K := K) H →ₐ[K] H'))) ∈
        quotientPointsSubgroup H J (CommAlgCat.of k A) := by
  have h := mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (K := K) (R := A) J
    ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := A)).symm
      (toConv (p.ofConv.comp (φ.hom : baseChange (K := K) H →ₐ[K] H'))))
  rw [MulEquiv.apply_symm_apply] at h
  have hφ := mem_quotientPointsSubgroup_map_iff φ (baseChangeHopfIdeal (K := K) J) _ p
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hφ
  exact hφ.trans h.symm

end TauCeti.CommHopfAlgCat
