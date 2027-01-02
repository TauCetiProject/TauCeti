/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Conjugation
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# Conjugation of closed subgroups and base change

Let `G = Spec H` be an affine group over a commutative ring `k`. A closed subgroup of `G`, cut out
by a Hopf ideal `I` of `H`, is conjugated by the rational points of `G`. This file compares that
operation with a change of the scalar ring.

* For `g ∈ G(k)` and a commutative `k`-algebra `K`, the base change of `g N g⁻¹` is the conjugate
  of `N_K` by the base change of `g`.
* For an isomorphism `e : K₁ ≃ K₂` of `k`-algebras and `g ∈ G(K₁)`, the transport along `e` of a
  conjugate `g N g⁻¹` of a closed subgroup `N` of `G_{K₁}` is the conjugate of the transport of `N`
  by `e(g)`. For an automorphism of a field extension this is the semilinearity used to descend a
  conjugate of a closed subgroup to the base field.

## Main results

* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_conjugate`
* `TauCeti.CommHopfAlgCat.mapBaseChangeHopfIdeal_conjugate`

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.d and 2.a.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w x

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k}

/-- **Base change commutes with conjugation of closed subgroups.** -/
@[simp]
theorem baseChangeHopfIdeal_conjugate {K : Type w} [CommRing K] [Algebra k K] (I : HopfIdeal k H)
    (g : WithConv (H →ₐ[k] k)) :
    baseChangeHopfIdeal (K := K) (I.conjugate g) =
      (baseChangeHopfIdeal (K := K) I).conjugate (AlgHom.pointsBaseChange K g) := by
  have hle (I : HopfIdeal k H) (g : WithConv (H →ₐ[k] k)) :
      baseChangeHopfIdeal (K := K) (I.conjugate g) ≤
        (baseChangeHopfIdeal (K := K) I).conjugate (AlgHom.pointsBaseChange K g) := by
    rw [← HopfIdeal.toIdeal_le_toIdeal, baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, HopfIdeal.mem_toIdeal, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, HopfIdeal.mem_conjugate,
      HopfAlgebra.pointConjugationAlgHom_pointsBaseChange_tmul]
    exact one_tmul_mem_baseChangeHopfIdeal (HopfIdeal.mem_conjugate.mp hx)
  refine le_antisymm (hle I g) ?_
  rw [HopfIdeal.conjugate_le_iff_le_conjugate_inv, ← map_inv]
  simpa only [HopfIdeal.conjugate_inv_conjugate] using hle (I.conjugate g) g⁻¹

/-- **Transport of a conjugate.** Along an isomorphism `e : K₁ ≃ₐ[k] K₂` of scalar rings, the
conjugate of a closed subgroup of `G_{K₁}` by `g ∈ G(K₁)` is carried to the conjugate by `e(g)` of
the transported subgroup. -/
@[simp]
theorem mapBaseChangeHopfIdeal_conjugate {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂]
    [Algebra k K₁] [Algebra k K₂] (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₁ (baseChange (K := K₁) H))
    (g : WithConv (H →ₐ[k] K₁)) :
    mapBaseChangeHopfIdeal e (I.conjugate (AlgHom.baseChangePointsMulEquiv g)) =
      (mapBaseChangeHopfIdeal e I).conjugate
        (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (e : K₁ →ₐ[k] K₂) g)) := by
  refine HopfIdeal.ext fun y ↦ ?_
  have h := HopfAlgebra.pointConjugationAlgHom_baseChangePointsMulEquiv_map (e.symm : K₂ →ₐ[k] K₁)
    (AlgHom.mapValue (e : K₁ →ₐ[k] K₂) g) y
  have hg : AlgHom.mapValue (e.symm : K₂ →ₐ[k] K₁) (AlgHom.mapValue (e : K₁ →ₐ[k] K₂) g) = g := by
    ext a
    simp
  rw [hg, Algebra.TensorProduct.map_apply_eq_map, Algebra.TensorProduct.map_apply_eq_map,
    AlgHom.toLinearMap_id, AlgEquiv.toAlgHom_toLinearMap] at h
  rw [mem_mapBaseChangeHopfIdeal_iff, HopfIdeal.mem_conjugate, HopfIdeal.mem_conjugate,
    mem_mapBaseChangeHopfIdeal_iff, h]

end TauCeti.CommHopfAlgCat
