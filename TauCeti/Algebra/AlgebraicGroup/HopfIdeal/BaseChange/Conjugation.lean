/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.AlgHom
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Conjugation

/-!
# Conjugation of closed subgroups and base change

Let `G = Spec H` be an affine group over a commutative ring `k`. A closed subgroup of `G`, cut out
by a Hopf ideal `I` of `H`, is conjugated by the rational points of `G`. This file compares that
operation with a change of the scalar ring.

* For `g ∈ G(k)` and a commutative `k`-algebra `K`, the base change of `g N g⁻¹` is the conjugate
  of `N_K` by the base change of `g`.
* For a homomorphism `f : S → S'` of `k`-algebras and `g ∈ G(S)`, the base change along `f` of a
  conjugate `g N g⁻¹` of a closed subgroup `N` of `G_S` is the conjugate of the base change of `N`
  by `f(g)`. For an automorphism of a field extension this is the semilinearity used to descend a
  conjugate of a closed subgroup to the base field.

## Main results

* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_conjugate`
* `TauCeti.CommHopfAlgCat.mapScalarsHopfIdeal_conjugate`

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

/-- **Base change along a homomorphism commutes with conjugation.** The base change along
`f : S →ₐ[k] S'` of the conjugate of a closed subgroup of `G_S` by `g ∈ G(S)` is the conjugate of
its base change by `f(g) ∈ G(S')`. -/
@[simp]
theorem mapScalarsHopfIdeal_conjugate {S : Type w} {S' : Type x} [CommRing S] [CommRing S']
    [Algebra k S] [Algebra k S'] (f : S →ₐ[k] S') (I : HopfIdeal S (S ⊗[k] H))
    (g : WithConv (H →ₐ[k] S)) :
    mapScalarsHopfIdeal f (I.conjugate (AlgHom.baseChangePointsMulEquiv g)) =
      (mapScalarsHopfIdeal f I).conjugate
        (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue f g)) := by
  have hle (I : HopfIdeal S (S ⊗[k] H)) (g : WithConv (H →ₐ[k] S)) :
      mapScalarsHopfIdeal f (I.conjugate (AlgHom.baseChangePointsMulEquiv g)) ≤
        (mapScalarsHopfIdeal f I).conjugate
          (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue f g)) :=
    mapScalarsHopfIdeal_le_iff.mpr fun x hx ↦ by
      rw [HopfIdeal.mem_conjugate, HopfAlgebra.pointConjugationAlgHom_baseChangePointsMulEquiv_map]
      exact map_mem_mapScalarsHopfIdeal f (HopfIdeal.mem_conjugate.mp hx)
  refine le_antisymm (hle I g) ?_
  rw [HopfIdeal.conjugate_le_iff_le_conjugate_inv, ← map_inv, ← map_inv]
  simpa only [map_inv, HopfIdeal.conjugate_inv_conjugate] using
    hle (I.conjugate (AlgHom.baseChangePointsMulEquiv g)) g⁻¹

end TauCeti.CommHopfAlgCat
