/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Points of closed subgroups after base change

Let `J` be a Hopf ideal of a commutative Hopf algebra `H` over `k`, and let `φ : K ⊗[k] H ⟶ H'` be a
morphism of Hopf algebras over a `k`-algebra `K`, for instance an isomorphism identifying the base
change of an affine group scheme with a known one. This file describes the points of `H'` killing
the image under `φ` of the base change of `J` in terms of the points of `H` killing `J`. Together
with `TauCeti.HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq` this computes that image from
points.

A Hopf ideal of the scalar extension need not be defined over the ground ring.
`CommHopfAlgCat.quotientPointsHomOfBaseChange` still realizes its group of points
in the original group. When the ideal descends, its image recovers the original point
subgroup.

## Main results

* `TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_map_baseChangeHopfIdeal_iff`: the description
  of the points.
* `TauCeti.CommHopfAlgCat.map_baseChangeHopfIdeal_eq_of_forall_mem_iff`: the image is determined by
  its points.
* `TauCeti.CommHopfAlgCat.quotientPointsHom_comp_quotientBaseChangeIsoOfMapEq_hom`: the effect on
  points of the identification of the base change of `H ⧸ J` with a quotient of `H'`.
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

/-- **The image of a base-changed Hopf ideal is determined by points.** Let `φ : K ⊗[k] H ⟶ H'` be a
morphism and `I` a Hopf ideal of `H'`. If, over every `K`-algebra `A`, a point `p` of `H'` kills `I`
exactly when the point `h ↦ p (φ (1 ⊗ h))` of `H` kills `J`, then `I` is the image of `J_K` under
`φ`. -/
theorem map_baseChangeHopfIdeal_eq_of_forall_mem_iff {L : Type max w v} [CommRing L] [Algebra k L]
    {H' : _root_.CommHopfAlgCat.{max w v} L} (J : HopfIdeal k H)
    (φ : baseChange (K := L) H ⟶ H') {I : HopfIdeal L H'}
    (hI : ∀ (A : Type max w v) [CommRing A] [Algebra L A] [Algebra k A] [IsScalarTower k L A]
      (p : HopfAlgebra.points (R := L) (H := H') (CommAlgCat.of L A)),
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := L) (A := H) (R := A)).symm
          (toConv (p.ofConv.comp (φ.hom : baseChange (K := L) H →ₐ[L] H'))) ∈
        quotientPointsSubgroup H J (CommAlgCat.of k A) ↔
      p ∈ quotientPointsSubgroup H' I (CommAlgCat.of L A)) :
    (baseChangeHopfIdeal (K := L) J).map φ.hom = I :=
  HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ Subgroup.ext fun p ↦
    letI : Algebra k A := Algebra.compHom A (algebraMap k L)
    haveI : IsScalarTower k L A := .of_algebraMap_eq' rfl
    (mem_quotientPointsSubgroup_map_baseChangeHopfIdeal_iff J φ p).trans (hI A p)

/-- **Points and base change of quotients.** Let `e : K ⊗[k] H ≅ H'` carry the base change of `J` to
`J'`. Restricting a point of `H' ⧸ J'` along the induced isomorphism `K ⊗[k] (H ⧸ J) ≅ H' ⧸ J'` to a
point of `H ⧸ J`, and including it in the points of `H`, is the same as including it in the points
of `H'` and restricting along `e` to a point of `H`. -/
theorem quotientPointsHom_comp_quotientBaseChangeIsoOfMapEq_hom
    {A : Type x} [CommRing A] [Algebra K A] [Algebra k A] [IsScalarTower k K A]
    {H' : _root_.CommHopfAlgCat.{max w v} K} (J : HopfIdeal k H) (J' : HopfIdeal K H')
    (e : baseChange (K := K) H ≅ H') (hJ : (baseChangeHopfIdeal (K := K) J).map e.hom.hom = J')
    (p : HopfAlgebra.points (R := K) (H := _root_.CommHopfAlgCat.quotient H' J')
      (CommAlgCat.of K A)) :
    quotientPointsHom H J (CommAlgCat.of k A)
        ((AlgHom.baseChangePointsMulEquiv (k := k) (K := K)
          (A := _root_.CommHopfAlgCat.quotient H J) (R := A)).symm
          (toConv (p.ofConv.comp ((quotientBaseChangeIsoOfMapEq J J' e hJ).hom.hom :
            baseChange (K := K) (_root_.CommHopfAlgCat.quotient H J) →ₐ[K]
              _root_.CommHopfAlgCat.quotient H' J')))) =
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := A)).symm
        (toConv ((quotientPointsHom H' J' (CommAlgCat.of K A) p).ofConv.comp
          (e.hom.hom : baseChange (K := K) H →ₐ[K] H'))) := by
  rw [quotientPointsHom_apply, quotientPointsHom_apply]
  refine WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
  -- Both sides evaluate `p` on the image of `1 ⊗ x` in `H' ⧸ J'`, along the two sides of the
  -- square.
  exact congrArg (fun φ : baseChange (K := K) H ⟶ _root_.CommHopfAlgCat.quotient H' J' ↦
    p.ofConv (φ.hom (1 ⊗ₜ x)))
    (baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom J J' e hJ)

end TauCeti.CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat

universe u v w

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]

section

variable (H : CommHopfAlgCat.{v} k) (I : HopfIdeal K (baseChange (K := K) H))
  (A : Type*) [CommSemiring A] [Algebra K A] [Algebra k A] [IsScalarTower k K A]

/-- Points of a closed subgroup of `G_K` as points of `G`, where `G = Spec H`.
For example, a Borel pair over a completion gives two subgroups of the original group
over an algebraic closure of the completion. Neither subgroup need descend to `k`. -/
noncomputable def quotientPointsHomOfBaseChange :
    WithConv (quotient (baseChange (K := K) H) I →ₐ[K] A) →*
      WithConv (H →ₐ[k] A) :=
  (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := A)).symm.toMonoidHom.comp
    (mkQuotient (baseChange (K := K) H) I).hom.mapDomain

theorem quotientPointsHomOfBaseChange_def :
    quotientPointsHomOfBaseChange H I A =
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := A)).symm.toMonoidHom.comp
        (mkQuotient (baseChange (K := K) H) I).hom.mapDomain := by
  rw [quotientPointsHomOfBaseChange]

@[simp↓]
theorem quotientPointsHomOfBaseChange_apply_apply
    (x : WithConv (quotient (baseChange (K := K) H) I →ₐ[K] A)) (h : H) :
    (quotientPointsHomOfBaseChange H I A x).ofConv h =
      x.ofConv ((mkQuotient (baseChange (K := K) H) I).hom (1 ⊗ₜ[k] h)) := by
  rw [quotientPointsHomOfBaseChange, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgHom.baseChangePointsMulEquiv_symm_apply, BialgHom.mapDomain_apply_apply]

theorem quotientPointsHomOfBaseChange_injective :
    Function.Injective (quotientPointsHomOfBaseChange H I A) :=
  (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := A)).symm.injective.comp
    (BialgHom.mapDomain_injective_of_surjective _
      (mkQuotient_surjective (baseChange (K := K) H) I))

-- Simplify before `quotientMapOfLe` is replaced by the underlying factor map.
variable {I} in
/-- An inclusion through an intermediate subgroup, such as the inclusion of the torus
through its Borel, gives the same point of the original group. -/
@[simp↓]
theorem quotientPointsHomOfBaseChange_comp_quotientMapOfLe
    {J : HopfIdeal K (baseChange (K := K) H)} (h : I ≤ J) :
    (quotientPointsHomOfBaseChange H I A).comp
      (quotientMapOfLe (baseChange (K := K) H) h).hom.mapDomain =
        quotientPointsHomOfBaseChange H J A := by
  rw [quotientPointsHomOfBaseChange, MonoidHom.comp_assoc, ← BialgHom.mapDomain_comp,
    ← hom_comp, mkQuotient_comp_quotientMapOfLe]
  rfl

variable {A} in
/-- Inclusion in the original group commutes with change of the coefficient algebra over
`K`, in particular with Galois automorphisms over `K`. -/
@[simp↓]
theorem mapValue_quotientPointsHomOfBaseChange {B : Type*} [CommSemiring B] [Algebra K B]
    [Algebra k B] [IsScalarTower k K B] (f : A →ₐ[K] B)
    (x : WithConv (quotient (baseChange (K := K) H) I →ₐ[K] A)) :
    _root_.AlgHom.mapValue (f.restrictScalars k) (quotientPointsHomOfBaseChange H I A x) =
      quotientPointsHomOfBaseChange H I B (_root_.AlgHom.mapValue f x) := by
  simp only [quotientPointsHomOfBaseChange_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    BialgHom.mapDomain_mapValue_apply, _root_.AlgHom.baseChangePointsMulEquiv_symm_mapValue]

end

section

variable (H : CommHopfAlgCat.{v} k) (I : HopfIdeal K (baseChange (K := K) H))
  (A : Type*) [CommRing A] [Algebra K A] [Algebra k A] [IsScalarTower k K A]

/-- The range is the point subgroup cut out by `I`, transported along the base change
equivalence on the ambient points. -/
theorem range_quotientPointsHomOfBaseChange :
    (quotientPointsHomOfBaseChange H I A).range =
      (quotientPointsSubgroup (baseChange (K := K) H) I (CommAlgCat.of K A)).map
        (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := A)).symm.toMonoidHom := by
  rw [quotientPointsHomOfBaseChange_def, MonoidHom.range_comp]
  apply congrArg (Subgroup.map _)
  apply SetLike.coe_injective
  rw [MonoidHom.coe_range, range_mapDomain_mkQuotient]

theorem mem_range_quotientPointsHomOfBaseChange_iff (x : WithConv (H →ₐ[k] A)) :
    x ∈ (quotientPointsHomOfBaseChange H I A).range ↔
      AlgHom.baseChangePointsMulEquiv (K := K) x ∈
        quotientPointsSubgroup (baseChange (K := K) H) I (CommAlgCat.of K A) := by
  rw [range_quotientPointsHomOfBaseChange, Subgroup.mem_map_equiv, MulEquiv.symm_symm]

-- Simplify before the ideal is expanded in the tensor product.
/-- For an ideal defined over the ground ring this range is the original point subgroup. -/
@[simp↓]
theorem range_quotientPointsHomOfBaseChange_baseChangeHopfIdeal (J : HopfIdeal k H) :
    (quotientPointsHomOfBaseChange H (baseChangeHopfIdeal (K := K) J) A).range =
      quotientPointsSubgroup H J (CommAlgCat.of k A) := by
  ext x
  rw [mem_range_quotientPointsHomOfBaseChange_iff,
    ← mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem]

end

end CommHopfAlgCat
