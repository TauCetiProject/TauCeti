/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.FormallySmooth
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Smooth.Injective
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Ideal.Maps

/-!
# Differentials of dominant homomorphisms of affine groups

Over a field of characteristic zero, a schematically dominant homomorphism of finite-type
affine groups is smooth. Its coordinate map is faithfully flat, and its scheme-theoretic
kernel is smooth by Cartier's theorem.

Without finite-type assumptions, schematic dominance still implies injectivity on cotangent
spaces and surjectivity of the Lie differential with values in every coefficient algebra.
Membership in the square of the augmentation ideal is witnessed in finite-type Hopf subalgebras,
where smoothness gives the result. Surjectivity on points valued in any algebra separating the
target coordinates suffices. For a finite-type target this includes every algebraically closed
extension of the base field.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.e and §5.
-/

public section

open CategoryTheory WithConv TauCeti

namespace CommHopfAlgCat.Hom

universe u v w

variable {k : Type u} [Field k] [CharZero k] {H K : _root_.CommHopfAlgCat.{u} k}

open TauCeti.Bialgebra

/-- Over a field of characteristic zero, the square of the augmentation ideal pulls back
exactly under any injective Hopf algebra map with finitely generated domain. -/
private theorem reflect_sq_from_finite_domain [Algebra.FiniteType k H]
    (f : H ⟶ K) (hf : Function.Injective f.hom) {a : H}
    (hfa : f.hom a ∈ AugmentationIdeal k K ^ 2) :
    a ∈ AugmentationIdeal k H ^ 2 := by
  rw [pow_two] at hfa
  obtain ⟨s, hs, hw⟩ := (AugmentationIdeal k K).exists_finite_witness_of_mem_mul _ hfa
  have hfg : f.hom.toAlgHom.range.FG := by
    simpa only [Algebra.map_top] using
      (Algebra.FiniteType.out (R := k) (A := H)).map f.hom.toAlgHom
  obtain ⟨L, _, i, g, hi, hgi, hs'⟩ :=
    _root_.CommHopfAlgCat.exists_finiteType_factor_range_contains f hfg s hs
  obtain ⟨b, hb, hbmem⟩ := hw i.hom.toAlgHom.toRingHom hs'
  have hcomp (x : H) : i.hom (g.hom x) = f.hom x := by
    change (g ≫ i).hom x = _
    rw [hgi]
  have hg : Function.Injective g.hom := fun x y h ↦ hf <| by
    simpa only [← hcomp] using congrArg i.hom h
  have hb' : b = g.hom a := hi (hb.trans (hcomp a).symm)
  rw [← pow_two, hb'] at hbmem
  have haug : (AugmentationIdeal k K).comap i.hom.toAlgHom.toRingHom = AugmentationIdeal k L :=
    i.hom.comap_augmentationIdeal
  rw [haug] at hbmem
  have hd := derivationComp_surjective_of_formallySmooth (B := k) g.hom
    (g.smooth_of_injective_of_charZero hg).formallySmooth
  have hi := g.hom.cotangentSpaceMap_injective_iff_derivationComp_surjective.mpr hd
  exact g.hom.cotangentSpaceMap_injective_iff_comap_augmentationIdeal_sq_le.mp hi hbmem

/-- The cotangent map at the identity is injective for every dominant homomorphism of
affine group schemes in characteristic zero, including arbitrary proalgebraic groups. -/
theorem cotangentSpaceMap_injective_of_injective (f : H ⟶ K) (hf : Function.Injective f.hom) :
    Function.Injective (cotangentSpaceMap f.hom) := by
  apply f.hom.cotangentSpaceMap_injective_iff_comap_augmentationIdeal_sq_le.mpr
  intro a hfa
  obtain ⟨D, _, j, hj, hs⟩ := _root_.CommHopfAlgCat.exists_finiteType_injective_range_contains
    H {a} (Set.finite_singleton a)
  obtain ⟨x, hx⟩ := hs (Set.mem_singleton a)
  have hx' : j.hom x = a := hx
  have hfx : (j ≫ f).hom x ∈ AugmentationIdeal k K ^ 2 := by
    rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, hx']
    exact hfa
  have hbase := reflect_sq_from_finite_domain (j ≫ f) (hf.comp hj) hfx
  rw [← hx']
  exact Ideal.map_mem_pow_of_le_comap j.hom.toAlgHom.toRingHom
    j.hom.comap_augmentationIdeal.ge hbase

/-- A schematically dominant homomorphism of affine groups over a characteristic-zero
field induces a surjection on Lie algebras with values in every coefficient algebra. -/
theorem derivationCompLieHom_surjective_of_injective (f : H ⟶ K) (hf : Function.Injective f.hom)
    (B : Type w) [CommRing B] [Algebra k B] :
    Function.Surjective (derivationCompLieHom (B := B) f.hom) := by
  simpa only [Function.Surjective, derivationCompLieHom_apply] using
    f.hom.derivationComp_surjective_of_cotangentSpaceMap_injective
      (cotangentSpaceMap_injective_of_injective f hf) B

/-- If the points valued in `A` separate the coordinate functions of the target group,
surjectivity on these points implies surjectivity of the Lie differential, including with
values in a nonreduced coefficient algebra `B`. -/
theorem derivationCompLieHom_surjective_of_separating_points (f : H ⟶ K)
    (A : CommAlgCat.{v} k)
    (hA : Function.Injective (fun x : H ↦ fun a : H →ₐ[k] A ↦ a x))
    (hp : Function.Surjective ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor f).app A))
    (B : Type w) [CommRing B] [Algebra k B] :
    Function.Surjective (derivationCompLieHom (B := B) f.hom) := by
  apply derivationCompLieHom_surjective_of_injective
  intro x y hxy
  apply hA
  funext a
  obtain ⟨g, hg⟩ := hp (toConv a)
  have hcomp : g.ofConv.comp f.hom.toAlgHom = a :=
    congrArg ofConv ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply f A g).symm.trans hg)
  rw [← hcomp]
  exact congrArg g.ofConv hxy

/-- When the target group is of finite type, surjectivity on points over one algebraically
closed extension implies surjectivity of the Lie differential with arbitrary coefficients. -/
theorem derivationCompLieHom_surjective_of_surjective_geometricPoints [Algebra.FiniteType k H]
    (f : H ⟶ K)
    {L : Type v} [Field L] [Algebra k L] [IsAlgClosed L]
    (hp : Function.Surjective ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor f).app
      (CommAlgCat.of k L))) (B : Type w) [CommRing B] [Algebra k B] :
    Function.Surjective (derivationCompLieHom (B := B) f.hom) := by
  apply derivationCompLieHom_surjective_of_separating_points f _ _ hp B
  have : IsReduced H := HopfAlgebra.isReduced_of_charZero k H
  intro x y hxy
  exact eq_of_forall_algHom_apply_eq (k := k) (K := L) (fun a ↦ congrFun hxy a)

end CommHopfAlgCat.Hom
