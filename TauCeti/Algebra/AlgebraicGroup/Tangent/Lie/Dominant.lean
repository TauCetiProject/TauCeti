/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.FormallySmooth
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Smooth.Injective
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Ideal.Maps

/-!
# Differentials of dominant homomorphisms of affine groups

Throughout, the base field has characteristic zero. A schematically dominant homomorphism of
affine groups induces an injection on cotangent spaces at the identity and a surjection on Lie
algebras with values in every commutative coefficient algebra, including nonreduced algebras.
Both groups may be of infinite type. More generally, the base-field Lie differential is
surjective if and only if the coordinate kernel lies in the square of the augmentation ideal.

Surjectivity on points valued in a commutative algebra that separates the coordinate functions
of the target group suffices. For a finite-type target, surjectivity on points over one
algebraically closed extension therefore implies surjectivity of the Lie differential.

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
    rw [← hgi, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  have hg := TauCeti.CommHopfAlgCat.injective_hom_of_comp_eq (i := 𝟙 H)
    (hgi.trans (Category.id_comp f).symm) hf Function.injective_id
  have hb' : b = g.hom a := hi (hb.trans (hcomp a).symm)
  rw [← pow_two, hb'] at hbmem
  have haug : (AugmentationIdeal k K).comap i.hom.toAlgHom.toRingHom = AugmentationIdeal k L :=
    i.hom.comap_augmentationIdeal
  rw [haug] at hbmem
  have hd := derivationComp_surjective_of_formallySmooth (B := k) g.hom
    (g.smooth_of_injective_of_charZero hg).formallySmooth
  have hi := g.hom.cotangentSpaceMap_injective_iff_derivationComp_surjective.mpr hd
  exact g.hom.cotangentSpaceMap_injective_iff_comap_augmentationIdeal_sq_le.mp hi
    (Ideal.mem_comap.mpr hbmem)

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
    exact Ideal.mem_comap.mp hfa
  have hinj : Function.Injective (j ≫ f).hom := by
    rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
    exact hf.comp hj
  have hbase := reflect_sq_from_finite_domain (j ≫ f) hinj hfx
  rw [← hx']
  exact Ideal.map_mem_pow_of_le_comap j.hom.toAlgHom.toRingHom
    j.hom.comap_augmentationIdeal.ge hbase

/-- Over a field of characteristic zero, a schematically dominant homomorphism of affine groups
induces a surjection on Lie algebras written as duals of cotangent spaces. -/
theorem dualCotangentMap_surjective_of_injective (f : H ⟶ K) (hf : Function.Injective f.hom) :
    Function.Surjective (Derivation.dualCotangentMap f.hom) := by
  intro y
  obtain ⟨x, hx⟩ := LinearMap.dualMap_surjective_of_injective
    (cotangentSpaceMap_injective_of_injective f hf) y
  refine ⟨x, LinearMap.ext fun c ↦ ?_⟩
  obtain ⟨a, rfl⟩ := cotangentMap_surjective k H c
  rw [Derivation.dualCotangentMap_apply_cotangentMap, ← hx, LinearMap.dualMap_apply,
    cotangentSpaceMap_cotangentMap]

/-- Over a field of characteristic zero, the cotangent map at the identity is injective exactly
when the coordinate kernel lies in the square of the augmentation ideal. -/
theorem cotangentSpaceMap_injective_iff_ker_le_sq (f : H ⟶ K) :
    Function.Injective (cotangentSpaceMap f.hom) ↔
      (HopfIdeal.ker f.hom).toIdeal ≤ AugmentationIdeal k H ^ 2 := by
  let i := TauCeti.CommHopfAlgCat.imageι f
  let q := TauCeti.CommHopfAlgCat.mkImage f
  have hi := cotangentSpaceMap_injective_of_injective i
    (TauCeti.CommHopfAlgCat.imageι_injective f)
  have heq : cotangentSpaceMap f.hom =
      cotangentSpaceMap i.hom ∘ₗ cotangentSpaceMap q.hom := calc
    _ = cotangentSpaceMap (q ≫ i).hom := congrArg (fun g : H ⟶ K => cotangentSpaceMap g.hom)
      (TauCeti.CommHopfAlgCat.mkImage_comp_imageι f).symm
    _ = _ := cotangentSpaceMap_comp i.hom q.hom
  have hq : cotangentSpaceMap q.hom = (HopfIdeal.ker f.hom).quotientCotangentMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := cotangentMap_surjective k H x
    rw [cotangentSpaceMap_cotangentMap, HopfIdeal.quotientCotangentMap_cotangentMap]
    exact congrArg (cotangentMap k _) (TauCeti.CommHopfAlgCat.mkImage_apply f a)
  rw [← HopfIdeal.conormalSubspace_eq_bot_iff_toIdeal_le_sq_augmentationIdeal,
    ← HopfIdeal.ker_quotientCotangentMap, LinearMap.ker_eq_bot, ← hq, heq]
  rw [LinearMap.coe_comp]
  exact hi.of_comp_iff _

/-- Over a field of characteristic zero, the base-field Lie differential is surjective exactly
when every function in the coordinate kernel vanishes to second order at the identity. -/
theorem derivationCompLieHom_surjective_iff_ker_le_sq (f : H ⟶ K) :
    Function.Surjective (derivationCompLieHom (B := k) f.hom) ↔
      (HopfIdeal.ker f.hom).toIdeal ≤ AugmentationIdeal k H ^ 2 := by
  simpa only [Function.Surjective, derivationCompLieHom_apply] using
    f.hom.cotangentSpaceMap_injective_iff_derivationComp_surjective.symm.trans
      (cotangentSpaceMap_injective_iff_ker_le_sq f)

/-- A schematically dominant homomorphism of affine groups over a characteristic-zero
field induces a surjection on Lie algebras with values in every commutative coefficient algebra,
including nonreduced algebras. -/
theorem derivationCompLieHom_surjective_of_injective (f : H ⟶ K) (hf : Function.Injective f.hom)
    (B : Type w) [CommRing B] [Algebra k B] :
    Function.Surjective (derivationCompLieHom (B := B) f.hom) := by
  simpa only [Function.Surjective, derivationCompLieHom_apply] using
    f.hom.derivationComp_surjective_of_cotangentSpaceMap_injective
      (cotangentSpaceMap_injective_of_injective f hf) B

/-- Over a field of characteristic zero, suppose the points valued in a commutative algebra `A`
separate the coordinate functions of the target group. Surjectivity on these points implies
surjectivity of the Lie differential for every commutative algebra `B`, including nonreduced
algebras. -/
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
  have heval (z : H) : g.ofConv (f.hom z) = a z := by
    simpa only [WithConv.ofConv_toConv] using
      (_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply f A g z).symm.trans
        (congrArg (fun p ↦ p.ofConv z) hg)
  exact (heval x).symm.trans ((congrArg g.ofConv hxy).trans (heval y))

/-- Over a field of characteristic zero, if the target group has finite type, surjectivity on
points over one algebraically closed extension implies surjectivity of the Lie differential with
values in any commutative coefficient algebra, including nonreduced algebras. -/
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
