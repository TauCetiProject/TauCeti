/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.FormallySmooth
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import TauCeti.Algebra.AlgebraicGroup.GeometricallyReduced.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Differentials of dominant homomorphisms of affine groups

Over a field of characteristic zero, a schematically dominant homomorphism of finite-type
affine groups is smooth. Its coordinate map is faithfully flat, and its scheme-theoretic
kernel is smooth by Cartier's theorem.

In particular, surjectivity on points over one algebraically closed extension implies
surjectivity of the Lie differential with values in every commutative coefficient algebra.
More generally, it suffices to test surjectivity on points valued in any algebra that
separates the target coordinate functions.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.e and §5.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {k : Type u} [Field k] [CharZero k] {H K : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k K]

/-- A schematically dominant homomorphism from a finite-type affine group over a field of
characteristic zero is smooth. The target is automatically of finite type. -/
theorem smooth_of_injective_of_charZero (f : H ⟶ K) (hf : Function.Injective f.hom) :
    f.hom.toAlgHom.toRingHom.Smooth := by
  have : Algebra.Smooth k K :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k _)
  have : Algebra.FiniteType k H := _root_.CommHopfAlgCat.finiteType_of_injective f hf
  have : Algebra.IsGeometricallyReduced k H :=
    Algebra.IsGeometricallyReduced.of_injective f.hom.toAlgHom hf
  have hflat := (faithfullyFlat_iff_injective_of_isGeometricallyReduced f).mpr hf
  apply (_root_.CommHopfAlgCat.smooth_iff_algebraSmooth_quotient_kernelHopfIdeal f hflat).mpr
  exact (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_charZero k (_root_.CommHopfAlgCat.quotient K (kernelHopfIdeal f)))

/-- If the points valued in `A` separate the coordinate functions of the target group,
surjectivity on these points implies surjectivity of the Lie differential, including with
values in a nonreduced coefficient algebra `B`. -/
theorem derivationCompLieHom_surjective_of_separating_points (f : H ⟶ K)
    (A : CommAlgCat.{v} k)
    (hA : Function.Injective (fun x : H ↦ fun a : H →ₐ[k] A ↦ a x))
    (hp : Function.Surjective ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor f).app A))
    (B : Type w) [CommRing B] [Algebra k B] :
    Function.Surjective (derivationCompLieHom (B := B) f.hom) := by
  apply derivationCompLieHom_surjective_of_formallySmooth
  apply RingHom.Smooth.formallySmooth
  apply smooth_of_injective_of_charZero
  intro x y hxy
  apply hA
  funext a
  obtain ⟨g, hg⟩ := hp (toConv a)
  have hcomp : g.ofConv.comp f.hom.toAlgHom = a :=
    congrArg ofConv ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply f A g).symm.trans hg)
  rw [← hcomp]
  exact congrArg g.ofConv hxy

/-- Surjectivity on points over one algebraically closed extension of the ground field
implies surjectivity of the Lie differential with arbitrary coefficients. -/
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

end TauCeti.CommHopfAlgCat
