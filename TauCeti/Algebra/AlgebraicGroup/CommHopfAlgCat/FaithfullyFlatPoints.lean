/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic
public import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Points of faithfully flat affine group morphisms

Let `f : H ⟶ K` be a morphism of commutative Hopf algebras over a commutative ring `R`.
Contravariantly, it represents an affine group morphism from `Spec K` to `Spec H`. If the
underlying algebra map is faithfully flat and of finite type, this morphism is surjective on
points valued in every algebraically closed field over `R`.

The algebraic point-lifting theorem is
`AlgHom.surjective_comp_right_of_faithfullyFlat`. The result here records it in the group-valued
functor-of-points API, where precomposition is the component of
`CommHopfAlgCat.Hom.mapPointsFunctor f`. Applied to the faithfully flat morphism from an affine
group onto its scheme-theoretic image, it lets properties of source points descend to all
image points.

Without the finite-type hypothesis, a point valued in an arbitrary `R`-algebra `B` still lifts
after a faithfully flat extension of `B`, namely the base change of `K` along the point.

## Main declarations

* `TauCeti.CommHopfAlgCat.exists_faithfullyFlat_mapDomain_eq_mapValue`: points lift along a
  faithfully flat morphism after a faithfully flat extension of the value algebra. Two points lift
  over a common extension
  (`TauCeti.CommHopfAlgCat.exists_faithfullyFlat_mapDomain_eq_mapValue_and`).
* `TauCeti.CommHopfAlgCat.mapPointsFunctor_app_surjective_of_faithfullyFlat`: a faithfully flat
  finite-type coordinate morphism induces a surjection on algebraically closed points.

## References

* The Stacks Project, Tag 00HQ, Lemma 10.39.16.
* The Stacks Project, Tag 00FV, *Hilbert Nullstellensatz*.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R]
variable {H K : _root_.CommHopfAlgCat.{v} R}

/-- A point of the target of a faithfully flat affine group homomorphism lifts to the source
after a faithfully flat extension of its value algebra. In particular the extension is injective. -/
theorem exists_faithfullyFlat_mapDomain_eq_mapValue (f : H ⟶ K)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) {B : Type w} [CommRing B] [Algebra R B]
    (h : WithConv (H →ₐ[R] B)) :
    ∃ (C : Type (max v w)) (_ : CommRing C) (_ : Algebra R C) (i : B →ₐ[R] C)
      (l : WithConv (K →ₐ[R] C)),
      i.toRingHom.FaithfullyFlat ∧ BialgHom.mapDomain f.hom l = AlgHom.mapValue i h := by
  let _ : Algebra H K := f.hom.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower R H K := .of_algebraMap_eq fun x ↦ (f.hom.toAlgHom.commutes x).symm
  have : Module.FaithfullyFlat H K := hf
  obtain ⟨C, _, _, i, l, hi, hil⟩ :=
    Module.FaithfullyFlat.exists_faithfullyFlat_comp_toAlgHom_eq_comp (B := K) h.ofConv
  refine ⟨C, inferInstance, inferInstance, i, toConv l, hi, ?_⟩
  rw [BialgHom.mapDomain_apply, AlgHom.mapValue_apply, ofConv_toConv]
  exact congrArg toConv hil

/-- Two points of the target of a faithfully flat affine group homomorphism lift to the source over
a common faithfully flat extension of their value algebra. -/
theorem exists_faithfullyFlat_mapDomain_eq_mapValue_and (f : H ⟶ K)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) {B : Type w} [CommRing B] [Algebra R B]
    (x y : WithConv (H →ₐ[R] B)) :
    ∃ (C : Type (max v w)) (_ : CommRing C) (_ : Algebra R C) (i : B →ₐ[R] C)
      (a b : WithConv (K →ₐ[R] C)), i.toRingHom.FaithfullyFlat ∧
        BialgHom.mapDomain f.hom a = AlgHom.mapValue i x ∧
        BialgHom.mapDomain f.hom b = AlgHom.mapValue i y := by
  obtain ⟨C₁, _, _, i₁, a, hi₁, ha⟩ := exists_faithfullyFlat_mapDomain_eq_mapValue f hf x
  obtain ⟨C, _, _, i₂, b, hi₂, hb⟩ :=
    exists_faithfullyFlat_mapDomain_eq_mapValue f hf (AlgHom.mapValue i₁ y)
  refine ⟨C, inferInstance, inferInstance, i₂.comp i₁, AlgHom.mapValue i₂ a, b,
    RingHom.FaithfullyFlat.comp hi₁ hi₂, ?_, ?_⟩
  · rw [BialgHom.mapDomain_mapValue_apply, ha, AlgHom.mapValue_mapValue]
  · rw [hb, AlgHom.mapValue_mapValue]

variable (L : Type w) [Field L] [Algebra R L] [IsAlgClosed L]

/-- A faithfully flat finite-type morphism of commutative Hopf algebras is surjective on points
valued in an algebraically closed field.

The conclusion is stated for the component of the group-valued points functor, rather than for
bare algebra maps, so it can be used directly with group-theoretic point properties. -/
theorem mapPointsFunctor_app_surjective_of_faithfullyFlat (f : H ⟶ K)
    (hfinite : f.hom.toAlgHom.FiniteType)
    (hflat : f.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    Function.Surjective ((CommHopfAlgCat.Hom.mapPointsFunctor f).app (CommAlgCat.of R L)) := by
  intro p
  obtain ⟨q, hq⟩ := AlgHom.surjective_comp_right_of_faithfullyFlat
    f.hom.toAlgHom hfinite hflat p.ofConv
  refine ⟨WithConv.toConv q, ?_⟩
  apply WithConv.ofConv_injective
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  simpa only [WithConv.ofConv_toConv] using hq

end TauCeti.CommHopfAlgCat
