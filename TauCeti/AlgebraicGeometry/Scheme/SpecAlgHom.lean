/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# The spectrum of ring and algebra homomorphisms

For a ring map `f : R ⟶ S`, the map `Spec.map f` on global functions is `f`, up to the
isomorphisms `AlgebraicGeometry.Scheme.ΓSpecIso` between the global functions of `Spec R` and `R`.
This is Mathlib's naturality square `AlgebraicGeometry.Scheme.ΓSpecIso_naturality` solved for
`(Spec.map f).appTop`. It transfers properties of `f` to `(Spec.map f).appTop`.

For commutative `R`-algebras `A` and `B`, an `R`-algebra homomorphism `f : A →ₐ[R] B` commutes with
the structure maps, `f ∘ algebraMap R A = algebraMap R B`. Hence `Spec f : Spec B ⟶ Spec A`
commutes with the structure morphisms to `Spec R`. In particular, for a scalar tower `R → S → T`
the structure morphisms `Spec T ⟶ Spec S ⟶ Spec R` compose to `Spec T ⟶ Spec R`.

## Main declarations

* `AlgebraicGeometry.Spec.map_appTop`: `(Spec.map f).appTop` is `f` conjugated by `ΓSpecIso`.
* `AlgebraicGeometry.Spec.map_appTop_surjective_iff`: `(Spec.map f).appTop` is surjective if and
  only if `f` is.
* `AlgebraicGeometry.Spec.map_algHom_comp_map_algebraMap`: `Spec f` followed by the structure
  morphism `Spec A ⟶ Spec R` is the structure morphism `Spec B ⟶ Spec R`, for any `f` in a type of
  `R`-algebra homomorphisms (such as `A →ₐ[R] B` or `A ≃ₐ[R] B`).
* `AlgebraicGeometry.Spec.algebraMap_comp_algebraMap`: for a scalar tower `R → S → T`, the
  structure morphisms compose, `Spec T ⟶ Spec S ⟶ Spec R` is `Spec T ⟶ Spec R`.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Spec

universe u

section appTop

variable {R S : CommRingCat.{u}} (f : R ⟶ S)

/-- On global functions, `Spec.map f` is `f` conjugated by the isomorphisms `Scheme.ΓSpecIso`. -/
theorem map_appTop :
    (Spec.map f).appTop = (Scheme.ΓSpecIso R).hom ≫ f ≫ (Scheme.ΓSpecIso S).inv := by
  rw [← Scheme.ΓSpecIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `Spec.map f` is surjective on global functions if and only if `f` is surjective. -/
theorem map_appTop_surjective_iff :
    Function.Surjective (Spec.map f).appTop ↔ Function.Surjective f := by
  rw [map_appTop]
  exact (EquivLike.comp_surjective _ (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv.symm).trans
    (EquivLike.surjective_comp (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv _)

end appTop

/-- An `R`-algebra map `f : A → B` gives a morphism `Spec f : Spec B ⟶ Spec A` over `Spec R`. In
particular, every `σ ∈ Gal(Ω/K)` gives an automorphism `Spec σ` of the geometric point
`Spec Ω ⟶ Spec K` over `Spec K`. -/
@[reassoc (attr := simp)]
theorem map_algHom_comp_map_algebraMap {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {F : Type*} [FunLike F A B] [AlgHomClass F R A B] (f : F) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg _ (congrArg _ (RingHom.ext (AlgHomClass.commutes f)))

/-- For a scalar tower `R → S → T`, the morphism `Spec T ⟶ Spec S`, followed by
`Spec S ⟶ Spec R`, is `Spec T ⟶ Spec R`. Applied to fields `K → L → Ω`, this says the geometric
point `Spec Ω ⟶ Spec L` lies over the geometric point `Spec Ω ⟶ Spec K`. -/
@[reassoc (attr := simp)]
theorem algebraMap_comp_algebraMap (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    Spec.algebraMap S T ≫ Spec.algebraMap R S = Spec.algebraMap R T := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

end AlgebraicGeometry.Spec

namespace CategoryTheory.IsPullback

open AlgebraicGeometry Limits

universe u

/-- The residue fibre of a scalar extension is a scalar extension of the original scheme. -/
theorem residueFiber_of_isPullback {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {C X : Scheme.{u}} {g : X ⟶ C} {f : X ⟶ Spec (.of R)} {c : C ⟶ Spec (.of k)}
    (hX : IsPullback g f c (Spec.algebraMap k R)) (p : PrimeSpectrum R) :
    let K := p.asIdeal.ResidueField
    letI := Algebra.compHom K (algebraMap k R)
    IsPullback (pullback.fst f (Spec.algebraMap R K) ≫ g)
      (pullback.snd f (Spec.algebraMap R K)) c (Spec.algebraMap k K) := by
  let K := p.asIdeal.ResidueField
  let := Algebra.compHom K (algebraMap k R)
  have : IsScalarTower k R K := IsScalarTower.of_compHom k R K
  simpa only [Spec.algebraMap_comp_algebraMap] using
    (IsPullback.of_hasPullback f (Spec.algebraMap R K)).paste_horiz hX

end CategoryTheory.IsPullback
