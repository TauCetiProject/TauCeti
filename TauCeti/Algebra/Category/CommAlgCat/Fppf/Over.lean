/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Fppf
public import TauCeti.Algebra.Category.CommAlgCat.Under
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.Pushforward

/-!
# The affine fppf site of an algebra is a localized site

Let `S` be a commutative `R`-algebra. Affine schemes over `Spec S` are the affine schemes over
`Spec R` together with a map to `Spec S`, and an fppf covering of an affine `S`-scheme is the same
whether `S` or `R` is regarded as the base: in both cases it is an fppf covering of the underlying
scheme. This file makes this precise for Tau Ceti's affine fppf sites
`TauCeti.CommAlgCat.fppfTopology`: the affine fppf site of `S` is the localization of the affine
fppf site of `R` at `Spec S`, and restriction of scalars `CommAlgCat S ⥤ CommAlgCat R` is a
continuous and cocontinuous functor of sites.

As a consequence, the cohomology of an `S`-algebra `A` with coefficients in an abelian sheaf `F` on
the affine fppf site of `R` may be computed on the affine fppf site of `S`: the map
`Hⁿ(A, F) ⟶ Hⁿ(A, F|_S)` that restricts a class to the site of `S` is bijective. This is what
makes flat cohomology independent of the choice of base ring.

## Main declarations

* `TauCeti.CommAlgCat.opEquivOver`: affine `S`-schemes are the affine `R`-schemes over `Spec S`,
  `(CommAlgCat S)ᵒᵖ ≌ Over (op S)`, with `opEquivOver_functor_comp_forget` identifying the
  forgetful functor with restriction of scalars, `opEquivOver_functor_obj` giving its objects,
  and `opEquivOver_inverse` describing the inverse;
* the instance `(opEquivOver R S).functor.IsDenseSubsite`: under this equivalence, the affine fppf
  topology of `S` is the localization at `Spec S` of the affine fppf topology of `R`;
* `TauCeti.CommAlgCat.extUliftFreeYonedaSheafPushforward_bijective_restrictScalars`: cohomology
  of an `S`-algebra computed on the affine fppf site of `R` agrees with cohomology computed on the
  affine fppf site of `S`, by
  `TauCeti.CategoryTheory.extUliftFreeYonedaSheafPushforward_bijective_of_equivalence_over`.

## References

* Stacks Project, Section 18.19, Localization (03DJ), and Lemma 21.7.1 (03F3).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace TauCeti

universe w₁ w₂ u

namespace CommAlgCat

open _root_.CommAlgCat

variable (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

/-- The scheme underlying the relative spectrum of an `S`-algebra does not depend on whether its
scalars are restricted to `R`. -/
theorem restrictScalars_op_comp_algSpec_comp_forget :
    (restrictScalars (algebraMap R S)).op ⋙ algSpec (.of R) ⋙ Over.forget _ =
      algSpec (.of S) ⋙ Over.forget _ :=
  (rfl)

/-- **Affine `S`-schemes are the affine `R`-schemes over `Spec S`.** For an `R`-algebra `S`, an
`S`-algebra is an `R`-algebra under `S` (`CommAlgCat.equivUnder`); passing to opposite categories,
affine `S`-schemes are the objects of the slice of affine `R`-schemes over `Spec S`. -/
noncomputable def opEquivOver : (CommAlgCat.{u} S)ᵒᵖ ≌ Over (op (CommAlgCat.of R S)) :=
  (equivUnder (CommAlgCat.of R S)).op.trans (Over.opEquivOpUnder _).symm

/-- The affine `R`-scheme over `Spec S` attached to an affine `S`-scheme `A` is the restriction of
scalars of `A` together with the spectrum of the structure map `S ⟶ A`. -/
@[simp]
lemma opEquivOver_functor_obj (A : (CommAlgCat.{u} S)ᵒᵖ) :
    (opEquivOver R S).functor.obj A = Over.mk (structureMap A.unop).op := by
  rw [opEquivOver, Equivalence.trans_functor, Equivalence.op_functor, equivUnder_functor]
  rfl

/-- The inverse of `opEquivOver R S` reverses the structure arrow and then applies the inverse
`CommAlgCat.fromUnder` of `CommAlgCat.equivUnder`. -/
lemma opEquivOver_inverse :
    (opEquivOver R S).inverse = (Over.opEquivOpUnder _).functor ⋙ (fromUnder _).op := by
  rw [opEquivOver, Equivalence.trans_inverse, Equivalence.op_inverse, equivUnder_inverse]
  rfl

/-- Forgetting the map to `Spec S` from an affine `S`-scheme is restriction of scalars. -/
theorem opEquivOver_functor_comp_forget :
    (opEquivOver R S).functor ⋙ Over.forget _ = (restrictScalars (algebraMap R S)).op := by
  rw [opEquivOver, Equivalence.trans_functor, Equivalence.op_functor, equivUnder_functor]
  -- On objects and morphisms, both sides are `op` of restriction of scalars by definition: the
  -- object part of `toUnder` is restriction of scalars with the structure map (`toUnder_obj`,
  -- `toUnder_map`), and `(Over.opEquivOpUnder _).inverse` only reverses the structure arrow.
  rfl

/-- **The affine fppf site of `S` is the localization of the affine fppf site of `R` at
`Spec S`.** Under `opEquivOver R S`, a sieve on an affine `S`-scheme covers for the fppf topology
of `S` exactly when it covers for the localized fppf topology of `R`, since both conditions say
that the underlying sieve of schemes is an fppf covering (`mem_fppfTopology_iff`). -/
instance : (opEquivOver R S).functor.IsDenseSubsite (fppfTopology S)
    ((fppfTopology R).over (op (CommAlgCat.of R S))) where
  functorPushforward_mem_iff {X T} := by
    -- Membership of a pushed-forward sieve depends only on the functor, so it may be transported
    -- along the two equations of functors above.
    have congr_functor {D : Type (u + 1)} [Category.{u} D] (K : GrothendieckTopology D)
        {F F' : (CommAlgCat.{u} S)ᵒᵖ ⥤ D} (h : F = F') :
        T.functorPushforward F ∈ K (F.obj X) ↔ T.functorPushforward F' ∈ K (F'.obj X) := by
      subst h
      rfl
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_apply, ← Sieve.functorPushforward_comp]
    refine (congr_functor _ (opEquivOver_functor_comp_forget R S)).trans ?_
    rw [mem_fppfTopology_iff, mem_fppfTopology_iff, ← Sieve.functorPushforward_comp]
    exact congr_functor _ (restrictScalars_op_comp_algSpec_comp_forget R S)

/-- Restriction of scalars is a continuous functor of affine fppf sites: restricting an fppf sheaf
on affine `R`-schemes to affine `S`-schemes gives an fppf sheaf. -/
instance : (restrictScalars (algebraMap R S)).op.IsContinuous (fppfTopology S)
    (fppfTopology R) := by
  rw [← opEquivOver_functor_comp_forget]
  exact Functor.isContinuous_comp _ _ _ ((fppfTopology R).over (op (CommAlgCat.of R S))) _

/-- Restriction of scalars is a cocontinuous functor of affine fppf sites: an fppf covering of the
`R`-algebra underlying an `S`-algebra is refined by an fppf covering of the `S`-algebra. -/
instance : (restrictScalars (algebraMap R S)).op.IsCocontinuous (fppfTopology S)
    (fppfTopology R) := by
  rw [← opEquivOver_functor_comp_forget]
  exact isCocontinuous_comp (K := (fppfTopology R).over (op (CommAlgCat.of R S))) ..

section Cohomology

open TauCeti.CategoryTheory Abelian

variable [HasExt.{w₁} (Sheaf (fppfTopology S) AddCommGrpCat.{u + 1})]
  [HasExt.{w₂} (Sheaf (fppfTopology R) AddCommGrpCat.{u + 1})]

/-- **Cohomology of an `S`-algebra does not depend on the base.** For an abelian sheaf `F` on the
affine fppf site of `R` and an `S`-algebra `A`, the map `Hⁿ(A, F) ⟶ Hⁿ(A, F|_S)`, from the
cohomology of `A` regarded as an `R`-algebra to the cohomology of `A` on the affine fppf site of
`S` with coefficients in the restriction of `F`, is bijective. -/
theorem extUliftFreeYonedaSheafPushforward_bijective_restrictScalars
    (F : Sheaf (fppfTopology R) AddCommGrpCat.{u + 1}) (A : CommAlgCat.{u} S) (n : ℕ) :
    Function.Bijective ((restrictScalars (algebraMap R S)).op.extUliftFreeYonedaSheafPushforward.{
      w₁, w₂, u + 1} (fppfTopology S) (fppfTopology R) F (op A) n) :=
  extUliftFreeYonedaSheafPushforward_bijective_of_equivalence_over (fppfTopology R)
    (fppfTopology S) (opEquivOver R S) (eqToIso (opEquivOver_functor_comp_forget R S)) F (op A) n

end Cohomology

end CommAlgCat

end TauCeti
