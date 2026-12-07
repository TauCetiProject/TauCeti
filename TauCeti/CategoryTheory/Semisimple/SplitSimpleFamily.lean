/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Simple.Classes

/-!
# Split simple families over a field and finite semisimple categories

A split simple family `S : ι → C` (`TauCeti.IsSplitSimpleFamily k S`) asks that each `S i` has
endomorphisms the scalars, that there are no nonzero morphisms between distinct members, and that
every object is a finite biproduct of members. The notion makes sense over a commutative ring and
needs no abelian structure. Over a field `k`, this file compares it with the definitions of finite
semisimple abelian categories (`TauCeti.IsFiniteSemisimpleCategory`) and of their simple classes
(`TauCeti.SimpleClasses`).

Over any nontrivial commutative semiring, every simple object is isomorphic to a member
(`TauCeti.IsSplitSimpleFamily.exists_nonempty_iso`), since it is a nonzero biproduct of members
and the inclusion of any summand is a nonzero monomorphism. Hence, over a commutative semiring with
the strong rank condition, simple objects have one-dimensional endomorphism algebras
(`TauCeti.IsSplitSimpleFamily.finrank_end_eq_one`). Over a field, every member of a split simple
family is simple (`TauCeti.IsSplitSimpleFamily.simple`): a nonzero monomorphism `m` into `S i` is
nonzero after precomposition with some morphism `f` out of a member, which must be `S i` itself, so
`f ≫ m` is a nonzero scalar and `m` is a split epimorphism.

In an abelian category, a family `S` with pairwise non-isomorphic members is a split simple family
if and only if the category is finite semisimple, `S` represents the simple classes bijectively,
and every simple object has one-dimensional endomorphism algebra
(`TauCeti.isSplitSimpleFamily_iff`). Over a commutative ring which is not a field, a split simple
family need not consist of simple objects: in graded free modules of finite rank over `ℤ`, the
monomorphism `2 • 𝟙` of a rank-one module is not an isomorphism.

## Main declarations

* `TauCeti.IsSplitSimpleFamily.exists_nonempty_iso` and
  `TauCeti.IsSplitSimpleFamily.finrank_end_eq_one`: every simple object is isomorphic to a member,
  so simple objects have scalar endomorphisms.
* `TauCeti.IsSplitSimpleFamily.simple`: over a field the members are simple.
* `TauCeti.IsSplitSimpleFamily.isFiniteSemisimpleCategory`: an abelian category with a split simple
  family is finite semisimple.
* `TauCeti.IsSplitSimpleFamily.simpleClassesEquiv`: a split simple family with pairwise
  non-isomorphic members is indexed by the simple classes.
* `TauCeti.IsSplitSimpleFamily.of_isFiniteSemisimpleCategory`: in a finite semisimple category,
  representatives of the simple classes with one-dimensional endomorphism algebras form a split
  simple family.
* `TauCeti.isSplitSimpleFamily_iff`: the characterization.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §1.8 and §4.1,
  for semisimple categories over a field whose simple objects have scalar endomorphisms.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe w v u

variable {k : Type w} [Field k]

namespace IsSplitSimpleFamily

section Semiring

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
include hS

/-- **Every simple object is isomorphic to a member of a split simple family.** It is a nonzero
finite biproduct of members, and the inclusion of any summand is a nonzero monomorphism. -/
theorem exists_nonempty_iso [Nontrivial R] (X : C) [Simple X] : ∃ i, Nonempty (S i ≅ X) := by
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    exact absurd ((isZero_biproduct_of_isEmpty _).of_iso e) (Simple.not_isZero X)
  | inr h =>
    obtain ⟨l⟩ := h
    let m : S (f l) ⟶ X := biproduct.ι (fun l ↦ S (f l)) l ≫ e.inv
    have hm : m ≫ e.hom ≫ biproduct.π (fun l ↦ S (f l)) l = 𝟙 _ := by simp [m]
    have : IsSplitMono m := IsSplitMono.mk' ⟨_, hm⟩
    have hm0 : m ≠ 0 := fun h ↦ hS.id_ne_zero (f l) (by rw [← hm, h, zero_comp])
    have := isIso_of_mono_of_ne_zero hm0
    exact ⟨f l, ⟨asIso m⟩⟩

/-- **Simple objects have one-dimensional endomorphism algebras** in a category with a split
simple family over a commutative semiring with the strong rank condition, because each is
isomorphic to a member. -/
theorem finrank_end_eq_one [StrongRankCondition R] (X : C) [Simple X] :
    Module.finrank R (End X) = 1 := by
  obtain ⟨i, ⟨e⟩⟩ := hS.exists_nonempty_iso X
  rw [← (End.linearEquiv.trans ((Linear.homCongr R e e).trans End.linearEquiv.symm)).finrank_eq]
  exact Module.finrank_of_bijective_algebraMap (hS.bijective_algebraMap i)

end Semiring

section Linear

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily k S)
include hS

/-- **Over a field, the members of a split simple family are simple.** A nonzero monomorphism
`m` into `S i` is nonzero after precomposition with a morphism out of some member, which must be
`S i` itself; this composite is a nonzero scalar, so `m` is a split epimorphism. -/
theorem simple (i : ι) : Simple (S i) where
  mono_isIso_iff_nonzero {Y} m _ := by
    refine ⟨fun _ hm ↦ hS.id_ne_zero i ?_, fun hm ↦ ?_⟩
    · rw [← IsIso.inv_hom_id m]
      simp [hm]
    obtain ⟨j, f, hf⟩ : ∃ j, ∃ f : S j ⟶ Y, f ≫ m ≠ 0 := by
      by_contra! h
      exact hm (hS.hom_ext fun j f ↦ by rw [h j f, comp_zero])
    obtain rfl : j = i := by
      by_contra hji
      exact hf (hS.homOrthogonal.eq_zero hji _)
    obtain ⟨c, hc⟩ := End.exists_smul_id_eq_of_surjective (hS.bijective_algebraMap j).2 (f ≫ m)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hf (by rw [← hc, zero_smul])
    have : IsIso (f ≫ m) := Linear.isIso_of_smul_eq_id (c := c⁻¹) <| by
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have : IsSplitEpi m := IsSplitEpi.mk' ⟨inv (f ≫ m) ≫ f, by simp⟩
    exact isIso_of_mono_of_isSplitEpi m

variable (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)

/-- A split simple family over a field with pairwise non-isomorphic members is indexed by the
simple classes: `i` is sent to the class of `S i`, characterized by
`TauCeti.IsSplitSimpleFamily.simpleClassesEquiv_eq_iff`. -/
def simpleClassesEquiv : ι ≃ SimpleClasses C :=
  haveI := hS.simple
  Equiv.ofBijective (fun i ↦ SimpleClasses.classOf (S i))
    ⟨fun i j h ↦ hinj i j ((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).1 h), fun T ↦ by
      obtain ⟨i, ⟨e⟩⟩ := hS.exists_nonempty_iso T.repr
      exact ⟨i, ((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).2 ⟨e⟩).trans
        (SimpleClasses.classOf_repr T)⟩⟩

/-- The simple class indexed by `i` is the class of `S i`. -/
theorem simpleClassesEquiv_eq_iff (i : ι) (T : SimpleClasses C) :
    hS.simpleClassesEquiv hinj i = T ↔ Nonempty (S i ≅ T.repr) := by
  have := hS.simple
  simp only [simpleClassesEquiv]
  rw [SimpleClasses.eq_iff_nonempty_iso]
  exact ⟨fun ⟨φ⟩ ↦ ⟨(SimpleClasses.classOfReprIso (S i)).symm ≪≫ φ⟩,
    fun ⟨φ⟩ ↦ ⟨SimpleClasses.classOfReprIso (S i) ≪≫ φ⟩⟩

/-- The member `S i` is isomorphic to the representative of the simple class indexed by `i`. -/
theorem nonempty_iso_simpleClassesEquiv (i : ι) :
    Nonempty (S i ≅ (hS.simpleClassesEquiv hinj i).repr) :=
  (hS.simpleClassesEquiv_eq_iff hinj i _).1 rfl

end Linear

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C}

/-- **An abelian category with a split simple family over a field is finite semisimple**, since
the members of the family are simple. -/
theorem isFiniteSemisimpleCategory (hS : IsSplitSimpleFamily k S) :
    IsFiniteSemisimpleCategory C where
  exists_biproduct_simples X := by
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
    exact ⟨κ, inferInstance, fun l ↦ S (f l), fun l ↦ hS.simple (f l), inferInstance, ⟨e⟩⟩

/-- **Representatives of the simple classes form a split simple family** in a finite semisimple
category over a field, as soon as their endomorphism algebras are one-dimensional. -/
theorem of_isFiniteSemisimpleCategory [IsFiniteSemisimpleCategory C] (e : ι ≃ SimpleClasses C)
    (he : ∀ i, Nonempty (S i ≅ (e i).repr)) (hend : ∀ i, Module.finrank k (End (S i)) = 1) :
    IsSplitSimpleFamily k S where
  bijective_algebraMap i := Algebra.finrank_eq_one_iff_bijective_algebraMap.1 (hend i)
  homOrthogonal i j hij := by
    -- A nonzero morphism `S i ⟶ S j` between simple objects is an isomorphism, so the simple
    -- classes `e i` and `e j` agree.
    suffices ∀ f : S i ⟶ S j, f = 0 from ⟨fun f g ↦ (this f).trans (this g).symm⟩
    intro f
    by_contra hf
    obtain ⟨φ⟩ := he i
    obtain ⟨ψ⟩ := he j
    have := Simple.of_iso φ
    have := Simple.of_iso ψ
    have := isIso_of_hom_simple hf
    exact hij (e.injective ((SimpleClasses.eq_iff_nonempty_iso _ _).2 ⟨φ.symm ≪≫ asIso f ≪≫ ψ⟩))
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, _, _, ⟨i⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    have hf (l : κ) : Nonempty (S (e.symm (SimpleClasses.classOf (f l))) ≅ f l) := by
      obtain ⟨φ⟩ := he (e.symm (SimpleClasses.classOf (f l)))
      rw [e.apply_symm_apply] at φ
      exact ⟨φ ≪≫ SimpleClasses.classOfReprIso (f l)⟩
    exact ⟨κ, inferInstance, fun l ↦ e.symm (SimpleClasses.classOf (f l)),
      ⟨i ≪≫ biproduct.mapIso fun l ↦ (hf l).some.symm⟩⟩

end Abelian

end IsSplitSimpleFamily

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C}

/-- **Split simple families in abelian categories over a field.** A family `S` with pairwise
non-isomorphic members is a split simple family if and only if the category is finite semisimple,
`S` represents the simple classes bijectively, and every simple object has one-dimensional
endomorphism algebra. -/
theorem isSplitSimpleFamily_iff (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j) :
    IsSplitSimpleFamily k S ↔ IsFiniteSemisimpleCategory C ∧
      (∃ e : ι ≃ SimpleClasses C, ∀ i, Nonempty (S i ≅ (e i).repr)) ∧
      ∀ X : C, Simple X → Module.finrank k (End X) = 1 := by
  refine ⟨fun hS ↦ ⟨hS.isFiniteSemisimpleCategory, ⟨hS.simpleClassesEquiv hinj,
    hS.nonempty_iso_simpleClassesEquiv hinj⟩, fun X _ ↦ hS.finrank_end_eq_one X⟩,
    fun ⟨_, ⟨e, he⟩, hend⟩ ↦ IsSplitSimpleFamily.of_isFiniteSemisimpleCategory e he fun i ↦ ?_⟩
  obtain ⟨φ⟩ := he i
  exact hend _ (Simple.of_iso φ)

end TauCeti
