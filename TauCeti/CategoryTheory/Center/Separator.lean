/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import TauCeti.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.GabrielPopescu

/-!
# The centre of a category with a separator

A central endomorphism of a category acts on every object `P` by a central element of `End P`. If
`P` is a separator, this element determines the central endomorphism. If moreover the functor
`Hom(P, ·)` to modules over `(End P)ᵐᵒᵖ` is full, then every central element of `End P` occurs. By
the Gabriel–Popescu theorem, this applies to every separator of a Grothendieck abelian category
`C`, so the centre of `C` is the centre of `End P`.

The separator need not be projective or finitely generated. If `P` is a finitely generated
projective separator, this is the computation of the centre of `C` from a progenerator. In this
form it identifies the centre of a Bernstein block with the centre of the endomorphism ring of a
faithfully projective object.

More generally, let `F` be a functor that preserves epimorphisms and the coproducts which cover the
objects of its source by a separating class. A natural transformation from `F` is then determined by
its components on that class. Central endomorphisms are the case of the identity functor, where no
coproducts are needed.

## Main declarations

* `CategoryTheory.ObjectProperty.IsSeparating.natTrans_ext`: natural transformations out of such a
  functor that agree on a separating class are equal.
* `CategoryTheory.IsSeparator.catCenter_ext`: central endomorphisms that agree on a separator are
  equal.
* `CategoryTheory.IsSeparator.bijective_appCenterAlgHom`: evaluation at a separator `P`, as the
  homomorphism `CategoryTheory.CatCenter.appCenterAlgHom` to the centre of `End P`, is bijective if
  `preadditiveCoyonedaObj P` is full.
* `CategoryTheory.IsGrothendieckAbelian.catCenterAlgEquiv`,
  `CategoryTheory.IsGrothendieckAbelian.catCenterRingEquiv`: the centre of a Grothendieck abelian
  category is the centre of the endomorphism ring of any separator.

## References

* D. Helm, *The Bernstein center of the category of smooth W(k)[GL_n(F)]-modules*,
  arXiv:1201.1874v3, Corollaries 11.18 and 11.19, for the application to Bernstein blocks.
-/

public section

universe w v u

namespace CategoryTheory

section Category

variable {C : Type u} [Category.{v} C]

open Limits in
/-- Let `P` be a separating class of objects, and suppose that for every object `V` the coproduct of
the sources of all morphisms from objects of `P` to `V` exists. If `F` preserves these coproducts
and epimorphisms, then two natural transformations from `F` that agree on `P` are equal. -/
theorem ObjectProperty.IsSeparating.natTrans_ext {D : Type*} [Category* D] {P : ObjectProperty C}
    (hP : P.IsSeparating) {F G : C ⥤ D} [F.PreservesEpimorphisms]
    [∀ V, HasCoproduct (P.coproductFromFamily V)]
    [∀ V, PreservesColimit (Discrete.functor (P.coproductFromFamily V)) F]
    {α β : F ⟶ G} (h : ∀ X, P X → α.app X = β.app X) : α = β := by
  ext V
  have := hP.epi_coproductFrom V
  have compat {X Y : C} (f : X ⟶ Y) (e : α.app X = β.app X) :
      F.map f ≫ α.app Y = F.map f ≫ β.app Y := by
    rw [α.naturality, β.naturality, e]
  refine (cancel_epi (F.map (P.coproductFrom V))).1 (compat _ ?_)
  refine (isColimitOfPreserves F (coproductIsCoproduct (P.coproductFromFamily V))).hom_ext ?_
  rintro ⟨i⟩
  simp only [Functor.mapCocone_ι_app, Cofan.mk_ι_app]
  exact compat (Sigma.ι (P.coproductFromFamily V) i) (h _ i.left.property)

/-- Two central endomorphisms that agree on the objects of a separating class are equal. -/
theorem ObjectProperty.IsSeparating.catCenter_ext {S : ObjectProperty C} (hS : S.IsSeparating)
    {z z' : CatCenter C} (h : ∀ P, S P → z.app P = z'.app P) : z = z' :=
  CatCenter.ext _ _ fun _ ↦ hS _ _ fun P hP f ↦ by
    rw [z.naturality, z'.naturality, h P hP]

/-- Two central endomorphisms that agree on a separator are equal. -/
theorem IsSeparator.catCenter_ext {P : C} (hP : IsSeparator P) {z z' : CatCenter C}
    (h : z.app P = z'.app P) : z = z' :=
  ObjectProperty.IsSeparating.catCenter_ext hP fun Q hQ ↦ by
    obtain rfl := (ObjectProperty.singleton_iff _ _).1 hQ
    exact h

end Category

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace IsSeparator

variable {P : C}

/-- Let `P` be a separator such that `Hom(P, ·)`, as a functor to modules over `(End P)ᵐᵒᵖ`, is
full. Then every central element of `End P` is the action of a central endomorphism. -/
theorem exists_catCenter_app_eq (hP : IsSeparator P) [(preadditiveCoyonedaObj P).Full] {c : End P}
    (hc : c ∈ Set.center (End P)) : ∃ z : CatCenter C, z.app P = c.asHom := by
  -- Precomposition with `c` is linear on `Hom(P, X)`, so it is postcomposition with some `a X`.
  have h (X : C) : ∃ a : X ⟶ X, ∀ f : P ⟶ X, f ≫ a = c.asHom ≫ f := by
    obtain ⟨a, ha⟩ := (preadditiveCoyonedaObj P).map_surjective (X := X) (Y := X)
      (ModuleCat.ofHom (Module.End.smulLeft (.op c) (MulOpposite.op_mem_center_iff.2 hc)))
    refine ⟨a, fun f ↦ ?_⟩
    -- By definition, `(preadditiveCoyonedaObj P).obj X` is `P ⟶ X`, and `a` is sent to
    -- postcomposition with `a`.
    have hl : ((preadditiveCoyonedaObj P).map a).hom f = f ≫ a := rfl
    have hr : Module.End.smulLeft (MulOpposite.op c) (MulOpposite.op_mem_center_iff.2 hc) f =
        c.asHom ≫ f := by simp [End.smul_left]
    exact hl.symm.trans (congr(($ha).hom f).trans hr)
  choose a ha using h
  refine ⟨.of { app := a, naturality := fun X Y g ↦ hP.def _ _ fun f ↦ ?_ }, ?_⟩
  · simp only [Functor.id_obj, Functor.id_map]
    rw [← Category.assoc, ha, reassoc_of% ha X f]
  · simpa using ha P (𝟙 P)

/-- Evaluation at a separator `P` identifies the centre of the category with the centre of `End P`,
if `Hom(P, ·)`, as a functor to modules over `(End P)ᵐᵒᵖ`, is full. -/
theorem bijective_appCenterAlgHom (R : Type w) [CommSemiring R] [Linear R C] (hP : IsSeparator P)
    [(preadditiveCoyonedaObj P).Full] :
    Function.Bijective (CatCenter.appCenterAlgHom R P) := by
  refine ⟨fun z z' h ↦ hP.catCenter_ext ?_, fun c ↦ ?_⟩
  · simpa using congr(($h : End P).asHom)
  · obtain ⟨z, hz⟩ := hP.exists_catCenter_app_eq c.property
    exact ⟨z, Subtype.ext <| End.ext <| by simpa using hz⟩

end IsSeparator

end Preadditive

namespace IsGrothendieckAbelian

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C] {P : C}

section Linear

variable (R : Type w) [CommSemiring R] [Linear R C]

/-- **The centre of a Grothendieck abelian category is the centre of the endomorphism algebra of a
separator.** A central endomorphism corresponds to its component at the separator `P`. -/
noncomputable def catCenterAlgEquiv (hP : IsSeparator P) :
    CatCenter C ≃ₐ[R] Subalgebra.center R (End P) :=
  haveI := GabrielPopescu.full P hP
  AlgEquiv.ofBijective (CatCenter.appCenterAlgHom R P) (hP.bijective_appCenterAlgHom R)

@[simp]
theorem coe_catCenterAlgEquiv_apply (hP : IsSeparator P) (z : CatCenter C) :
    (catCenterAlgEquiv R hP z : End P) = CatCenter.appAlgHom R P z := by
  rw [catCenterAlgEquiv, AlgEquiv.ofBijective_apply, CatCenter.coe_appCenterAlgHom_apply]

/-- The central endomorphism given by `c` acts on the separator by `c`. -/
@[simp]
theorem catCenterAlgEquiv_symm_app_self (hP : IsSeparator P)
    (c : Subalgebra.center R (End P)) :
    ((catCenterAlgEquiv R hP).symm c).app P = (c : End P).asHom := by
  rw [← CatCenter.appAlgHom_asHom (R := R), ← coe_catCenterAlgEquiv_apply R hP,
    AlgEquiv.apply_symm_apply]

/-- The action on an object `X` of the central endomorphism given by `c` is characterized by its
composites with the morphisms `f` from the separator: these are the composites of `c` with `f`. -/
@[reassoc]
theorem comp_catCenterAlgEquiv_symm_app (hP : IsSeparator P) (c : Subalgebra.center R (End P))
    {X : C} (f : P ⟶ X) :
    f ≫ ((catCenterAlgEquiv R hP).symm c).app X = (c : End P).asHom ≫ f := by
  rw [CatCenter.naturality, catCenterAlgEquiv_symm_app_self]

end Linear

/-- **The centre of a Grothendieck abelian category is the centre of the endomorphism ring of a
separator.** This is `catCenterAlgEquiv` for the linear structure over `ℤ`. -/
noncomputable def catCenterRingEquiv (hP : IsSeparator P) :
    CatCenter C ≃+* Subring.center (End P) :=
  (catCenterAlgEquiv ℤ hP).toRingEquiv.trans
    (RingEquiv.subringCongr (Subalgebra.center_toSubring ℤ (End P)))

@[simp]
theorem coe_catCenterRingEquiv_apply_asHom (hP : IsSeparator P) (z : CatCenter C) :
    (catCenterRingEquiv hP z : End P).asHom = z.app P := by
  rw [catCenterRingEquiv, RingEquiv.trans_apply, RingEquiv.coe_subringCongr_apply,
    AlgEquiv.coe_toRingEquiv, coe_catCenterAlgEquiv_apply, CatCenter.appAlgHom_asHom]

/-- The central endomorphism given by `c` acts on the separator by `c`. -/
@[simp]
theorem catCenterRingEquiv_symm_app_self (hP : IsSeparator P) (c : Subring.center (End P)) :
    ((catCenterRingEquiv hP).symm c).app P = (c : End P).asHom := by
  rw [← coe_catCenterRingEquiv_apply_asHom hP, RingEquiv.apply_symm_apply]

/-- The action on an object `X` of the central endomorphism given by `c` is characterized by its
composites with the morphisms `f` from the separator: these are the composites of `c` with `f`. -/
@[reassoc]
theorem comp_catCenterRingEquiv_symm_app (hP : IsSeparator P) (c : Subring.center (End P))
    {X : C} (f : P ⟶ X) :
    f ≫ ((catCenterRingEquiv hP).symm c).app X = (c : End P).asHom ≫ f := by
  rw [CatCenter.naturality, catCenterRingEquiv_symm_app_self]

end IsGrothendieckAbelian

end CategoryTheory
