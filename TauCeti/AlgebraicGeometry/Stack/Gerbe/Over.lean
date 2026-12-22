/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import TauCeti.AlgebraicGeometry.Stack.Pi
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Composition
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Descent
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Faithful

/-!
# Gerbes over a stack in groupoids

A morphism `p : X ⟶ Y` of stacks in groupoids over schemes makes `X` a *gerbe over* `Y` if every
object of `Y` lifts fppf-locally to `X` up to isomorphism, and every isomorphism `p x ≅ p x'` lifts
fppf-locally to an isomorphism between `x` and `x'` (Stacks, Definition 101.28.1). This is
`CategoryTheory.Pseudofunctor.StrongTrans.IsRelativeGerbe` for the fppf topology.

Gerbes are stable under base change and composition, descend along locally essentially surjective
base changes, and depend on `X` and `Y` only up to equivalence. A gerbe over `Y` which is faithful
on fibres is an equivalence. In particular an fppf sheaf `F` is a gerbe over `Y` only through an
equivalence, and then the objects of `Y` have no nontrivial automorphisms
(`StackInGroupoids.Hom.IsGerbeOver.subsingleton_aut`). For instance, the morphism from the base to
the classifying stack of a nontrivial group is not a gerbe.

Being a gerbe over some stack is weaker than the condition
`CategoryTheory.Pseudofunctor.IsGerbe` for the fppf topology, which is being a gerbe over the
terminal stack (`StackInGroupoids.isGerbe_iff_isGerbeOver_terminal`). An fppf sheaf satisfies the
latter only if it is terminal (`StackInGroupoids.isGerbe_ofSheaf_iff`).

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsGerbeOver`: the morphism makes its source a
  gerbe over its target.
* `StackInGroupoids.Hom.IsGerbeOver.comp`, `StackInGroupoids.twoFiberProduct.isGerbeOver_fst`:
  composition and base change.
* `StackInGroupoids.twoFiberProduct.isGerbeOver_of_fst`: descent along locally essentially
  surjective morphisms.
* `StackInGroupoids.Hom.IsFiberwiseEquiv.isGerbeOver_vcomp_iff_right`,
  `StackInGroupoids.Hom.IsFiberwiseEquiv.isGerbeOver_vcomp_iff_left`: invariance under equivalences
  of the source and of the target.
* `StackInGroupoids.Hom.IsGerbeOver.isFiberwiseEquiv`: a faithful gerbe is an equivalence.

## References

* Stacks Project, Morphisms of Stacks, Definition 101.28.1 and Lemmas 101.28.3 to 101.28.5
* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

variable {X Y Z : StackInGroupoids.{u}}

namespace Hom

/-- A morphism `p : X ⟶ Y` of stacks in groupoids makes `X` a *gerbe over* `Y` if it is a relative
gerbe for the fppf topology: every object of `Y` lifts fppf-locally to `X` up to isomorphism, and
every isomorphism between the images of two objects of `X` lifts fppf-locally (Stacks, Definition
101.28.1). -/
abbrev IsGerbeOver (p : Hom X Y) : Prop :=
  p.IsRelativeGerbe Scheme.fppfTopology

/-- Being a gerbe is invariant under 2-isomorphism of morphisms. -/
theorem IsGerbeOver.of_iso {p q : Hom X Y} (hp : p.IsGerbeOver)
    (e : Iso (C := X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) p q) : q.IsGerbeOver :=
  have := hp
  Pseudofunctor.StrongTrans.isRelativeGerbe_of_iso e

/-- A fiberwise equivalence is a gerbe. -/
theorem IsFiberwiseEquiv.isGerbeOver {p : Hom X Y} (hp : p.IsFiberwiseEquiv) : p.IsGerbeOver :=
  Pseudofunctor.StrongTrans.isRelativeGerbe_of_isEquivalence p ((isFiberwiseEquiv_iff p).1 hp)

/-- A stack in groupoids is a gerbe over itself. -/
theorem isGerbeOver_id (X : StackInGroupoids.{u}) :
    IsGerbeOver (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :=
  (isFiberwiseEquiv_id X).isGerbeOver

/-- **Composition.** A gerbe over a gerbe is a gerbe (Stacks, Lemma 101.28.4). -/
theorem IsGerbeOver.comp {p : Hom X Y} {q : Hom Y Z} (hp : p.IsGerbeOver) (hq : q.IsGerbeOver) :
    IsGerbeOver (Pseudofunctor.StrongTrans.vcomp p q) :=
  have := hp
  have := hq
  Pseudofunctor.StrongTrans.isRelativeGerbe_comp p q

/-- Being a gerbe over `Z` is invariant under equivalences of the source. -/
theorem IsFiberwiseEquiv.isGerbeOver_vcomp_iff_right {e : Hom X Y} (he : e.IsFiberwiseEquiv)
    (p : Hom Y Z) :
    IsGerbeOver (Pseudofunctor.StrongTrans.vcomp e p) ↔ p.IsGerbeOver := by
  refine ⟨fun h ↦ ?_, fun h ↦ he.isGerbeOver.comp h⟩
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (e.app S).toFunctor.IsEquivalence :=
    (isFiberwiseEquiv_iff e).1 he S.as.unop
  -- `p` is the composite of an inverse of `e` with `e ≫ p`.
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence e
  have hinv : IsFiberwiseEquiv (X := Y) (Y := X) E.inv := (isFiberwiseEquiv_iff _).2 fun T ↦ by
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app, Functor.toCatHom_toFunctor]
    infer_instance
  exact (hinv.isGerbeOver.comp h).of_iso
    ((α_ E.inv e p).symm ≪≫ whiskerRightIso E.counit p ≪≫
      leftUnitor (a := Y.toSchPseudofunctor) p)

/-- Being a gerbe is invariant under equivalences of the target. -/
theorem IsFiberwiseEquiv.isGerbeOver_vcomp_iff_left {e : Hom Y Z} (he : e.IsFiberwiseEquiv)
    (p : Hom X Y) :
    IsGerbeOver (Pseudofunctor.StrongTrans.vcomp p e) ↔ p.IsGerbeOver :=
  ⟨fun h ↦
    have : (p ≫ e : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor).IsRelativeGerbe
        Scheme.fppfTopology := h
    Pseudofunctor.StrongTrans.isRelativeGerbe_of_comp p e fun T ↦
      have := (isFiberwiseEquiv_iff e).1 he T
      .ofFullyFaithful _,
    fun h ↦ h.comp he.isGerbeOver⟩

/-- **A faithful gerbe is an equivalence.** If `p : X ⟶ Y` is a gerbe which is faithful on fibres,
then `p` is a fiberwise equivalence. -/
theorem IsGerbeOver.isFiberwiseEquiv {p : Hom X Y} (hp : p.IsGerbeOver)
    (hf : ∀ T : Scheme.{u}, (p.app (.mk (op T))).toFunctor.Faithful) : p.IsFiberwiseEquiv :=
  have := hp
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (p.app S).toFunctor.Faithful := hf S.as.unop
  (isFiberwiseEquiv_iff p).2
    (Pseudofunctor.StrongTrans.isEquivalence_of_isRelativeGerbe p Scheme.fppfTopology)

/-- A morphism of stacks in groupoids is a fiberwise equivalence exactly when it is a gerbe which
is faithful on fibres. -/
theorem isFiberwiseEquiv_iff_isGerbeOver_and_faithful (p : Hom X Y) :
    p.IsFiberwiseEquiv ↔
      p.IsGerbeOver ∧ ∀ T : Scheme.{u}, (p.app (.mk (op T))).toFunctor.Faithful :=
  ⟨fun h ↦ ⟨h.isGerbeOver, fun T ↦ have := (isFiberwiseEquiv_iff p).1 h T; inferInstance⟩,
    fun h ↦ h.1.isFiberwiseEquiv h.2⟩

section Sheaf

variable {F : Sheaf Scheme.fppfTopology.{u} (Type u)} (p : Hom (ofSheaf F) Y)

/-- An fppf sheaf, for instance a scheme or an algebraic space, is a gerbe over a stack in
groupoids only through an equivalence. -/
theorem isGerbeOver_iff_isFiberwiseEquiv : p.IsGerbeOver ↔ p.IsFiberwiseEquiv :=
  ⟨fun h ↦ h.isFiberwiseEquiv fun _ ↦ ⟨fun _ ↦ Subsingleton.elim _ _⟩,
    IsFiberwiseEquiv.isGerbeOver⟩

/-- If an fppf sheaf is a gerbe over a stack in groupoids `Y`, there is at most one morphism between
two objects of `Y` over a scheme. -/
theorem IsGerbeOver.subsingleton_hom {p : Hom (ofSheaf F) Y} (hp : p.IsGerbeOver) {T : Scheme.{u}}
    (y y' : Y.toSchPseudofunctor.obj (.mk (op T))) : Subsingleton (y ⟶ y') := by
  have := (isFiberwiseEquiv_iff p).1 ((isGerbeOver_iff_isFiberwiseEquiv p).1 hp) T
  let E := (p.app (.mk (op T))).toFunctor.asEquivalence
  exact ⟨fun _ _ ↦ E.inverse.map_injective (Subsingleton.elim _ _)⟩

/-- If an fppf sheaf is a gerbe over a stack in groupoids `Y`, the objects of `Y` have no nontrivial
automorphisms. So the morphism from the base to the classifying stack of a nontrivial group is not
a gerbe. -/
theorem IsGerbeOver.subsingleton_aut {p : Hom (ofSheaf F) Y} (hp : p.IsGerbeOver) {T : Scheme.{u}}
    (y : Y.toSchPseudofunctor.obj (.mk (op T))) : Subsingleton (Aut y) :=
  have := hp.subsingleton_hom y y
  ⟨fun _ _ ↦ Aut.ext (Iso.ext (Subsingleton.elim _ _))⟩

end Sheaf

end Hom

/-! ### Base change and descent -/

namespace twoFiberProduct

variable (f : Hom X Z) (g : Hom Y Z)

/-- **Base change.** If `X` is a gerbe over `Z`, then `X ×_Z Y` is a gerbe over `Y`. -/
theorem isGerbeOver_snd (hf : f.IsGerbeOver) :
    Hom.IsGerbeOver (X := twoFiberProduct f g) (Stack.twoFiberProduct.snd.{u + 1, u} f g) :=
  have := hf
  Pseudofunctor.StrongTrans.isRelativeGerbe_twoFiberProduct_snd f g

/-- The swap `X ×_Z Y ⟶ Y ×_Z X` is a fiberwise equivalence. -/
private lemma isFiberwiseEquiv_swap :
    Hom.IsFiberwiseEquiv (X := twoFiberProduct f g) (Y := twoFiberProduct g f)
      (Stack.twoFiberProduct.swap.{u + 1, u} f g) :=
  (Hom.isFiberwiseEquiv_iff _).2 fun T ↦
    Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} f g (.mk (op T))

/-- **Base change.** If `Y` is a gerbe over `Z`, then `X ×_Z Y` is a gerbe over `X` (Stacks, Lemma
101.28.3). -/
theorem isGerbeOver_fst (hg : g.IsGerbeOver) :
    Hom.IsGerbeOver (X := twoFiberProduct f g) (Stack.twoFiberProduct.fst.{u + 1, u} f g) :=
  ((isFiberwiseEquiv_swap f g).isGerbeOver.comp (isGerbeOver_snd g f hg)).of_iso
    (Stack.twoFiberProduct.swapCompSnd.{u + 1, u} f g)

/-- **Descent.** If `X ×_Z Y` is a gerbe over `X` and `X ⟶ Z` is fppf-locally essentially
surjective, then `Y` is a gerbe over `Z` (compare Stacks, Lemma 101.28.5). -/
theorem isGerbeOver_of_fst [f.IsLocallyEssSurj Scheme.fppfTopology]
    (h : Hom.IsGerbeOver (X := twoFiberProduct f g)
      (Stack.twoFiberProduct.fst.{u + 1, u} f g)) : g.IsGerbeOver :=
  have : (Stack.twoFiberProduct.snd.{u + 1, u} g f).IsRelativeGerbe Scheme.fppfTopology :=
    ((isFiberwiseEquiv_swap g f).isGerbeOver.comp h).of_iso
      (Stack.twoFiberProduct.swapCompFst.{u + 1, u} g f)
  Pseudofunctor.StrongTrans.isRelativeGerbe_of_twoFiberProduct_snd g f

end twoFiberProduct

/-! ### Gerbes over the terminal stack -/

/-- A stack in groupoids is a gerbe on the big fppf site of all schemes, in the sense of
`Pseudofunctor.IsGerbe`, exactly when it is a gerbe over the terminal stack `Spec ℤ`. -/
theorem isGerbe_iff_isGerbeOver_terminal (X : StackInGroupoids.{u}) :
    X.toSchPseudofunctor.IsGerbe Scheme.fppfTopology ↔
      Hom.IsGerbeOver (X := X) (Y := terminal)
        (Stack.terminal.lift.{u + 1, u} X.toSchPseudofunctor) :=
  (Pseudofunctor.isRelativeGerbe_terminal_lift_iff X.toSchPseudofunctor _).symm

/-- An fppf sheaf `F` satisfies the condition `Pseudofunctor.IsGerbe` exactly when it has one
section over every scheme. -/
theorem isGerbe_ofSheaf_iff (F : Sheaf Scheme.fppfTopology.{u} (Type u)) :
    (ofSheaf F).toSchPseudofunctor.IsGerbe Scheme.fppfTopology ↔
      ∀ T : Scheme.{u}, Nonempty (F.obj.obj (op T)) ∧ Subsingleton (F.obj.obj (op T)) := by
  refine (isGerbe_iff_isGerbeOver_terminal _).trans
    ((Hom.isGerbeOver_iff_isFiberwiseEquiv (Y := terminal) _).trans ?_)
  refine ⟨fun h T ↦ ?_, fun h ↦ terminal.isFiberwiseEquiv_lift _ (fun T ↦ ?_) (fun T ↦ ?_)
    fun T x y ↦ ?_⟩
  · let π := ((Stack.terminal.lift.{u + 1, u} (ofSheaf F).toSchPseudofunctor).app
      (.mk (op T))).toFunctor
    have : π.IsEquivalence := (Hom.isFiberwiseEquiv_iff _).1 h T
    let E := π.asEquivalence
    refine ⟨⟨ofSheaf.objEquiv F T (E.inverse.obj default)⟩, ⟨fun s t ↦ ?_⟩⟩
    exact (ofSheaf.objEquiv F T).symm.injective (IsDiscrete.eq_of_hom
      (E.functor.preimage (eqToHom (Subsingleton.elim _ _))))
  · have := (h T).1
    exact ⟨(ofSheaf.objEquiv F T).symm (Classical.arbitrary _)⟩
  · exact fun _ _ ↦ inferInstance
  · have := (h T).2
    exact ⟨eqToHom ((ofSheaf.objEquiv F T).injective (Subsingleton.elim _ _))⟩

end TauCeti.AlgebraicGeometry.StackInGroupoids
