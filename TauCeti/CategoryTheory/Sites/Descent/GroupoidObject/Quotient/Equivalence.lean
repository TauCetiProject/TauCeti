/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Cocycle
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import TauCeti.CategoryTheory.Sites.Descent.Pi
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.IsStack

/-!
# Quotient stacks which are sheaves or points

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets. This file treats the two
extreme cases of the quotient stack `[X/R]`.

* If all arrows of `G` are identities and `X` is a sheaf, then the projection `X ⟶ [X/R]` is an
  equivalence (`TauCeti.Stack.quotient.isEquivalence_π_app`). For example, the quotient stack of
  the action of a trivial group on `X` is `X`.
* If there is exactly one arrow of `G` between any two sections of `X`, `X` locally has sections
  and `[X/R]` is a stack, then `[X/R]` is the terminal stack
  (`TauCeti.Stack.quotient.isEquivalence_terminal_lift_app`).
  Over an object at which `X` has a section this needs no stack condition
  (`TauCeti.Stack.quotient.isEquivalence_terminal_lift_app_of_nonempty`).
  For example, the quotient stack of the action of a group on itself by translation is a point.
-/

public section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

namespace TauCeti.Stack.quotient

open Stackification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  (G : GroupoidObject.{w} C) [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J]

/-- **The quotient by a groupoid with only identity arrows.** If every arrow of `G` is an identity
and `X` is a sheaf, then the projection `X ⟶ [X/R]` is an equivalence on fibres. -/
theorem isEquivalence_π_app (hX : Presieve.IsSheaf J G.X)
    (hG : ∀ ⦃U : Cᵒᵖ⦄ (r : G.R.obj U), r = G.e.app U (G.s.app U r)) (U : C) :
    ((π J G).app (.mk (op U))).toFunctor.IsEquivalence :=
  have : (ofPresheaf.{max (w + 1) u v} G.X).IsStack J := (isStack_ofPresheaf_iff _ _).2 hX
  -- By definition (`π_def`), `π J G` is `ofObjects G ≫ unit J G`, whose value at `V` is the
  -- functor `ofObjectsFunctor G (.mk (op V))` followed by `Obj.toObjFunctor J _ V`. The composite
  -- of the two fully faithful functors below is therefore accepted for `(π J G).app (.mk (op V))`.
  StrongTrans.isEquivalence_of_isLocallyEssSurj (J := J) (π J G) (fun V ↦
    Functor.FullyFaithful.comp (G := Obj.toObjFunctor J (toPseudofunctor.{max (w + 1) u v} G) V)
      (F := ofObjectsFunctor G (.mk (op V)))
      { preimage φ := ofPresheaf.homMk
          (φ.s_arr.symm.trans ((G.t_e _).symm.trans ((congrArg _ (hG φ.arr).symm).trans φ.t_arr)))
        map_preimage φ := Fiber.hom_ext ((ofObjectsFunctor_map_arr _).trans
          ((congrArg _ φ.s_arr.symm).trans (hG φ.arr).symm))
        preimage_map _ := Subsingleton.elim (α := (_ : (ofPresheaf G.X).obj (.mk (op V))) ⟶ _) _ _ }
      (Obj.fullyFaithfulToObjFunctor J _ V)) U

section SimplyTransitive

variable {G}
  (hG : ∀ ⦃U : Cᵒᵖ⦄ (x y : G.X.obj U), ∃! r : G.R.obj U, G.s.app U r = x ∧ G.t.app U r = y)
  {U : C} (A B : Obj.{w} J (toPseudofunctor.{max (w + 1) u v} G) U)

include hG in
omit [HasPullbacks C] [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J] in
private lemma arrow_unique {U : Cᵒᵖ} {r r' : G.R.obj U} (hs : G.s.app U r = G.s.app U r')
    (ht : G.t.app U r = G.t.app U r') : r = r' :=
  (hG _ _).unique ⟨hs, ht⟩ ⟨rfl, rfl⟩

include hG in
/-- If there is exactly one arrow of `G` between any two sections of `X`, then there is exactly one
morphism between any two objects of the quotient stack. -/
theorem nonempty_unique_hom : Nonempty (Unique (A ⟶ B)) := ⟨{
  default := homOfArrow (fun _ i j a b _ ↦
      (hG (G.X.map a.op (sec A i)) (G.X.map b.op (sec B j))).choose)
    (fun _ _ _ _ _ _ ↦ (hG _ _).choose_spec.1.1)
    (fun _ _ _ _ _ _ ↦ (hG _ _).choose_spec.1.2)
    (fun _ _ _ _ _ _ _ _ ↦ arrow_unique hG
      (by rw [NatTrans.naturality_apply, (hG _ _).choose_spec.1.1, (hG _ _).choose_spec.1.1]; simp)
      (by rw [NatTrans.naturality_apply, (hG _ _).choose_spec.1.2, (hG _ _).choose_spec.1.2]; simp))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ arrow_unique hG
      (by rw [G.s_c, G.s_c, (hG _ _).choose_spec.1.1, s_transition])
      (by rw [G.t_c, G.t_c, (hG _ _).choose_spec.1.2, t_transition]))
  uniq φ := hom_ext_arrow fun T i j a b h ↦ arrow_unique hG
    ((s_arrow φ a b h).trans (s_arrow _ a b h).symm)
    ((t_arrow φ a b h).trans (t_arrow _ a b h).symm) }⟩

end SimplyTransitive

variable (hG : ∀ ⦃U : Cᵒᵖ⦄ (x y : G.X.obj U), ∃! r : G.R.obj U, G.s.app U r = x ∧ G.t.app U r = y)

/-- If there is exactly one arrow of `G` between any two sections of `X`, then the projection of
`[X/R]` to the terminal pseudofunctor is fully faithful on fibres. -/
private noncomputable def fullyFaithfulTerminalLiftApp (U : C) :
    ((terminal.lift (quotient J G)).app (.mk (op U))).toFunctor.FullyFaithful where
  preimage {A B} _ := (nonempty_unique_hom J hG A B).some.default
  map_preimage _ := Subsingleton.elim _ _
  preimage_map {A B} φ := ((nonempty_unique_hom J hG A B).some.uniq φ).symm

include hG in
/-- **The quotient by a simply transitive groupoid is a point over an object with a section.** If
there is exactly one arrow of `G` between any two sections of `X`, and `X` has a section over `U`,
then the projection of `[X/R]` to the terminal pseudofunctor is an equivalence on fibres over `U`.
-/
theorem isEquivalence_terminal_lift_app_of_nonempty (U : C) (hU : Nonempty (G.X.obj (op U))) :
    ((terminal.lift (quotient J G)).app (.mk (op U))).toFunctor.IsEquivalence where
  faithful := (fullyFaithfulTerminalLiftApp J G hG U).faithful
  full := (fullyFaithfulTerminalLiftApp J G hG U).full
  essSurj := ⟨fun _ ↦ ⟨(Obj.toObjFunctor.{w} J (toPseudofunctor G) U).obj
    (⟨hU.some⟩ : Fiber.{max (w + 1) u v} G (op U)), ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩

include hG in
/-- **The quotient by a simply transitive groupoid is a point.** If there is exactly one arrow of
`G` between any two sections of `X`, if `X` locally has sections and if `[X/R]` is a stack, then the
projection of `[X/R]` to the terminal pseudofunctor is an equivalence on fibres. -/
theorem isEquivalence_terminal_lift_app [(quotient J G).IsStack J]
    (hX : ∀ U : C, ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → Nonempty (G.X.obj (op V))) (U : C) :
    ((terminal.lift (quotient J G)).app (.mk (op U))).toFunctor.IsEquivalence :=
  have : (terminal.lift (quotient J G)).IsLocallyEssSurj J := ⟨fun {V} _ ↦ by
    obtain ⟨S, hS, h⟩ := hX V
    exact ⟨S, hS, fun W f hf ↦ ⟨(Obj.toObjFunctor.{w} J (toPseudofunctor G) W).obj
      (⟨(h f hf).some⟩ : Fiber.{max (w + 1) u v} G (op W)),
      ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩⟩
  StrongTrans.isEquivalence_of_isLocallyEssSurj (J := J) _ (fullyFaithfulTerminalLiftApp J G hG) U

end TauCeti.Stack.quotient

end
