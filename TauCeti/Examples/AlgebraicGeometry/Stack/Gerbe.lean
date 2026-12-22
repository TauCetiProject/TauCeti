/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Classifying
public import TauCeti.AlgebraicGeometry.Stack.Gerbe

/-!
# Classifying stacks and the affine line as gerbes

* For an fppf sheaf of groups `G` on schemes, the classifying stack `BG` is a gerbe over the
  terminal stack `Spec ℤ` (`isGerbeOver_terminal_classifyingStack`).
* If `G` is not trivial, no morphism from an fppf sheaf to `BG`, in particular not the morphism
  from `Spec ℤ` given by the trivial torsor, makes its source a gerbe over `BG`
  (`not_isGerbeOver_classifyingStack`): the automorphisms of the trivial torsor do not lift.
* The affine line over a field is a gerbe over some algebraic space, namely itself, and it does not
  satisfy the condition `Pseudofunctor.IsGerbe` of being a gerbe over `Spec ℤ`: the points `0` and
  `1` are not fppf-locally isomorphic (`isGerbeOverSomeSpace_and_not_isGerbe_affineLine`).
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Bicategory
open scoped Polynomial Pseudofunctor.StrongTrans

universe u

namespace TauCeti.GerbeExample

open TauCeti.AlgebraicGeometry StackInGroupoids

section Classifying

variable (G : Sheaf Scheme.fppfTopology.{u} GrpCat.{u})

/-- The classifying stack `BG` of an fppf sheaf of groups on schemes. -/
def classifyingStack : StackInGroupoids.{u} where
  toSchPseudofunctor := Stack.classifying Scheme.fppfTopology G
  isGroupoid _ := inferInstance
  isStack := Stack.isStack_stackification _ _ fun _ _ hR ↦
    Precoverage.exists_ofArrows_le_of_mem_toGrothendieck _ hR

/-- The classifying stack `BG` is a gerbe over the terminal stack `Spec ℤ`. -/
theorem isGerbeOver_terminal_classifyingStack :
    Hom.IsGerbeOver (X := classifyingStack G) (Y := terminal)
      (Stack.terminal.lift.{u + 1, u} (classifyingStack G).toSchPseudofunctor) :=
  Stack.classifying.isRelativeGerbe_terminal_lift Scheme.fppfTopology G

/-- If `G` has a nontrivial section over some scheme, then no morphism `p : F ⟶ BG` from an fppf
sheaf is a gerbe. -/
theorem not_isGerbeOver_classifyingStack {T : Scheme.{u}} [Nontrivial (G.obj.obj (op T))]
    {F : Sheaf Scheme.fppfTopology.{u} (Type u)} (p : (ofSheaf F).Hom (classifyingStack G)) :
    ¬ p.IsGerbeOver := by
  intro hp
  -- The sections of `G` over `T` are endomorphisms of an object `x` of the prestack of the action
  -- groupoid, on which the functor to the fibre of `BG` over `T` is faithful.
  let A := (Sheaf.MulActionSheaf.point G).actionGroupoid
  let x : (CategoryTheory.GroupoidObject.toPseudofunctor.{u + 1} A).obj (.mk (op T)) :=
    ⟨PUnit.unit⟩
  have hBG := hp.subsingleton_hom (((Stack.quotient.unit _ A).app (.mk (op T))).toFunctor.obj x)
    (((Stack.quotient.unit _ A).app (.mk (op T))).toFunctor.obj x)
  have hx : Subsingleton (x ⟶ x) :=
    ⟨fun _ _ ↦ ((Stack.quotient.unit _ A).app (.mk (op T))).toFunctor.map_injective
      (hBG.elim _ _)⟩
  let e := Sheaf.MulActionSheaf.actionGroupoid.homEquiv x x
  exact not_subsingleton (G.obj.obj (op T)) ⟨fun g g' ↦ congrArg Subtype.val
    (e.symm.injective (a₁ := ⟨g, rfl⟩) (a₂ := ⟨g', rfl⟩) (hx.elim _ _))⟩

end Classifying

/-- The affine line over a field `k` is a gerbe over an algebraic space, itself, and is not a gerbe
over `Spec ℤ`, since it has two distinct points over `Spec k`. -/
theorem isGerbeOverSomeSpace_and_not_isGerbe_affineLine (k : Type u) [Field k] :
    (ofScheme (Spec (.of k[X]))).IsGerbeOverSomeSpace ∧
      ¬ (ofScheme (Spec (.of k[X]))).toSchPseudofunctor.IsGerbe Scheme.fppfTopology := by
  refine ⟨isGerbeOverSomeSpace_ofSheaf (Spaces.IsAlgebraicSpace.yoneda_obj _), fun h ↦ ?_⟩
  have hsub : Subsingleton (Spec (.of k) ⟶ Spec (.of k[X])) :=
    ((isGerbe_ofSheaf_iff _).1 h (Spec (.of k))).2
  have h01 := Spec.map_injective (Subsingleton.elim
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))))
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : k)))))
  have := congrArg (fun φ : CommRingCat.of k[X] ⟶ CommRingCat.of k ↦ φ.hom Polynomial.X) h01
  simp at this

end TauCeti.GerbeExample
