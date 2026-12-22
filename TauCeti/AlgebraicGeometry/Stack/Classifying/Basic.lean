/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.AlgebraicGeometry.Stack.Gerbe.Over
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying

/-!
# Classifying stacks

For an fppf sheaf of groups `G` on schemes, the classifying stack `BG` is a stack in groupoids
(`TauCeti.AlgebraicGeometry.StackInGroupoids.classifying`), and it is a gerbe over the terminal
stack `Spec ℤ`. The fibre of `BG` over a scheme `T` contains the trivial torsor, whose endomorphisms
are the sections of `G` over `T`; so this fibre is not thin if `G` has a nontrivial section
over `T`.

## Main results

* `TauCeti.AlgebraicGeometry.StackInGroupoids.classifying`: the classifying stack `BG` of an fppf
  sheaf of groups on schemes.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.classifying.isGerbeOver_terminal_lift`: `BG` is a
  gerbe over the terminal stack.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.classifying.trivial G T`: the trivial torsor over `T`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.classifying.endTrivialEquiv G T`: its endomorphisms
  are the sections of `G` over `T`; a section `g` corresponds to the image of the arrow of the
  action groupoid given by `g`
  (`TauCeti.AlgebraicGeometry.StackInGroupoids.classifying.endTrivialEquiv_symm_apply_asHom`).
* `TauCeti.AlgebraicGeometry.StackInGroupoids.classifying.not_isThin`: if `G` has a nontrivial
  section over `T`, then the fibre of `BG` over `T` is not thin.

## References

* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry Sheaf.MulActionSheaf

variable (G : Sheaf Scheme.fppfTopology.{u} GrpCat.{u})

/-- The classifying stack `BG` of an fppf sheaf of groups on schemes. -/
@[expose, simps! toSchPseudofunctor]
noncomputable def classifying : StackInGroupoids.{u} where
  toSchPseudofunctor := Stack.classifying Scheme.fppfTopology G
  isGroupoid _ := inferInstance
  isStack := Stack.isStack_stackification _ _ fun _ _ hR ↦
    Precoverage.exists_ofArrows_le_of_mem_toGrothendieck _ hR

namespace classifying

/-- The classifying stack `BG` is a gerbe over the terminal stack `Spec ℤ`. -/
theorem isGerbeOver_terminal_lift :
    Hom.IsGerbeOver (X := classifying G) (Y := terminal)
      (Stack.terminal.lift.{u + 1, u} (classifying G).toSchPseudofunctor) :=
  Stack.classifying.isRelativeGerbe_terminal_lift Scheme.fppfTopology G

/-- The trivial torsor over a scheme `T`, as an object of the fibre of `BG` over `T`. -/
noncomputable abbrev trivial (T : Scheme.{u}) :
    (classifying G).toSchPseudofunctor.obj (.mk (op T)) :=
  Stack.classifying.trivial Scheme.fppfTopology G T

/-- The endomorphisms of the trivial torsor over `T`, with the multiplication `φ * ψ = ψ ≫ φ`, are
the sections of `G` over `T`. -/
noncomputable def endTrivialEquiv (T : Scheme.{u}) :
    End (trivial G T) ≃* G.obj.obj (op T) :=
  Stack.classifying.endTrivialEquiv Scheme.fppfTopology G T

/-- The definition of `endTrivialEquiv`, whose body is not exposed. -/
lemma endTrivialEquiv_def (T : Scheme.{u}) :
    endTrivialEquiv G T = Stack.classifying.endTrivialEquiv Scheme.fppfTopology G T :=
  (rfl)

/-- The image of an endomorphism `φ` of the point in the action groupoid under the projection to
`BG` corresponds to the section of `G` that gives `φ`. -/
@[simp]
lemma endTrivialEquiv_unit_map (T : Scheme.{u})
    (φ : Stack.classifying.pointObj Scheme.fppfTopology G T ⟶
      Stack.classifying.pointObj Scheme.fppfTopology G T) :
    endTrivialEquiv G T (End.of
      (((Stack.quotient.unit Scheme.fppfTopology (point G).actionGroupoid).app
        (.mk (op T))).toFunctor.map φ)) =
      (actionGroupoid.homEquiv (U := op T) (Stack.classifying.pointObj Scheme.fppfTopology G T)
        (Stack.classifying.pointObj Scheme.fppfTopology G T) φ).val :=
  Stack.classifying.endTrivialEquiv_unit_map Scheme.fppfTopology G T φ

/-- The endomorphism of the trivial torsor corresponding to a section `g` of `G` is the image under
the projection to `BG` of the arrow of the action groupoid given by `g`. -/
lemma endTrivialEquiv_symm_apply_asHom (T : Scheme.{u}) (g : G.obj.obj (op T)) :
    ((endTrivialEquiv G T).symm g).asHom =
      ((Stack.quotient.unit Scheme.fppfTopology (point G).actionGroupoid).app
        (.mk (op T))).toFunctor.map
        ((actionGroupoid.homEquiv (U := op T) (Stack.classifying.pointObj Scheme.fppfTopology G T)
          (Stack.classifying.pointObj Scheme.fppfTopology G T)).symm ⟨g, rfl⟩) :=
  Stack.classifying.endTrivialEquiv_symm_apply_asHom Scheme.fppfTopology G T g

/-- Composition of endomorphisms of the trivial torsor corresponds to multiplication in the group,
in the opposite order. -/
@[simp]
lemma endTrivialEquiv_comp (T : Scheme.{u}) (φ ψ : trivial G T ⟶ trivial G T) :
    endTrivialEquiv G T (.of (φ ≫ ψ)) = endTrivialEquiv G T (.of ψ) * endTrivialEquiv G T (.of φ) :=
  map_mul (endTrivialEquiv G T) (.of ψ) (.of φ)

/-- If `G` has a nontrivial section over `T`, then the fibre of `BG` over `T` is not thin. -/
theorem not_isThin (T : Scheme.{u}) [Nontrivial (G.obj.obj (op T))] :
    ¬ Quiver.IsThin ((classifying G).toSchPseudofunctor.obj (.mk (op T))) :=
  Stack.classifying.not_isThin Scheme.fppfTopology G T

end classifying

end TauCeti.AlgebraicGeometry.StackInGroupoids
