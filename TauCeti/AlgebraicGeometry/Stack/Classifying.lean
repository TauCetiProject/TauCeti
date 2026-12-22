/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.ContinuousMapGroup
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.AlgebraicGeometry.Stack.Gerbe.Over
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Classifying stacks

For an fppf sheaf of groups `G` on schemes, the classifying stack `BG` is a stack in groupoids
(`TauCeti.AlgebraicGeometry.StackInGroupoids.classifying`), and it is a gerbe over the terminal
stack `Spec ℤ`.

## Classifying stacks of sheaves of continuous maps to topological groups

For a topological group `G` and a scheme `S`, the continuous maps `T ↦ C(T, G)` form a sheaf of
groups on the big fppf site of `S`; for a discrete group `G` it is the constant group with value
`G`. A continuous homomorphism `φ : H →ₜ* G` induces a morphism `BH ⟶ BG` of the classifying
stacks, which is locally essentially surjective. If it is a relative gerbe and `S` is nonempty,
then `φ` is surjective: a constant section of `G` lifts to `H` over some nonempty scheme.

## Main results

* `TauCeti.AlgebraicGeometry.StackInGroupoids.classifying`: the classifying stack `BG` of an fppf
  sheaf of groups on schemes, a gerbe over the terminal stack
  (`TauCeti.AlgebraicGeometry.StackInGroupoids.classifying.isGerbeOver_terminal_lift`).
* `AlgebraicGeometry.Scheme.surjective_of_isRelativeGerbe_classifying_map`: if `BH ⟶ BG` is a
  relative gerbe over a nonempty scheme, then `H →ₜ* G` is surjective.
* `AlgebraicGeometry.Scheme.not_isRelativeGerbe_classifying_map_subgroupSubtype`: over a nonempty
  scheme `S`, `BH ⟶ BG` is not a relative gerbe for a proper subgroup `H` of `G`.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

open CategoryTheory Opposite
open TauCeti.ContinuousMonoidHom (subgroupSubtype)
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

variable (G : Sheaf Scheme.fppfTopology.{u} GrpCat.{u})

/-- The classifying stack `BG` of an fppf sheaf of groups on schemes. -/
@[expose]
noncomputable def classifying : StackInGroupoids.{u} where
  toSchPseudofunctor := Stack.classifying Scheme.fppfTopology G
  isGroupoid _ := inferInstance
  isStack := Stack.isStack_stackification _ _ fun _ _ hR ↦
    Precoverage.exists_ofArrows_le_of_mem_toGrothendieck _ hR

/-- The classifying stack `BG` is a gerbe over the terminal stack `Spec ℤ`. -/
theorem classifying.isGerbeOver_terminal_lift :
    Hom.IsGerbeOver (X := classifying G) (Y := terminal)
      (Stack.terminal.lift.{u + 1, u} (classifying G).toSchPseudofunctor) :=
  Stack.classifying.isRelativeGerbe_terminal_lift Scheme.fppfTopology G

end TauCeti.AlgebraicGeometry.StackInGroupoids

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u}) {H G : Type u} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- If the morphism `BH ⟶ BG` induced by a continuous homomorphism `φ : H →ₜ* G` of topological
groups on the big fppf site of a nonempty scheme is a relative gerbe, then `φ` is surjective. -/
theorem surjective_of_isRelativeGerbe_classifying_map [Nonempty S] (φ : H →ₜ* G)
    [(TauCeti.Stack.classifying.map _ (Scheme.continuousMapGroupMap S φ)).IsRelativeGerbe
      (Scheme.fppfTopology.over S)] : Function.Surjective φ := by
  intro g
  have hφ := TauCeti.Stack.classifying.isLocallySurjective_of_isRelativeGerbe_map _
    (Scheme.continuousMapGroupMap S φ)
  have hR := hφ.imageSieve_mem (U := Over.mk (𝟙 S)) (ContinuousMap.const S g)
  -- Some nonempty member `f : T ⟶ S` of a covering family lies in the sieve of local lifts.
  rw [GrothendieckTopology.mem_over_iff] at hR
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
  obtain ⟨R, ⟨hsurj, -⟩, hRS⟩ := hR
  obtain ⟨_, _, hf, y, -⟩ := hsurj (Classical.arbitrary S)
  cases hf with
  | @of T f hf =>
  obtain ⟨t, ht⟩ := (Sieve.overEquiv_iff _ f).1 (hRS T f hf)
  -- The sections of `continuousMapGroup S H` over `T` are, by the exposed definition, the
  -- continuous maps `C(T, H)`, so `t` is read as a continuous map, and `ht` as an equality in
  -- `C(T, G)`.
  let t' : C(T, H) := t
  have hy := continuousMapGroupMap_hom_app_apply S φ (op (Over.mk f)) t' y
  exact ⟨t' y, hy.symm.trans (congrArg (fun a : C(T, G) ↦ a y) ht)⟩

/-- **`BH ⟶ BG` is not a relative gerbe for a proper subgroup `H` of `G`**, over any nonempty
scheme. -/
theorem not_isRelativeGerbe_classifying_map_subgroupSubtype [Nonempty S] {H : Subgroup G}
    (hH : H ≠ ⊤) :
    ¬ (TauCeti.Stack.classifying.map _
      (Scheme.continuousMapGroupMap S (subgroupSubtype H))).IsRelativeGerbe
      (Scheme.fppfTopology.over S) :=
  fun _ ↦ hH <| H.range_subtype.symm.trans <| MonoidHom.range_eq_top.2 <|
    surjective_of_isRelativeGerbe_classifying_map S (subgroupSubtype H)

end AlgebraicGeometry.Scheme
