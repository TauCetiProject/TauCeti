/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.AlgebraicGeometry.Stack.Stackification
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying

/-!
# `BH ⟶ BG` is not a relative gerbe for a proper subgroup `H` of `G`

For a topological group `G` and a scheme `S`, the continuous maps `T ↦ C(T, G)` form a sheaf of
groups on the big fppf site of `S`; for a discrete group `G` it is the constant group with value
`G`. A continuous homomorphism `φ : H →ₜ* G` induces a morphism `BH ⟶ BG` of the classifying
stacks, which is locally essentially surjective. If it is a relative gerbe and `S` is nonempty,
then `φ` is surjective (`surjective_of_isRelativeGerbe_map`): a constant section of `G` lifts to
`H` over some nonempty scheme.

In particular, over an algebraically closed field and for a proper subgroup `H` of a finite
group `G`, the morphism `BH ⟶ BG` of classifying stacks of constant groups is locally essentially
surjective but not a relative gerbe. So local liftability of isomorphisms, the second condition in
the definition of a relative gerbe, does not follow from the first.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.ClassifyingSubgroupExample

/-- The presheaf of groups `T ↦ C(T, G)` on schemes, for a topological group `G`. -/
@[expose] def continuousMapPresheafGrp (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : Scheme.{u}ᵒᵖ ⥤ GrpCat.{u} where
  obj T := .of C(T.unop, G)
  map f := GrpCat.ofHom (ContinuousMap.compMonoidHom' f.unop.base.hom)

/-- The sheaf of groups `T ↦ C(T, G)` on the big fppf site of a scheme `S`, for a topological
group `G`. If `G` is discrete, this is the constant group with value `G`. -/
@[expose] def continuousMapGroup (S : Scheme.{u}) (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u} :=
  Sheaf.over
    ⟨continuousMapPresheafGrp G,
      Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat)
        (Presheaf.IsSheaf.of_le Scheme.fppfTopology_le_fpqcTopology
          (isSheaf_fpqcTopology_continuousMapPresheaf G))⟩ S

variable (S : Scheme.{u}) {H G : Type u} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- The morphism of sheaves of groups `C(-, H) ⟶ C(-, G)` given by composition with a continuous
homomorphism `φ : H →ₜ* G`. -/
@[expose] def continuousMapGroupMap (φ : H →ₜ* G) :
    continuousMapGroup S H ⟶ continuousMapGroup S G :=
  ⟨{ app T := GrpCat.ofHom
      (MonoidHom.compLeftContinuous T.unop.left (φ : H →* G) φ.continuous_toFun) }⟩

/-- If the morphism `BH ⟶ BG` induced by a continuous homomorphism `φ : H →ₜ* G` of topological
groups on the big fppf site of a nonempty scheme is a relative gerbe, then `φ` is surjective. -/
theorem surjective_of_isRelativeGerbe_map [Nonempty S] (φ : H →ₜ* G)
    [(Stack.classifying.map _ (continuousMapGroupMap S φ)).IsRelativeGerbe
      (Scheme.fppfTopology.over S)] : Function.Surjective φ := by
  intro g
  have hφ := Stack.classifying.isLocallySurjective_of_isRelativeGerbe_map _
    (continuousMapGroupMap S φ)
  have hR := hφ.imageSieve_mem (U := Over.mk (𝟙 S)) (ContinuousMap.const S g)
  -- Some nonempty member `f : T ⟶ S` of a covering family lies in the sieve of local lifts.
  rw [GrothendieckTopology.mem_over_iff] at hR
  have : Scheme.fppfPrecoverage.HasIsos := ⟨fun f _ ↦ f.singleton_mem_fppfPrecoverage⟩
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
  obtain ⟨R, ⟨hsurj, -⟩, hRS⟩ := hR
  obtain ⟨_, _, hf, y, -⟩ := hsurj (Classical.arbitrary S)
  cases hf with
  | @of T f hf =>
  obtain ⟨t, ht⟩ := (Sieve.overEquiv_iff _ f).1 (hRS T f hf)
  let t' : C(T, H) := t
  exact ⟨t' y, congrArg (fun a : C(T, G) ↦ a y) ht⟩

/-- The inclusion of a subgroup of a topological group, as a continuous homomorphism. -/
abbrev subtype (H : Subgroup G) : H →ₜ* G :=
  ⟨H.subtype, continuous_subtypeVal⟩

/-- **`BH ⟶ BG` is not a relative gerbe for a proper subgroup `H` of `G`**, over any nonempty
scheme. -/
theorem not_isRelativeGerbe_map_subtype [Nonempty S] {H : Subgroup G} (hH : H ≠ ⊤) :
    ¬ (Stack.classifying.map _ (continuousMapGroupMap S (subtype H))).IsRelativeGerbe
      (Scheme.fppfTopology.over S) :=
  fun _ ↦ hH <| H.range_subtype.symm.trans <| MonoidHom.range_eq_top.2 <|
    surjective_of_isRelativeGerbe_map S (subtype H)

/-- Over an algebraically closed field, for a proper subgroup `H` of a finite group `G`, the
morphism `BH ⟶ BG` of classifying stacks of constant groups is locally essentially surjective and
is not a relative gerbe. -/
example (k : Type u) [Field k] [IsAlgClosed k] [Finite G] [DiscreteTopology G] (H : Subgroup G)
    (hH : H ≠ ⊤) :
    (Stack.classifying.map _ (continuousMapGroupMap (Spec (.of k)) (subtype H))).IsLocallyEssSurj
        (Scheme.fppfTopology.over _) ∧
      ¬ (Stack.classifying.map _ (continuousMapGroupMap (Spec (.of k)) (subtype H))).IsRelativeGerbe
        (Scheme.fppfTopology.over _) :=
  ⟨inferInstance, not_isRelativeGerbe_map_subtype _ hH⟩

/-- The classifying stack of the constant group `G` is a stack on the big fppf site, and a gerbe
over it. -/
example :
    (Stack.classifying _ (continuousMapGroup S G)).IsStack (Scheme.fppfTopology.over S) ∧
      (Stack.terminal.lift (Stack.classifying _ (continuousMapGroup S G))).IsRelativeGerbe
        (Scheme.fppfTopology.over S) :=
  ⟨inferInstance, inferInstance⟩

end TauCeti.ClassifyingSubgroupExample
