/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Galois.Topology
public import TauCeti.CategoryTheory.Aut.Torsor

/-!
# The topology on natural isomorphisms of functors to finite sets

For a functor `F : C ⥤ FintypeCat`, Mathlib topologizes `Aut F` as a subspace of
`∀ X, Aut (F.obj X)`, each factor being discrete (`CategoryTheory.PreGaloisCategory.autEmbedding`).
This file topologizes the natural isomorphisms `F ≅ G` between two such functors in the same way,
as a subspace of `∀ X, (F.obj X ≅ G.obj X)` with discrete factors. The natural families form a
closed subspace (`CategoryTheory.PreGaloisCategory.isoEmbedding_isClosedEmbedding`), so `F ≅ G`
is compact, Hausdorff and totally disconnected. When `F` and `G` are fibre functors of a Galois
category, for instance the geometric fibre functors at two geometric points of a scheme, `F ≅ G`
is the space of paths between the two base points, and its topology is that of a profinite torsor
under the fundamental groups at the two ends.

Composition and inversion of natural isomorphisms are continuous
(`Continuous.isoTrans`, `Continuous.isoSymm`), and so are the bijections `Aut F ≃ (F ≅ F)` in both
directions (`CategoryTheory.PreGaloisCategory.continuous_autAsIso`,
`CategoryTheory.PreGaloisCategory.continuous_autOf`). Hence the actions of `Aut F` by
precomposition and of `Aut G` by postcomposition on `F ≅ G` are continuous.

## Main definitions

* `CategoryTheory.PreGaloisCategory.isoEmbedding F G`: the family of components of a natural
  isomorphism `F ≅ G`.
* `CategoryTheory.PreGaloisCategory.instTopologicalSpaceIso`: the topology on `F ≅ G` induced by
  `isoEmbedding F G`, with discrete factors.

## Main results

* `CategoryTheory.PreGaloisCategory.isoEmbedding_isClosedEmbedding`: `F ≅ G` is a closed subspace
  of `∀ X, (F.obj X ≅ G.obj X)`; hence the instances `CompactSpace (F ≅ G)`, `T2Space (F ≅ G)` and
  `TotallyDisconnectedSpace (F ≅ G)`.
* `CategoryTheory.PreGaloisCategory.continuous_iso_iff`: a map to `F ≅ G` is continuous exactly
  when each of its components is.
* `CategoryTheory.PreGaloisCategory.instContinuousSMulMulOppositeAutIso`: precomposition by
  `Aut F` is continuous.
* `CategoryTheory.PreGaloisCategory.instContinuousSMulAutIso`: postcomposition by `Aut G` is
  continuous.
-/

public section

universe u₁ u₂ w

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u₁} [Category.{u₂} C]

/-- We put the discrete topology on the isomorphisms between two finite types. -/
scoped instance instTopologicalSpaceFintypeCatIso (A B : FintypeCat.{w}) :
    TopologicalSpace (A ≅ B) := ⊥

@[scoped instance]
lemma iso_discreteTopology (A B : FintypeCat.{w}) : DiscreteTopology (A ≅ B) := ⟨rfl⟩

variable (F G H : C ⥤ FintypeCat.{w})

/-- The family of components of a natural isomorphism `F ≅ G` of functors to finite types. -/
def isoEmbedding (γ : F ≅ G) (X : C) : F.obj X ≅ G.obj X :=
  γ.app X

@[simp]
lemma isoEmbedding_apply (γ : F ≅ G) (X : C) : isoEmbedding F G γ X = γ.app X :=
  (rfl)

/-- A natural isomorphism is determined by its components. -/
lemma isoEmbedding_injective : Function.Injective (isoEmbedding F G) := fun _ _ h ↦
  Iso.ext (NatTrans.ext (funext fun X ↦ congrArg Iso.hom (congrFun h X)))

/-- The natural isomorphisms `F ≅ G` carry the topology induced by `isoEmbedding F G`, as a
subspace of `∀ X, (F.obj X ≅ G.obj X)` with discrete factors. -/
instance instTopologicalSpaceIso : TopologicalSpace (F ≅ G) :=
  TopologicalSpace.induced (isoEmbedding F G) inferInstance

/-- The image of `isoEmbedding F G` consists of the natural families of isomorphisms. -/
lemma isoEmbedding_range : Set.range (isoEmbedding F G) =
    ⋂ f : Arrow C, {a | F.map f.hom ≫ (a f.right).hom = (a f.left).hom ≫ G.map f.hom} := by
  ext a
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun ⟨γ, h⟩ i ↦ ?_, fun h ↦ ⟨NatIso.ofComponents a fun {X Y} f ↦ h ⟨X, Y, f⟩, rfl⟩⟩
  subst h
  simp

/-- The image of `isoEmbedding F G` is closed. -/
lemma isClosed_range_isoEmbedding : IsClosed (Set.range (isoEmbedding F G)) := by
  rw [isoEmbedding_range]
  -- Each naturality condition only involves the components at the two ends of the arrow, and
  -- every set of such pairs of components is closed, the components being discrete.
  refine isClosed_iInter fun f ↦ ?_
  let t : Set ((F.obj f.left ≅ G.obj f.left) × (F.obj f.right ≅ G.obj f.right)) :=
    {p | F.map f.hom ≫ p.2.hom = p.1.hom ≫ G.map f.hom}
  exact (isClosed_discrete t).preimage
    ((continuous_apply (A := fun X ↦ F.obj X ≅ G.obj X) f.left).prodMk (continuous_apply f.right))

/-- `F ≅ G` is a closed subspace of `∀ X, (F.obj X ≅ G.obj X)`. -/
lemma isoEmbedding_isClosedEmbedding : Topology.IsClosedEmbedding (isoEmbedding F G) where
  eq_induced := rfl
  injective := isoEmbedding_injective F G
  isClosed_range := isClosed_range_isoEmbedding F G

instance : CompactSpace (F ≅ G) :=
  (isoEmbedding_isClosedEmbedding F G).compactSpace

instance : T2Space (F ≅ G) :=
  T2Space.of_injective_continuous (isoEmbedding_injective F G) continuous_induced_dom

instance : TotallyDisconnectedSpace (F ≅ G) :=
  (isoEmbedding_isClosedEmbedding F G).isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

variable {F G H}

/-- The topology on `F ≅ G` is induced by the family of components. -/
lemma isInducing_isoEmbedding : Topology.IsInducing (isoEmbedding F G) :=
  ⟨rfl⟩

/-- The component at `X` of a natural isomorphism depends continuously on it. -/
@[fun_prop]
lemma continuous_isoApp (X : C) : Continuous fun γ : F ≅ G ↦ γ.app X :=
  (continuous_apply X).comp isInducing_isoEmbedding.continuous

/-- A map to `F ≅ G` is continuous exactly when each of its components is continuous. -/
lemma continuous_iso_iff {Z : Type*} [TopologicalSpace Z] {f : Z → (F ≅ G)} :
    Continuous f ↔ ∀ X, Continuous fun z ↦ (f z).app X :=
  isInducing_isoEmbedding.continuous_iff.trans continuous_pi_iff

/-- The underlying natural isomorphism of an automorphism depends continuously on it. -/
@[fun_prop]
lemma continuous_autAsIso : Continuous (Aut.asIso : Aut F → (F ≅ F)) :=
  continuous_iso_iff.2 fun X ↦
    ((continuous_of_discreteTopology (f := fun σ : Aut (F.obj X) ↦ σ.asIso)).comp
      ((continuous_apply X).comp (autEmbedding_isClosedEmbedding F).continuous)).congr
        fun σ ↦ by simp [autEmbedding_apply]

/-- The automorphism given by a natural isomorphism `F ≅ F` depends continuously on it. -/
@[fun_prop]
lemma continuous_autOf : Continuous (Aut.of : (F ≅ F) → Aut F) := by
  rw [(autEmbedding_isClosedEmbedding F).isInducing.continuous_iff, continuous_pi_iff]
  exact fun X ↦ ((continuous_of_discreteTopology (f := fun e : F.obj X ≅ F.obj X ↦ Aut.of e)).comp
    (continuous_isoApp X)).congr fun e ↦ by simp [autEmbedding_apply]

end CategoryTheory.PreGaloisCategory

open CategoryTheory PreGaloisCategory

variable {C : Type u₁} [Category.{u₂} C] {F G H : C ⥤ FintypeCat.{w}} {Z : Type*}
  [TopologicalSpace Z]

/-- The composite of two natural isomorphisms depends continuously on them. -/
@[fun_prop]
lemma Continuous.isoTrans {f : Z → (F ≅ G)} {g : Z → (G ≅ H)} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun z ↦ f z ≪≫ g z :=
  continuous_iso_iff.2 fun X ↦
    ((continuous_of_discreteTopology
      (f := fun e : (F.obj X ≅ G.obj X) × (G.obj X ≅ H.obj X) ↦ e.1 ≪≫ e.2)).comp
        (((continuous_isoApp X).comp hf).prodMk ((continuous_isoApp X).comp hg))).congr
      fun z ↦ (NatIso.trans_app (f z) (g z) X).symm

/-- The inverse of a natural isomorphism depends continuously on it. -/
@[fun_prop]
lemma Continuous.isoSymm {f : Z → (F ≅ G)} (hf : Continuous f) :
    Continuous fun z ↦ (f z).symm :=
  continuous_iso_iff.2 fun X ↦
    ((continuous_of_discreteTopology (f := fun e : F.obj X ≅ G.obj X ↦ e.symm)).comp
      ((continuous_isoApp X).comp hf)).congr fun _ ↦
        -- The components of the inverse are the inverses of the components, by definition.
        Iso.ext rfl

namespace CategoryTheory.PreGaloisCategory

/-- Precomposition by automorphisms of `F` is continuous on `F ≅ G`. -/
instance instContinuousSMulMulOppositeAutIso : ContinuousSMul (Aut F)ᵐᵒᵖ (F ≅ G) where
  continuous_smul :=
    ((continuous_autAsIso.comp (MulOpposite.continuous_unop.comp continuous_fst)).isoTrans
      continuous_snd).congr fun p ↦ (Aut.op_smul_iso_def p.1 p.2).symm

/-- Postcomposition by automorphisms of `G` is continuous on `F ≅ G`. -/
instance instContinuousSMulAutIso : ContinuousSMul (Aut G) (F ≅ G) where
  continuous_smul :=
    (continuous_snd.isoTrans (continuous_autAsIso.comp continuous_fst)).congr fun p ↦
      (Aut.smul_iso_def p.1 p.2).symm

end CategoryTheory.PreGaloisCategory
