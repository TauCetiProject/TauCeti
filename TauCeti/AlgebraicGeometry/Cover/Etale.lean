/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Finite families of étale morphisms covering subsets

Extract a finite subcover of a compact set and extend refinements over a closed
subset to a surjective étale morphism by adjoining the open complement. If a scheme has an open
surjective map to a quasi-compact space, then finitely many of its affine opens suffice to cover
that space (`AlgebraicGeometry.Scheme.exists_isAffine_etale_surjective_comp`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

universe u v

namespace TopologicalSpace.Closeds

variable {X : Scheme.{u}}

/-- Suppose `P` is stable under finite coproducts and holds on the complement of a closed set.
If a finite family of étale morphisms covers the set and admits surjective étale refinements
satisfying `P`, then some surjective étale morphism to the whole scheme satisfies `P`. -/
theorem exists_surjective_etale_of_finite_family
    {ι : Type v} [Finite ι] {U : ι → Scheme.{u}}
    (Z : TopologicalSpace.Closeds X) (P : ∀ {Y : Scheme.{u}}, (Y ⟶ X) → Prop)
    (htop : P (Scheme.Opens.ι (X := X) Z.compl))
    (hsigma : ∀ {κ : Type v} [Finite κ] (V : κ → Scheme.{u}) (g : ∀ i, V i ⟶ X),
      (∀ i, P (g i)) → P (Sigma.desc g))
    (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)]
    (hcov : (Z : Set X) ⊆ ⋃ i, Set.range (f i))
    (hD : ∀ i, ∃ (V : Scheme.{u}) (g : V ⟶ U i), Etale g ∧ Surjective g ∧ P (g ≫ f i)) :
    ∃ (V : Scheme.{u}) (q : V ⟶ X), Etale q ∧ Surjective q ∧ P q := by
  choose V g hgE hgS hg using hD
  let W : X.Opens := Z.compl
  let Y : Option ι → Scheme.{u} := fun i ↦ i.elim W.toScheme V
  let u : ∀ i, Y i ⟶ X | none => W.ι | some i => g i ≫ f i
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine ⟨∐ Y, Sigma.desc u, IsZariskiLocalAtSource.sigmaDesc ?_,
    Surjective.sigmaDesc_of_union_range_eq_univ ?_, hsigma Y u ?_⟩
  · rintro (_ | i)
    · exact (inferInstance : Etale W.ι)
    · exact (inferInstance : Etale (g i ≫ f i))
  · have h₀ : Set.range (u none) = (Z : Set X)ᶜ := W.range_ι
    rw [Set.iUnion_option, h₀, ← Set.compl_subset_iff_union, _root_.compl_compl]
    have hrange (i : ι) : Set.range (u (some i)) = Set.range (f i) :=
      by
        have : Surjective (g i) := hgS i
        exact range_eq_range_of_surjective (g i ≫ f i) (f i) (g i) rfl
    simpa only [hrange] using hcov
  · exact fun | none => htop | some i => hg i

end TopologicalSpace.Closeds

namespace Set

variable {X : Scheme.{u}}

/-- A compact subset admits a finite family of étale neighborhoods with any
prescribed property whenever each point has such a neighborhood. -/
theorem exists_finite_etale_family_of_isCompact (Z : Set X)
    (P : ∀ {Y : Scheme.{u}}, (Y ⟶ X) → Prop) (hcomp : IsCompact Z)
    (hD : ∀ x : Z, ∃ (U : Scheme.{u}) (u : U ⟶ X),
      Etale u ∧ (x : X) ∈ Set.range u ∧ P u) :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X),
      (∀ i, Etale (f i)) ∧ Z ⊆ ⋃ i, Set.range (f i) ∧ ∀ i, P (f i) := by
  choose U f hfE hxf hf using hD
  obtain ⟨s, hs⟩ := hcomp.elim_nhds_subcover' (fun y hy ↦ Set.range (f ⟨y, hy⟩))
    (fun y hy ↦ (f ⟨y, hy⟩).isOpenMap.isOpen_range.mem_nhds (hxf ⟨y, hy⟩))
  exact ⟨s, inferInstance, fun i ↦ U i.val, fun i ↦ f i.val, fun i ↦ hfE i.val,
    by simpa only [Set.iUnion_subtype] using hs, fun i ↦ hf i.val⟩

end Set

namespace AlgebraicGeometry.Scheme

open Topology

/-- Let `f : U → B` be an open surjective map from a scheme to a quasi-compact topological space.
Then there is an étale morphism `v : V ⟶ U` from an affine scheme for which `f ∘ v` is still
surjective: take for `V` a disjoint union of finitely many affine opens of `U`. -/
theorem exists_isAffine_etale_surjective_comp (U : Scheme.{u}) {B : Type*} [TopologicalSpace B]
    [CompactSpace B] {f : U → B} (hf : IsOpenMap f) (hs : Function.Surjective f) :
    ∃ (V : Scheme.{u}) (v : V ⟶ U), IsAffine V ∧ Etale v ∧ Function.Surjective (f ∘ v) := by
  let 𝒰 := U.affineCover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ f '' Set.range (𝒰.f i))
    (fun i ↦ hf _ (𝒰.f i).isOpenEmbedding.isOpen_range) fun b _ ↦ by
      obtain ⟨x, rfl⟩ := hs b
      exact Set.mem_iUnion.2 ⟨𝒰.idx x, x, 𝒰.covers x, rfl⟩
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine ⟨∐ fun i : t ↦ 𝒰.X i, Sigma.desc fun i ↦ 𝒰.f i, inferInstance,
    IsZariskiLocalAtSource.sigmaDesc fun i ↦ (inferInstance : Etale (𝒰.f i)), fun b ↦ ?_⟩
  obtain ⟨i, hi, _, ⟨x, rfl⟩, rfl⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ b))
  refine ⟨Sigma.ι (fun i : t ↦ 𝒰.X i) ⟨i, hi⟩ x, ?_⟩
  rw [Function.comp_apply, ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]

end AlgebraicGeometry.Scheme
