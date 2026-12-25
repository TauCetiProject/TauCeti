/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice

/-!
# Comma simplicial sets and their cones

For `i : A ⟶ B` and a vertex `b` of `B`, `SSet.comma i b` is the pullback
`A ×_B B_{b/}`. It parametrizes vertices of `A` together with arrows from `b` to
their images, including their higher simplices. The universal property of the coslice
gives a cone `Δ[0] ⋆ comma i b ⟶ B` on its diagram in `B`, with apex `b`.

`SSet.comma.lift` and `SSet.comma.hom_ext` express the universal property using
maps to `A` and cones in `B`. Reindexing the map to `B` induces maps of comma
simplicial sets, compatible with these cones; they are base changes of the reindexing map
(`SSet.comma.isPullback_map`). The comma simplicial set has a vertex exactly when `B` has an edge
from `b` to the image of a vertex of `A` (`SSet.comma.nonempty_iff`).

For a vertex `a` of `A`, the comma simplicial set at `i a` has the identity vertex
`SSet.comma.idVertex i a`, given by `a` and the identity of `i a`, and cones over a comma diagram
restrict to it by `SSet.comma.restrictIdVertex`. The comma simplicial set of a subcomplex that
contains all simplices under `b` is the coslice under `b` (`SSet.comma.isIso_toCoslice`).

## References

* J. Lurie, *Higher Topos Theory*, §§1.2.9, 4.3.2–4.3.3.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {A B C : SSet.{u}}

/-- The comma simplicial set `A ×_B B_{b/}` of a map `i : A ⟶ B` under a vertex `b`.
Its projection to `A` indexes the pointwise right Kan extension formula at `b`. -/
noncomputable def comma (i : A ⟶ B) (b : B _⦋0⦌) : SSet.{u} :=
  pullback i (coslice.π (const b : Δ[0] ⟶ B))

namespace comma

variable (i : A ⟶ B) (b : B _⦋0⦌)

/-- The projection from the comma simplicial set to the source of `i`. -/
noncomputable def π : comma i b ⟶ A :=
  pullback.fst _ _

/-- The projection remembering the arrow in `B` with source `b`. -/
noncomputable def toCoslice : comma i b ⟶ coslice (const b : Δ[0] ⟶ B) :=
  pullback.snd _ _

/-- The defining square of the comma simplicial set is a pullback. -/
theorem isPullback : IsPullback (π i b) (toCoslice i b) i
    (coslice.π (const b : Δ[0] ⟶ B)) :=
  IsPullback.of_hasPullback _ _

/-- The tautological cone in `B` with apex `b` over the comma diagram. -/
noncomputable def coneMap : join Δ[0] (comma i b) ⟶ B :=
  (coslice.homEquiv (toCoslice i b)).val

@[reassoc (attr := simp)]
lemma inl_coneMap : join.inl _ _ ≫ coneMap i b = const b :=
  (coslice.homEquiv (toCoslice i b)).property

/-- The coslice projection corresponds to the tautological cone under the coslice
universal property. -/
@[simp]
lemma homEquiv_toCoslice :
    coslice.homEquiv (toCoslice i b) = ⟨coneMap i b, inl_coneMap i b⟩ :=
  (rfl)

@[reassoc (attr := simp)]
lemma inr_coneMap : join.inr _ _ ≫ coneMap i b = π i b ≫ i := by
  rw [coneMap, ← coslice.comp_π]
  exact (isPullback i b).w.symm

/-- The tautological cone over the comma diagram in `B`, as a vertex of its slice. -/
noncomputable def cone : (slice (π i b ≫ i)) _⦋0⦌ :=
  slice.objEquiv.symm ⟨coneMap i b, inr_coneMap i b⟩

@[simp]
lemma objEquiv_cone_coe : (slice.objEquiv (cone i b)).val = coneMap i b := by
  simp [cone]

/-- The apex of the tautological comma cone is `b`. -/
-- Not `@[simp]`: `SSet.slice.π_app` rewrites the left-hand side.
lemma π_cone : (slice.π (π i b ≫ i)).app _ (cone i b) = b := by
  rw [slice.π_app, objEquiv_cone_coe, inl_coneMap, yonedaEquiv_const]

variable {i b} {X : SSet.{u}}

/-- A map to `A` together with a cone from `b` to its image in `B` determines a
map to the comma simplicial set. -/
noncomputable def lift (a : X ⟶ A) (c : join Δ[0] X ⟶ B)
    (hc₀ : join.inl _ _ ≫ c = const b) (hc₁ : join.inr _ _ ≫ c = a ≫ i) : X ⟶ comma i b :=
  pullback.lift a (coslice.homEquiv.symm ⟨c, hc₀⟩) (by
    rw [coslice.comp_π, Equiv.apply_symm_apply, hc₁])

@[reassoc (attr := simp)]
lemma lift_π (a : X ⟶ A) (c : join Δ[0] X ⟶ B) (hc₀ hc₁) :
    lift a c hc₀ hc₁ ≫ π i b = a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma lift_toCoslice (a : X ⟶ A) (c : join Δ[0] X ⟶ B) (hc₀ hc₁) :
    lift a c hc₀ hc₁ ≫ toCoslice i b = coslice.homEquiv.symm ⟨c, hc₀⟩ :=
  pullback.lift_snd _ _ _

/-- The cone induced by a lift is the supplied cone. -/
@[reassoc (attr := simp)]
lemma map_lift_coneMap (a : X ⟶ A) (c : join Δ[0] X ⟶ B) (hc₀ hc₁) :
    join.map (𝟙 _) (lift a c hc₀ hc₁) ≫ coneMap i b = c := by
  rw [coneMap, ← coslice.homEquiv_comp_coe]
  rw [lift_toCoslice, Equiv.apply_symm_apply]

/-- Maps to the comma simplicial set are determined by their projections to `A`
and their associated cones in `B`. -/
@[ext]
lemma hom_ext {f g : X ⟶ comma i b} (hπ : f ≫ π i b = g ≫ π i b)
    (hc : join.map (𝟙 _) f ≫ coneMap i b = join.map (𝟙 _) g ≫ coneMap i b) : f = g := by
  apply (isPullback i b).hom_ext hπ
  apply coslice.hom_ext
  simpa only [coslice.homEquiv_comp_coe, coneMap] using hc

variable {A' A'' : SSet.{u}} {i' : A' ⟶ B} {i'' : A'' ⟶ B}

/-- Reindexing a map to `B` induces a map of its comma simplicial sets under `b`. -/
noncomputable def map (a : A' ⟶ A) (h : a ≫ i = i') : comma i' b ⟶ comma i b :=
  pullback.map i' (coslice.π (const b)) i (coslice.π (const b))
    a (𝟙 _) (𝟙 _) (by simp [h]) (by simp)

@[reassoc (attr := simp)]
lemma map_π (a : A' ⟶ A) (h : a ≫ i = i') : map a h ≫ π i b = π i' b ≫ a :=
  pullback.lift_fst _ _ _

/-- Reindexing preserves the projection to the coslice. -/
@[reassoc (attr := simp)]
lemma map_toCoslice (a : A' ⟶ A) (h : a ≫ i = i') :
    map a h ≫ toCoslice i b = toCoslice i' b := by
  simp only [comma, map, pullback.map, toCoslice, pullback.lift_snd, Category.comp_id]

/-- The map of comma simplicial sets induced by `a : A' ⟶ A` is the base change of `a` along the
projection `A ×_B B_{b/} ⟶ A`. -/
lemma isPullback_map (a : A' ⟶ A) (h : a ≫ i = i') :
    IsPullback (π i' b) (map a h) a (π i b) := by
  refine .of_bot ?_ (map_π a h).symm (isPullback i b)
  rw [map_toCoslice, h]
  exact isPullback i' b

@[reassoc (attr := simp)]
lemma map_coneMap (a : A' ⟶ A) (h : a ≫ i = i') :
    join.map (𝟙 _) (map a h (b := b)) ≫ coneMap i b = coneMap i' b := by
  rw [coneMap, ← coslice.homEquiv_comp_coe, map_toCoslice, coneMap]

@[simp]
lemma map_id : map (𝟙 A) (Category.id_comp i) (b := b) = 𝟙 (comma i b) := by
  exact pullback.map_id

@[reassoc (attr := simp)]
lemma map_comp (a : A' ⟶ A) (h : a ≫ i = i') (a' : A'' ⟶ A') (h' : a' ≫ i' = i'') :
    map a' h' (b := b) ≫ map a h = map (a' ≫ a) (by simp [h, h']) := by
  simpa only [comma, map, Category.id_comp] using
    (pullback.map_comp (f := i'') (g := coslice.π (const b)) (f' := i')
      (g' := coslice.π (const b)) (f'' := i) (g'' := coslice.π (const b))
      a' a (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
      (by simp [h']) (by simp) (by simp [h]) (by simp))

/-- If all simplices of `B` under `b` lie in the subcomplex `S`, then the comma simplicial set of
`S` at `b` is the whole coslice. -/
lemma isIso_toCoslice {S : B.Subcomplex} {b : B _⦋0⦌}
    (h : Subcomplex.range (coslice.π (const b : Δ[0] ⟶ B)) ≤ S) : IsIso (toCoslice S.ι b) := by
  have : Mono (toCoslice S.ι b) :=
    (monomorphisms SSet.{u}).of_isPullback (isPullback S.ι b) (monomorphisms.infer_property _)
  have : IsSplitEpi (toCoslice S.ι b) :=
    ⟨⟨(isPullback S.ι b).lift (Subcomplex.lift _ h) (𝟙 _)
      (by rw [Subcomplex.lift_ι, Category.id_comp]),
      (isPullback S.ι b).lift_snd _ _ _⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

section idVertex

variable (i : A ⟶ B) (a : A _⦋0⦌)

/-- The vertex of `A ×_B B_{i a/}` given by the vertex `a` of `A` and the identity of `i a`. -/
noncomputable def idVertex : (comma i (i.app _ a)) _⦋0⦌ :=
  yonedaEquiv (lift (const a) (const (i.app _ a)) (comp_const ..) (by rw [comp_const, const_comp]))

/-- The map classifying the identity vertex is given by two constant maps. -/
lemma const_idVertex : (const (idVertex i a) : Δ[0] ⟶ _) =
    lift (const a) (const (i.app _ a)) (comp_const ..) (by rw [comp_const, const_comp]) := by
  rw [← yonedaEquiv_symm_zero, idVertex, Equiv.symm_apply_apply]

@[simp]
lemma π_app_idVertex : (π i _).app _ (idVertex i a) = a := by
  rw [idVertex, ← yonedaEquiv_comp, lift_π, yonedaEquiv_const]

@[simp]
lemma toCoslice_app_idVertex :
    (toCoslice i _).app _ (idVertex i a) = coslice.idVertex (i.app _ a) := by
  rw [idVertex, ← yonedaEquiv_comp, lift_toCoslice, ← coslice.const_idVertex,
    yonedaEquiv_const]

/-- The tautological cone restricts to a constant map over the identity vertex. -/
@[reassoc]
lemma map_const_idVertex_coneMap :
    join.map (𝟙 _) (const (idVertex i a) : Δ[0] ⟶ _) ≫ coneMap i _ = const (i.app _ a) := by
  rw [const_idVertex, map_lift_coneMap]

/-- The restriction of cones over the comma diagram of `F : A ⟶ C` at `i a` to the identity
vertex. -/
noncomputable abbrev restrictIdVertex (F : A ⟶ C) :
    slice (π i (i.app _ a) ≫ F) ⟶ slice (const (F.app _ a) : Δ[0] ⟶ C) :=
  slice.map (const (idVertex i a)) (𝟙 C) (by
    rw [Category.comp_id, const_comp, NatTrans.comp_app, ConcreteCategory.comp_apply,
      π_app_idVertex])

end idVertex

/-- The comma simplicial set `A ×_B B_{b/}` has a vertex exactly when `B` has an edge from `b` to
the image of a vertex of `A`. -/
lemma nonempty_iff : (comma i b).Nonempty ↔ ∃ a : A _⦋0⦌, Nonempty (B.Edge b (i.app _ a)) := by
  refine ⟨fun ⟨v⟩ ↦ ⟨(π i b).app _ v, ⟨?_⟩⟩, fun ⟨a, ⟨e⟩⟩ ↦ ?_⟩
  · -- The edge of the cocone under `b` underlying `v`.
    refine (coslice.edge ((toCoslice i b).app _ v) (stdSimplex.obj₀Equiv.symm 0)).ofEq (by simp) ?_
    exact congrArg (fun f ↦ f.app _ v) (isPullback i b).w.symm
  · -- The cone `Δ[0] ⋆ Δ[0] ⟶ B` with edge `e`.
    let τ := (join.coneEdgeEquiv (i.app _ a) b).symm e
    exact ⟨(lift (const a : Δ[0] ⟶ A) τ.val τ.property.1
      (τ.property.2.trans (const_comp _ _).symm)).app _ (stdSimplex.obj₀Equiv.symm 0)⟩

end comma

end SSet
