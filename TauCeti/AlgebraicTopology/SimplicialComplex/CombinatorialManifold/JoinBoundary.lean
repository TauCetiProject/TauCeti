/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link

/-!
# Boundaries of joins of balls and spheres

The join of a combinatorial ball `L` and a combinatorial sphere `K` is a combinatorial ball
(`IsCombinatorialBall.join_sphere`), and its boundary is the
join of the boundary of `L` with `K`:
`manifoldBoundary (join L K) = join (manifoldBoundary L) K`. Here `join` denotes
`PreAbstractSimplicialComplex.join`. The proof reads the boundary off the
face links: the link of a face `s ⊔ t` of the join is the join of the links of `s` in `L` and of
`t` in `K` (`PreAbstractSimplicialComplex.link_join`). Links in `K` are spheres or void, so this
join is a ball exactly when the link of `s` in `L` is a ball, or `s` is empty.

For two combinatorial balls the same reading gives
`manifoldBoundary (join L K) = join (manifoldBoundary L) K ⊔ join L (manifoldBoundary K)`: the
join of two links is a ball exactly when one of them is. Here a precomplex has no empty face, so
`join L ⊥` is `L` with its vertices tagged, matching the convention that joining with the empty
simplex changes nothing.

For `L` a single vertex, the boundary of the cone on a combinatorial sphere is the sphere. Applied
to a closed vertex star, written as a join by `PreAbstractSimplicialComplex.map_closedStar_eq_join`,
the boundary of the closed star of an interior vertex of a combinatorial manifold is its link,
and that of a boundary vertex is its link together with the cone over the boundary of its link.

## Main results

* `PreAbstractSimplicialComplex.IsCombinatorialBall.manifoldBoundary_join_sphere`: the boundary of
  the join of a combinatorial ball and a combinatorial sphere.
* `PreAbstractSimplicialComplex.IsCombinatorialBall.manifoldBoundary_join`: the boundary of
  the join of two combinatorial balls.
* `PreAbstractSimplicialComplex.IsCombinatorialSphere.manifoldBoundary_cone`:
  the boundary of the cone on a combinatorial sphere.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.manifoldBoundary_map_closedStar_of_notMem`
  and
  `PreAbstractSimplicialComplex.manifoldBoundary_map_closedStar_of_mem`: the boundary of the closed
  star of an interior, respectively boundary, face.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.manifoldBoundary_map_closedStar`: the
  uniform relative closed-star boundary formula for every face of a combinatorial manifold.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Section 2.1.3 (the closed star
  of a simplex is the join of the simplex with its link; Example 2.17, joining with the empty
  simplex changes nothing).
-/

public section

open Finset TauCeti

namespace PreAbstractSimplicialComplex

section SphereOrBot

variable {γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
  {A : PreAbstractSimplicialComplex γ} {B : PreAbstractSimplicialComplex δ}

/-- A join of two complexes that are each a combinatorial sphere or void is again one. -/
private theorem join_sphere_or_bot (hA : (∃ d, IsCombinatorialSphere A d) ∨ A = ⊥)
    (hB : (∃ d, IsCombinatorialSphere B d) ∨ B = ⊥) :
    (∃ d, IsCombinatorialSphere (PreAbstractSimplicialComplex.join A B) d) ∨
      PreAbstractSimplicialComplex.join A B = ⊥ := by
  rcases hA with ⟨d, hd⟩ | rfl <;> rcases hB with ⟨e, he⟩ | rfl
  · exact Or.inl ⟨_, hd.join he⟩
  · exact Or.inl ⟨d, by rw [join_bot]; exact hd.map _ Sum.inl_injective⟩
  · exact Or.inl ⟨e, by rw [bot_join]; exact he.map _ Sum.inr_injective⟩
  · exact Or.inr (by rw [join_bot, map_bot])

/-- The join of a combinatorial ball with a complex that is a combinatorial sphere or void is a
combinatorial ball. -/
private theorem join_ball_of_sphere_or_bot {e : ℕ} (hA : IsCombinatorialBall A e)
    (hB : (∃ d, IsCombinatorialSphere B d) ∨ B = ⊥) :
    ∃ d, IsCombinatorialBall (PreAbstractSimplicialComplex.join A B) d := by
  rcases hB with ⟨d, hd⟩ | rfl
  · exact ⟨_, hA.join_sphere hd⟩
  · exact ⟨e, by rw [join_bot]; exact hA.map _ Sum.inl_injective⟩

/-- A combinatorial sphere or the void complex is not a combinatorial ball. -/
private theorem not_isCombinatorialBall_of_sphere_or_bot {d : ℕ}
    (hA : (∃ d, IsCombinatorialSphere A d) ∨ A = ⊥) : ¬ IsCombinatorialBall A d := by
  rcases hA with ⟨e, he⟩ | rfl
  · exact he.not_isCombinatorialBall
  · exact fun h => h.ne_bot rfl

end SphereOrBot

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {L : PreAbstractSimplicialComplex α} {K : PreAbstractSimplicialComplex β} {m n : ℕ}

/-- In a combinatorial manifold, the link of a face off the boundary is a combinatorial sphere or
void. -/
private theorem IsCombinatorialManifold.link_sphere_or_bot_of_notMem
    (hL : IsCombinatorialManifold L n) {s : Finset α} (hs : s ∈ L)
    (hb : s ∉ manifoldBoundary L) :
    (∃ d, IsCombinatorialSphere (link L s) d) ∨ link L s = ⊥ := by
  by_cases hc : s.card ≤ n
  · exact Or.inl ⟨_, (hL.notMem_manifoldBoundary_iff hs hc).mp hb⟩
  · exact Or.inr (Classical.byContradiction fun hne ↦ hc (hL.card_le_of_link_ne_bot hne))

/-- The link of any finset in a combinatorial sphere is a combinatorial sphere or void. -/
private theorem IsCombinatorialSphere.link_sphere_or_bot (hK : IsCombinatorialSphere K m)
    (t : Finset β) : (∃ d, IsCombinatorialSphere (link K t) d) ∨ link K t = ⊥ := by
  by_cases ht : t ∈ K
  · exact hK.isCombinatorialManifold.link_sphere_or_bot_of_notMem ht
      (by rw [hK.manifoldBoundary_eq_bot]; exact notMem_bot)
  · by_cases h0 : t = ∅
    · subst t
      exact Or.inl ⟨m, by rw [link_empty]; exact hK⟩
    · exact Or.inr (link_eq_bot_of_notMem (Finset.ne_empty_iff_nonempty.mp h0) ht)

/-- In a combinatorial ball, the link of the empty face or of a boundary face is a combinatorial
ball. -/
private theorem IsCombinatorialBall.link_ball_of_empty_or_mem (hL : IsCombinatorialBall L n)
    {s : Finset α} (hs : s = ∅ ∨ s ∈ manifoldBoundary L) :
    ∃ d, IsCombinatorialBall (link L s) d := by
  rcases hs with rfl | hs
  · exact ⟨n, by rw [link_empty]; exact hL⟩
  · exact ⟨_, (hL.isCombinatorialManifold.mem_manifoldBoundary_iff.mp hs).2⟩

/-- **The boundary of the join of a ball and a sphere.** For a combinatorial ball `L` and a
combinatorial sphere `K`, `manifoldBoundary (join L K) = join (manifoldBoundary L) K`. -/
theorem IsCombinatorialBall.manifoldBoundary_join_sphere (hL : IsCombinatorialBall L n)
    (hK : IsCombinatorialSphere K m) :
    manifoldBoundary (PreAbstractSimplicialComplex.join L K) =
      PreAbstractSimplicialComplex.join (manifoldBoundary L) K := by
  obtain ⟨d, hJ⟩ := join_ball_of_sphere_or_bot hL (Or.inl ⟨m, hK⟩)
  replace hJ := hJ.isCombinatorialManifold
  have hLm := hL.isCombinatorialManifold
  refine SetLike.ext fun σ => ?_
  rw [hJ.mem_manifoldBoundary_iff_exists_isCombinatorialBall, mem_join_iff, mem_join_iff]
  have hσ : σ.toLeft.disjSum σ.toRight = σ := Finset.toLeft_disjSum_toRight
  constructor
  · rintro ⟨⟨hne, hl, hr⟩, d, hd⟩
    refine ⟨hne, ?_, hr⟩
    rcases hl with hl | hl
    · exact Or.inl hl
    · by_cases hb : σ.toLeft ∈ manifoldBoundary L
      · exact Or.inr hb
      exfalso
      rw [← hσ, link_join (Or.inr hl) hr] at hd
      exact not_isCombinatorialBall_of_sphere_or_bot (join_sphere_or_bot
        (hLm.link_sphere_or_bot_of_notMem hl hb) (hK.link_sphere_or_bot σ.toRight)) hd
  · rintro ⟨hne, hl, hr⟩
    have hlL : σ.toLeft = ∅ ∨ σ.toLeft ∈ L := hl.imp_right fun h => manifoldBoundary_le h
    refine ⟨⟨hne, hlL, hr⟩, ?_⟩
    rw [← hσ, link_join hlL hr]
    obtain ⟨e, he⟩ := hL.link_ball_of_empty_or_mem hl
    exact join_ball_of_sphere_or_bot he (hK.link_sphere_or_bot σ.toRight)

/-- **The boundary of the cone on a sphere.** The cone on a combinatorial sphere `K` has
boundary `K`, tagged into the base vertices. -/
theorem IsCombinatorialSphere.manifoldBoundary_cone (hK : IsCombinatorialSphere K m) :
    manifoldBoundary (cone K) = K.map Sum.inl := by
  have hpoint : IsCombinatorialBall
      (⊤ : PreAbstractSimplicialComplex PUnit) 0 := by
    rw [← simplex_univ]
    exact isCombinatorialBall_simplex (by simp)
  rw [cone_eq_join, ← map_join_swap, ← map_manifoldBoundary _ Sum.swap_injective]
  simpa [hpoint.manifoldBoundary_eq_bot_of_zero, bot_join, Function.comp_def] using
    congrArg (fun P => P.map Sum.swap) (hpoint.manifoldBoundary_join_sphere hK)

/-- Joining the boundary of the left ball with the right ball gives boundary faces of the join. -/
private theorem IsCombinatorialBall.join_manifoldBoundary_le (hL : IsCombinatorialBall L n)
    (hK : IsCombinatorialBall K m) :
    PreAbstractSimplicialComplex.join (manifoldBoundary L) K ≤
      manifoldBoundary (PreAbstractSimplicialComplex.join L K) := by
  intro σ hσ
  -- The order goal uses the face predicate; state its SetLike form for the boundary API.
  change σ ∈ manifoldBoundary (PreAbstractSimplicialComplex.join L K)
  obtain ⟨hne, hl, hr⟩ := mem_join_iff.mp hσ
  have hlL : σ.toLeft = ∅ ∨ σ.toLeft ∈ L := hl.imp_right fun h => manifoldBoundary_le h
  rw [(hL.join hK).isCombinatorialManifold.mem_manifoldBoundary_iff_exists_isCombinatorialBall]
  refine ⟨mem_join_iff.mpr ⟨hne, hlL, hr⟩, ?_⟩
  rw [← Finset.toLeft_disjSum_toRight (u := σ), link_join hlL hr]
  obtain ⟨e, he⟩ := hL.link_ball_of_empty_or_mem hl
  by_cases ht : σ.toRight = ∅ ∨ σ.toRight ∈ manifoldBoundary K
  · obtain ⟨f, hf⟩ := hK.link_ball_of_empty_or_mem ht
    exact ⟨_, he.join hf⟩
  · obtain ⟨ht₁, ht₂⟩ := not_or.mp ht
    exact join_ball_of_sphere_or_bot he
      (hK.isCombinatorialManifold.link_sphere_or_bot_of_notMem (hr.resolve_left ht₁) ht₂)

/-- The boundary of the join of two combinatorial balls is the union of the joins with each
factor's boundary. -/
theorem IsCombinatorialBall.manifoldBoundary_join (hL : IsCombinatorialBall L n)
    (hK : IsCombinatorialBall K m) :
    manifoldBoundary (PreAbstractSimplicialComplex.join L K) =
      PreAbstractSimplicialComplex.join (manifoldBoundary L) K ⊔
        PreAbstractSimplicialComplex.join L (manifoldBoundary K) := by
  refine le_antisymm (fun σ hσ => ?_) (sup_le (hL.join_manifoldBoundary_le hK) ?_)
  · -- The order predicates need their SetLike membership form for the membership lemmas.
    change σ ∈ manifoldBoundary (PreAbstractSimplicialComplex.join L K) at hσ
    change σ ∈ PreAbstractSimplicialComplex.join (manifoldBoundary L) K ⊔
      PreAbstractSimplicialComplex.join L (manifoldBoundary K)
    rw [(hL.join hK).isCombinatorialManifold.mem_manifoldBoundary_iff_exists_isCombinatorialBall,
      mem_join_iff] at hσ
    obtain ⟨⟨hne, hl, hr⟩, d, hd⟩ := hσ
    rw [← Finset.toLeft_disjSum_toRight (u := σ), link_join hl hr] at hd
    rw [mem_sup, mem_join_iff, mem_join_iff]
    by_cases hs : σ.toLeft = ∅ ∨ σ.toLeft ∈ manifoldBoundary L
    · exact Or.inl ⟨hne, hs, hr⟩
    by_cases ht : σ.toRight = ∅ ∨ σ.toRight ∈ manifoldBoundary K
    · exact Or.inr ⟨hne, hl, ht⟩
    obtain ⟨hs₁, hs₂⟩ := not_or.mp hs
    obtain ⟨ht₁, ht₂⟩ := not_or.mp ht
    exact (not_isCombinatorialBall_of_sphere_or_bot (join_sphere_or_bot
      (hL.isCombinatorialManifold.link_sphere_or_bot_of_notMem (hl.resolve_left hs₁) hs₂)
      (hK.isCombinatorialManifold.link_sphere_or_bot_of_notMem (hr.resolve_left ht₁) ht₂))
      hd).elim
  · intro σ hσ
    -- Use SetLike membership rather than the face predicates exposed by the order relation.
    change σ ∈ PreAbstractSimplicialComplex.join L (manifoldBoundary K) at hσ
    change σ ∈ manifoldBoundary (PreAbstractSimplicialComplex.join L K)
    rw [← map_join_swap] at hσ
    obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hσ
    rw [← map_join_swap, ← map_manifoldBoundary _ Sum.swap_injective]
    exact mem_map_iff.mpr ⟨τ, hK.join_manifoldBoundary_le hL hτ, rfl⟩

/-- The boundary of the closed star of an interior face of a combinatorial manifold is the join
of the face's simplex boundary with its link, with vertices tagged by membership in the face. -/
theorem IsCombinatorialManifold.manifoldBoundary_map_closedStar_of_notMem {ι : Type*}
    [DecidableEq ι] {P : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hP : IsCombinatorialManifold P n) (hσ : σ ∈ P) (hb : σ ∉ manifoldBoundary P) :
    manifoldBoundary ((closedStar P σ).map (partitionEmbedding (· ∈ σ))) =
      PreAbstractSimplicialComplex.join (simplexBoundary σ) (link P σ) := by
  have hσpos : 0 < σ.card := Finset.card_pos.mpr (P.isRelLowerSet_faces hσ).1
  have hS : IsCombinatorialBall (simplex σ) (σ.card - 1) :=
    isCombinatorialBall_simplex (by omega)
  rw [map_closedStar_eq_join hσ]
  rcases hP.link_sphere_or_bot_of_notMem hσ hb with ⟨d, hd⟩ | hbot
  · rw [hS.manifoldBoundary_join_sphere hd, manifoldBoundary_simplex]
  · rw [hbot, join_bot, ← map_manifoldBoundary _ Sum.inl_injective,
      manifoldBoundary_simplex, join_bot]

/-- The boundary of the closed star of a boundary face is the union of the join of the face's
simplex boundary with its link and the join of the face's simplex with the manifold boundary of
its link, with vertices tagged by membership in the face. No manifold hypothesis is needed. -/
theorem manifoldBoundary_map_closedStar_of_mem {ι : Type*} [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {σ : Finset ι} (hb : σ ∈ manifoldBoundary P) :
    manifoldBoundary ((closedStar P σ).map (partitionEmbedding (· ∈ σ))) =
      PreAbstractSimplicialComplex.join (simplexBoundary σ) (link P σ) ⊔
        PreAbstractSimplicialComplex.join (simplex σ) (manifoldBoundary (link P σ)) := by
  have hσ := manifoldBoundary_le hb
  have hσne := (P.isRelLowerSet_faces hσ).1
  obtain ⟨d, hd⟩ := (mem_manifoldBoundary_iff.mp hb).2 hσne Finset.Subset.rfl
  have hS : IsCombinatorialBall (simplex σ) (σ.card - 1) :=
    isCombinatorialBall_simplex (by have := Finset.card_pos.mpr hσne; omega)
  rw [map_closedStar_eq_join hσ, hS.manifoldBoundary_join hd, manifoldBoundary_simplex]

/-- **The relative closed-star boundary formula.** In a combinatorial manifold, the intrinsic
boundary of the tagged closed star of any face `σ` is the union of the join of `simplexBoundary σ`
with `link P σ` (the faces of the closed star not containing `σ`) and the closed star of `σ` in
the manifold boundary, with vertices tagged by membership in `σ`. The second part is void when
`σ` is not a boundary face. -/
theorem IsCombinatorialManifold.manifoldBoundary_map_closedStar {ι : Type*} [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {σ : Finset ι} (hP : IsCombinatorialManifold P n)
    (hσ : σ ∈ P) :
    manifoldBoundary ((closedStar P σ).map (partitionEmbedding (· ∈ σ))) =
      PreAbstractSimplicialComplex.join (simplexBoundary σ) (link P σ) ⊔
        (closedStar (manifoldBoundary P) σ).map (partitionEmbedding (· ∈ σ)) := by
  by_cases hb : σ ∈ manifoldBoundary P
  · rw [manifoldBoundary_map_closedStar_of_mem hb, map_closedStar_eq_join hb,
      hP.link_manifoldBoundary]
  · have hB : closedStar (manifoldBoundary P) σ = ⊥ := by
      refine eq_bot_iff.mpr fun τ hτ => ?_
      have hUnion := (mem_closedStar_nonempty.mp hτ).2
      exact (hb (((manifoldBoundary P).isRelLowerSet_faces hUnion).2
        Finset.subset_union_right (P.isRelLowerSet_faces hσ).1)).elim
    rw [hP.manifoldBoundary_map_closedStar_of_notMem hσ hb, hB,
      PreAbstractSimplicialComplex.map_bot, sup_bot_eq]

end PreAbstractSimplicialComplex
