/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link

/-!
# The boundary of the join of a ball and a sphere

The join of a combinatorial ball `L` and a combinatorial sphere `K` is a combinatorial ball, and
its boundary is the join of the boundary of `L` with `K`:
`manifoldBoundary (join L K) = join (manifoldBoundary L) K`. The proof reads the boundary off the
face links: the link of a face `s ⊔ t` of the join is the join of the links of `s` in `L` and of
`t` in `K` (`PreAbstractSimplicialComplex.link_join`). Links in `K` are spheres or void, so this
join is a ball exactly when the link of `s` in `L` is a ball, or `s` is empty.

For `L` a single vertex, the boundary of the cone on a combinatorial sphere is the sphere. Applied
to a closed vertex star, written as a join by `PreAbstractSimplicialComplex.map_closedStar_eq_join`,
the boundary of the closed star of an interior vertex of a combinatorial manifold is its link.

## Main results

* `PreAbstractSimplicialComplex.IsCombinatorialBall.join_sphere`: the join of a combinatorial
  ball and a combinatorial sphere is a combinatorial ball.
* `PreAbstractSimplicialComplex.IsCombinatorialBall.manifoldBoundary_join`: the boundary of the
  join of a combinatorial ball and a combinatorial sphere.
* `PreAbstractSimplicialComplex.IsCombinatorialSphere.manifoldBoundary_join_simplex_singleton`:
  the boundary of the cone on a combinatorial sphere.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.manifoldBoundary_map_closedStar`: the
  boundary of the closed star of an interior vertex is its link.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Section 2.1.3 (the closed star
  of a simplex is the join of the simplex with its link).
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
    (∃ d, IsCombinatorialSphere (join A B) d) ∨ join A B = ⊥ := by
  rcases hA with ⟨d, hd⟩ | rfl <;> rcases hB with ⟨e, he⟩ | rfl
  · exact Or.inl ⟨_, hd.join he⟩
  · exact Or.inl ⟨d, by rw [join_bot]; exact hd.map _ Sum.inl_injective⟩
  · exact Or.inl ⟨e, by rw [bot_join]; exact he.map _ Sum.inr_injective⟩
  · refine Or.inr (eq_bot_iff.mpr fun σ hσ => ?_)
    obtain ⟨hne, hl, hr⟩ := mem_join_iff.mp hσ
    have hl' : σ.toLeft = ∅ := hl.resolve_right notMem_bot
    have hr' : σ.toRight = ∅ := hr.resolve_right notMem_bot
    have hσ : σ = ∅ := by
      rw [← Finset.toLeft_disjSum_toRight (u := σ), hl', hr']
      simp
    exact Finset.not_nonempty_empty (hσ ▸ hne)

/-- The join of a combinatorial `n`-ball and a combinatorial `m`-sphere is a combinatorial
`(n + m + 1)`-ball. -/
theorem IsCombinatorialBall.join_sphere {n m : ℕ} (hA : IsCombinatorialBall A n)
    (hB : IsCombinatorialSphere B m) :
    IsCombinatorialBall (PreAbstractSimplicialComplex.join A B) (n + m + 1) := by
  rw [← map_join_swap, show n + m + 1 = m + n + 1 by omega]
  exact (hB.join_ball hA).map _ Sum.swap_injective

/-- The join of a combinatorial ball with a complex that is a combinatorial sphere or void is a
combinatorial ball. -/
private theorem join_ball_of_sphere_or_bot {e : ℕ} (hA : IsCombinatorialBall A e)
    (hB : (∃ d, IsCombinatorialSphere B d) ∨ B = ⊥) : ∃ d, IsCombinatorialBall (join A B) d := by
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

/-- The link of the empty face or of a face of a combinatorial sphere is a combinatorial sphere or
void (void exactly for top-dimensional faces). -/
private theorem IsCombinatorialSphere.link_sphere_or_bot (hK : IsCombinatorialSphere K m)
    {t : Finset β} (ht : t = ∅ ∨ t ∈ K) :
    (∃ d, IsCombinatorialSphere (link K t) d) ∨ link K t = ⊥ := by
  rcases ht with rfl | ht
  · exact Or.inl ⟨m, by rw [link_empty]; exact hK⟩
  · by_cases hc : t.card ≤ m
    · exact Or.inl ⟨_, hK.isCombinatorialSphere_link ht hc⟩
    · refine Or.inr ((hK.isCombinatorialManifold.link_eq_bot_iff ht).mpr ?_)
      have := hK.isCombinatorialManifold.isPure.card_le ht
      omega

/-- In a combinatorial manifold, the link of a face off the boundary is a combinatorial sphere or
void. -/
private theorem IsCombinatorialManifold.link_sphere_or_bot_of_notMem
    (hL : IsCombinatorialManifold L n) {s : Finset α} (hs : s ∈ L)
    (hb : s ∉ manifoldBoundary L) :
    (∃ d, IsCombinatorialSphere (link L s) d) ∨ link L s = ⊥ := by
  by_cases hc : s.card ≤ n
  · exact Or.inl ⟨_, (hL.notMem_manifoldBoundary_iff hs hc).mp hb⟩
  · refine Or.inr ((hL.link_eq_bot_iff hs).mpr ?_)
    have := hL.isPure.card_le hs
    omega

/-- **The boundary of the join of a ball and a sphere.** For a combinatorial ball `L` and a
combinatorial sphere `K`, `manifoldBoundary (join L K) = join (manifoldBoundary L) K`. -/
theorem IsCombinatorialBall.manifoldBoundary_join (hL : IsCombinatorialBall L n)
    (hK : IsCombinatorialSphere K m) :
    manifoldBoundary (PreAbstractSimplicialComplex.join L K) =
      PreAbstractSimplicialComplex.join (manifoldBoundary L) K := by
  have hJ := (hL.join_sphere hK).isCombinatorialManifold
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
        (hLm.link_sphere_or_bot_of_notMem hl hb) (hK.link_sphere_or_bot hr)) hd
  · rintro ⟨hne, hl, hr⟩
    have hlL : σ.toLeft = ∅ ∨ σ.toLeft ∈ L := hl.imp_right fun h => manifoldBoundary_le h
    refine ⟨⟨hne, hlL, hr⟩, ?_⟩
    rw [← hσ, link_join hlL hr]
    rcases hl with hl | hl
    · rw [hl, link_empty]
      exact join_ball_of_sphere_or_bot hL (hK.link_sphere_or_bot hr)
    · exact join_ball_of_sphere_or_bot (hLm.mem_manifoldBoundary_iff.mp hl).2
        (hK.link_sphere_or_bot hr)

/-- **The boundary of the cone on a sphere.** The join of a single vertex with a combinatorial
sphere `K` has boundary `K`, tagged on the right. -/
theorem IsCombinatorialSphere.manifoldBoundary_join_simplex_singleton
    (hK : IsCombinatorialSphere K m) (x : α) :
    manifoldBoundary (PreAbstractSimplicialComplex.join (simplex {x}) K) = K.map Sum.inr := by
  rw [(isCombinatorialBall_simplex (V := {x}) (n := 0) (by simp)).manifoldBoundary_join hK,
    manifoldBoundary_simplex, simplexBoundary_singleton, bot_join]

/-- In a combinatorial `(n + 1)`-manifold, the closed star of a vertex `v` off the boundary, with
its vertices tagged according to whether they are `v`, has as boundary the link of `v`, tagged on
the right. -/
theorem IsCombinatorialManifold.manifoldBoundary_map_closedStar {ι : Type*} [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {v : ι} (hP : IsCombinatorialManifold P (n + 1))
    (hv : ({v} : Finset ι) ∈ P) (hb : ({v} : Finset ι) ∉ manifoldBoundary P) :
    manifoldBoundary ((closedStar P {v}).map (partitionEmbedding (· ∈ ({v} : Finset ι)))) =
      (link P {v}).map Sum.inr := by
  have hs : IsCombinatorialSphere (link P {v}) n := by
    simpa using (hP.notMem_manifoldBoundary_iff hv (by simp)).mp hb
  rw [map_closedStar_eq_join hv, hs.manifoldBoundary_join_simplex_singleton]

end PreAbstractSimplicialComplex
