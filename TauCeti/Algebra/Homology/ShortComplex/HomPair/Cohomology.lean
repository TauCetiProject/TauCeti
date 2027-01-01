/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.HomPair.Rep
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Biproduct
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Cohomology classes of compatible triples

Let `S` and `T` be short complexes in a preadditive category with an action of `G`. A compatible
triple is a morphism `S.V ⟶ T.V` of the underlying short complexes, not necessarily equivariant, and
`G` acts on these morphisms by conjugation.

Assume that the sequence `Action.homPairShortComplex` of representations is short exact and that the
cohomology of `Hom(S₂, T₃)` vanishes in degree `n`. Then two classes in degree `n + 1` are the last
two components of a unique class of triples if and only if they have the same image in the
cohomology of `Hom(S₂, T₃)` (`Action.existsUnique_map_homRep_iff_of_shortExact`). The sequence is
short exact if the category is balanced, `T` is short exact and `S₂` is projective
(`Action.existsUnique_map_homRep_iff_of_exact`).

In degree two, Tate and Kottwitz combine local and global fundamental classes in this way.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §6.2, Lemma 6.3.
-/

public section

open CategoryTheory ShortComplex Limits groupCohomology

namespace Action

variable {C : Type*} [Category.{0} C] [Preadditive C] {G : Type} [Group G]
  (S T : Action (ShortComplex C) G)

/-- The sign in the second map of the sequence cancels on cohomology classes. -/
private lemma neg_map_id_neg_apply {A B : Rep.{0} ℤ G} (φ : A ⟶ B) {n : ℕ}
    (x : groupCohomology A n) :
    -map (MonoidHom.id G) (-φ) n x = map (MonoidHom.id G) φ n x := by
  simp

/-- **Classes of compatible triples with given components.** Let `homPairShortComplex S T` be short
exact and let `Hⁿ(G, Hom(S₂, T₃)) = 0`. Two classes `a ∈ Hⁿ⁺¹(G, Hom(S₂, T₂))` and
`b ∈ Hⁿ⁺¹(G, Hom(S₃, T₃))` are the components of exactly one class of `Hⁿ⁺¹(G, Hom(S, T))` if and
only if they have the same image in `Hⁿ⁺¹(G, Hom(S₂, T₃))`. -/
theorem existsUnique_map_homRep_iff_of_shortExact (hST : (S.homPairShortComplex T).ShortExact)
    {n : ℕ}
    (h : IsZero (groupCohomology (((π₂.mapAction G).obj S).homRep ((π₃.mapAction G).obj T)) n))
    (a : groupCohomology (((π₂.mapAction G).obj S).homRep ((π₂.mapAction G).obj T)) (n + 1))
    (b : groupCohomology (((π₃.mapAction G).obj S).homRep ((π₃.mapAction G).obj T)) (n + 1)) :
    (∃! z : groupCohomology (S.homRep T) (n + 1),
      map (MonoidHom.id G) (π₂.mapHomRep S T) (n + 1) z = a ∧
        map (MonoidHom.id G) (π₃.mapHomRep S T) (n + 1) z = b) ↔
      map (MonoidHom.id G) (Hom.homRepMap (A := (π₂.mapAction G).obj S)
          (B := (π₂.mapAction G).obj T) (MonoidHom.id G) (𝟙 ((π₂.mapAction G).obj S))
          ((NatTrans.mapAction π₂Toπ₃ G).app T)) (n + 1) a =
        map (MonoidHom.id G) (Hom.homRepMap (A := (π₃.mapAction G).obj S)
          (B := (π₃.mapAction G).obj T) (MonoidHom.id G)
          ((NatTrans.mapAction π₂Toπ₃ G).app S) (𝟙 ((π₃.mapAction G).obj T))) (n + 1) b := by
  have key := (S.homPairBiconeIsBilimit T).existsUnique_map_fst_map_snd_iff_of_isZero
    (f := (S.homPairShortComplex T).f) (g := (S.homPairShortComplex T).g) hST h a b
  rw [homPairBicone_inr_comp_g, homPairBicone_inl_comp_g, homPairShortComplex_f_comp_fst,
    homPairShortComplex_f_comp_snd] at key
  exact key.trans (Eq.congr_right (neg_map_id_neg_apply _ b))

/-- `existsUnique_map_homRep_iff_of_shortExact` in a balanced category, when `T` is short exact and
`S.V.X₂` is projective. -/
theorem existsUnique_map_homRep_iff_of_exact [Balanced C] [Mono T.V.f] [Epi T.V.g]
    [Projective S.V.X₂] (hT : T.V.Exact) {n : ℕ}
    (h : IsZero (groupCohomology (((π₂.mapAction G).obj S).homRep ((π₃.mapAction G).obj T)) n))
    (a : groupCohomology (((π₂.mapAction G).obj S).homRep ((π₂.mapAction G).obj T)) (n + 1))
    (b : groupCohomology (((π₃.mapAction G).obj S).homRep ((π₃.mapAction G).obj T)) (n + 1)) :
    (∃! z : groupCohomology (S.homRep T) (n + 1),
      map (MonoidHom.id G) (π₂.mapHomRep S T) (n + 1) z = a ∧
        map (MonoidHom.id G) (π₃.mapHomRep S T) (n + 1) z = b) ↔
      map (MonoidHom.id G) (Hom.homRepMap (A := (π₂.mapAction G).obj S)
          (B := (π₂.mapAction G).obj T) (MonoidHom.id G) (𝟙 ((π₂.mapAction G).obj S))
          ((NatTrans.mapAction π₂Toπ₃ G).app T)) (n + 1) a =
        map (MonoidHom.id G) (Hom.homRepMap (A := (π₃.mapAction G).obj S)
          (B := (π₃.mapAction G).obj T) (MonoidHom.id G)
          ((NatTrans.mapAction π₂Toπ₃ G).app S) (𝟙 ((π₃.mapAction G).obj T))) (n + 1) b :=
  S.existsUnique_map_homRep_iff_of_shortExact T (S.homPairShortComplex_shortExact T hT) h a b

end Action
