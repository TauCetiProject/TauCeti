/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.HomPair.Rep
public import TauCeti.CategoryTheory.Action.MapAction
public import TauCeti.RepresentationTheory.Rep.ActionHom
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Biproduct

/-!
# Cohomology classes of compatible triples

Let `S` and `T` be short complexes with an action of `G`. A morphism `S ⟶ T` is a compatible triple.
`Action.existsUnique_map_homRep_iff_of_isZero` characterizes the pairs of cohomology classes that
are the last two components of a unique class of triples: they have the same image in the cohomology
of `Hom(S₂, T₃)`, if this cohomology vanishes one degree lower.

In degree two, Tate and Kottwitz combine local and global fundamental classes in this way.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §6.2, Lemma 6.3.
-/

public section

open CategoryTheory ShortComplex Limits groupCohomology

namespace Action

variable {C : Type*} [Category.{0} C] [Preadditive C] {G : Type} [Group G]
  (S T : Action (ShortComplex C) G)

/-- The middle term of `homPairShortComplex`, as a biproduct of two representations. -/
-- Reducible, so that its point is seen as that middle term.
private noncomputable abbrev pairBicone :
    BinaryBicone (((π₂.mapAction G).obj S).homRep ((π₂.mapAction G).obj T))
      (((π₃.mapAction G).obj S).homRep ((π₃.mapAction G).obj T)) where
  pt := (S.homPairShortComplex T).X₂
  fst := Rep.ofHom ⟨LinearMap.fst ℤ (S.V.X₂ ⟶ T.V.X₂) (S.V.X₃ ⟶ T.V.X₃), fun g ↦
    LinearMap.ext fun p ↦ (congrArg Prod.fst (S.homPairShortComplex_X₂_ρ_apply T g p)).trans
      (homRep_ρ_apply ((π₂.mapAction G).obj S) ((π₂.mapAction G).obj T) g p.1).symm⟩
  snd := Rep.ofHom ⟨LinearMap.snd ℤ (S.V.X₂ ⟶ T.V.X₂) (S.V.X₃ ⟶ T.V.X₃), fun g ↦
    LinearMap.ext fun p ↦ (congrArg Prod.snd (S.homPairShortComplex_X₂_ρ_apply T g p)).trans
      (homRep_ρ_apply ((π₃.mapAction G).obj S) ((π₃.mapAction G).obj T) g p.2).symm⟩
  inl := Rep.ofHom ⟨LinearMap.inl ℤ (S.V.X₂ ⟶ T.V.X₂) (S.V.X₃ ⟶ T.V.X₃), fun g ↦
    LinearMap.ext fun (f : S.V.X₂ ⟶ T.V.X₂) ↦ by
      refine Eq.trans ?_ (S.homPairShortComplex_X₂_ρ_apply T g (f, 0)).symm
      exact Prod.ext (homRep_ρ_apply ((π₂.mapAction G).obj S) ((π₂.mapAction G).obj T) g f)
        (by simp)⟩
  inr := Rep.ofHom ⟨LinearMap.inr ℤ (S.V.X₂ ⟶ T.V.X₂) (S.V.X₃ ⟶ T.V.X₃), fun g ↦
    LinearMap.ext fun (f : S.V.X₃ ⟶ T.V.X₃) ↦ by
      refine Eq.trans ?_ (S.homPairShortComplex_X₂_ρ_apply T g (0, f)).symm
      exact Prod.ext (by simp)
        (homRep_ρ_apply ((π₃.mapAction G).obj S) ((π₃.mapAction G).obj T) g f)⟩
  inl_fst := by ext; rfl
  inl_snd := by ext; rfl
  inr_fst := by ext; rfl
  inr_snd := by ext; rfl

private theorem map_apply_of_eq_neg {A B : Rep ℤ G} {φ ψ : A ⟶ B} (h : φ = -ψ) (n : ℕ)
    (x : groupCohomology A n) : map (MonoidHom.id G) φ n x = -map (MonoidHom.id G) ψ n x :=
  h ▸ ConcreteCategory.congr_hom ((groupCohomology.functor ℤ G n).map_neg (f := ψ)) x

private theorem inl_diffMap : (pairBicone S T).inl ≫ (S.homPairShortComplex T).g =
    homRepMap (𝟙 _) ((NatTrans.mapAction π₂Toπ₃ G).app T) := by
  ext (f : S.V.X₂ ⟶ T.V.X₂)
  refine (S.homPairShortComplex_g_hom_apply T (f, 0)).trans (.trans ?_
    (homRepMap_hom_apply (𝟙 ((π₂.mapAction G).obj S))
      ((NatTrans.mapAction π₂Toπ₃ G).app T) f).symm)
  exact (by simp : f ≫ T.V.g - S.V.g ≫ 0 = 𝟙 _ ≫ f ≫ T.V.g)

private theorem inr_diffMap : (pairBicone S T).inr ≫ (S.homPairShortComplex T).g =
    -homRepMap ((NatTrans.mapAction π₂Toπ₃ G).app S) (𝟙 _) := by
  ext (f : S.V.X₃ ⟶ T.V.X₃)
  refine (S.homPairShortComplex_g_hom_apply T (0, f)).trans (.trans ?_
    (congrArg Neg.neg
      (homRepMap_hom_apply ((NatTrans.mapAction π₂Toπ₃ G).app S)
        (𝟙 ((π₃.mapAction G).obj T)) f)).symm)
  exact (by simp : 0 ≫ T.V.g - S.V.g ≫ f = -(S.V.g ≫ f ≫ 𝟙 _))

private theorem pairMap_fst : (S.homPairShortComplex T).f ≫ (pairBicone S T).fst =
    homRepMapFunctor π₂ S T := by
  ext (φ : S.V ⟶ T.V)
  exact (congrArg Prod.fst (S.homPairShortComplex_f_hom_apply T φ)).trans
    (homRepMapFunctor_hom_apply π₂ S T φ).symm

private theorem pairMap_snd : (S.homPairShortComplex T).f ≫ (pairBicone S T).snd =
    homRepMapFunctor π₃ S T := by
  ext (φ : S.V ⟶ T.V)
  exact (congrArg Prod.snd (S.homPairShortComplex_f_hom_apply T φ)).trans
    (homRepMapFunctor_hom_apply π₃ S T φ).symm

/-- **Classes of compatible triples with given components.** Let `T` be short exact and `S.V.X₂`
projective, and let `Hⁿ(G, Hom(S₂, T₃)) = 0`. Two classes `a ∈ Hⁿ⁺¹(G, Hom(S₂, T₂))` and
`b ∈ Hⁿ⁺¹(G, Hom(S₃, T₃))` are the components of exactly one class of `Hⁿ⁺¹(G, Hom(S, T))` if and
only if they have the same image in `Hⁿ⁺¹(G, Hom(S₂, T₃))`. -/
theorem existsUnique_map_homRep_iff_of_isZero [Balanced C] [Mono T.V.f] [Epi T.V.g]
    [Projective S.V.X₂] (hT : T.V.Exact) {n : ℕ}
    (h : IsZero (groupCohomology (((π₂.mapAction G).obj S).homRep ((π₃.mapAction G).obj T)) n))
    (a : groupCohomology (((π₂.mapAction G).obj S).homRep ((π₂.mapAction G).obj T)) (n + 1))
    (b : groupCohomology (((π₃.mapAction G).obj S).homRep ((π₃.mapAction G).obj T)) (n + 1)) :
    (∃! z : groupCohomology (S.homRep T) (n + 1),
      map (MonoidHom.id G) (homRepMapFunctor π₂ S T) (n + 1) z = a ∧
        map (MonoidHom.id G) (homRepMapFunctor π₃ S T) (n + 1) z = b) ↔
      map (MonoidHom.id G) (homRepMap (𝟙 _) ((NatTrans.mapAction π₂Toπ₃ G).app T)) (n + 1) a =
        map (MonoidHom.id G) (homRepMap ((NatTrans.mapAction π₂Toπ₃ G).app S) (𝟙 _)) (n + 1) b := by
  have hc : (pairBicone S T).IsBilimit := isBinaryBilimitOfTotal _ <|
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun p ↦ Prod.fst_add_snd p
  have key := hc.existsUnique_map_fst_map_snd_iff_of_isZero
    (f := (S.homPairShortComplex T).f) (g := (S.homPairShortComplex T).g)
    (S.homPairShortComplex_shortExact T hT) h a b
  rw [map_apply_of_eq_neg (inr_diffMap S T), neg_neg, inl_diffMap, pairMap_fst, pairMap_snd] at key
  exact key

end Action
