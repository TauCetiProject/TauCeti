/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Comma
public import TauCeti.CategoryTheory.FiberedCategory.Cocleavage
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.HomotopyGroup
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Op
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Comma
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.HomotopyCartesian
import TauCeti.CategoryTheory.Category.ULift
import TauCeti.CategoryTheory.Comma.Projection
import TauCeti.CategoryTheory.FiberedCategory.Fibered.CostructuredArrow
import TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Basic
import TauCeti.Topology.Homotopy.HomotopyPullback.Contractible
import TauCeti.Topology.Homotopy.HomotopyPullback.Pasting

/-!
# Quillen's Theorem B

Let `F : C ⥤ D` be a functor and `d` an object of `D`. The classifying space of the category
`CostructuredArrow F d` of arrows `F c ⟶ d` maps to the homotopy fibre of `BF : BC → BD` over the
vertex of `d` (`CategoryTheory.Functor.costructuredArrowToHomotopyFiber`). **Quillen's Theorem B**
says that this map is a weak homotopy equivalence if every arrow `g : d ⟶ d'` of `D` induces a weak
homotopy equivalence from the classifying space of `CostructuredArrow F d` to that of
`CostructuredArrow F d'`, by composition with `g`. Dually, the comparison map
`CategoryTheory.Functor.structuredArrowToHomotopyFiber` is a weak homotopy equivalence if all the
functors `StructuredArrow d' F ⥤ StructuredArrow d F` induce weak homotopy equivalences. The
hypotheses cannot be omitted. For the first form, let `F` be the inclusion of `1` into the ordered
category `0 < 1`: there are no arrows from an object in the image to `0`, so `CostructuredArrow F 0`
is empty, while the homotopy fibre over `0` is contractible. For the dual form, let `F` be the
inclusion of `0`: then `StructuredArrow 1 F` is empty, while the homotopy fibre over `1` is
contractible.

As in Quillen's proof, we use the category `Comma F (𝟭 D)` of all arrows `F c ⟶ d`. The functor
`c ↦ (c, F c, 𝟙)` from `C` to it is a left adjoint, so `BF` may be replaced by the map induced by
the projection `(c, F c ⟶ d) ↦ d` to `D`. The base change of the nerve of this projection to a
simplex `d₀ ⟶ ⋯ ⟶ dₙ` of `nerve D` is the nerve of the category of arrows `F c ⟶ dᵢ`. This category
contains `CostructuredArrow F dₙ` as a reflective subcategory, so by hypothesis the fibres over the
vertices of the simplex are included by weak equivalences. By
`SSet.isHomotopyCartesian_toTop_map_of_isPullback`, the realization of the pullback square of the
nerve of the projection and a vertex of `nerve D` is then homotopy-cartesian, so the fibre over the
vertex is weakly equivalent to the homotopy fibre. The dual statement follows by passing to opposite
categories.

The comparison maps are weak homotopy equivalences exactly when the squares

```
B(F ↓ d) ----> BC            B(d ↓ F) ----> BC
   |            |               |            |
   v            v               v            v
B(D ↓ d) ----> BD            B(d ↓ D) ----> BD
```

are homotopy-cartesian, which is the form in which Quillen states the theorem. The spaces in the
lower left corners are contractible.

If `F` is prefibred, then the strict fibre of `F` over `d` is a coreflective subcategory of
`StructuredArrow d F`, and composition with `g` corresponds to pullback along `g`, up to a natural
transformation. So in Theorem B the comma categories may be replaced by the strict fibres. Dually,
this holds for `CostructuredArrow F d` and pushforward along `g` if `F` is precofibred.

## Main results

* `CategoryTheory.Functor.isWeakHomotopyEquivalence_costructuredArrowToHomotopyFiber`,
  `CategoryTheory.Functor.isWeakHomotopyEquivalence_structuredArrowToHomotopyFiber`: the two forms
  of Quillen's Theorem B. The compatibility with the projections to `BC` is
  `CategoryTheory.Functor.proj_comp_costructuredArrowToHomotopyFiber` and
  `CategoryTheory.Functor.proj_comp_structuredArrowToHomotopyFiber`.
* `CategoryTheory.Functor.isHomotopyCartesian_classifyingSpaceMap_toOver_iff`,
  `CategoryTheory.Functor.isHomotopyCartesian_classifyingSpaceMap_toUnder_iff`: the comparison maps
  are weak homotopy equivalences if and only if the squares above are homotopy-cartesian.
* `CategoryTheory.Functor.isHomotopyCartesian_classifyingSpaceMap_toOver`,
  `CategoryTheory.Functor.isHomotopyCartesian_classifyingSpaceMap_toUnder`: Quillen's Theorem B for
  the squares.
* `CategoryTheory.Functor.isWeakHomotopyEquivalence_ofFiber_comp_of_cleavage`,
  `CategoryTheory.Functor.isWeakHomotopyEquivalence_ofFiber_comp_of_cocleavage`:
  **Quillen's Theorem B for prefibred and precofibred functors.** If the pullback functors, or the
  pushforward functors, between the strict fibres of `F` induce weak homotopy equivalences, then the
  classifying space of each strict fibre is weakly equivalent to the homotopy fibre of `BF`.
* `CategoryTheory.Functor.isWeakHomotopyEquivalence_ofFiber_comp_of_isGroupoid`,
  `TauCeti.CategoryTheory.classifyingSpace.isWeakHomotopyEquivalence_toHomotopyFiber_iff`: the case
  of an isofibration over a groupoid, where the hypothesis holds automatically. In the second form
  the categories may lie in different universes.
* `classifyingSpace.isWeakHomotopyEquivalence_toHomotopyFiber_iff_of_cleavage`,
  `classifyingSpace.isWeakHomotopyEquivalence_toHomotopyFiber_iff_of_cocleavage`:
  Theorem B for prefibred and precofibred functors between categories in different universes, with
  the strict fibre replaced by any category which maps to it by a weak homotopy equivalence.

## References

* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in Math.
  341, Springer, 1973, §1, Theorem B and its proof, pp. 97–99.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145, AMS, 2013, Chapter IV, Theorem 3.8,
  Corollary 3.8.1 and Exercise 3.6.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite Simplicial SSet.modelCategoryQuillen
  TauCeti TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace unitInterval

universe v₁ v₂ v₃ v u₁ u₂ u₃ u

namespace CategoryTheory

variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D] {F : C ⥤ D}

section Fiber

variable (F)

/-- The inclusion of the category of arrows `F c ⟶ G i` in the category of all arrows `F c ⟶ G j`,
as the strict fibre over `i` of the projection to `J`. -/
private abbrev commaFiber {J : Type*} [Category* J] (G : J ⥤ D) (i : J) :
    CostructuredArrow F (G.obj i) ⥤ Comma F G :=
  Comma.costructuredArrowSndInclusion F G i ⋙ CostructuredArrow.proj (Comma.snd F G) i

variable {J : Type} [SmallCategory J] (G : J ⥤ D)

/-- An arrow `f : i ⟶ j` gives a transformation from the inclusion of the fibre over `i` to the
composition with `G.map f` followed by the inclusion of the fibre over `j`. -/
private def commaFiberTrans {i j : J} (f : i ⟶ j) :
    commaFiber F G i ⟶ CostructuredArrow.map (G.map f) ⋙ commaFiber F G j where
  app X := ⟨𝟙 _, f, by simp⟩

/-- The fibre over a terminal object is a reflective subcategory up to equivalence, so its inclusion
is a weak homotopy equivalence of classifying spaces. -/
private lemma isWeakHomotopyEquivalence_commaFiber_of_isTerminal {i : J} (hi : IsTerminal i) :
    (commaFiber F G i).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
  have := (Comma.costructuredArrowSndAdjunction F G i).isRightAdjoint
  have : (CostructuredArrow.proj (Comma.snd F G) i).IsEquivalence :=
    (CostructuredArrow.equivalenceOfIsTerminal (Comma.snd F G) hi).isEquivalence_functor
  exact (commaFiber F G i).isWeakHomotopyEquivalence_classifyingSpaceMap_of_isRightAdjoint

/-- If the base changes along the arrows of `D` are weak homotopy equivalences and `J` has a
terminal object, then the inclusions of all fibres are weak homotopy equivalences. -/
private lemma isWeakHomotopyEquivalence_commaFiber
    (hF : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (CostructuredArrow.map (S := F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    {t : J} (ht : IsTerminal t) (i : J) :
    (commaFiber F G i).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
  refine .of_homotopic ?_ ⟨(commaFiberTrans F G (ht.from i)).classifyingSpaceHomotopy.symm⟩
  rw [Functor.classifyingSpaceMap_comp, TopCat.hom_comp]
  exact (isWeakHomotopyEquivalence_commaFiber_of_isTerminal F G ht).comp (hF _)

end Fiber

/-- Restriction of the string of objects does not change the fibres. -/
private lemma commaFiber_comp_preRight {J K : Type*} [Category* J] [Category* K]
    (s : K ⥤ J) (G : J ⥤ D) (k : K) :
    commaFiber F (s ⋙ G) k ⋙ Comma.preRight F s G = commaFiber F G (s.obj k) := by
  refine Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  ext <;> simp

/-- The projection to `J` is constant on the fibre over `i`, by definition. -/
private lemma commaFiber_comp_snd {J : Type*} [Category* J] (G : J ⥤ D) (i : J) :
    commaFiber F G i ⋙ Comma.snd F G = (Functor.const _).obj i :=
  rfl

/-- The fibre of `Comma F G` over a vertex of the string `G`, given by a functor `s` from the string
of length zero, is included by a weak homotopy equivalence. -/
private lemma isWeakHomotopyEquivalence_preRight
    (hF : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (CostructuredArrow.map (S := F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    {n : ℕ} (G : Fin (n + 1) ⥤ D) (s : Fin (0 + 1) ⥤ Fin (n + 1)) :
    (Comma.preRight F s G).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
  have h₁ := isWeakHomotopyEquivalence_commaFiber F G hF (Preorder.isTerminalTop _) (s.obj ⊤)
  rw [← commaFiber_comp_preRight, Functor.classifyingSpaceMap_comp, TopCat.hom_comp] at h₁
  exact (isWeakHomotopyEquivalence_commaFiber F (s ⋙ G) hF
    (Preorder.isTerminalTop _) ⊤).of_precomp h₁

/-- The realization of the pullback of the nerve of `Comma F (𝟭 D) ⥤ D` along a simplex `G` of the
nerve of `D` is homotopy-cartesian. -/
private theorem isHomotopyCartesian_nerveMap_snd
    (hF : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (CostructuredArrow.map (S := F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    {n : ℕ} (G : ComposableArrows D n) :
    ((Comma.isPullback_nerveMap_preRight F (𝟭 D) G).toCommSq.map
      SSet.toTop).IsHomotopyCartesian := by
  refine SSet.isHomotopyCartesian_toTop_map_of_isPullback (fun {m} τ v ↦ ?_)
    (Comma.isPullback_nerveMap_preRight F (𝟭 D) G)
  obtain ⟨T, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  obtain ⟨φ, rfl⟩ := SSet.stdSimplex.map_surjective v
  -- The base change along the simplex `T` is the nerve of `Comma F T`, and its fibre over the
  -- vertex `φ` is the nerve of the category of arrows to the corresponding object of `T`.
  let s : Fin (0 + 1) ⥤ Fin (m + 1) := (SimplexCategory.toCat.map φ).toFunctor
  have sq := Comma.isPullback_nerveMap_preRight F (𝟭 D) T
  have sq₀ : IsPullback (nerveMap (Comma.preRight F s (T ⋙ 𝟭 D)))
      (nerve.toStdSimplex (Comma.snd F (s ⋙ T ⋙ 𝟭 D)))
      (nerve.toStdSimplex (Comma.snd F (T ⋙ 𝟭 D))) (SSet.stdSimplex.map φ) := by
    refine .of_right (h₁₂ := nerveMap (Comma.preRight F T (𝟭 D)))
      (h₂₂ := SSet.yonedaEquiv.symm T) ?_ ?_ sq
    · rw [SSet.yonedaEquiv_symm_naturality_left, ← Functor.nerveMap_comp]
      -- By definition, `Comma.preRight` along `s` followed by `Comma.preRight` along `T` is
      -- `Comma.preRight` along `s ⋙ T`: both send an arrow `F c ⟶ T.obj (s.obj i)` to itself.
      exact Comma.isPullback_nerveMap_preRight F (𝟭 D) (n := 0) (s ⋙ T)
    · rw [nerve.nerveMap_comp_toStdSimplex, nerve.toStdSimplex_comp_stdSimplex_map]
      -- Both functors send an arrow `F c ⟶ (s ⋙ T).obj i` to `s.obj i`.
      rfl
  refine ⟨_, _, _, _, _, _, sq, sq₀, ?_⟩
  rw [SSet.modelCategoryQuillen.weakEquivalence_iff]
  exact isWeakHomotopyEquivalence_preRight hF (T ⋙ 𝟭 D) s

/-! ### The comparison with the homotopy fibres -/

namespace Functor

variable (F)

/-- The comparison map of the projection `Comma F (𝟭 D) ⥤ D` restricts to the map given by constant
paths on the strict fibre over `d`, which is the category of arrows `F c ⟶ d`. -/
private lemma val_costructuredArrowToHomotopyFiber_snd (d : D) (p) :
    ((Comma.snd F (𝟭 D)).costructuredArrowToHomotopyFiber d
      ((Comma.costructuredArrowSndInclusion F (𝟭 D) d).classifyingSpaceMap p)).val =
      ((commaFiber F (𝟭 D) d).classifyingSpaceMap p, ContinuousMap.const I (vertex d)) := by
  have hd := commaFiber_comp_snd (F := F) (𝟭 D) d
  have h : whiskerLeft (Comma.costructuredArrowSndInclusion F (𝟭 D) d)
      (CostructuredArrow.ι d (Comma.snd F (𝟭 D))) = eqToHom hd := by
    ext X
    simp
  exact costructuredArrowToHomotopyFiber_classifyingSpaceMap_val _ d _ hd h p

/-- The classifying space of the strict fibre of the projection `Comma F (𝟭 D) ⥤ D` over `d` is
weakly equivalent to the homotopy fibre, by the inclusion as constant paths. -/
private lemma isWeakHomotopyEquivalence_costructuredArrowToHomotopyFiber_snd_comp
    (hF : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (CostructuredArrow.map (S := F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    (d : D) :
    (((Comma.snd F (𝟭 D)).costructuredArrowToHomotopyFiber d).comp
      (Comma.costructuredArrowSndInclusion F
        (𝟭 D) d).classifyingSpaceMap.hom).IsWeakHomotopyEquivalence := by
  have hsq := (CommSq.isHomotopyCartesian_iff _).1
    (isHomotopyCartesian_nerveMap_snd hF (ComposableArrows.mk₀ d))
  let q := (SSet.toTop.map (nerve.toStdSimplex (Comma.snd F (ComposableArrows.mk₀ d ⋙ 𝟭 D)))).hom
  let α := (commaFiber F (ComposableArrows.mk₀ d ⋙ 𝟭 D) ⊤).classifyingSpaceMap.hom
  have hL : q.comp α = (ContinuousMap.id _).comp (q.comp α) := (ContinuousMap.id_comp _).symm
  refine (isHomotopyCartesian_iff_of_subsingleton _ (fun b' ↦ ?_) fun p ↦ ?_).1
    ((TauCeti.isHomotopyCartesian_paste_horiz_iff_of_isWeakHomotopyEquivalence hL _
      (isWeakHomotopyEquivalence_commaFiber F _ hF (Preorder.isTerminalTop _) ⊤) .id).2 hsq)
  · obtain rfl := Subsingleton.elim (SSet.toTopPoint (SSet.yonedaEquiv (𝟙 Δ[0]))) b'
    refine (SSet.toTop_map_toTopPoint _ _).trans ?_
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    refine (congrArg SSet.toTopPoint (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
    -- `vertex d` is the point of the string `nerveEquiv.symm d`, which is `mk₀ d` by definition.
    rfl
  · refine (val_costructuredArrowToHomotopyFiber_snd F d p).trans
      (Prod.ext ?_ rfl)
    have h := commaFiber_comp_preRight (F := F) (ComposableArrows.mk₀ d) (𝟭 D) ⊤
    refine (congrArg (fun K : CostructuredArrow F d ⥤ Comma F (𝟭 D) ↦ K.classifyingSpaceMap p)
      h.symm).trans ?_
    rw [Functor.classifyingSpaceMap_comp]
    -- The right-hand side is the value at `p` of the composite of `α` and of the map of nerves in
    -- `isHomotopyCartesian_nerveMap_snd`. The two sides differ in the category in which `p` is
    -- taken, `CostructuredArrow F d` or `CostructuredArrow F ((mk₀ d ⋙ 𝟭 D).obj ⊤)`. These agree
    -- because `(mk₀ d).obj ⊤` is `d` by definition, which cannot be rewritten in the type of `p`.
    rfl

/-- **Quillen's Theorem B**: if the functors `CostructuredArrow F d ⥤ CostructuredArrow F d'` given
by composition with the arrows `d ⟶ d'` of `D` induce weak homotopy equivalences of classifying
spaces, then the comparison map from the classifying space of `CostructuredArrow F d` to the
homotopy fibre of `BF` over the vertex of `d` is a weak homotopy equivalence for every `d`. It lies
over `BC` by `CategoryTheory.Functor.proj_comp_costructuredArrowToHomotopyFiber`. -/
theorem isWeakHomotopyEquivalence_costructuredArrowToHomotopyFiber
    (hF : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (CostructuredArrow.map (S := F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    (d : D) : (F.costructuredArrowToHomotopyFiber d).IsWeakHomotopyEquivalence := by
  -- Compare `F` with the projection `π` from the category of all arrows `F c ⟶ d`, by the functor
  -- `K` on arrows to `d` induced by `c ↦ (c, F c, 𝟙)`.
  let π := Comma.snd F (𝟭 D)
  let K : CostructuredArrow F d ⥤ CostructuredArrow π d :=
    CostructuredArrow.pre (Comma.idArrow F) π d
  -- `K` sends `f : F c ⟶ d` to the pair of `𝟙 (F c)` and `f`. The arrow `f` maps this pair to the
  -- pair of `f` and `𝟙 d`, the image of `f` under the inclusion of the strict fibre of `π`.
  let θ : K ⟶ Comma.costructuredArrowSndInclusion F (𝟭 D) d :=
    { app X := CostructuredArrow.homMk
        ⟨𝟙 X.left, X.hom, congrArg (· ≫ X.hom) (F.map_id X.left)⟩ (Category.comp_id X.hom)
      naturality X Y f := by
        ext
        -- By definition of `K`, the source components are `f.left ≫ 𝟙 _` and `𝟙 _ ≫ f.left`.
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        -- The target components are `F.map f.left ≫ Y.hom` and `X.hom ≫ 𝟙 d`.
        · exact (CostructuredArrow.w f).trans (Category.comp_id _).symm }
  have hK : ((π.costructuredArrowToHomotopyFiber d).comp
      K.classifyingSpaceMap.hom).IsWeakHomotopyEquivalence :=
    (isWeakHomotopyEquivalence_costructuredArrowToHomotopyFiber_snd_comp F hF d).of_homotopic
      ((ContinuousMap.Homotopic.refl _).comp ⟨θ.classifyingSpaceHomotopy.symm⟩)
  have := (Comma.fstAdjunction F).isLeftAdjoint
  have hmap := MappingPathFiber.isWeakHomotopyEquivalence_map (f := F.classifyingSpaceMap.hom)
    (f' := π.classifyingSpaceMap.hom)
    (Comma.idArrow F).isWeakHomotopyEquivalence_classifyingSpaceMap (b := .id _) .id
    (by rw [ContinuousMap.id_comp, ← TopCat.hom_comp, ← classifyingSpaceMap_comp,
      Comma.idArrow_comp_snd]) (k := vertex d) (k' := vertex d) (ContinuousMap.id_apply _)
  -- The two comparison maps agree under `K` and the map of homotopy fibres.
  rw [← hmap.postcomp_iff]
  convert hK using 1
  ext p : 2
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, MappingPathFiber.map_val]
  refine Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_)
  · rw [costructuredArrowToHomotopyFiber_apply_val_fst,
      costructuredArrowToHomotopyFiber_apply_val_fst]
    -- Both functors send `f : F c ⟶ d` to `𝟙 (F c)`.
    have h : CostructuredArrow.proj F d ⋙ Comma.idArrow F = K ⋙ CostructuredArrow.proj π d := rfl
    simpa using congrArg (fun K ↦ K.classifyingSpaceMap p) h
  · refine (costructuredArrowToHomotopyFiber_apply_val_snd_apply F d p t).trans <|
      .trans ?_ (costructuredArrowToHomotopyFiber_apply_val_snd_apply π d _ t).symm
    -- The components of both tautological transformations at `f : F c ⟶ d` are `f`.
    exact NatTrans.classifyingSpaceHomotopy_whiskerLeft_apply K (CostructuredArrow.ι d π) t p

/-- The hypothesis of the dual of Quillen's Theorem B for `F` is that of Quillen's Theorem B for
`F.op`. -/
private lemma isWeakHomotopyEquivalence_costructuredArrow_map_op
    (hF : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (StructuredArrow.map (T := F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    ⦃d d' : Dᵒᵖ⦄ (g : d ⟶ d') :
    (CostructuredArrow.map (S := F.op) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
  have := (structuredArrowOpEquivalence F d.unop).isEquivalence_functor
  have := (structuredArrowOpEquivalence F d'.unop).isEquivalence_functor
  -- Both functors send `f : d.unop ⟶ F c` to `f.op` followed by `g`.
  have h : (structuredArrowOpEquivalence F d.unop).functor ⋙ CostructuredArrow.map (S := F.op) g =
      (StructuredArrow.map (T := F) g.unop).op ⋙ (structuredArrowOpEquivalence F d'.unop).functor :=
    rfl
  rw [← (isWeakHomotopyEquivalence_classifyingSpaceMap
      (structuredArrowOpEquivalence F d.unop).functor).precomp_iff, ← TopCat.hom_comp,
    ← classifyingSpaceMap_comp, h, classifyingSpaceMap_comp, TopCat.hom_comp]
  exact (isWeakHomotopyEquivalence_classifyingSpaceMap _).comp
    ((isWeakHomotopyEquivalence_classifyingSpaceMap_op_iff _).2 (hF _))

/-- The dual of **Quillen's Theorem B**: if the functors
`StructuredArrow d' F ⥤ StructuredArrow d F` given by composition with the arrows `d ⟶ d'` of `D`
induce weak homotopy equivalences of classifying spaces, then the comparison map from the
classifying space of `StructuredArrow d F` to the homotopy fibre of `BF` over the vertex of `d` is a
weak homotopy equivalence for every `d`. It lies over `BC` by
`CategoryTheory.Functor.proj_comp_structuredArrowToHomotopyFiber`. -/
theorem isWeakHomotopyEquivalence_structuredArrowToHomotopyFiber
    (hF : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (StructuredArrow.map (T := F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    (d : D) : (F.structuredArrowToHomotopyFiber d).IsWeakHomotopyEquivalence := by
  -- Apply the theorem to `F.op`, using `(StructuredArrow d F)ᵒᵖ ≌ CostructuredArrow F.op (op d)`.
  let E := (structuredArrowOpEquivalence F d).functor
  have : E.IsEquivalence := (structuredArrowOpEquivalence F d).isEquivalence_functor
  have hop := (F.op.isWeakHomotopyEquivalence_costructuredArrowToHomotopyFiber
    (isWeakHomotopyEquivalence_costructuredArrow_map_op F hF) (op d)).comp
      E.isWeakHomotopyEquivalence_classifyingSpaceMap
  have hnat : (opHomeomorph D).toContinuousMap.comp F.op.classifyingSpaceMap.hom =
      F.classifyingSpaceMap.hom.comp (opHomeomorph C).toContinuousMap :=
    ContinuousMap.ext (opHomeomorph_classifyingSpaceMap_op F)
  have hv : (opHomeomorph D).toContinuousMap (vertex (op d)) = vertex d := opHomeomorph_vertex d
  have hmap := MappingPathFiber.isWeakHomotopyEquivalence_map (f := F.op.classifyingSpaceMap.hom)
    (f' := F.classifyingSpaceMap.hom) (opHomeomorph C).isWeakHomotopyEquivalence
    (opHomeomorph D).isWeakHomotopyEquivalence hnat hv
  rw [← (opHomeomorph (StructuredArrow d F)).isWeakHomotopyEquivalence.precomp_iff]
  convert hmap.comp hop using 1
  ext p : 2
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    MappingPathFiber.map_val]
  refine Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_)
  · rw [structuredArrowToHomotopyFiber_apply_val_fst,
      costructuredArrowToHomotopyFiber_apply_val_fst]
    -- Both functors send `f : d ⟶ F c` to `c`.
    have h : (StructuredArrow.proj d F).op = E ⋙ CostructuredArrow.proj F.op (op d) := rfl
    refine (opHomeomorph_classifyingSpaceMap_op _ p).symm.trans ?_
    simp [h]
  · refine (structuredArrowToHomotopyFiber_apply_val_snd_apply F d _ t).trans <|
      .trans ?_ (congrArg (opHomeomorph D)
        (costructuredArrowToHomotopyFiber_apply_val_snd_apply F.op (op d) _ t)).symm
    refine (opHomeomorph_classifyingSpaceHomotopy_op (StructuredArrow.ι d F) t p).symm.trans ?_
    -- The components of both transformations at `f : d ⟶ F c` are `f.op`.
    exact congrArg (opHomeomorph D) (NatTrans.classifyingSpaceHomotopy_whiskerLeft_apply E
      (CostructuredArrow.ι (op d) F.op) t p)

/-! ### The homotopy-cartesian squares -/

/-- The functor `CostructuredArrow F d ⥤ Over d`, which sends `f : F c ⟶ d` to `f` and forgets `c`,
lies over `F : C ⥤ D`, so the classifying spaces form a commutative square. -/
theorem commSq_classifyingSpaceMap_toOver (d : D) :
    CommSq (CostructuredArrow.proj F d).classifyingSpaceMap
      (CostructuredArrow.toOver F d).classifyingSpaceMap F.classifyingSpaceMap
      (Over.forget d).classifyingSpaceMap where
  w := by
    -- Both composites of functors send an arrow `f : F c ⟶ d` to `F c`, by definition.
    have h : CostructuredArrow.proj F d ⋙ F = CostructuredArrow.toOver F d ⋙ Over.forget d := rfl
    rw [← classifyingSpaceMap_comp, h, classifyingSpaceMap_comp]

/-- The square of the classifying spaces of `CostructuredArrow F d`, `Over d`, `C` and `D` is
homotopy-cartesian if and only if the comparison map from the classifying space of
`CostructuredArrow F d` to the homotopy fibre of `BF` over the vertex of `d` is a weak homotopy
equivalence. -/
theorem isHomotopyCartesian_classifyingSpaceMap_toOver_iff (d : D) :
    (F.commSq_classifyingSpaceMap_toOver d).IsHomotopyCartesian ↔
      (F.costructuredArrowToHomotopyFiber d).IsWeakHomotopyEquivalence := by
  have : ContractibleSpace (classifyingSpace (Over d)) :=
    Over.mkIdTerminal.contractibleSpace_classifyingSpace
  -- The morphisms to the terminal object `𝟙 d` of `Over d` contract `B(Over d)` to its vertex.
  let η : 𝟭 _ ⋙ CostructuredArrow.toOver F d ⟶ (Functor.const _).obj (Over.mk (𝟙 d)) :=
    { app X := Over.homMk X.hom (Category.comp_id _)
      naturality _ _ _ := Over.mkIdTerminal.hom_ext _ _ }
  rw [CommSq.isHomotopyCartesian_iff, isHomotopyCartesian_iff_map_comp_of_section _
    (η.homotopyFiberLift.property.trans (by rw [classifyingSpaceMap_id, TopCat.hom_id]))
    (classifyingSpaceMap_vertex _ _ : _ = vertex d)]
  refine iff_of_eq (congrArg _ ?_)
  ext p : 2
  rw [ContinuousMap.comp_apply, MappingPathFiber.map_val]
  refine Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_)
  · simp
  · rw [costructuredArrowToHomotopyFiber_apply_val_snd_apply, ContinuousMap.comp_apply,
      ← MappingPathFiber.Lift.path_apply, NatTrans.path_homotopyFiberLift_apply]
    -- The component of `η` at `f : F c ⟶ d` is `f`.
    exact (NatTrans.classifyingSpaceHomotopy_whiskerRight_apply η (Over.forget d) t p).symm

/-- **Quillen's Theorem B** for squares: if composition with the arrows `d ⟶ d'` of `D` induces weak
homotopy equivalences from the classifying space of `CostructuredArrow F d` to that of
`CostructuredArrow F d'`, then the square of the classifying spaces of `CostructuredArrow F d`,
`Over d`, `C` and `D` is homotopy-cartesian for every `d`. -/
theorem isHomotopyCartesian_classifyingSpaceMap_toOver
    (hF : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (CostructuredArrow.map (S := F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    (d : D) : (F.commSq_classifyingSpaceMap_toOver d).IsHomotopyCartesian :=
  (F.isHomotopyCartesian_classifyingSpaceMap_toOver_iff d).2
    (F.isWeakHomotopyEquivalence_costructuredArrowToHomotopyFiber hF d)

/-- The functor `StructuredArrow d F ⥤ Under d`, which sends `f : d ⟶ F c` to `f` and forgets `c`,
lies over `F : C ⥤ D`, so the classifying spaces form a commutative square. -/
theorem commSq_classifyingSpaceMap_toUnder (d : D) :
    CommSq (StructuredArrow.proj d F).classifyingSpaceMap
      (StructuredArrow.toUnder d F).classifyingSpaceMap F.classifyingSpaceMap
      (Under.forget d).classifyingSpaceMap where
  w := by
    -- Both composites of functors send an arrow `f : d ⟶ F c` to `F c`, by definition.
    have h : StructuredArrow.proj d F ⋙ F = StructuredArrow.toUnder d F ⋙ Under.forget d := rfl
    rw [← classifyingSpaceMap_comp, h, classifyingSpaceMap_comp]

/-- The square of the classifying spaces of `StructuredArrow d F`, `Under d`, `C` and `D` is
homotopy-cartesian if and only if the comparison map from the classifying space of
`StructuredArrow d F` to the homotopy fibre of `BF` over the vertex of `d` is a weak homotopy
equivalence. -/
theorem isHomotopyCartesian_classifyingSpaceMap_toUnder_iff (d : D) :
    (F.commSq_classifyingSpaceMap_toUnder d).IsHomotopyCartesian ↔
      (F.structuredArrowToHomotopyFiber d).IsWeakHomotopyEquivalence := by
  have : ContractibleSpace (classifyingSpace (Under d)) :=
    Under.mkIdInitial.contractibleSpace_classifyingSpace
  -- The morphisms from the initial object `𝟙 d` of `Under d` contract `B(Under d)` to its vertex.
  let θ : (Functor.const _).obj (Under.mk (𝟙 d)) ⟶ 𝟭 _ ⋙ StructuredArrow.toUnder d F :=
    { app X := Under.homMk X.hom (Category.id_comp _)
      naturality _ _ _ := Under.mkIdInitial.hom_ext _ _ }
  rw [CommSq.isHomotopyCartesian_iff, isHomotopyCartesian_iff_map_comp_of_section _
    (θ.homotopyFiberLiftSymm.property.trans (by rw [classifyingSpaceMap_id, TopCat.hom_id]))
    (classifyingSpaceMap_vertex _ _ : _ = vertex d)]
  refine iff_of_eq (congrArg _ ?_)
  ext p : 2
  rw [ContinuousMap.comp_apply, MappingPathFiber.map_val]
  refine Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_)
  · simp
  · rw [structuredArrowToHomotopyFiber_apply_val_snd_apply, ContinuousMap.comp_apply,
      ← MappingPathFiber.Lift.path_apply, NatTrans.path_homotopyFiberLiftSymm_apply]
    -- The component of `θ` at `f : d ⟶ F c` is `f`.
    exact (NatTrans.classifyingSpaceHomotopy_whiskerRight_apply θ (Under.forget d) (σ t) p).symm

/-- The dual of **Quillen's Theorem B** for squares: if composition with the arrows `d ⟶ d'` of `D`
induces weak homotopy equivalences from the classifying space of `StructuredArrow d' F` to that of
`StructuredArrow d F`, then the square of the classifying spaces of `StructuredArrow d F`,
`Under d`, `C` and `D` is homotopy-cartesian for every `d`. -/
theorem isHomotopyCartesian_classifyingSpaceMap_toUnder
    (hF : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (StructuredArrow.map (T := F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    (d : D) : (F.commSq_classifyingSpaceMap_toUnder d).IsHomotopyCartesian :=
  (F.isHomotopyCartesian_classifyingSpaceMap_toUnder_iff d).2
    (F.isWeakHomotopyEquivalence_structuredArrowToHomotopyFiber hF d)

/-! ### The strict fibres -/

section FiberComma

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}

/-- For a functor `F` with a cleavage, the inclusion of the strict fibre over `d` in
`StructuredArrow d F` induces a weak homotopy equivalence of classifying spaces. -/
theorem isWeakHomotopyEquivalence_mapOfFunctor_toStructuredArrow (L : F.Cleavage) (d : D) :
    (mapOfFunctor (Fiber.toStructuredArrow F d)).IsWeakHomotopyEquivalence :=
  have := (L.structuredArrowAdjunction d).isLeftAdjoint
  isWeakHomotopyEquivalence_mapOfFunctor _

/-- For a functor `F` with a cocleavage, the inclusion of the strict fibre over `d` in
`CostructuredArrow F d` induces a weak homotopy equivalence of classifying spaces. -/
theorem isWeakHomotopyEquivalence_mapOfFunctor_toCostructuredArrow (K : F.Cocleavage) (d : D) :
    (mapOfFunctor (Fiber.toCostructuredArrow F d)).IsWeakHomotopyEquivalence :=
  have := (K.costructuredArrowAdjunction d).isRightAdjoint
  isWeakHomotopyEquivalence_mapOfFunctor_of_isRightAdjoint _

/-- For a functor `F` with a cleavage, composition with `g : d ⟶ d'` induces a weak homotopy
equivalence of classifying spaces from `StructuredArrow d' F` to `StructuredArrow d F` if and only
if the pullback functor along `g` does so from the strict fibre over `d'` to that over `d`. -/
theorem isWeakHomotopyEquivalence_classifyingSpaceMap_structuredArrow_map_iff (L : F.Cleavage)
    {d d' : D} (g : d ⟶ d') :
    (StructuredArrow.map (T := F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence ↔
      (L.pullback g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
  simp only [← mapOfFunctor_eq_classifyingSpaceMap]
  rw [← (isWeakHomotopyEquivalence_mapOfFunctor_toStructuredArrow L d').precomp_iff,
    ← (isWeakHomotopyEquivalence_mapOfFunctor_toStructuredArrow L d).postcomp_iff,
    ← mapOfFunctor_comp, ← mapOfFunctor_comp]
  exact (isWeakHomotopyEquivalence_mapOfFunctor_iff_of_natTrans
    (L.pullbackToStructuredArrow g)).symm

/-- For a functor `F` with a cocleavage, composition with `g : d ⟶ d'` induces a weak homotopy
equivalence of classifying spaces from `CostructuredArrow F d` to `CostructuredArrow F d'` if and
only if the pushforward functor along `g` does so from the strict fibre over `d` to that over
`d'`. -/
theorem isWeakHomotopyEquivalence_classifyingSpaceMap_costructuredArrow_map_iff (K : F.Cocleavage)
    {d d' : D} (g : d ⟶ d') :
    (CostructuredArrow.map (S := F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence ↔
      (K.pushforward g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
  simp only [← mapOfFunctor_eq_classifyingSpaceMap]
  rw [← (isWeakHomotopyEquivalence_mapOfFunctor_toCostructuredArrow K d).precomp_iff,
    ← (isWeakHomotopyEquivalence_mapOfFunctor_toCostructuredArrow K d').postcomp_iff,
    ← mapOfFunctor_comp, ← mapOfFunctor_comp]
  exact isWeakHomotopyEquivalence_mapOfFunctor_iff_of_natTrans (K.pushforwardToCostructuredArrow g)

end FiberComma

section Fiber

variable {F}

/-- **Quillen's Theorem B for prefibred functors**: let `L` be a cleavage of `F`, which exists if
`F` is prefibred (`CategoryTheory.Functor.IsPreFibered.cleavage`). If the pullback functors between
the strict fibres of `F` induce weak homotopy equivalences of classifying spaces, then
`B(F⁻¹(d)) → BC → BD` is a homotopy fibre sequence for every `d`: the classifying space of the
strict fibre of `F` over `d` is weakly equivalent to the homotopy fibre of `BF` over the vertex of
`d`, by the inclusion as constant paths. -/
theorem isWeakHomotopyEquivalence_ofFiber_comp_of_cleavage
    (L : F.Cleavage) (hL : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (L.pullback g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) (d : D) :
    ((MappingPathFiber.ofFiber F.classifyingSpaceMap.hom (vertex d)).comp
      (F.classifyingSpaceFiberMap d)).IsWeakHomotopyEquivalence := by
  rw [← structuredArrowToHomotopyFiber_comp_toStructuredArrow]
  have h ⦃d d' : D⦄ (g : d ⟶ d') :=
    (isWeakHomotopyEquivalence_classifyingSpaceMap_structuredArrow_map_iff L g).2 (hL g)
  exact (F.isWeakHomotopyEquivalence_structuredArrowToHomotopyFiber h d).comp
    (mapOfFunctor_eq_classifyingSpaceMap (Fiber.toStructuredArrow F d) ▸
      isWeakHomotopyEquivalence_mapOfFunctor_toStructuredArrow L d)

/-- **Quillen's Theorem B for precofibred functors**: let `K` be a cocleavage of `F`, which exists
if `F.op` is prefibred (`CategoryTheory.Functor.IsPreFibered.cocleavage`). If the pushforward
functors between the strict fibres of `F` induce weak homotopy equivalences of classifying spaces,
then `B(F⁻¹(d)) → BC → BD` is a homotopy fibre sequence for every `d`, by the inclusion of the
strict fibres as constant paths. -/
theorem isWeakHomotopyEquivalence_ofFiber_comp_of_cocleavage
    (K : F.Cocleavage) (hK : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (K.pushforward g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) (d : D) :
    ((MappingPathFiber.ofFiber F.classifyingSpaceMap.hom (vertex d)).comp
      (F.classifyingSpaceFiberMap d)).IsWeakHomotopyEquivalence := by
  rw [← costructuredArrowToHomotopyFiber_comp_toCostructuredArrow]
  have h ⦃d d' : D⦄ (g : d ⟶ d') :=
    (isWeakHomotopyEquivalence_classifyingSpaceMap_costructuredArrow_map_iff K g).2 (hK g)
  exact (F.isWeakHomotopyEquivalence_costructuredArrowToHomotopyFiber h d).comp
    (mapOfFunctor_eq_classifyingSpaceMap (Fiber.toCostructuredArrow F d) ▸
      isWeakHomotopyEquivalence_mapOfFunctor_toCostructuredArrow K d)

end Fiber

/-- For an isofibration `F` over a groupoid, `B(F⁻¹(d)) → BC → BD` is a homotopy fibre sequence for
every `d`, by the inclusion of the strict fibres as constant paths: the pullback functors between
the strict fibres are equivalences of categories. -/
theorem isWeakHomotopyEquivalence_ofFiber_comp_of_isGroupoid
    [IsGroupoid D] [F.IsIsofibration] (d : D) :
    ((MappingPathFiber.ofFiber F.classifyingSpaceMap.hom (vertex d)).comp
      (F.classifyingSpaceFiberMap d)).IsWeakHomotopyEquivalence :=
  have := IsIsofibration.isFibered_of_isGroupoid F
  isWeakHomotopyEquivalence_ofFiber_comp_of_cleavage
    (IsPreFibered.cleavage F) (fun _ _ _ ↦ isWeakHomotopyEquivalence_classifyingSpaceMap _) d

end Functor

end CategoryTheory

namespace TauCeti.CategoryTheory.classifyingSpace

open CategoryTheory.Functor

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C] {D : Type u₃}
  [Category.{v₃} D]

/-- The functor which `F : C ⥤ D` induces between small categories in one universe. -/
private abbrev small (F : C ⥤ D) : AsSmall.{max u₃ v₃} C ⥤ AsSmall.{max u₂ v₂} D :=
  AsSmall.down ⋙ F ⋙ AsSmall.up

/-- Reduction of a homotopy fibre sequence `BJ → BC → BD`, for categories in different universes, to
the functor `small F` between small categories in one universe: if the strict fibre of `small F`
over the image of `d` is weakly equivalent to the homotopy fibre, then the map from `BJ` to the
homotopy fibre of `BF` is a weak homotopy equivalence if and only if the functor from `J` to the
strict fibre of `F` over `d` induces one. -/
private theorem isWeakHomotopyEquivalence_toHomotopyFiber_iff_of_asSmall (K : J ⥤ C) (F : C ⥤ D)
    {d : D} (h : K ⋙ F = (Functor.const J).obj d)
    (hF : ((MappingPathFiber.ofFiber (small F).classifyingSpaceMap.hom
      (vertex (AsSmall.up.obj d))).comp
      ((small F).classifyingSpaceFiberMap (AsSmall.up.obj d))).IsWeakHomotopyEquivalence) :
    (toHomotopyFiber K F h).IsWeakHomotopyEquivalence ↔
      (mapOfFunctor (Fiber.inducedFunctor h)).IsWeakHomotopyEquivalence := by
  have w : AsSmall.up ⋙ small F = F ⋙ AsSmall.up := AsSmall.up_comp_down_comp_comp_up F
  -- The strict fibre of `small F` is equivalent to that of `F`.
  have : (Fiber.mapSquare w d).IsEquivalence := Fiber.isEquivalence_mapSquare_asSmall F d
  rw [← map_id_comp_toHomotopyFiber_fiberInclusion] at hF
  replace hF := (MappingPathFiber.isWeakHomotopyEquivalence_map .id .id _ _).postcomp_iff.1 hF
  have hK : K ⋙ AsSmall.up =
      (Fiber.inducedFunctor h ⋙ Fiber.mapSquare w d) ⋙ Fiber.fiberInclusion := by
    rw [Functor.assoc, Fiber.mapSquare_comp_fiberInclusion, ← Functor.assoc,
      Fiber.inducedFunctor_comp]
  have key := map_comp_toHomotopyFiber K F h (d' := AsSmall.up.obj d)
    Fiber.fiberInclusion_comp_eq_const hK w.symm rfl
  have hup := MappingPathFiber.isWeakHomotopyEquivalence_map
    (isWeakHomotopyEquivalence_mapOfFunctor (AsSmall.up : C ⥤ AsSmall.{max u₃ v₃} C))
    (isWeakHomotopyEquivalence_mapOfFunctor (AsSmall.up : D ⥤ AsSmall.{max u₂ v₂} D))
    (by rw [← mapOfFunctor_comp, ← mapOfFunctor_comp, w]) (mapOfFunctor_vertex AsSmall.up d)
  rw [← hup.postcomp_iff, key, hF.postcomp_iff, mapOfFunctor_comp,
    (isWeakHomotopyEquivalence_mapOfFunctor _).postcomp_iff]

/-- Let `F : C ⥤ D` be an isofibration over a groupoid, and let `K : J ⥤ C` be a functor whose
composite with `F` is constant at `d`. Then `BJ → BC → BD` is a homotopy fibre sequence, that is,
the map from `BJ` to the homotopy fibre of `BF` over the vertex of `d` is a weak homotopy
equivalence, if and only if the functor from `J` to the strict fibre of `F` over `d` induces a weak
homotopy equivalence of classifying spaces. The three categories may lie in different universes. -/
theorem isWeakHomotopyEquivalence_toHomotopyFiber_iff [IsGroupoid D] (K : J ⥤ C) (F : C ⥤ D)
    [F.IsIsofibration] {d : D} (h : K ⋙ F = (Functor.const J).obj d) :
    (toHomotopyFiber K F h).IsWeakHomotopyEquivalence ↔
      (mapOfFunctor (Fiber.inducedFunctor h)).IsWeakHomotopyEquivalence := by
  have : IsGroupoid (AsSmall.{max u₂ v₂} D) := ⟨fun f ↦ isIso_of_reflects_iso f AsSmall.down⟩
  have : (AsSmall.down : AsSmall.{max u₃ v₃} C ⥤ C).IsIsofibration :=
    .of_obj_surjective _ fun X ↦ ⟨AsSmall.up.obj X, by simp⟩
  have : (AsSmall.up : D ⥤ AsSmall.{max u₂ v₂} D).IsIsofibration :=
    .of_obj_surjective _ fun X ↦ ⟨AsSmall.down.obj X, ULift.ext (by simp)⟩
  exact isWeakHomotopyEquivalence_toHomotopyFiber_iff_of_asSmall K F h
    (isWeakHomotopyEquivalence_ofFiber_comp_of_isGroupoid _ _)

/-- In a strictly commuting square `F ⋙ q = p ⋙ f`, let `F` be an equivalence which restricts to an
equivalence from the strict fibre of `p` over `d` to that of `q` over `f.obj d`, and let `f` be
fully faithful. Then the inclusion of the strict fibre of `p` in `CostructuredArrow p d` induces a
weak homotopy equivalence if and only if the inclusion of the strict fibre of `q` in
`CostructuredArrow q (f.obj d)` does. -/
private theorem isWeakHomotopyEquivalence_mapOfFunctor_toCostructuredArrow_iff_of_mapSquare
    {𝒮 𝒯 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒯] [Category* 𝒳] [Category* 𝒴] {p : 𝒳 ⥤ 𝒮}
    {q : 𝒴 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} [F.IsEquivalence] [f.Full] [f.Faithful]
    (w : F ⋙ q = p ⋙ f) (d : 𝒮) [(Fiber.mapSquare w d).IsEquivalence] :
    (mapOfFunctor (Fiber.toCostructuredArrow p d)).IsWeakHomotopyEquivalence ↔
      (mapOfFunctor (Fiber.toCostructuredArrow q (f.obj d))).IsWeakHomotopyEquivalence := by
  have h := Fiber.mapSquare_comp_fiberInclusion w d
  let Ψ : CostructuredArrow p d ⥤ CostructuredArrow q (f.obj d) :=
    CostructuredArrow.map₂ (eqToHom w) (𝟙 _)
  have : Ψ.IsEquivalence := CostructuredArrow.isEquivalenceMap₂ _ _
  let β : Fiber.mapSquare w d ⋙ Fiber.toCostructuredArrow q (f.obj d) ≅
      Fiber.toCostructuredArrow p d ⋙ Ψ :=
    NatIso.ofComponents
      (fun X ↦ CostructuredArrow.isoMk ((eqToIso h).app X) (by simp [Ψ, eqToHom_app, eqToHom_map]))
      fun u ↦ by ext; simpa [Ψ] using (eqToHom h).naturality u
  rw [← (isWeakHomotopyEquivalence_mapOfFunctor Ψ).postcomp_iff, ← mapOfFunctor_comp,
    ← isWeakHomotopyEquivalence_mapOfFunctor_iff_of_natTrans β.hom, mapOfFunctor_comp,
    (isWeakHomotopyEquivalence_mapOfFunctor _).precomp_iff]

/-- **Theorem B for precofibred functors, in arbitrary universes.** Let `F : C ⥤ D` be a functor
with a cocleavage whose pushforward functors induce weak homotopy equivalences of classifying
spaces, and let `K : J ⥤ C` be a functor whose composite with `F` is constant at `d`. Then
`BJ → BC → BD` is a homotopy fibre sequence if and only if the functor from `J` to the strict fibre
of `F` over `d` induces a weak homotopy equivalence of classifying spaces. -/
theorem isWeakHomotopyEquivalence_toHomotopyFiber_iff_of_cocleavage (K : J ⥤ C) {F : C ⥤ D}
    (L : F.Cocleavage) (hL : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (L.pushforward g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    {d : D} (h : K ⋙ F = (Functor.const J).obj d) :
    (toHomotopyFiber K F h).IsWeakHomotopyEquivalence ↔
      (mapOfFunctor (Fiber.inducedFunctor h)).IsWeakHomotopyEquivalence := by
  -- The comma categories of `small F` are equivalent to those of `F`, compatibly with composition.
  let Φ (e : AsSmall.{max u₂ v₂} D) :
      CostructuredArrow (small F) e ⥤ CostructuredArrow F (AsSmall.down.obj e) :=
    CostructuredArrow.map₂ (eqToHom (AsSmall.down_comp_comp_up_comp_down F).symm) (𝟙 _)
  have hΦ (e) : (Φ e).IsEquivalence := CostructuredArrow.isEquivalenceMap₂ _ _
  have hmap ⦃e e' : AsSmall.{max u₂ v₂} D⦄ (g : e ⟶ e') :
      (CostructuredArrow.map (S := small F)
        g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
    let α : CostructuredArrow.map (S := small F) g ⋙ Φ e' ≅
        Φ e ⋙ CostructuredArrow.map (S := F) (AsSmall.down.map g) :=
      NatIso.ofComponents
        (fun X ↦ CostructuredArrow.isoMk (Iso.refl _)
          (by simp [-AsSmall.down_map, Φ, eqToHom_app]))
        fun f ↦ by ext; simp [-AsSmall.down_map, Φ]
    have hg := (isWeakHomotopyEquivalence_classifyingSpaceMap_costructuredArrow_map_iff L
      (AsSmall.down.map g)).2 (hL _)
    rw [← mapOfFunctor_eq_classifyingSpaceMap] at hg ⊢
    rw [← (isWeakHomotopyEquivalence_mapOfFunctor (Φ e')).postcomp_iff, ← mapOfFunctor_comp,
      isWeakHomotopyEquivalence_mapOfFunctor_iff_of_natTrans α.hom, mapOfFunctor_comp]
    exact hg.comp (isWeakHomotopyEquivalence_mapOfFunctor (Φ e))
  refine isWeakHomotopyEquivalence_toHomotopyFiber_iff_of_asSmall K F h ?_
  rw [← costructuredArrowToHomotopyFiber_comp_toCostructuredArrow]
  refine ((small F).isWeakHomotopyEquivalence_costructuredArrowToHomotopyFiber hmap _).comp ?_
  -- The strict fibre of `small F` is equivalent to that of `F`, compatibly with the inclusions.
  rw [← mapOfFunctor_eq_classifyingSpaceMap]
  exact (isWeakHomotopyEquivalence_mapOfFunctor_toCostructuredArrow_iff_of_mapSquare
    (AsSmall.up_comp_down_comp_comp_up F) d).1
    (isWeakHomotopyEquivalence_mapOfFunctor_toCostructuredArrow L d)

/-- In a strictly commuting square `F ⋙ q = p ⋙ f`, let `F` be an equivalence which restricts to an
equivalence from the strict fibre of `p` over `d` to that of `q` over `f.obj d`, and let `f` be
fully faithful. Then the inclusion of the strict fibre of `p` in `StructuredArrow d p` induces a
weak homotopy equivalence if and only if the inclusion of the strict fibre of `q` in
`StructuredArrow (f.obj d) q` does. -/
private theorem isWeakHomotopyEquivalence_mapOfFunctor_toStructuredArrow_iff_of_mapSquare
    {𝒮 𝒯 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒯] [Category* 𝒳] [Category* 𝒴] {p : 𝒳 ⥤ 𝒮}
    {q : 𝒴 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} [F.IsEquivalence] [f.Full] [f.Faithful]
    (w : F ⋙ q = p ⋙ f) (d : 𝒮) [(Fiber.mapSquare w d).IsEquivalence] :
    (mapOfFunctor (Fiber.toStructuredArrow p d)).IsWeakHomotopyEquivalence ↔
      (mapOfFunctor (Fiber.toStructuredArrow q (f.obj d))).IsWeakHomotopyEquivalence := by
  have h := Fiber.mapSquare_comp_fiberInclusion w d
  let Ψ : StructuredArrow d p ⥤ StructuredArrow (f.obj d) q :=
    StructuredArrow.map₂ (𝟙 _) (eqToHom w.symm)
  have : Ψ.IsEquivalence := StructuredArrow.isEquivalenceMap₂ _ _
  let β : Fiber.mapSquare w d ⋙ Fiber.toStructuredArrow q (f.obj d) ≅
      Fiber.toStructuredArrow p d ⋙ Ψ :=
    NatIso.ofComponents
      (fun X ↦ StructuredArrow.isoMk ((eqToIso h).app X) (by simp [Ψ, eqToHom_app, eqToHom_map]))
      fun u ↦ by ext; simpa [Ψ] using (eqToHom h).naturality u
  rw [← (isWeakHomotopyEquivalence_mapOfFunctor Ψ).postcomp_iff, ← mapOfFunctor_comp,
    ← isWeakHomotopyEquivalence_mapOfFunctor_iff_of_natTrans β.hom, mapOfFunctor_comp,
    (isWeakHomotopyEquivalence_mapOfFunctor _).precomp_iff]

/-- **Theorem B for prefibred functors, in arbitrary universes.** Let `F : C ⥤ D` be a functor with
a cleavage whose pullback functors induce weak homotopy equivalences of classifying spaces, and let
`K : J ⥤ C` be a functor whose composite with `F` is constant at `d`. Then `BJ → BC → BD` is a
homotopy fibre sequence if and only if the functor from `J` to the strict fibre of `F` over `d`
induces a weak homotopy equivalence of classifying spaces. -/
theorem isWeakHomotopyEquivalence_toHomotopyFiber_iff_of_cleavage (K : J ⥤ C) {F : C ⥤ D}
    (L : F.Cleavage) (hL : ∀ ⦃d d' : D⦄ (g : d ⟶ d'),
      (L.pullback g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence)
    {d : D} (h : K ⋙ F = (Functor.const J).obj d) :
    (toHomotopyFiber K F h).IsWeakHomotopyEquivalence ↔
      (mapOfFunctor (Fiber.inducedFunctor h)).IsWeakHomotopyEquivalence := by
  -- The comma categories of `small F` are equivalent to those of `F`, compatibly with composition.
  let Φ (e : AsSmall.{max u₂ v₂} D) :
      StructuredArrow e (small F) ⥤ StructuredArrow (AsSmall.down.obj e) F :=
    StructuredArrow.map₂ (𝟙 _) (eqToHom (AsSmall.down_comp_comp_up_comp_down F))
  have hΦ (e) : (Φ e).IsEquivalence := StructuredArrow.isEquivalenceMap₂ _ _
  have hmap ⦃e e' : AsSmall.{max u₂ v₂} D⦄ (g : e ⟶ e') :
      (StructuredArrow.map (T := small F) g).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence := by
    let α : StructuredArrow.map (T := small F) g ⋙ Φ e ≅
        Φ e' ⋙ StructuredArrow.map (T := F) (AsSmall.down.map g) :=
      NatIso.ofComponents
        (fun X ↦ StructuredArrow.isoMk (Iso.refl _)
          (by simp [-AsSmall.down_map, Φ, eqToHom_app]))
        fun f ↦ by ext; simp [-AsSmall.down_map, Φ]
    have hg := (isWeakHomotopyEquivalence_classifyingSpaceMap_structuredArrow_map_iff L
      (AsSmall.down.map g)).2 (hL _)
    rw [← mapOfFunctor_eq_classifyingSpaceMap] at hg ⊢
    rw [← (isWeakHomotopyEquivalence_mapOfFunctor (Φ e)).postcomp_iff, ← mapOfFunctor_comp,
      isWeakHomotopyEquivalence_mapOfFunctor_iff_of_natTrans α.hom, mapOfFunctor_comp]
    exact hg.comp (isWeakHomotopyEquivalence_mapOfFunctor (Φ e'))
  refine isWeakHomotopyEquivalence_toHomotopyFiber_iff_of_asSmall K F h ?_
  rw [← structuredArrowToHomotopyFiber_comp_toStructuredArrow]
  refine ((small F).isWeakHomotopyEquivalence_structuredArrowToHomotopyFiber hmap _).comp ?_
  -- The strict fibre of `small F` is equivalent to that of `F`, compatibly with the inclusions.
  rw [← mapOfFunctor_eq_classifyingSpaceMap]
  exact (isWeakHomotopyEquivalence_mapOfFunctor_toStructuredArrow_iff_of_mapSquare
    (AsSmall.up_comp_down_comp_comp_up F) d).1
    (isWeakHomotopyEquivalence_mapOfFunctor_toStructuredArrow L d)

end TauCeti.CategoryTheory.classifyingSpace
