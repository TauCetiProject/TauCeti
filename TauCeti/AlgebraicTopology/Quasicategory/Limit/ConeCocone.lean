/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Iterated
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# The functor from cones to cocones given by colimits

Let `p : K ⟶ C` be a diagram in a quasicategory. A cone `x` over `p` is a diagram `Δ[0] ⋆ K ⟶ C`;
a colimit cocone `e x` under it has an underlying cocone under `p`. This file shows that `x ↦ e x`
is a functor from the homotopy category of `C_{/p}` to that of `C_{p/}`
(`SSet.slice.under.colimitFunctor`). If moreover every `e x`, read as a cone over its underlying
cocone, is a limit cone, and every cocone under `p` arises in this way, then the functor is an
equivalence (`SSet.slice.under.colimitEquivalence`).

The case of two points `K = ∂Δ[1]` with values at a zero vertex is the suspension functor of a
pointed quasicategory: `e x` is then a pushout square with two zero corners, and in a stable
quasicategory these squares are also pullback squares.

Since colimit cocones are only unique up to contractible choice, the functor is not strictly
defined on simplices. On morphisms it is characterized by the relation
`SSet.slice.under.Compatible e e' φ ψ`, which says that a morphism `φ : x ⟶ x'` of cones and a
morphism `ψ` of the cocones underlying `e` and `e'` form a square which commutes up to homotopy.
If `e` is a colimit cocone, each `φ` has exactly one compatible `ψ`, and this is functorial: the
existence uses that cocones under an edge `x ⟶ x'` of cones and cocones under `x'` agree up to a
trivial fibration, and the compatibility with composition uses the same statement for a triangle
of cones. The relation is self-dual under the exchange of cocones under cones with cones over
cocones (`SSet.slice.under.compatible_toOver_iff`), so that if `e'` is a limit cone then each `ψ`
has exactly one compatible `φ`.

## Main definitions

* `SSet.HomotopyCategory.edgeClass q η`: the class of the image of an edge.
* `SSet.slice.under.Compatible`, `SSet.coslice.over.Compatible`: compatible morphisms of cones and
  cocones.
* `SSet.slice.under.colimitFunctor`: the functor given by colimit cocones.
* `SSet.slice.under.colimitEquivalence`: the equivalence, when colimit cocones are limit cones.

## Main results

* `SSet.slice.under.colimitFunctor_map_eq_iff`: the characterization on morphisms.
* `SSet.slice.under.compatible_toOver_iff`: self-duality of compatibility.
* `SSet.slice.under.isoOfIsInitialVertex`: uniqueness of colimit cocones in the homotopy category.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.13 and §4.3.2.
* J. Lurie, *Higher Algebra*, §1.1.2.
-/

public section

open CategoryTheory MorphismProperty Opposite Simplicial

universe u

namespace SSet

namespace HomotopyCategory

variable {Q Q' T : SSet.{u}}

/-- For a map `q : Q ⟶ T` and an edge `η` of `Q`, the class of `q η` in the homotopy category of
`T`, as a morphism between any two vertices equal to the endpoints of `q η`. -/
noncomputable def edgeClass (q : Q ⟶ T) {a b : Q _⦋0⦌} (η : Q.Edge a b) {z z' : T _⦋0⦌}
    (h : q.app _ a = z) (h' : q.app _ b = z') : mk z ⟶ mk z' :=
  homMk (Edge.mk (q.app _ η.edge) (by rw [← h, ← δ_naturality_apply, η.src_eq])
    (by rw [← h', ← δ_naturality_apply, η.tgt_eq]))

/-- `SSet.HomotopyCategory.edgeClass q η` depends only on the edge `q η`. -/
lemma edgeClass_congr {q : Q ⟶ T} {q' : Q' ⟶ T} {a b : Q _⦋0⦌} {a' b' : Q' _⦋0⦌}
    {η : Q.Edge a b} {η' : Q'.Edge a' b'} {z z' : T _⦋0⦌}
    (h₀ : q.app _ a = z) (h₁ : q.app _ b = z') (h₀' : q'.app _ a' = z) (h₁' : q'.app _ b' = z')
    (h : q.app _ η.edge = q'.app _ η'.edge) :
    edgeClass q η h₀ h₁ = edgeClass q' η' h₀' h₁' := by
  simp only [edgeClass, h]

/-- If `q η` is degenerate, its class is an identity. -/
lemma edgeClass_eq_id (q : Q ⟶ T) {a b : Q _⦋0⦌} {η : Q.Edge a b} {z : T _⦋0⦌}
    (h : q.app _ a = z) (h' : q.app _ b = z) (e : q.app _ η.edge = T.σ 0 z) :
    edgeClass q η h h' = 𝟙 _ := by
  rw [← homMk_id, edgeClass]
  exact congrArg homMk (Edge.ext e)

/-- The class of a composite of edges is the composite of their classes. -/
lemma edgeClass_comp (q : Q ⟶ T) {a b c : Q _⦋0⦌} {η : Q.Edge a b} {η' : Q.Edge b c}
    {η'' : Q.Edge a c} (s : Edge.CompStruct η η' η'') {z z' z'' : T _⦋0⦌}
    (h : q.app _ a = z) (h' : q.app _ b = z') (h'' : q.app _ c = z'') :
    edgeClass q η h h' ≫ edgeClass q η' h' h'' = edgeClass q η'' h h'' := by
  subst h h' h''
  exact homMk_comp_homMk (s.map q)

/-- Parallel edges out of an initial vertex have the same class. -/
private lemma edgeClass_eq_of_isInitialVertex {Q T : SSet.{u}} (q : Q ⟶ T) {a b b' : Q _⦋0⦌}
    (ha : IsInitialVertex a) (η : Q.Edge a b) (η' : Q.Edge a b') (hb : b = b') {z z' : T _⦋0⦌}
    (h h' h'') :
    (edgeClass q η h h' : mk z ⟶ mk z') = edgeClass q η' h h'' := by
  subst hb h h'
  obtain ⟨s⟩ := ha.nonempty_compStruct (.id a) η η'
  rw [← edgeClass_comp q s rfl rfl rfl, edgeClass_eq_id q _ _ (by
    rw [Edge.id_edge, σ_naturality_apply]), Category.id_comp]

/-- Parallel edges into a terminal vertex have the same class. -/
private lemma edgeClass_eq_of_isTerminalVertex {Q T : SSet.{u}} (q : Q ⟶ T) {a b b' : Q _⦋0⦌}
    (ha : IsTerminalVertex a) (η : Q.Edge b a) (η' : Q.Edge b' a) (hb : b = b') {z z' : T _⦋0⦌}
    (h h' h'') :
    (edgeClass q η h h' : mk z ⟶ mk z') = edgeClass q η' h'' h' := by
  subst hb h h'
  obtain ⟨s⟩ := ha.nonempty_compStruct η (.id a) η'
  rw [← edgeClass_comp q s rfl rfl rfl, edgeClass_eq_id q _ _ (by
    rw [Edge.id_edge, σ_naturality_apply]), Category.comp_id]

end HomotopyCategory

open HomotopyCategory

/-- Changing the endpoints of an edge by equalities does not change the underlying simplex. This
is Mathlib's `SSet.Edge.ofEq_edge`, whose left side `rw` does not find when the vertices are given
by maps of simplicial sets. -/
private lemma ofEq_edge {Q : SSet.{u}} {a b a' b' : Q _⦋0⦌} (η : Q.Edge a b) (h : a = a')
    (h' : b = b') : (η.ofEq h h').edge = η.edge :=
  rfl

variable {K C A A' B B' : SSet.{u}} {p : K ⟶ C}

namespace slice

/-! ### Compatible morphisms for cocones under cones -/

/-- Let `e` and `e'` be cocones under the cones `x` and `x'` over `p`. Morphisms `φ : x ⟶ x'` of
cones and `ψ : e ⟶ e'` of the underlying cocones under `p`, in the homotopy categories, are
*compatible* if `φ` is the class of an edge `f` of cones and there is a cocone `m` under `f` which
restricts to `e'` under `x'`, together with an edge under `x` from `e` to the restriction of `m`
whose class is `ψ`. Informally, the square formed by `φ`, `ψ`, `e` and `e'` commutes up to
homotopy, relative to `p`. -/
def under.Compatible {x x' : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌)
    (e' : (under (yonedaEquiv.symm x')) _⦋0⦌) (φ : mk x ⟶ mk x')
    (ψ : mk ((under.π _).app _ e) ⟶ mk ((under.π _).app _ e')) : Prop :=
  ∃ (f : (slice p).Edge x x') (m : (under (yonedaEquiv.symm f.edge)) _⦋0⦌)
    (hm : (under.δ 0 f.edge f.tgt_eq).app _ m = e')
    (ε : (under (yonedaEquiv.symm x)).Edge e ((under.δ 1 f.edge f.src_eq).app _ m)),
    homMk f = φ ∧ edgeClass (under.π _) ε rfl
      (by rw [under.π_app_map_app, ← hm, under.π_app_map_app]) = ψ

/-- The definition of compatible morphisms, unfolded. -/
lemma under.compatible_iff {x x' : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌)
    (e' : (under (yonedaEquiv.symm x')) _⦋0⦌) (φ : mk x ⟶ mk x')
    (ψ : mk ((under.π _).app _ e) ⟶ mk ((under.π _).app _ e')) :
    under.Compatible e e' φ ψ ↔
      ∃ (f : (slice p).Edge x x') (m : (under (yonedaEquiv.symm f.edge)) _⦋0⦌)
        (hm : (under.δ 0 f.edge f.tgt_eq).app _ m = e')
        (ε : (under (yonedaEquiv.symm x)).Edge e ((under.δ 1 f.edge f.src_eq).app _ m)),
        homMk f = φ ∧ edgeClass (under.π _) ε rfl
          (by rw [under.π_app_map_app, ← hm, under.π_app_map_app]) = ψ :=
  Iff.rfl

/-- Restricting the family of cones does not change the class of an underlying edge of cocones. -/
lemma under.edgeClass_map (θ : A' ⟶ A) {f : A ⟶ slice p} {f' : A' ⟶ slice p} (h : θ ≫ f = f')
    {a b : (under f) _⦋0⦌} (η : (under f).Edge a b) {z z' : (coslice p) _⦋0⦌}
    (hz : (under.π f').app _ ((under.map θ h).app _ a) = z)
    (hz' : (under.π f').app _ ((under.map θ h).app _ b) = z') :
    edgeClass (under.π f') (η.map (under.map θ h)) hz hz' =
      edgeClass (under.π f) η ((under.π_app_map_app θ h a).symm.trans hz)
        ((under.π_app_map_app θ h b).symm.trans hz') :=
  edgeClass_congr _ _ _ _ ((congrArg _ (Edge.map_edge _ _)).trans (under.π_app_map_app θ h _))

/-- Identities are compatible. -/
lemma under.compatible_id {x : (slice p) _⦋0⦌} (e : (under (yonedaEquiv.symm x)) _⦋0⦌) :
    under.Compatible e e (𝟙 _) (𝟙 _) := by
  have h : stdSimplex.map (SimplexCategory.σ 0) ≫ yonedaEquiv.symm x =
      yonedaEquiv.symm (Edge.id x).edge := by
    rw [Edge.id_edge]
    exact (yonedaEquiv_symm_naturality_left (SimplexCategory.σ 0) x)
  have key (i : Fin 2) (h') (s : (under (yonedaEquiv.symm x)) _⦋0⦌) :
      (under.δ i (Edge.id x).edge h').app _ ((under.map _ h).app _ s) = s := by
    have : stdSimplex.δ i ≫ stdSimplex.map (SimplexCategory.σ 0) = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← NatTrans.comp_app_apply, under.map_comp]
    exact congrArg (fun m ↦ m.app _ s) ((under.map_congr this _).trans (under.map_id _ _))
  refine ⟨.id x, (under.map _ h).app _ e, key _ _ _,
    (Edge.id e).ofEq rfl (key _ _ _).symm, homMk_id x, edgeClass_eq_id _ _ _ ?_⟩
  rw [ofEq_edge, Edge.id_edge, σ_naturality_apply]

section

variable [Quasicategory C] {x x' x'' : (slice p) _⦋0⦌} {e : (under (yonedaEquiv.symm x)) _⦋0⦌}
  {e' : (under (yonedaEquiv.symm x')) _⦋0⦌} {e'' : (under (yonedaEquiv.symm x'')) _⦋0⦌}

/-- If `e` is a colimit cocone, every morphism of cones has a compatible morphism of cocones. -/
lemma under.exists_compatible (he : IsInitialVertex e) (e' : (under (yonedaEquiv.symm x')) _⦋0⦌)
    (φ : mk x ⟶ mk x') : ∃ ψ, under.Compatible e e' φ ψ := by
  obtain ⟨f, rfl⟩ := homMk_surjective φ
  obtain ⟨m, hm⟩ := surjective_app_of_rlp_monomorphisms (under.rlp_δ_zero f.edge f.tgt_eq) _ e'
  obtain ⟨ε⟩ := he.nonempty_edge ((under.δ 1 f.edge f.src_eq).app _ m)
  exact ⟨_, f, m, hm, ε, rfl, rfl⟩

/-- Two cocones under an edge of cones with the same restriction to the target are joined by an
edge whose class on underlying cocones under `p` is an identity. -/
private lemma under.exists_edge_edgeClass_eq_id {f : (slice p).Edge x x'}
    {m m' : (under (yonedaEquiv.symm f.edge)) _⦋0⦌}
    (h : (under.δ 0 f.edge f.tgt_eq).app _ m = e')
    (h' : (under.δ 0 f.edge f.tgt_eq).app _ m' = e') :
    ∃ α : (under (yonedaEquiv.symm f.edge)).Edge m m',
      ∀ {z} (hz : (under.π _).app _ m = z) (hz' : (under.π _).app _ m' = z),
        edgeClass (under.π _) α hz hz' = 𝟙 (mk z) := by
  obtain ⟨α, hα⟩ := exists_edge_map_eq_of_rlp_monomorphisms (under.rlp_δ_zero f.edge f.tgt_eq)
    ((Edge.id e').ofEq h.symm h'.symm)
  refine ⟨α, fun {z} hz hz' ↦ edgeClass_eq_id _ _ _ ?_⟩
  rw [← under.π_app_map_app (stdSimplex.δ 0) (f' := yonedaEquiv.symm x')
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq]), ← Edge.map_edge, hα, ofEq_edge,
    Edge.id_edge, σ_naturality_apply, ← h, under.π_app_map_app, hz]

/-- Every cocone under the last vertex of a `2`-simplex of cones extends to the simplex. -/
private lemma under.exists_δ_zero_δ_zero_eq {f : (slice p).Edge x x'} {f' : (slice p).Edge x' x''}
    {f'' : (slice p).Edge x x''} (F : Edge.CompStruct f f' f'')
    (e'' : (under (yonedaEquiv.symm x'')) _⦋0⦌) :
    ∃ M : (under (yonedaEquiv.symm F.simplex)) _⦋0⦌,
      (under.δ 0 f'.edge f'.tgt_eq).app _ ((under.δ 0 F.simplex F.d₀).app _ M) = e'' := by
  have hlast : (monomorphisms SSet.{u}).rlp (under.map (p := p)
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last _)))
      (f := yonedaEquiv.symm F.simplex) (f' := yonedaEquiv.symm x'') (by
        exact (yonedaEquiv_symm_naturality_left _ _).trans
          (congrArg _ F.map_const_two_simplex))) :=
    under.rlp_map _ (rightAnodyneExtensions_last 1) _
  obtain ⟨M, hM⟩ := surjective_app_of_rlp_monomorphisms hlast _ e''
  have : stdSimplex.δ 0 ≫ stdSimplex.δ 0 =
    stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last _)) :=
    (stdSimplex.map_comp _ _).symm.trans (congrArg _ (by ext i; fin_cases i; rfl))
  exact ⟨M, by rw [← hM, ← NatTrans.comp_app_apply, under.map_comp, under.map_congr this]⟩

/-- The composite of two compatible pairs, over a given composite `f''` of edges of cones. -/
private lemma under.exists_edgeClass_eq_comp {f : (slice p).Edge x x'} {f' : (slice p).Edge x' x''}
    {f'' : (slice p).Edge x x''} (F : Edge.CompStruct f f' f'')
    {m : (under (yonedaEquiv.symm f.edge)) _⦋0⦌} (hm : (under.δ 0 f.edge f.tgt_eq).app _ m = e')
    (ε : (under (yonedaEquiv.symm x)).Edge e ((under.δ 1 f.edge f.src_eq).app _ m))
    {m' : (under (yonedaEquiv.symm f'.edge)) _⦋0⦌}
    (hm' : (under.δ 0 f'.edge f'.tgt_eq).app _ m' = e'')
    (ε' : (under (yonedaEquiv.symm x')).Edge e' ((under.δ 1 f'.edge f'.src_eq).app _ m')) :
    ∃ (M : (under (yonedaEquiv.symm f''.edge)) _⦋0⦌)
      (_ : (under.δ 0 f''.edge f''.tgt_eq).app _ M = e'')
      (χ : (under (yonedaEquiv.symm x)).Edge e ((under.δ 1 f''.edge f''.src_eq).app _ M)),
      ∀ h h' h'', edgeClass (under.π _) χ (z := (under.π _).app _ e)
        (z' := (under.π _).app _ e'') rfl h =
          edgeClass (under.π _) ε (z' := (under.π _).app _ e') rfl h' ≫
            edgeClass (under.π _) ε' rfl h'' := by
  obtain ⟨M, hM₀⟩ := under.exists_δ_zero_δ_zero_eq F e''
  have hM₂ : (under.δ 1 f'.edge f'.src_eq).app _ ((under.δ 0 F.simplex F.d₀).app _ M) =
      (under.δ 0 f.edge f.tgt_eq).app _ ((under.δ 2 F.simplex F.d₂).app _ M) :=
    under.δ_app_δ_app _ _ _ _ (by ext i; fin_cases i; rfl) M
  have hM₃ : (under.δ 1 f''.edge f''.src_eq).app _ ((under.δ 1 F.simplex F.d₁).app _ M) =
      (under.δ 1 f.edge f.src_eq).app _ ((under.δ 2 F.simplex F.d₂).app _ M) :=
    under.δ_app_δ_app _ _ _ _ (by ext i; fin_cases i; rfl) M
  obtain ⟨α, hα⟩ := under.exists_edge_edgeClass_eq_id hm' hM₀
  obtain ⟨γ, ⟨sγ⟩⟩ := Edge.exists_compStruct ε' (α.map (under.δ 1 f'.edge f'.src_eq))
  obtain ⟨δ, hδ⟩ := exists_edge_map_eq_of_rlp_monomorphisms (under.rlp_δ_zero f.edge f.tgt_eq)
    (γ.ofEq hm.symm hM₂)
  obtain ⟨χ, ⟨sχ⟩⟩ := Edge.exists_compStruct ε (δ.map (under.δ 1 f.edge f.src_eq))
  refine ⟨(under.δ 1 F.simplex F.d₁).app _ M,
    (under.δ_app_δ_app _ _ _ _ (by ext i; fin_cases i; rfl) M).trans hM₀,
    χ.ofEq rfl hM₃.symm, fun h h' h'' ↦ ?_⟩
  have z₁ : (under.π _).app _ m = (under.π _).app _ e' := by rw [← hm, under.π_app_map_app]
  have zM : (under.π _).app _ M = (under.π _).app _ e'' := by
    rw [← hM₀, under.π_app_map_app, under.π_app_map_app]
  have zM₂ := (under.π_app_map_app (stdSimplex.δ 2)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, F.d₂]) M).trans zM
  have zM₀ := (under.π_app_map_app (stdSimplex.δ 0)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, F.d₀]) M).trans zM
  have hδγ : edgeClass (under.π _) δ z₁ zM₂ =
      edgeClass (under.π _) γ rfl ((under.π_app_map_app _ _ _).trans zM₀) :=
    edgeClass_congr _ _ _ _ (by
      rw [← ofEq_edge γ hm.symm hM₂, ← hδ, Edge.map_edge, under.π_app_map_app])
  rw [edgeClass_congr rfl h rfl ((under.π_app_map_app _ _ _).trans zM₂)
      (congrArg _ (ofEq_edge χ rfl hM₃.symm)),
    ← edgeClass_comp _ sχ rfl h', under.edgeClass_map, hδγ, ← edgeClass_comp _ sγ rfl h'',
    under.edgeClass_map, hα, Category.comp_id]

/-- Compatible pairs of morphisms compose. -/
lemma under.Compatible.comp {φ : mk x ⟶ mk x'} {φ' : mk x' ⟶ mk x''} {ψ ψ'}
    (h : under.Compatible e e' φ ψ) (h' : under.Compatible e' e'' φ' ψ') :
    under.Compatible e e'' (φ ≫ φ') (ψ ≫ ψ') := by
  obtain ⟨f, m, hm, ε, rfl, rfl⟩ := h
  obtain ⟨f', m', hm', ε', rfl, rfl⟩ := h'
  obtain ⟨f'', ⟨F⟩⟩ := Edge.exists_compStruct f f'
  obtain ⟨M, hM, χ, hχ⟩ := under.exists_edgeClass_eq_comp F hm ε hm' ε'
  exact ⟨f'', M, hM, χ, (homMk_comp_homMk F).symm, hχ _ _ _⟩

/-- If `e` is a colimit cocone, the morphism of cocones compatible with a composite is the
composite of the compatible morphisms. -/
private lemma under.Compatible.eq_comp (he : IsInitialVertex e) {φ : mk x ⟶ mk x'}
    {φ' : mk x' ⟶ mk x''} {ψ ψ' ψ''} (h : under.Compatible e e' φ ψ)
    (h' : under.Compatible e' e'' φ' ψ') (h'' : under.Compatible e e'' (φ ≫ φ') ψ'') :
    ψ'' = ψ ≫ ψ' := by
  obtain ⟨f, m, hm, ε, rfl, rfl⟩ := h
  obtain ⟨f', m', hm', ε', rfl, rfl⟩ := h'
  obtain ⟨f'', m'', hm'', ε'', hf'', rfl⟩ := h''
  obtain ⟨F⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hf''.symm
  obtain ⟨M, hM, χ, hχ⟩ := under.exists_edgeClass_eq_comp F hm ε hm' ε'
  obtain ⟨β, hβ⟩ := under.exists_edge_edgeClass_eq_id hm'' hM
  obtain ⟨χ', ⟨sχ'⟩⟩ := Edge.exists_compStruct ε'' (β.map (under.δ 1 f''.edge f''.src_eq))
  have z₃ : (under.π _).app _ m'' = (under.π _).app _ e'' := by rw [← hm'', under.π_app_map_app]
  have zM : (under.π _).app _ M = (under.π _).app _ e'' := by rw [← hM, under.π_app_map_app]
  have key := edgeClass_eq_of_isInitialVertex (under.π _) he χ' χ rfl rfl
    ((under.π_app_map_app _ _ _).trans zM) ((under.π_app_map_app _ _ _).trans zM)
  rw [← edgeClass_comp _ sχ' rfl ((under.π_app_map_app _ _ _).trans z₃), under.edgeClass_map, hβ,
    Category.comp_id] at key
  exact key.trans (hχ _ _ _)

end

end slice

namespace coslice

/-! ### Compatible morphisms for cones over cocones -/

/-- The dual of `SSet.slice.under.Compatible`, for cones `e` and `e'` over the cocones `z` and
`z'` under `p`, with underlying cones `x` and `x'` over `p`: `ψ` is the class of an edge `g` of
cocones and there is a cone over `g` which restricts to `e` over `z`, together with an edge over
`z'` from its restriction to `e'` whose class is `φ`. -/
def over.Compatible {z z' : (coslice p) _⦋0⦌} (e : (over (yonedaEquiv.symm z)) _⦋0⦌)
    (e' : (over (yonedaEquiv.symm z')) _⦋0⦌) {x x' : (slice p) _⦋0⦌}
    (hx : (over.π _).app _ e = x) (hx' : (over.π _).app _ e' = x')
    (φ : mk x ⟶ mk x') (ψ : mk z ⟶ mk z') : Prop :=
  ∃ (g : (coslice p).Edge z z') (m : (over (yonedaEquiv.symm g.edge)) _⦋0⦌)
    (hm : (over.δ 1 g.edge g.src_eq).app _ m = e)
    (ε : (over (yonedaEquiv.symm z')).Edge ((over.δ 0 g.edge g.tgt_eq).app _ m) e'),
    homMk g = ψ ∧ edgeClass (over.π _) ε
      (by rw [over.π_app_map_app, ← hx, ← hm, over.π_app_map_app]) hx' = φ

/-- The definition of compatible morphisms, unfolded. -/
lemma over.compatible_iff {z z' : (coslice p) _⦋0⦌} (e : (over (yonedaEquiv.symm z)) _⦋0⦌)
    (e' : (over (yonedaEquiv.symm z')) _⦋0⦌) {x x' : (slice p) _⦋0⦌}
    (hx : (over.π _).app _ e = x) (hx' : (over.π _).app _ e' = x')
    (φ : mk x ⟶ mk x') (ψ : mk z ⟶ mk z') :
    over.Compatible e e' hx hx' φ ψ ↔
      ∃ (g : (coslice p).Edge z z') (m : (over (yonedaEquiv.symm g.edge)) _⦋0⦌)
        (hm : (over.δ 1 g.edge g.src_eq).app _ m = e)
        (ε : (over (yonedaEquiv.symm z')).Edge ((over.δ 0 g.edge g.tgt_eq).app _ m) e'),
        homMk g = ψ ∧ edgeClass (over.π _) ε
          (by rw [over.π_app_map_app, ← hx, ← hm, over.π_app_map_app]) hx' = φ :=
  Iff.rfl

/-- Restricting the family of cocones does not change the class of the underlying edge of cones.
-/
lemma over.edgeClass_map (κ : B' ⟶ B) {g : B ⟶ coslice p} {g' : B' ⟶ coslice p} (h : κ ≫ g = g')
    {a b : (over g) _⦋0⦌} (η : (over g).Edge a b) {z z' : (slice p) _⦋0⦌}
    (hz : (over.π g').app _ ((over.map κ h).app _ a) = z)
    (hz' : (over.π g').app _ ((over.map κ h).app _ b) = z') :
    edgeClass (over.π g') (η.map (over.map κ h)) hz hz' =
      edgeClass (over.π g) η ((over.π_app_map_app κ h a).symm.trans hz)
        ((over.π_app_map_app κ h b).symm.trans hz') :=
  edgeClass_congr _ _ _ _ ((congrArg _ (Edge.map_edge _ _)).trans (over.π_app_map_app κ h _))

/-- Identities are compatible. -/
lemma over.compatible_id {z : (coslice p) _⦋0⦌} (e : (over (yonedaEquiv.symm z)) _⦋0⦌)
    {x : (slice p) _⦋0⦌} (hx : (over.π _).app _ e = x) : over.Compatible e e hx hx (𝟙 _) (𝟙 _) := by
  subst hx
  have h : stdSimplex.map (SimplexCategory.σ 0) ≫ yonedaEquiv.symm z =
      yonedaEquiv.symm (Edge.id z).edge := by
    rw [Edge.id_edge]
    exact (yonedaEquiv_symm_naturality_left (SimplexCategory.σ 0) z)
  have key (i : Fin 2) (h') (s : (over (yonedaEquiv.symm z)) _⦋0⦌) :
      (over.δ i (Edge.id z).edge h').app _ ((over.map _ h).app _ s) = s := by
    have : stdSimplex.δ i ≫ stdSimplex.map (SimplexCategory.σ 0) = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← NatTrans.comp_app_apply, over.map_comp]
    exact congrArg (fun m ↦ m.app _ s) ((over.map_congr this _).trans (over.map_id _ _))
  refine ⟨.id z, (over.map _ h).app _ e, key _ _ _,
    (Edge.id e).ofEq (key _ _ _).symm rfl, homMk_id z, edgeClass_eq_id _ _ _ ?_⟩
  rw [ofEq_edge, Edge.id_edge, σ_naturality_apply]

section

variable [Quasicategory C] {z z' z'' : (coslice p) _⦋0⦌} {e : (over (yonedaEquiv.symm z)) _⦋0⦌}
  {e' : (over (yonedaEquiv.symm z')) _⦋0⦌} {e'' : (over (yonedaEquiv.symm z'')) _⦋0⦌}

/-- If `e'` is a limit cone, every morphism of cocones has a compatible morphism of cones. -/
lemma over.exists_compatible (e : (over (yonedaEquiv.symm z)) _⦋0⦌) (he' : IsTerminalVertex e')
    {x x' : (slice p) _⦋0⦌} (hx : (over.π _).app _ e = x) (hx' : (over.π _).app _ e' = x')
    (ψ : mk z ⟶ mk z') : ∃ φ, over.Compatible e e' hx hx' φ ψ := by
  obtain ⟨g, rfl⟩ := homMk_surjective ψ
  obtain ⟨m, hm⟩ := surjective_app_of_rlp_monomorphisms (over.rlp_δ_one g.edge g.src_eq) _ e
  obtain ⟨ε⟩ := he'.nonempty_edge ((over.δ 0 g.edge g.tgt_eq).app _ m)
  exact ⟨_, g, m, hm, ε, rfl, rfl⟩

/-- Two cones over an edge of cocones with the same restriction to the source are joined by an
edge whose class on underlying cones over `p` is an identity. -/
private lemma over.exists_edge_edgeClass_eq_id {g : (coslice p).Edge z z'}
    {m m' : (over (yonedaEquiv.symm g.edge)) _⦋0⦌}
    (h : (over.δ 1 g.edge g.src_eq).app _ m = e) (h' : (over.δ 1 g.edge g.src_eq).app _ m' = e) :
    ∃ α : (over (yonedaEquiv.symm g.edge)).Edge m m',
      ∀ {x} (hx : (over.π _).app _ m = x) (hx' : (over.π _).app _ m' = x),
        edgeClass (over.π _) α hx hx' = 𝟙 (mk x) := by
  obtain ⟨α, hα⟩ := exists_edge_map_eq_of_rlp_monomorphisms (over.rlp_δ_one g.edge g.src_eq)
    ((Edge.id e).ofEq h.symm h'.symm)
  refine ⟨α, fun {x} hx hx' ↦ edgeClass_eq_id _ _ _ ?_⟩
  rw [← over.π_app_map_app (stdSimplex.δ 1) (g' := yonedaEquiv.symm z)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, g.src_eq]), ← Edge.map_edge, hα, ofEq_edge,
    Edge.id_edge, σ_naturality_apply, ← h, over.π_app_map_app, hx]

/-- Every cone over the first vertex of a `2`-simplex of cocones extends to the simplex. -/
private lemma over.exists_δ_one_δ_two_eq {g : (coslice p).Edge z z'} {g' : (coslice p).Edge z' z''}
    {g'' : (coslice p).Edge z z''} (F : Edge.CompStruct g g' g'')
    (e : (over (yonedaEquiv.symm z)) _⦋0⦌) :
    ∃ M : (over (yonedaEquiv.symm F.simplex)) _⦋0⦌,
      (over.δ 1 g.edge g.src_eq).app _ ((over.δ 2 F.simplex F.d₂).app _ M) = e := by
  have hfirst : (monomorphisms SSet.{u}).rlp (over.map (p := p)
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))
      (g := yonedaEquiv.symm F.simplex) (g' := yonedaEquiv.symm z) (by
        exact (yonedaEquiv_symm_naturality_left _ _).trans
          (congrArg _ F.map_const_zero_simplex))) :=
    over.rlp_map _ (leftAnodyneExtensions_zero 1) _
  obtain ⟨M, hM⟩ := surjective_app_of_rlp_monomorphisms hfirst _ e
  have : stdSimplex.δ 1 ≫ stdSimplex.δ 2 =
    stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) :=
    (stdSimplex.map_comp _ _).symm.trans (congrArg _ (by ext i; fin_cases i; rfl))
  exact ⟨M, by rw [← hM, ← NatTrans.comp_app_apply, over.map_comp, over.map_congr this]⟩

/-- The composite of two compatible pairs, over a given composite `g''` of edges of cocones. -/
private lemma over.exists_edgeClass_eq_comp {g : (coslice p).Edge z z'}
    {g' : (coslice p).Edge z' z''} {g'' : (coslice p).Edge z z''} (F : Edge.CompStruct g g' g'')
    {m : (over (yonedaEquiv.symm g.edge)) _⦋0⦌} (hm : (over.δ 1 g.edge g.src_eq).app _ m = e)
    (ε : (over (yonedaEquiv.symm z')).Edge ((over.δ 0 g.edge g.tgt_eq).app _ m) e')
    {m' : (over (yonedaEquiv.symm g'.edge)) _⦋0⦌}
    (hm' : (over.δ 1 g'.edge g'.src_eq).app _ m' = e')
    (ε' : (over (yonedaEquiv.symm z'')).Edge ((over.δ 0 g'.edge g'.tgt_eq).app _ m') e'') :
    ∃ (M : (over (yonedaEquiv.symm g''.edge)) _⦋0⦌)
      (_ : (over.δ 1 g''.edge g''.src_eq).app _ M = e)
      (χ : (over (yonedaEquiv.symm z'')).Edge ((over.δ 0 g''.edge g''.tgt_eq).app _ M) e''),
      ∀ h h' h'', edgeClass (over.π _) χ (z := (over.π _).app _ e)
        (z' := (over.π _).app _ e'') h rfl =
          edgeClass (over.π _) ε (z' := (over.π _).app _ e') h' rfl ≫
            edgeClass (over.π _) ε' h'' rfl := by
  obtain ⟨M, hM₂⟩ := over.exists_δ_one_δ_two_eq F e
  have hM₀ : (over.δ 0 g.edge g.tgt_eq).app _ ((over.δ 2 F.simplex F.d₂).app _ M) =
      (over.δ 1 g'.edge g'.src_eq).app _ ((over.δ 0 F.simplex F.d₀).app _ M) :=
    over.δ_app_δ_app _ _ _ _ (by ext i; fin_cases i; rfl) M
  have hM₃ : (over.δ 0 g''.edge g''.tgt_eq).app _ ((over.δ 1 F.simplex F.d₁).app _ M) =
      (over.δ 0 g'.edge g'.tgt_eq).app _ ((over.δ 0 F.simplex F.d₀).app _ M) :=
    over.δ_app_δ_app _ _ _ _ (by ext i; fin_cases i; rfl) M
  obtain ⟨α, hα⟩ := over.exists_edge_edgeClass_eq_id hM₂ hm
  obtain ⟨γ, ⟨sγ⟩⟩ := Edge.exists_compStruct (α.map (over.δ 0 g.edge g.tgt_eq)) ε
  obtain ⟨δ, hδ⟩ := exists_edge_map_eq_of_rlp_monomorphisms (over.rlp_δ_one g'.edge g'.src_eq)
    (γ.ofEq hM₀ hm'.symm)
  obtain ⟨χ, ⟨sχ⟩⟩ := Edge.exists_compStruct (δ.map (over.δ 0 g'.edge g'.tgt_eq)) ε'
  refine ⟨(over.δ 1 F.simplex F.d₁).app _ M,
    (over.δ_app_δ_app _ _ _ _ (by ext i; fin_cases i; rfl) M).trans hM₂,
    χ.ofEq hM₃.symm rfl, fun h h' h'' ↦ ?_⟩
  have z₂ : (over.π _).app _ m' = (over.π _).app _ e' := by rw [← hm', over.π_app_map_app]
  have zM : (over.π _).app _ M = (over.π _).app _ e := by
    rw [← hM₂, over.π_app_map_app, over.π_app_map_app]
  have zM₂ := (over.π_app_map_app (stdSimplex.δ 2)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, F.d₂]) M).trans zM
  have zM₀ := (over.π_app_map_app (stdSimplex.δ 0)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, F.d₀]) M).trans zM
  have hδγ : edgeClass (over.π _) δ zM₀ z₂ =
      edgeClass (over.π _) γ ((over.π_app_map_app _ _ _).trans zM₂) rfl :=
    edgeClass_congr _ _ _ _ (by
      rw [← ofEq_edge γ hM₀ hm'.symm, ← hδ, Edge.map_edge, over.π_app_map_app])
  rw [edgeClass_congr h rfl ((over.π_app_map_app _ _ _).trans zM₀) rfl
      (congrArg _ (ofEq_edge χ hM₃.symm rfl)),
    ← edgeClass_comp _ sχ _ h'', over.edgeClass_map, hδγ, ← edgeClass_comp _ sγ _ h',
    over.edgeClass_map, hα, Category.id_comp]

variable {x x' x'' : (slice p) _⦋0⦌} {hx : (over.π _).app _ e = x}
  {hx' : (over.π _).app _ e' = x'} {hx'' : (over.π _).app _ e'' = x''}

/-- Compatible pairs of morphisms compose. -/
lemma over.Compatible.comp {ψ : mk z ⟶ mk z'} {ψ' : mk z' ⟶ mk z''} {φ φ'}
    (h : over.Compatible e e' hx hx' φ ψ) (h' : over.Compatible e' e'' hx' hx'' φ' ψ') :
    over.Compatible e e'' hx hx'' (φ ≫ φ') (ψ ≫ ψ') := by
  subst hx hx' hx''
  obtain ⟨g, m, hm, ε, rfl, rfl⟩ := h
  obtain ⟨g', m', hm', ε', rfl, rfl⟩ := h'
  obtain ⟨g'', ⟨F⟩⟩ := Edge.exists_compStruct g g'
  obtain ⟨M, hM, χ, hχ⟩ := over.exists_edgeClass_eq_comp F hm ε hm' ε'
  exact ⟨g'', M, hM, χ, (homMk_comp_homMk F).symm, hχ _ _ _⟩

/-- If `e''` is a limit cone, the morphism of cones compatible with a composite is the composite
of the compatible morphisms. -/
private lemma over.Compatible.eq_comp (he : IsTerminalVertex e'') {ψ : mk z ⟶ mk z'}
    {ψ' : mk z' ⟶ mk z''} {φ φ' φ''} (h : over.Compatible e e' hx hx' φ ψ)
    (h' : over.Compatible e' e'' hx' hx'' φ' ψ')
    (h'' : over.Compatible e e'' hx hx'' φ'' (ψ ≫ ψ')) : φ'' = φ ≫ φ' := by
  subst hx hx' hx''
  obtain ⟨g, m, hm, ε, rfl, rfl⟩ := h
  obtain ⟨g', m', hm', ε', rfl, rfl⟩ := h'
  obtain ⟨g'', m'', hm'', ε'', hg'', rfl⟩ := h''
  obtain ⟨F⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hg''.symm
  obtain ⟨M, hM, χ, hχ⟩ := over.exists_edgeClass_eq_comp F hm ε hm' ε'
  obtain ⟨β, hβ⟩ := over.exists_edge_edgeClass_eq_id hM hm''
  obtain ⟨χ', ⟨sχ'⟩⟩ := Edge.exists_compStruct (β.map (over.δ 0 g''.edge g''.tgt_eq)) ε''
  have z₃ : (over.π _).app _ m'' = (over.π _).app _ e := by rw [← hm'', over.π_app_map_app]
  have zM : (over.π _).app _ M = (over.π _).app _ e := by rw [← hM, over.π_app_map_app]
  have key := edgeClass_eq_of_isTerminalVertex (over.π _) he χ' χ rfl
    ((over.π_app_map_app _ _ _).trans zM) rfl ((over.π_app_map_app _ _ _).trans zM)
  rw [← edgeClass_comp _ sχ' _ ((over.π_app_map_app _ _ _).trans z₃), over.edgeClass_map, hβ,
    Category.id_comp] at key
  exact key.trans (hχ _ _ _)

/-- If `e'` is a limit cone, a morphism of cocones has at most one compatible morphism of cones.
-/
lemma over.Compatible.unique_left (he' : IsTerminalVertex e') {φ φ' : mk x ⟶ mk x'}
    {ψ : mk z ⟶ mk z'} (h : over.Compatible e e' hx hx' φ ψ)
    (h' : over.Compatible e e' hx hx' φ' ψ) : φ = φ' := by
  rw [h'.eq_comp he' (over.compatible_id _ _) (φ'' := φ) (by rwa [Category.comp_id]),
    Category.comp_id]

/-- An isomorphism of cocones is compatible with an isomorphism of the cones over `p` underlying
limit cones `e` and `e'`. -/
lemma over.exists_iso_compatible (he : IsTerminalVertex e) (he' : IsTerminalVertex e')
    (hx : (over.π _).app _ e = x) (hx' : (over.π _).app _ e' = x') (ψ : mk z ≅ mk z') :
    ∃ φ : mk x ≅ mk x', over.Compatible e e' hx hx' φ.hom ψ.hom := by
  obtain ⟨φ, h⟩ := over.exists_compatible e he' hx hx' ψ.hom
  obtain ⟨φ', h'⟩ := over.exists_compatible e' he hx' hx ψ.inv
  refine ⟨⟨φ, φ', ?_, ?_⟩, h⟩
  · exact over.Compatible.unique_left he (by simpa using h.comp h') (over.compatible_id e hx)
  · exact over.Compatible.unique_left he' (by simpa using h'.comp h) (over.compatible_id e' hx')

end

end coslice

namespace slice

open coslice

/-! ### Self-duality of compatibility -/

variable {x x' : (slice p) _⦋0⦌} {e : (under (yonedaEquiv.symm x)) _⦋0⦌}
  {e' : (under (yonedaEquiv.symm x')) _⦋0⦌}

/-- Compatibility passes from cocones under cones to cones over cocones. -/
private lemma under.compatible_toOver {φ : mk x ⟶ mk x'}
    {ψ : mk ((under.π _).app _ e) ⟶ mk ((under.π _).app _ e')} (h : under.Compatible e e' φ ψ) :
    over.Compatible (under.toOver e) (under.toOver e') (under.π_app_toOver e)
      (under.π_app_toOver e') φ ψ := by
  obtain ⟨f, m, hm, ε, rfl, rfl⟩ := h
  have hm' : (under.π (yonedaEquiv.symm f.edge)).app _ m = (under.π _).app _ e' := by
    rw [← hm, under.π_app_map_app]
  -- The edge of cocones under `p` below `ε`, and the edge of cones corresponding to `m`.
  let g : (coslice p).Edge ((under.π _).app _ e) ((under.π _).app _ e') :=
    Edge.mk ((under.π _).app _ ε.edge) (by rw [← δ_naturality_apply, ε.src_eq])
      (by rw [← δ_naturality_apply, ε.tgt_eq, under.π_app_map_app, hm'])
  let N := under.exchange (F := yonedaEquiv.symm x) (G := yonedaEquiv.symm g.edge)
    ⟨yonedaEquiv.symm ε.edge, yonedaEquiv_symm_comp _ _⟩
  let M := under.exchange (F := yonedaEquiv.symm f.edge)
    (G := yonedaEquiv.symm ((under.π (yonedaEquiv.symm x')).app _ e'))
    ⟨yonedaEquiv.symm m, by rw [yonedaEquiv_symm_comp, hm']⟩
  let O := under.exchange (F := yonedaEquiv.symm x)
    (G := yonedaEquiv.symm ((under.π (yonedaEquiv.symm x')).app _ e'))
    ⟨yonedaEquiv.symm ((under.δ 1 f.edge f.src_eq).app _ m), by
      rw [yonedaEquiv_symm_comp, under.π_app_map_app, hm']⟩
  have h₁ : yonedaEquiv.symm (under.toOver e) = N.val ≫ over.δ 1 g.edge g.src_eq := by
    rw [under.yonedaEquiv_symm_toOver, under.exchange_eq_comp_map_iff]
    exact ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ ε.src_eq)).symm
  have h₂ : O.val = N.val ≫ over.δ 0 g.edge g.tgt_eq := by
    rw [under.exchange_eq_comp_map_iff]
    exact ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ ε.tgt_eq)).symm
  have h₃ : O.val = stdSimplex.δ 1 ≫ M.val := by
    rw [under.exchange_eq_comp_iff (F' := yonedaEquiv.symm x) _
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq])]
    exact (yonedaEquiv_symm_comp _ _).symm
  have h₄ : yonedaEquiv.symm (under.toOver e') = stdSimplex.δ 0 ≫ M.val := by
    rw [under.yonedaEquiv_symm_toOver, under.exchange_eq_comp_iff _
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq])]
    exact (congrArg _ hm.symm).trans (yonedaEquiv_symm_comp _ _).symm
  refine ⟨g, yonedaEquiv N.val, ?_, Edge.mk (yonedaEquiv M.val) ?_ ?_, rfl, ?_⟩
  · rw [← yonedaEquiv_comp, ← h₁, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, ← h₂, h₃, stdSimplex.yonedaEquiv_δ_comp]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← h₄, Equiv.apply_symm_apply]
  · refine congrArg homMk (Edge.ext ?_)
    exact (yonedaEquiv_comp _ _).symm.trans
      ((congrArg _ M.property).trans (Equiv.apply_symm_apply _ _))

/-- Compatibility passes from cones over cocones to cocones under cones. -/
private lemma under.compatible_of_toOver {φ : mk x ⟶ mk x'}
    {ψ : mk ((under.π _).app _ e) ⟶ mk ((under.π _).app _ e')}
    (h : over.Compatible (under.toOver e) (under.toOver e') (under.π_app_toOver e)
      (under.π_app_toOver e') φ ψ) :
    under.Compatible e e' φ ψ := by
  obtain ⟨g, n, hn, ν, rfl, rfl⟩ := h
  have hn' : (over.π (yonedaEquiv.symm g.edge)).app _ n = x := by
    refine Eq.trans ?_ (under.π_app_toOver e)
    rw [← hn, over.π_app_map_app]
  -- The edge of cones over `p` below `ν`, and the edge of cocones corresponding to `n`.
  let f : (slice p).Edge x x' :=
    Edge.mk ((over.π _).app _ ν.edge)
      (by rw [← δ_naturality_apply, ν.src_eq, over.π_app_map_app, hn'])
      (by rw [← δ_naturality_apply, ν.tgt_eq, under.π_app_toOver])
  obtain ⟨N, hN⟩ := under.exchange.surjective
    (⟨yonedaEquiv.symm n, by rw [yonedaEquiv_symm_comp, hn']⟩ :
    {v : Δ[0] ⟶ over (yonedaEquiv.symm g.edge) // v ≫ over.π _ = yonedaEquiv.symm x})
  obtain ⟨M, hM⟩ := under.exchange.surjective
    (⟨yonedaEquiv.symm ν.edge, yonedaEquiv_symm_comp _ _⟩ :
    {v : Δ[1] ⟶ over (yonedaEquiv.symm ((under.π (yonedaEquiv.symm x')).app _ e')) //
      v ≫ over.π _ = yonedaEquiv.symm f.edge})
  obtain ⟨O, hO⟩ := under.exchange.surjective
    (⟨yonedaEquiv.symm ((over.δ 0 g.edge g.tgt_eq).app _ n), by
      rw [yonedaEquiv_symm_comp, over.π_app_map_app, hn']⟩ :
    {v : Δ[0] ⟶ over (yonedaEquiv.symm ((under.π (yonedaEquiv.symm x')).app _ e')) //
      v ≫ over.π _ = yonedaEquiv.symm x})
  have h₁ : yonedaEquiv.symm e = stdSimplex.δ 1 ≫ N.val := by
    refine (under.exchange_eq_comp_map_iff (stdSimplex.δ 1)
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, g.src_eq]) N
      ⟨yonedaEquiv.symm e, yonedaEquiv_symm_comp _ _⟩).1 ?_
    rw [← under.yonedaEquiv_symm_toOver, hN, yonedaEquiv_symm_comp, hn]
  have h₂ : O.val = stdSimplex.δ 0 ≫ N.val := by
    refine (under.exchange_eq_comp_map_iff (stdSimplex.δ 0)
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, g.tgt_eq]) N O).1 ?_
    rw [hN, hO]
    exact (yonedaEquiv_symm_comp _ _).symm
  have h₃ : O.val = M.val ≫ under.δ 1 f.edge f.src_eq := by
    refine (under.exchange_eq_comp_iff (stdSimplex.δ 1)
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq]) M O).1 ?_
    rw [hM, hO, stdSimplex.δ_comp_yonedaEquiv_symm, ν.src_eq]
  have h₄ : yonedaEquiv.symm e' = M.val ≫ under.δ 0 f.edge f.tgt_eq := by
    refine (under.exchange_eq_comp_iff (stdSimplex.δ 0)
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq]) M
      ⟨yonedaEquiv.symm e', yonedaEquiv_symm_comp _ _⟩).1 ?_
    rw [← under.yonedaEquiv_symm_toOver, hM, stdSimplex.δ_comp_yonedaEquiv_symm, ν.tgt_eq]
  refine ⟨f, yonedaEquiv M.val, ?_, Edge.mk (yonedaEquiv N.val) ?_ ?_, rfl, ?_⟩
  · rw [← yonedaEquiv_comp, ← h₄, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← h₁, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, ← h₃, h₂, stdSimplex.yonedaEquiv_δ_comp]
  · refine congrArg homMk (Edge.ext ?_)
    exact (yonedaEquiv_comp _ _).symm.trans
      ((congrArg _ N.property).trans (Equiv.apply_symm_apply _ _))

/-- **Compatibility is self-dual**: it agrees for cocones under cones and for the corresponding
cones over cocones. -/
lemma under.compatible_toOver_iff {φ : mk x ⟶ mk x'}
    {ψ : mk ((under.π _).app _ e) ⟶ mk ((under.π _).app _ e')} :
    over.Compatible (under.toOver e) (under.toOver e') (under.π_app_toOver e)
      (under.π_app_toOver e') φ ψ ↔
      under.Compatible e e' φ ψ :=
  ⟨under.compatible_of_toOver, under.compatible_toOver⟩

/-! ### The functor given by colimit cocones -/

variable [Quasicategory C]

/-- If `e` is a colimit cocone, a morphism of cones has at most one compatible morphism of
cocones. -/
lemma under.Compatible.unique_right (he : IsInitialVertex e) {φ : mk x ⟶ mk x'} {ψ ψ'}
    (h : under.Compatible e e' φ ψ) (h' : under.Compatible e e' φ ψ') : ψ = ψ' := by
  rw [(under.compatible_id e).eq_comp he h' (ψ'' := ψ) (by rwa [Category.id_comp]),
    Category.id_comp]

/-- If `e'`, read as a cone, is a limit cone, a morphism of cocones has at most one compatible
morphism of cones. -/
lemma under.Compatible.unique_left (he' : IsTerminalVertex (under.toOver e'))
    {φ φ' : mk x ⟶ mk x'} {ψ} (h : under.Compatible e e' φ ψ) (h' : under.Compatible e e' φ' ψ) :
    φ = φ' :=
  (under.compatible_toOver h).unique_left he' (under.compatible_toOver h')

/-- If `e'`, read as a cone, is a limit cone, every morphism of cocones has a compatible morphism
of cones. -/
lemma under.exists_compatible_left (he' : IsTerminalVertex (under.toOver e'))
    (ψ : mk ((under.π _).app _ e) ⟶ mk ((under.π _).app _ e')) :
    ∃ φ, under.Compatible e e' φ ψ := by
  obtain ⟨φ, h⟩ := over.exists_compatible (under.toOver e) he' (under.π_app_toOver e)
    (under.π_app_toOver e') ψ
  exact ⟨φ, under.compatible_of_toOver h⟩

/-- An isomorphism `φ` of cones in the homotopy category induces an isomorphism of the cocones
under `p` underlying colimit cocones `e` and `e'`. For `φ` the identity, this is the uniqueness of
colimit cocones under a cone. -/
noncomputable def under.isoOfIsInitialVertex (φ : mk x ≅ mk x') (he : IsInitialVertex e)
    (he' : IsInitialVertex e') : mk ((under.π _).app _ e) ≅ mk ((under.π _).app _ e') where
  hom := (under.exists_compatible he e' φ.hom).choose
  inv := (under.exists_compatible he' e φ.inv).choose
  hom_inv_id := ((under.compatible_id e).unique_right he (by
    simpa using (under.exists_compatible he e' φ.hom).choose_spec.comp
      (under.exists_compatible he' e φ.inv).choose_spec)).symm
  inv_hom_id := ((under.compatible_id e').unique_right he' (by
    simpa using (under.exists_compatible he' e φ.inv).choose_spec.comp
      (under.exists_compatible he e' φ.hom).choose_spec)).symm

/-- The comparison of two colimit cocones along `φ` is compatible with `φ`. -/
lemma under.compatible_isoOfIsInitialVertex_hom (φ : mk x ≅ mk x') (he : IsInitialVertex e)
    (he' : IsInitialVertex e') :
    under.Compatible e e' φ.hom (under.isoOfIsInitialVertex φ he he').hom :=
  (under.exists_compatible he e' φ.hom).choose_spec

/-- For a choice of a colimit cocone `e x` under every cone `x` over `p`, the functor between
homotopy categories that sends `x` to the cocone under `p` underlying `e x`. On morphisms it is
characterized by `SSet.slice.under.colimitFunctor_map_eq_iff`. Its body is exposed so that
`colimitFunctor_obj_mk` holds by definition, which the statements about its morphisms use. -/
@[expose]
noncomputable def under.colimitFunctor (e : ∀ x : (slice p) _⦋0⦌, (under (yonedaEquiv.symm x)) _⦋0⦌)
    (he : ∀ x, IsInitialVertex (e x)) :
    (slice p).HomotopyCategory ⥤ (coslice p).HomotopyCategory where
  obj a := mk ((under.π _).app _ (e (HomotopyCategory.objEquiv a)))
  map {a b} φ := (under.exists_compatible (x := HomotopyCategory.objEquiv a)
    (x' := HomotopyCategory.objEquiv b) (he _) (e _) φ).choose
  map_id _ := (under.exists_compatible (he _) (e _) (𝟙 _)).choose_spec.unique_right (he _)
    (under.compatible_id _)
  map_comp φ φ' := (under.exists_compatible (he _) (e _) (φ ≫ φ')).choose_spec.unique_right (he _)
    ((under.exists_compatible (he _) (e _) φ).choose_spec.comp
      (under.exists_compatible (he _) (e _) φ').choose_spec)

section

variable (e : ∀ x : (slice p) _⦋0⦌, (under (yonedaEquiv.symm x)) _⦋0⦌)
  (he : ∀ x, IsInitialVertex (e x))

/-- The value of `SSet.slice.under.colimitFunctor` at a cone. -/
lemma under.colimitFunctor_obj_mk (x : (slice p) _⦋0⦌) :
    (under.colimitFunctor e he).obj (mk x) = mk ((under.π _).app _ (e x)) := rfl

/-- The value of `SSet.slice.under.colimitFunctor` at `φ` is the unique morphism compatible with
`φ`. -/
lemma under.colimitFunctor_map_eq_iff (φ : mk x ⟶ mk x') (ψ) :
    (under.colimitFunctor e he).map φ = ψ ↔ under.Compatible (e x) (e x') φ ψ := by
  have h := (under.exists_compatible (he x) (e x') φ).choose_spec
  exact ⟨fun h' ↦ h' ▸ h, fun h' ↦ h.unique_right (he _) h'⟩

/-- The comparison of the chosen colimit cocones `e x` with other colimit cocones `e₁` and `e₂`
under `x` and `x'` is natural: it carries the functor given by colimit cocones to compatible
morphisms. -/
lemma under.colimitFunctor_map_comp_isoOfIsInitialVertex_hom
    {e₁ : (under (yonedaEquiv.symm x)) _⦋0⦌} {e₂ : (under (yonedaEquiv.symm x')) _⦋0⦌}
    (h₁ : IsInitialVertex e₁) (h₂ : IsInitialVertex e₂) {φ : mk x ⟶ mk x'}
    {ψ : mk ((under.π _).app _ e₁) ⟶ mk ((under.π _).app _ e₂)}
    (h : under.Compatible e₁ e₂ φ ψ) :
    (under.colimitFunctor e he).map φ ≫ (under.isoOfIsInitialVertex (Iso.refl _) (he x') h₂).hom =
      (under.isoOfIsInitialVertex (Iso.refl _) (he x) h₁).hom ≫ ψ := by
  -- Both composites are compatible with `φ`.
  refine under.Compatible.unique_right (φ := φ) (he x) ?_ ?_
  · have h' := ((under.colimitFunctor_map_eq_iff e he φ _).1 rfl).comp
      (under.compatible_isoOfIsInitialVertex_hom (Iso.refl _) (he x') h₂)
    rw [Iso.refl_hom, Category.comp_id] at h'
    exact h'
  · simpa only [Iso.refl_hom, Category.id_comp] using
      (under.compatible_isoOfIsInitialVertex_hom (Iso.refl _) (he x) h₁).comp h

/-- If the colimit cocones `e x` are also limit cones, the functor they define is faithful. -/
lemma under.faithful_colimitFunctor (hl : ∀ x, IsTerminalVertex (under.toOver (e x))) :
    (under.colimitFunctor e he).Faithful where
  map_injective {a b φ φ'} h :=
    ((under.colimitFunctor_map_eq_iff e he (x := HomotopyCategory.objEquiv a)
      (x' := HomotopyCategory.objEquiv b) φ _).1 h).unique_left (hl _)
        ((under.colimitFunctor_map_eq_iff e he φ' _).1 rfl)

/-- If the colimit cocones `e x` are also limit cones, the functor they define is full. -/
lemma under.full_colimitFunctor (hl : ∀ x, IsTerminalVertex (under.toOver (e x))) :
    (under.colimitFunctor e he).Full where
  map_surjective {a b} ψ := by
    obtain ⟨φ, h⟩ := under.exists_compatible_left (e := e (HomotopyCategory.objEquiv a))
      (hl (HomotopyCategory.objEquiv b)) ψ
    exact ⟨φ, (under.colimitFunctor_map_eq_iff e he _ _).2 h⟩

/-- If every cocone under `p` underlies a colimit cocone under some cone, the functor defined by
the `e x` is essentially surjective. -/
lemma under.essSurj_colimitFunctor (h : ∀ z : (coslice p) _⦋0⦌,
      ∃ (x : (slice p) _⦋0⦌) (e' : (under (yonedaEquiv.symm x)) _⦋0⦌),
        IsInitialVertex e' ∧ (under.π _).app _ e' = z) :
    (under.colimitFunctor e he).EssSurj where
  mem_essImage b := by
    obtain ⟨x, e', he', h'⟩ := h (HomotopyCategory.objEquiv b)
    obtain rfl : mk _ = b := (congrArg mk h').trans (HomotopyCategory.objEquiv.symm_apply_apply b)
    exact ⟨mk x, ⟨under.isoOfIsInitialVertex (Iso.refl _) (he x) he'⟩⟩

/-- **Colimits and limits give inverse equivalences between cones and cocones.** Suppose that
every cone `x` over `p` has a colimit cocone `e x` which, read as a cone over its underlying
cocone under `p`, is a limit cone, and that every cocone under `p` underlies a colimit cocone
under some cone. Then `x ↦ e x` is an equivalence between the homotopy categories of `C_{/p}` and
`C_{p/}`. -/
noncomputable def under.colimitEquivalence (hl : ∀ x, IsTerminalVertex (under.toOver (e x)))
    (hs : ∀ z : (coslice p) _⦋0⦌, ∃ (x : (slice p) _⦋0⦌) (e' : (under (yonedaEquiv.symm x)) _⦋0⦌),
      IsInitialVertex e' ∧ (under.π _).app _ e' = z) :
    (slice p).HomotopyCategory ≌ (coslice p).HomotopyCategory :=
  have := under.faithful_colimitFunctor e he hl
  have := under.full_colimitFunctor e he hl
  have := under.essSurj_colimitFunctor e he hs
  have : (under.colimitFunctor e he).IsEquivalence := { }
  (under.colimitFunctor e he).asEquivalence

/-- The functor underlying `SSet.slice.under.colimitEquivalence`. -/
@[simp]
lemma under.colimitEquivalence_functor (hl) (hs) :
    (under.colimitEquivalence e he hl hs).functor = under.colimitFunctor e he :=
  (rfl)

end

end slice

end SSet
