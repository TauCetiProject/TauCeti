/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
import TauCeti.CategoryTheory.FiberedCategory.HomLift

/-!
# CoCartesian edges and fibres in homotopy categories over a strict Segal base

Let `q : Y ⟶ T` be a map from a quasicategory to a strict Segal simplicial set, such as the nerve
of a category or a simplicial set of functors into a nerve. The base then has no nontrivial
homotopies of edges, so that two constructions relative to `q` are visible in the functor
`h Y ⥤ h T` of homotopy categories.

## Main results

* `SSet.Edge.IsCoCartesian.isStronglyCocartesian_homMk`: the class of a `q`-coCartesian edge is
  strongly coCartesian for `h Y ⥤ h T`.
* `SSet.HomotopyCategory.existsUnique_map_eq_of_isPullback`: the morphisms of the homotopy category
  of a fibre of `q` are the morphisms of `h Y` over the corresponding identity.

Over a general base both statements fail, since the homotopy category of `Y` forgets the homotopies
of `T` over which its homotopies lie.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.10 and Remark 2.4.1.4.
-/

public section

universe u

open CategoryTheory Functor Limits Simplicial

namespace SSet

variable {Y T : SSet.{u}} [T.IsStrictSegal]

open HomotopyCategory in
/-- **CoCartesian edges are coCartesian in the homotopy category.** Let `q : Y ⟶ T` be a map from a
quasicategory to a strict Segal simplicial set. The class of a `q`-coCartesian edge over `g` is
strongly coCartesian over the class of `g` for the functor `h Y ⥤ h T`. -/
theorem Edge.IsCoCartesian.isStronglyCocartesian_homMk [Quasicategory Y] {q : Y ⟶ T}
    {x y : Y _⦋0⦌} {f : Edge x y} (hf : f.IsCoCartesian q) {v w : T _⦋0⦌} {g : Edge v w}
    (hg : (f.map q).edge = g.edge) :
    (mapHomotopyCategory q).IsStronglyCocartesian (homMk g) (homMk f) := by
  obtain rfl : q.app _ x = v := by rw [← g.src_eq, ← hg, Edge.src_eq]
  obtain rfl : q.app _ y = w := by rw [← g.tgt_eq, ← hg, Edge.tgt_eq]
  obtain rfl := Edge.ext hg
  -- The functor `h q` sends the class of `f` to the class of its image, by definition.
  have : (mapHomotopyCategory q).IsHomLift (homMk (f.map q)) (homMk f) := IsHomLift.map (homMk f)
  refine { universal_property' := fun {z} g φ' _ ↦ ?_ }
  induction z with | mk z =>
  obtain ⟨f', rfl⟩ := homMk_surjective φ'
  -- The functor `h q` sends the class of a vertex or edge to the class of its image, by
  -- definition.
  obtain ⟨g, rfl⟩ : ∃ g₀ : Edge (q.app _ y) (q.app _ z), homMk g₀ = g := homMk_surjective g
  have hg : (mapHomotopyCategory q).map (homMk f') =
    (mapHomotopyCategory q).map (homMk f) ≫ homMk g := isHomLift_iff_map_eq.1 ‹_›
  obtain ⟨c⟩ : Nonempty (Edge.CompStruct (f.map q) g (f'.map q)) :=
    homMk_comp_homMk_eq_homMk_iff.1 hg.symm
  -- The factorization fills a horn `Λ[2, 0]` over `c`.
  obtain ⟨χ, d, hd⟩ := Edge.exists_compStruct_of_exists_lift_horn_zero q c.simplex f f'
    c.d₂ c.d₁ fun σ₀ hσ₀ hτ ↦ hf.exists_lift_horn_zero σ₀ hσ₀ _ hτ
  have hχ : (χ.map q).edge = g.edge :=
    (d.map q).d₀.symm.trans ((congrArg (T.δ 0) hd).trans c.d₀)
  have hχ' : (mapHomotopyCategory q).map (homMk χ) = homMk g := congrArg homMk (Edge.ext hχ)
  refine ⟨homMk χ, ⟨isHomLift_iff_map_eq.2 hχ', homMk_comp_homMk d⟩, ?_⟩
  rintro ψ ⟨hψ, hψ'⟩
  obtain ⟨ψ, rfl⟩ := homMk_surjective ψ
  have hψ : (mapHomotopyCategory q).map (homMk ψ) = homMk g := isHomLift_iff_map_eq.1 hψ
  have hψg : ψ.map q = g := homMk_injective_of_isStrictSegal hψ
  obtain ⟨e⟩ := homMk_comp_homMk_eq_homMk_iff.1 hψ'
  -- Uniqueness fills a horn `Λ[3, 0]` over a degenerate `3`-simplex.
  have he : (d.map q).simplex = (e.map q).simplex :=
    IsStrictSegal.ext_of_δ_zero_of_δ_last (n := 0)
      ((d.map q).d₀.trans (hχ.trans ((congrArg Edge.edge hψg).symm.trans (e.map q).d₀.symm)))
      ((d.map q).d₂.trans (e.map q).d₂.symm)
  obtain ⟨k, -⟩ := Edge.exists_compStruct_of_exists_lift_horn_three_zero q
    (T.σ 2 (d.map q).simplex) d (.compId f') e
    (((δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) _).trans
      (congrArg (T.σ 1) (d.map q).d₁)).trans (σ_naturality_apply q 1 f'.edge).symm)
    ((δ_comp_σ_self_apply (2 : Fin 3) _).trans he)
    (δ_comp_σ_succ_apply (2 : Fin 3) _)
    fun σ₀ hσ₀ hτ ↦ hf.exists_lift_horn_zero σ₀ hσ₀ _ hτ
  have := homMk_comp_homMk k
  rw [homMk_id, Category.comp_id] at this
  exact this.symm

namespace HomotopyCategory

omit [T.IsStrictSegal] in
/-- The class of an edge `e` lies over the class of an edge `g` when `e` lies over `g`. -/
lemma isHomLift_homMk {q : Y ⟶ T} {v w : T _⦋0⦌} {g : Edge v w} {x y : Y _⦋0⦌} {e : Edge x y}
    (h : (e.map q).edge = g.edge) : (mapHomotopyCategory q).IsHomLift (homMk g) (homMk e) := by
  have key {v' w' : T _⦋0⦌} (e' : Edge v' w') (h : e'.edge = g.edge) :
      Arrow.mk (homMk e') = Arrow.mk (homMk g) := by
    obtain rfl : v' = v := by rw [← e'.src_eq, h, g.src_eq]
    obtain rfl : w' = w := by rw [← e'.tgt_eq, h, g.tgt_eq]
    rw [Edge.ext h]
  exact isHomLift_iff_arrow_mk_eq.2 (key (e.map q) h)

/-- Over a strict Segal simplicial set, the class of an edge `e` lies over the class of an edge `g`
exactly when `e` lies over `g`. -/
lemma isHomLift_homMk_iff {q : Y ⟶ T} {v w : T _⦋0⦌} (g : Edge v w) {x y : Y _⦋0⦌} (e : Edge x y) :
    (mapHomotopyCategory q).IsHomLift (homMk g) (homMk e) ↔ (e.map q).edge = g.edge := by
  have key {v' w' : T _⦋0⦌} (e' : Edge v' w') (h : Arrow.mk (homMk e') = Arrow.mk (homMk g)) :
      e'.edge = g.edge := by
    obtain rfl : v' = v := objEquiv.symm.injective (congrArg (fun f ↦ f.left) h)
    obtain rfl : w' = w := objEquiv.symm.injective (congrArg (fun f ↦ f.right) h)
    exact congrArg Edge.edge (homMk_injective_of_isStrictSegal (Arrow.mk_injective _ _ h))
  refine ⟨fun h ↦ ?_, isHomLift_homMk⟩
  rw [isHomLift_iff_arrow_mk_eq] at h
  exact key (e.map q) h

/-- Over a strict Segal simplicial set, the class of an edge `e` lies over the identity of the class
of a vertex `v` exactly when `e` lies over the degenerate edge at `v`. -/
lemma isHomLift_id_homMk_iff {q : Y ⟶ T} {v : T _⦋0⦌} {x y : Y _⦋0⦌} (e : Edge x y) :
    (mapHomotopyCategory q).IsHomLift (𝟙 (mk v)) (homMk e) ↔
      (e.map q).edge = (Edge.id v).edge := by
  rw [← homMk_id, isHomLift_homMk_iff]

section fiber

variable {F P : SSet.{u}} {j : F ⟶ Y} {r : F ⟶ P} {q : Y ⟶ T} {t : P ⟶ T}

omit [T.IsStrictSegal] in
/-- Simplices of the fibre lie over a constant simplex of the base. -/
private lemma map_comp_eq_const (w : j ≫ q = r ≫ t) (hP : IsTerminal P) (a : F _⦋0⦌) {Z : SSet.{u}}
    (g : Z ⟶ P) : g ≫ t = const (q.app _ (j.app _ a)) := by
  obtain rfl : g = const a ≫ r := hP.hom_ext _ _
  rw [Category.assoc, ← w, const_comp, NatTrans.comp_app_apply]

omit [T.IsStrictSegal] in
/-- The morphisms of the homotopy category of a fibre of `q` lie over identities. -/
lemma isHomLift_id_map (w : j ≫ q = r ≫ t) (hP : IsTerminal P) {a b : F _⦋0⦌} (θ : mk a ⟶ mk b) :
    (mapHomotopyCategory q).IsHomLift (𝟙 (mk (q.app _ (j.app _ a))))
      ((mapHomotopyCategory j).map θ) := by
  -- The base vertex is that of `a`, also for the intermediate vertices of a composite.
  have key {a' b' : F.HomotopyCategory} (θ : a' ⟶ b') : (mapHomotopyCategory q).IsHomLift
      (𝟙 (mk (q.app _ (j.app _ a)))) ((mapHomotopyCategory j).map θ) := by
    induction θ with
    | homMk e =>
      rw [← homMk_id]
      refine isHomLift_homMk (e := e.map j) ?_
      have := map_comp_eq_const w hP a (yonedaEquiv.symm e.edge ≫ r)
      rw [Category.assoc, ← w] at this
      rw [← yonedaEquiv_const_one, ← this, yonedaEquiv_comp, Equiv.apply_symm_apply]
      -- A composite acts on simplices as the composite of the actions, by definition.
      rfl
    | comp φ ψ hφ hψ =>
      rw [Functor.map_comp]
      infer_instance
  exact key θ

/-- **Homotopy categories of fibres over a strict Segal base.** Let `q : Y ⟶ T` be a map from a
quasicategory to a strict Segal simplicial set and let `j : F ⟶ Y` be the inclusion of a fibre of
`q`, given as a pullback of `q` along a vertex of `T`. For vertices `a` and `b` of `F`, every
morphism `j a ⟶ j b` of the homotopy category of `Y` lying over an identity is the image of a unique
morphism `a ⟶ b` of the homotopy category of `F`. -/
theorem existsUnique_map_eq_of_isPullback [Quasicategory Y] (sq : IsPullback j r q t)
    (hP : IsTerminal P) {a b : F _⦋0⦌} (θ : mk (j.app _ a) ⟶ mk (j.app _ b))
    (hθ : (mapHomotopyCategory q).IsHomLift (𝟙 (mk (q.app _ (j.app _ a)))) θ) :
    ∃! θ' : mk a ⟶ mk b, (mapHomotopyCategory j).map θ' = θ := by
  have : Quasicategory F := (quasicategory_iff_of_isTerminal r hP).2
    ⟨MorphismProperty.of_isPullback sq (mem_innerFibrations q)⟩
  -- Simplices of `Y` over a constant simplex lift to `F`.
  have hlift {n : ℕ} (s : Y _⦋n⦌) (hs : yonedaEquiv.symm s ≫ q = const (q.app _ (j.app _ a))) :
      ∃ s' : F _⦋n⦌, j.app _ s' = s := by
    refine ⟨yonedaEquiv (sq.lift (yonedaEquiv.symm s) (hP.from _)
      (hs.trans (map_comp_eq_const sq.w hP a _).symm)), ?_⟩
    rw [← yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  have : Mono j := ⟨fun g h e ↦ sq.hom_ext e (hP.hom_ext _ _)⟩
  have hj {n : ℕ} : Function.Injective (j.app (Opposite.op ⦋n⦌)) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  obtain ⟨e, rfl⟩ := homMk_surjective θ
  have he := (isHomLift_id_homMk_iff e).1 hθ
  obtain ⟨e', he'⟩ := hlift e.edge (yonedaEquiv.injective (by
    rw [yonedaEquiv_const_one, ← he, yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]))
  let ε : Edge a b := .mk e' (hj (by rw [δ_naturality_apply, he', e.src_eq]))
    (hj (by rw [δ_naturality_apply, he', e.tgt_eq]))
  have hε : (mapHomotopyCategory j).map (homMk ε) = homMk e :=
    congrArg homMk (Edge.ext (e := ε.map j) he')
  refine ⟨homMk ε, hε, fun ψ hψ ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ := homMk_surjective ψ
  obtain ⟨c⟩ : Nonempty (Edge.CompStruct (.id _) (ψ.map j) (ε.map j)) :=
    (homMk_eq_homMk_iff _ _).1 (hψ.trans hε.symm)
  -- The homotopy `c` in `Y` lies over a degenerate simplex, since its spine does.
  have hc : yonedaEquiv.symm c.simplex ≫ q = const (q.app _ (j.app _ a)) := by
    have hδ (i : Fin 3) : T.δ i (yonedaEquiv (const (q.app _ (j.app _ a)))) =
        (Edge.id (q.app _ (j.app _ a))).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, comp_const, yonedaEquiv_const_one]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine IsStrictSegal.ext_of_δ_zero_of_δ_last (n := 0) ((c.map q).d₀.trans ?_)
      ((c.map q).d₂.trans ?_)
    · exact ((isHomLift_id_homMk_iff (ψ.map j)).1
        (isHomLift_id_map sq.w hP (homMk ψ))).trans (hδ 0).symm
    · exact (σ_naturality_apply q 0 _).trans (hδ 2).symm
  obtain ⟨c', hc'⟩ := hlift _ hc
  refine (homMk_eq_homMk_iff _ _).2 ⟨.mk c' (hj ?_) (hj ?_) (hj ?_)⟩ <;>
    rw [δ_naturality_apply, hc']
  · exact c.d₂.trans (σ_naturality_apply j 0 a).symm
  · exact c.d₀
  · exact c.d₁

end fiber

end HomotopyCategory

end SSet
