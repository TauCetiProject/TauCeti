/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Transition
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Opens
import TauCeti.Order.Fin.Induction

/-!
# Recovering the intermediate bundles of a chain of modifications

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` be a chain of modifications of vector bundles of rank `n` on a scheme `X`,
where `E_l ⤳ E_{l + 1}` is an isomorphism over an open `U_l`. Choose indices
`0 = s 0 ≤ s 1 ≤ ⋯ ≤ s k' = k`. The functor `TauCeti.AlgebraicGeometry.ModificationChain.coarsen`
forgets the bundles whose index is not one of the `s j`. In general this loses information. Suppose
that, for `s j ≤ l < l' < s (j + 1)`, the opens `U_l` and `U_{l'}` cover `X`: the modifications
which are composed take place along disjoint closed subsets. Suppose also that the modifications of
the coarser chain are given over the whole intersection of the `U_l` with `s j ≤ l < s (j + 1)`.
Then the chain can be recovered from `E_{s 0} ⤳ ⋯ ⤳ E_{s k'}`, and the functor is an equivalence
(`TauCeti.AlgebraicGeometry.ModificationChain.IsDisjointMerge.isEquivalence_coarsen`).

For the proof, let `s j ≤ l ≤ s (j + 1)`. The bundle `E_l` agrees with `E_{s j}` over the
intersection of the `U_i` with `s j ≤ i < l`, and with `E_{s (j + 1)}` over the intersection of
the `U_i` with `l ≤ i < s (j + 1)`. These two opens cover `X`, so `E_l` is obtained by gluing
`E_{s j}` and `E_{s (j + 1)}`. The gluing data are the isomorphisms
`TauCeti.AlgebraicGeometry.ModificationChain.transition`.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.IsDisjointMerge`: the condition on the indices `s j`
  and the opens;
* `TauCeti.AlgebraicGeometry.ModificationChain.IsDisjointMerge.isEquivalence_coarsen`: forgetting
  the bundles whose index is not one of the `s j` is an equivalence.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1 and the paragraph after Definition 2.14. The
  equivalence proved here is the statement about chains of bundles behind the comparison, over the
  locus where legs in distinct blocks are disjoint, of the stacks of shtukas for an ordered
  partition of the legs and for a coarser one.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.ModificationChain

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf
open Scheme.Opens (ι)

universe u

noncomputable section

variable {X : Scheme.{u}} {n k k' : ℕ} {U : Fin k → X.Opens} {V : Fin k' → X.Opens}
  {s : Fin (k' + 1) →o Fin (k + 1)}

/-- The condition under which a chain of modifications along the opens `U_l` can be recovered from
the bundles with indices `s 0 ≤ s 1 ≤ ⋯ ≤ s k'`, which form a chain of modifications along the opens
`V_j`. The first and the last bundle are kept, `V_j` is the intersection of the `U_l` with
`s j ≤ l < s (j + 1)`, and any two of these `U_l` cover `X`. -/
structure IsDisjointMerge (s : Fin (k' + 1) →o Fin (k + 1)) (U : Fin k → X.Opens)
    (V : Fin k' → X.Opens) : Prop where
  /-- The first bundle is kept. -/
  map_zero : s 0 = 0
  /-- The last bundle is kept. -/
  map_last : s (Fin.last k') = Fin.last k
  /-- All modifications which are composed to the `j`-th one are defined over `V_j`. -/
  le (j : Fin k') (l : Fin k) : s j.castSucc ≤ l.castSucc → l.castSucc < s j.succ → V j ≤ U l
  /-- `V_j` contains the open over which these modifications are defined. -/
  transitionOpen_le (j : Fin k') : transitionOpen U (s j.castSucc) (s j.succ) ≤ V j
  /-- Any two of these modifications take place along disjoint closed subsets. -/
  codisjoint (j : Fin k') (l l' : Fin k) : s j.castSucc ≤ l.castSucc → l < l' →
    l'.castSucc < s j.succ → Codisjoint (U l) (U l')

namespace IsDisjointMerge

/-- `V_j` is the open over which all modifications which are composed to the `j`-th one are defined,
that is, the intersection of the `U_l` with `s j ≤ l < s (j + 1)`. -/
theorem transitionOpen_eq (h : IsDisjointMerge s U V) (j : Fin k') :
    transitionOpen U (s j.castSucc) (s j.succ) = V j :=
  (h.transitionOpen_le j).antisymm
    ((le_transitionOpen_iff_of_le (s.monotone j.castSucc_le_succ)).mpr (h.le j))

/-- Every bundle of the chain can be compared with two of the bundles which are kept, over two opens
which cover `X`. -/
private theorem exists_sup_eq_top (h : IsDisjointMerge s U V) (l : Fin (k + 1)) :
    ∃ j j' : Fin (k' + 1), transitionOpen U (s j) l ⊔ transitionOpen U (s j') l = ⊤ := by
  obtain rfl | hl := l.le_last.eq_or_lt
  · exact ⟨Fin.last k', Fin.last k', by simp [h.map_last]⟩
  obtain ⟨j, hj, hj'⟩ := Fin.exists_castSucc_le_and_lt_succ s (c := l)
    (by simp [h.map_zero]) (by rwa [h.map_last])
  refine ⟨j.castSucc, j.succ, top_le_iff.mp fun z _ ↦ ?_⟩
  by_contra hz
  simp only [TopologicalSpace.Opens.mem_sup, not_or, mem_transitionOpen, not_forall,
    min_eq_left hj, max_eq_right hj, min_eq_right hj'.le, max_eq_left hj'.le] at hz
  obtain ⟨⟨i, h₁, h₂, hi⟩, i', h₁', h₂', hi'⟩ := hz
  have hii' := (h.codisjoint j i i' h₁ (Fin.castSucc_lt_castSucc_iff.mp (h₂.trans_le h₁'))
    h₂').eq_top.ge (Set.mem_univ z)
  exact (TopologicalSpace.Opens.mem_sup.mp hii').elim hi hi'

private theorem le_transitionOpen (h : IsDisjointMerge s U V) {W : X.Opens} {l : Fin (k + 1)}
    {j j' : Fin (k' + 1)} (h₁ : W ≤ transitionOpen U (s j) l)
    (h₂ : W ≤ transitionOpen U (s j') l) : W ≤ transitionOpen V j j' :=
  (le_transitionOpen_trans h₁ (h₂.trans (transitionOpen_comm _ _).le)).trans
    (transitionOpen_map_le_transitionOpen s h.transitionOpen_le j j')

/-- Morphisms agree if they agree wherever the `l`-th bundle can be compared with one of the bundles
which are kept. -/
private theorem restrictOpenHom_ext (h : IsDisjointMerge s U V) (l : Fin (k + 1)) {W : X.Opens}
    {E F : FiniteLocallyFreeSheaf X} {f g : (FiniteLocallyFreeSheaf.pullback (ι W)).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback (ι W)).obj F}
    (hfg : ∀ (j : Fin (k' + 1)) (W' : X.Opens) (hW : W' ≤ W), W' ≤ transitionOpen U (s j) l →
      restrictOpenHom hW f = restrictOpenHom hW g) : f = g := by
  obtain ⟨j, j', hjj'⟩ := h.exists_sup_eq_top l
  exact FiniteLocallyFreeSheaf.restrictOpenHom_ext
    (V := W ⊓ transitionOpen U (s j) l) (V' := W ⊓ transitionOpen U (s j') l)
    inf_le_left inf_le_left (by rw [← inf_sup_left, hjj', inf_top_eq])
    (hfg j _ _ inf_le_right) (hfg j' _ _ inf_le_right)

/-- Isomorphisms glue if they are given wherever the `l`-th bundle can be compared with one of the
bundles which are kept. -/
private theorem exists_iso (h : IsDisjointMerge s U V) (l : Fin (k + 1)) {W : X.Opens}
    {E F : FiniteLocallyFreeSheaf X}
    (e : ∀ j : Fin (k' + 1), (FiniteLocallyFreeSheaf.pullback
        (ι (W ⊓ transitionOpen U (s j) l))).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (ι (W ⊓ transitionOpen U (s j) l))).obj F)
    (he : ∀ (j j' : Fin (k' + 1)) (W' : X.Opens) (h₁ : W' ≤ W ⊓ transitionOpen U (s j) l)
      (h₂ : W' ≤ W ⊓ transitionOpen U (s j') l),
      restrictOpenHom h₁ (e j).hom = restrictOpenHom h₂ (e j').hom) :
    ∃ f : (FiniteLocallyFreeSheaf.pullback (ι W)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (ι W)).obj F,
      ∀ j, restrictOpenHom inf_le_left f.hom = (e j).hom := by
  obtain ⟨j₀, j₁, hj⟩ := h.exists_sup_eq_top l
  obtain ⟨f, hf₀, hf₁⟩ := exists_iso_restrictOpenHom_eq (W := W) inf_le_left inf_le_left
    (by rw [← inf_sup_left, hj, inf_top_eq]) (e j₀) (e j₁) (he j₀ j₁ _ _ _)
  refine ⟨f, fun j ↦ FiniteLocallyFreeSheaf.restrictOpenHom_ext
    (V := W ⊓ transitionOpen U (s j) l ⊓ (W ⊓ transitionOpen U (s j₀) l))
    (V' := W ⊓ transitionOpen U (s j) l ⊓ (W ⊓ transitionOpen U (s j₁) l))
    inf_le_left inf_le_left
    (by rw [← inf_sup_left, ← inf_sup_left, hj, inf_top_eq]; exact le_inf le_rfl inf_le_left) ?_ ?_⟩
  · rw [he j j₀ _ _ inf_le_right, ← hf₀, restrictOpenHom_trans, restrictOpenHom_trans]
  · rw [he j j₁ _ _ inf_le_right, ← hf₁, restrictOpenHom_trans, restrictOpenHom_trans]

/-! ### Morphisms -/

/-- Morphisms `θ j` between the bundles of `C` and `D` with indices `s j`, compatible with the
transition isomorphisms, extend compatibly to the bundles with index `l`. -/
private theorem exists_transition_comp_map_eq (h : IsDisjointMerge s U V)
    {C D : ModificationChain n U}
    (θ : ∀ j, (C.bundle (s j)).obj ⟶ (D.bundle (s j)).obj)
    (hθ : ∀ (j j' : Fin (k' + 1)) (W : X.Opens) (hW : W ≤ transitionOpen U (s j) (s j')),
      (C.transition hW).hom ≫ (FiniteLocallyFreeSheaf.pullback (ι W)).map (θ j') =
        (FiniteLocallyFreeSheaf.pullback (ι W)).map (θ j) ≫ (D.transition hW).hom)
    (l : Fin (k + 1)) :
    ∃ φ : (C.bundle l).obj ⟶ (D.bundle l).obj, ∀ (j : Fin (k' + 1)) (W : X.Opens)
      (hW : W ≤ transitionOpen U (s j) l),
      (C.transition hW).hom ≫ (FiniteLocallyFreeSheaf.pullback (ι W)).map φ =
        (FiniteLocallyFreeSheaf.pullback (ι W)).map (θ j) ≫ (D.transition hW).hom := by
  -- `θ j`, carried to the bundles with index `l`, does not depend on `j`.
  have hθ' {j j' : Fin (k' + 1)} {W : X.Opens} (h₁ : W ≤ transitionOpen U l (s j))
      (h₂ : W ≤ transitionOpen U l (s j')) :
      (C.transition h₁).hom ≫ (FiniteLocallyFreeSheaf.pullback (ι W)).map (θ j) ≫
          (D.transition (h₁.trans (transitionOpen_comm _ _).le)).hom =
        (C.transition h₂).hom ≫ (FiniteLocallyFreeSheaf.pullback (ι W)).map (θ j') ≫
          (D.transition (h₂.trans (transitionOpen_comm _ _).le)).hom := by
    have h₃ := le_transitionOpen_trans (h₁.trans (transitionOpen_comm _ _).le) h₂
    rw [← transition_hom_comp_transition_hom C h₁ h₃, Category.assoc, reassoc_of% (hθ j j' W h₃),
      transition_hom_comp_transition_hom]
  obtain ⟨j₀, j₁, hj⟩ := h.exists_sup_eq_top l
  obtain ⟨φ, ⟨h₀, h₁⟩, -⟩ := existsUnique_pullback_map_eq_of_sup_eq_top hj
    ((C.transition (transitionOpen_comm _ _).le).hom ≫
      (FiniteLocallyFreeSheaf.pullback (ι _)).map (θ j₀) ≫ (D.transition le_rfl).hom)
    ((C.transition (transitionOpen_comm _ _).le).hom ≫
      (FiniteLocallyFreeSheaf.pullback (ι _)).map (θ j₁) ≫ (D.transition le_rfl).hom) (by
      simp only [restrictOpenHom_comp, restrictOpenHom_transition_hom, restrictOpenHom_map]
      exact hθ' _ _)
  refine ⟨φ, fun j W hW ↦ ?_⟩
  have hW' := hW.trans (transitionOpen_comm _ _).le
  suffices (FiniteLocallyFreeSheaf.pullback (ι W)).map φ = (C.transition hW').hom ≫
      (FiniteLocallyFreeSheaf.pullback (ι W)).map (θ j) ≫ (D.transition hW).hom by
    rw [this, transition_hom_comp_transition_hom_assoc, transition_self, Iso.refl_hom,
      Category.id_comp]
  have key {j' : Fin (k' + 1)} (hφ : (FiniteLocallyFreeSheaf.pullback (ι _)).map φ =
      (C.transition (transitionOpen_comm _ _).le).hom ≫
        (FiniteLocallyFreeSheaf.pullback (ι _)).map (θ j') ≫
          (D.transition (le_refl (transitionOpen U (s j') l))).hom) :
      restrictOpenHom (inf_le_left : W ⊓ transitionOpen U (s j') l ≤ W)
          ((FiniteLocallyFreeSheaf.pullback (ι W)).map φ) =
        restrictOpenHom inf_le_left ((C.transition hW').hom ≫
          (FiniteLocallyFreeSheaf.pullback (ι W)).map (θ j) ≫ (D.transition hW).hom) := by
    have h₂ := congrArg (restrictOpenHom (inf_le_right : W ⊓ transitionOpen U (s j') l ≤ _)) hφ
    simp only [restrictOpenHom_comp, restrictOpenHom_transition_hom, restrictOpenHom_map] at h₂ ⊢
    exact h₂.trans (hθ' _ _)
  exact FiniteLocallyFreeSheaf.restrictOpenHom_ext inf_le_left inf_le_left
    (by rw [← inf_sup_left, hj, inf_top_eq]) (key h₀) (key h₁)

/-- A morphism of chains is determined by its components on the bundles which are kept. -/
private theorem faithful_coarsen (h : IsDisjointMerge s U V) :
    (coarsen (n := n) s h.le).Faithful where
  map_injective {C D φ ψ} hφψ := by
    refine hom_ext fun l ↦ ?_
    obtain ⟨j₀, j₁, hj⟩ := h.exists_sup_eq_top l
    have key (j : Fin (k' + 1)) :
        (FiniteLocallyFreeSheaf.pullback (ι (transitionOpen U (s j) l))).map (φ.app l) =
          (FiniteLocallyFreeSheaf.pullback (ι (transitionOpen U (s j) l))).map (ψ.app l) := by
      -- By `coarsen_obj_bundle`, the bundles of the coarsened chains are by definition those with
      -- indices `s j`. The equations are chained, since rewriting would keep the coarsened types.
      have hj : φ.app (s j) = ψ.app (s j) :=
        (coarsen_map_app _ _ φ j).symm.trans
          ((congrArg (Hom.app · j) hφψ).trans (coarsen_map_app _ _ ψ j))
      rw [← cancel_epi (C.transition (le_refl (transitionOpen U (s j) l))).hom,
        transition_hom_naturality, transition_hom_naturality, hj]
    exact hom_ext_of_sup_eq_top hj (key j₀) (key j₁)

/-- Every morphism between the coarsened chains comes from a morphism of the given chains. -/
private theorem full_coarsen (h : IsDisjointMerge s U V) : (coarsen (n := n) s h.le).Full where
  map_surjective {C D} θ := by
    -- By `coarsen_obj_bundle`, the bundles of the coarsened chains are by definition those with
    -- indices `s j`, so `θ.app j` is a morphism from `C.bundle (s j)` to `D.bundle (s j)`.
    have hθ (j j' : Fin (k' + 1)) (W : X.Opens) (hW : W ≤ transitionOpen U (s j) (s j')) :
        (C.transition hW).hom ≫ (FiniteLocallyFreeSheaf.pullback (ι W)).map (θ.app j') =
          (FiniteLocallyFreeSheaf.pullback (ι W)).map (θ.app j) ≫ (D.transition hW).hom := by
      have hn := transition_hom_naturality _ θ
        (hW.trans (transitionOpen_map_le_transitionOpen s h.transitionOpen_le j j'))
      rwa [transition_coarsen_obj, transition_coarsen_obj] at hn
    choose φ hφ using h.exists_transition_comp_map_eq (fun j ↦ θ.app j) hθ
    refine ⟨{ app := φ, comm := fun l ↦ ?_ }, hom_ext fun j ↦ ?_⟩
    · refine h.restrictOpenHom_ext l.castSucc fun j W hW hW' ↦ ?_
      have hl : W ≤ transitionOpen U l.castSucc l.succ :=
        hW.trans (transitionOpen_castSucc_succ l).ge
      have h₁ := hφ l.succ j W (le_transitionOpen_trans hW' hl)
      rw [← transition_hom_comp_transition_hom C hW' hl,
        ← transition_hom_comp_transition_hom D hW' hl, ← reassoc_of% (hφ l.castSucc j W hW'),
        Category.assoc, cancel_epi, transition_castSucc_succ, transition_castSucc_succ] at h₁
      simpa only [restrictOpenHom_comp, restrictOpenHom_map, asIso_hom] using h₁
    · have h₁ := hφ (s j) j ⊤ (transitionOpen_self _).ge
      rw [transition_self, transition_self, Iso.refl_hom, Iso.refl_hom, Category.id_comp,
        Category.comp_id] at h₁
      rw [coarsen_map_app]
      exact (FiniteLocallyFreeSheaf.pullback (ι (⊤ : X.Opens))).map_injective h₁

/-! ### Bundles -/

/-- A bundle `G` which can serve as the `l`-th bundle of a chain along the `U_l` with coarsening
`E`: it is identified with each `E_j` over the open over which the `l`-th bundle can be compared
with the one of index `s j`, compatibly with the transition isomorphisms of `E`. -/
private structure Chart (h : IsDisjointMerge s U V) (E : ModificationChain n V)
    (l : Fin (k + 1)) where
  /-- The bundle. -/
  bundle : FixedRank X n
  /-- The identification with `E_j`. -/
  iso (j : Fin (k' + 1)) :
    (FiniteLocallyFreeSheaf.pullback (ι (transitionOpen U (s j) l))).obj bundle.obj ≅
      (FiniteLocallyFreeSheaf.pullback (ι (transitionOpen U (s j) l))).obj (E.bundle j).obj
  /-- The identifications are compatible with the transition isomorphisms. -/
  comp_transition (j j' : Fin (k' + 1)) (W : X.Opens) (h₁ : W ≤ transitionOpen U (s j) l)
    (h₂ : W ≤ transitionOpen U (s j') l) :
    restrictOpenHom h₁ (iso j).hom ≫ (E.transition (h.le_transitionOpen h₁ h₂)).hom =
      restrictOpenHom h₂ (iso j').hom

/-- Bundles as in `Chart` exist, by gluing two of the `E_j`. -/
private theorem nonempty_chart (h : IsDisjointMerge s U V) (E : ModificationChain n V)
    (l : Fin (k + 1)) : Nonempty (h.Chart E l) := by
  obtain ⟨j₀, j₁, hj⟩ := h.exists_sup_eq_top l
  obtain ⟨G, t₀, t₁, ht⟩ := FixedRank.exists_glue_of_sup_eq_top hj (E.bundle j₀) (E.bundle j₁)
    (E.transition (h.le_transitionOpen inf_le_left inf_le_right))
  have ht' {W : X.Opens} (h₀ : W ≤ transitionOpen U (s j₀) l) (h₁ : W ≤ transitionOpen U (s j₁) l) :
      restrictOpenHom h₀ t₀.hom ≫ (E.transition (h.le_transitionOpen h₀ h₁)).hom =
        restrictOpenHom h₁ t₁.hom := by
    simpa only [restrictOpenHom_comp, restrictOpenHom_trans, restrictOpenHom_transition_hom] using
      congrArg (restrictOpenHom (le_inf h₀ h₁)) ht
  choose g hg₀ hg₁ using fun j ↦ exists_iso_restrictOpenHom_eq
    (V := transitionOpen U (s j) l ⊓ transitionOpen U (s j₀) l)
    (V' := transitionOpen U (s j) l ⊓ transitionOpen U (s j₁) l)
    inf_le_left inf_le_left (by rw [← inf_sup_left, hj, inf_top_eq])
    (asIso (restrictOpenHom inf_le_right t₀.hom) ≪≫
      E.transition (h.le_transitionOpen inf_le_right inf_le_left))
    (asIso (restrictOpenHom inf_le_right t₁.hom) ≪≫
      E.transition (h.le_transitionOpen inf_le_right inf_le_left)) (by
      simp only [Iso.trans_hom, asIso_hom, restrictOpenHom_comp, restrictOpenHom_trans,
        restrictOpenHom_transition_hom]
      rw [← ht' (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right), Category.assoc,
        transition_hom_comp_transition_hom])
  -- Over the open belonging to `j₀` or `j₁`, the isomorphisms `g j` and `g j'` are both given by
  -- the same isomorphism `t`, so there they are compatible.
  have key {i j j' : Fin (k' + 1)} {W : X.Opens}
      {t : (FiniteLocallyFreeSheaf.pullback (ι (transitionOpen U (s i) l))).obj G.obj ≅
        (FiniteLocallyFreeSheaf.pullback (ι (transitionOpen U (s i) l))).obj (E.bundle i).obj}
      (hg : ∀ j, restrictOpenHom inf_le_left (g j).hom = restrictOpenHom inf_le_right t.hom ≫
        (E.transition (h.le_transitionOpen (inf_le_right :
          transitionOpen U (s j) l ⊓ transitionOpen U (s i) l ≤ _) inf_le_left)).hom)
      (h₁ : W ≤ transitionOpen U (s j) l) (h₂ : W ≤ transitionOpen U (s j') l)
      (h₃ : W ≤ transitionOpen U (s i) l) :
      restrictOpenHom h₁ (g j).hom ≫ (E.transition (h.le_transitionOpen h₁ h₂)).hom =
        restrictOpenHom h₂ (g j').hom := by
    have hg' {j} (h₁ : W ≤ transitionOpen U (s j) l) : restrictOpenHom h₁ (g j).hom =
        restrictOpenHom h₃ t.hom ≫ (E.transition (h.le_transitionOpen h₃ h₁)).hom := by
      simpa only [restrictOpenHom_comp, restrictOpenHom_trans, restrictOpenHom_transition_hom]
        using congrArg (restrictOpenHom (le_inf h₁ h₃)) (hg j)
    rw [hg' h₁, hg' h₂, Category.assoc, transition_hom_comp_transition_hom]
  refine ⟨G, g, fun j j' W h₁ h₂ ↦ FiniteLocallyFreeSheaf.restrictOpenHom_ext
    (V := W ⊓ transitionOpen U (s j₀) l) (V' := W ⊓ transitionOpen U (s j₁) l)
    inf_le_left inf_le_left (by rw [← inf_sup_left, hj, inf_top_eq]) ?_ ?_⟩ <;>
    simp only [restrictOpenHom_comp, restrictOpenHom_trans, restrictOpenHom_transition_hom]
  · exact key hg₀ _ _ inf_le_right
  · exact key hg₁ _ _ inf_le_right

/-- Two bundles which can serve as the bundles with indices `l` and `l + 1` are related by a
modification over `U_l`, compatible with their identifications with the `E_j`. -/
private theorem Chart.exists_modification {h : IsDisjointMerge s U V} {E : ModificationChain n V}
    {l : Fin k} (G : h.Chart E l.castSucc) (G' : h.Chart E l.succ) :
    ∃ m : (FiniteLocallyFreeSheaf.pullback (ι (U l))).obj G.bundle.obj ≅
        (FiniteLocallyFreeSheaf.pullback (ι (U l))).obj G'.bundle.obj,
      ∀ (j : Fin (k' + 1)) (W : X.Opens) (h₀ : W ≤ U l)
        (h₁ : W ≤ transitionOpen U (s j) l.castSucc) (h₂ : W ≤ transitionOpen U (s j) l.succ),
        restrictOpenHom h₀ m.hom ≫ restrictOpenHom h₂ (G'.iso j).hom =
          restrictOpenHom h₁ (G.iso j).hom := by
  have hl {W : X.Opens} {j : Fin (k' + 1)} (h₀ : W ≤ U l)
      (h₁ : W ≤ transitionOpen U (s j) l.castSucc) : W ≤ transitionOpen U (s j) l.succ :=
    le_transitionOpen_trans h₁ (h₀.trans (transitionOpen_castSucc_succ l).ge)
  obtain ⟨m, hm⟩ := h.exists_iso l.castSucc (W := U l) (fun j ↦
    asIso (restrictOpenHom inf_le_right (G.iso j).hom) ≪≫
      (asIso (restrictOpenHom (hl inf_le_left inf_le_right) (G'.iso j).hom)).symm)
    fun j j' W h₁ h₂ ↦ by
    simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, restrictOpenHom_comp,
      restrictOpenHom_trans, restrictOpenHom_inv]
    have h₃ := G.comp_transition j j' W (h₁.trans inf_le_right) (h₂.trans inf_le_right)
    have h₄ := G'.comp_transition j j' W (h₁.trans (hl inf_le_left inf_le_right))
      (h₂.trans (hl inf_le_left inf_le_right))
    rw [IsIso.comp_inv_eq, ← cancel_mono (E.transition (h.le_transitionOpen
      (h₁.trans inf_le_right) (h₂.trans inf_le_right))).hom, h₃, Category.assoc, Category.assoc,
      h₄, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨m, fun j W h₀ h₁ h₂ ↦ ?_⟩
  have h₃ := congrArg (restrictOpenHom (le_inf h₀ h₁)) (hm j)
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, restrictOpenHom_comp,
    restrictOpenHom_trans, restrictOpenHom_inv] at h₃
  rw [h₃, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Let the bundles of a chain `C` serve as the bundles of a chain with coarsening `E`, compatibly
with the modifications of `C`. Then the identifications with the `E_j` are compatible with the
composites of the modifications of `C`. -/
private theorem composite_hom_comp_restrictOpenHom_iso_hom {h : IsDisjointMerge s U V}
    {E : ModificationChain n V} (G : ∀ l, h.Chart E l)
    (m : ∀ l : Fin k, (FiniteLocallyFreeSheaf.pullback (ι (U l))).obj (G l.castSucc).bundle.obj ≅
      (FiniteLocallyFreeSheaf.pullback (ι (U l))).obj (G l.succ).bundle.obj)
    (hm : ∀ (l : Fin k) (j : Fin (k' + 1)) (W : X.Opens) (h₀ : W ≤ U l)
      (h₁ : W ≤ transitionOpen U (s j) l.castSucc) (h₂ : W ≤ transitionOpen U (s j) l.succ),
      restrictOpenHom h₀ (m l).hom ≫ restrictOpenHom h₂ ((G l.succ).iso j).hom =
        restrictOpenHom h₁ ((G l.castSucc).iso j).hom)
    (j : Fin (k' + 1)) {a b : Fin (k + 1)} (hab : a ≤ b) {W : X.Opens}
    (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l)
    (h₁ : W ≤ transitionOpen U (s j) a) (h₂ : W ≤ transitionOpen U (s j) b) :
    ((⟨fun l ↦ (G l).bundle, m⟩ : ModificationChain n U).composite W hab hW).hom ≫
        restrictOpenHom h₂ ((G b).iso j).hom = restrictOpenHom h₁ ((G a).iso j).hom := by
  -- The bundles and modifications of the chain `⟨fun l ↦ (G l).bundle, m⟩` are by definition the
  -- `(G l).bundle` and `m l`. The composites are typed at the former and `hm` at the latter, so the
  -- last step of each case unifies them instead of rewriting.
  induction a, b, hab using Fin.le_induction_castSucc with
  | refl a =>
    rw [composite_self, Iso.refl_hom]
    exact Category.id_comp _
  | succ a l hal ih =>
    have hW' := fun l' h₁ (h₂ : l'.castSucc < l.castSucc) ↦ hW l' h₁ (h₂.trans l.castSucc_lt_succ)
    have h₃ := le_transitionOpen_trans h₁ ((le_transitionOpen_iff_of_le hal).mpr hW')
    rw [composite_succ _ W l hal, Iso.trans_hom, Category.assoc, asIso_hom]
    exact (congrArg (_ ≫ ·) (hm l j W _ h₃ h₂)).trans (ih hW' h₁ h₃)

/-- Every chain along the `V_j` is, up to isomorphism, the coarsening of a chain along the `U_l`. -/
private theorem essSurj_coarsen (h : IsDisjointMerge s U V) :
    (coarsen (n := n) s h.le).EssSurj where
  mem_essImage E := by
    let G (l : Fin (k + 1)) : h.Chart E l := (h.nonempty_chart E l).some
    choose m hm using fun l : Fin k ↦ (G l.castSucc).exists_modification (G l.succ)
    let C : ModificationChain n U := ⟨fun l ↦ (G l).bundle, m⟩
    choose e he using fun j ↦ exists_iso_pullback_map_eq_of_sup_eq_top
      ((sup_idem _).trans (transitionOpen_self (U := U) (s j)))
        ((G (s j)).iso j) ((G (s j)).iso j) rfl
    have he' (j) {W : X.Opens} (hW : W ≤ transitionOpen U (s j) (s j)) :
        (FiniteLocallyFreeSheaf.pullback (ι W)).map (e j).hom =
          restrictOpenHom hW ((G (s j)).iso j).hom := by
      rw [← (he j).1, restrictOpenHom_map]
    refine ⟨C, ⟨isoMk e fun j ↦ ?_⟩⟩
    have h₀ : V j ≤ transitionOpen U (s j.castSucc) (s j.succ) := (h.transitionOpen_eq j).ge
    have h₁ : V j ≤ transitionOpen U (s j.castSucc) (s j.castSucc) := by simp
    have h₂ : V j ≤ transitionOpen U (s j.succ) (s j.succ) := by simp
    have h₃ := (G (s j.succ)).comp_transition j.castSucc j.succ _ h₀ h₂
    rw [transition_castSucc_succ, asIso_hom, restrictOpenHom_rfl] at h₃
    have h₄ : (C.composite (V j) (s.monotone j.castSucc_le_succ) (h.le j)).hom ≫
        (FiniteLocallyFreeSheaf.pullback (ι (V j))).map (e j.succ).hom =
          (FiniteLocallyFreeSheaf.pullback (ι (V j))).map (e j.castSucc).hom ≫
            (E.modification j).hom := by
      rw [he' _ h₁, he' _ h₂, ← h₃, ← composite_hom_comp_restrictOpenHom_iso_hom G m hm j.castSucc
        (s.monotone j.castSucc_le_succ) (h.le j) h₁ h₀, Category.assoc]
    -- By `coarsen_obj_bundle` and `coarsen_obj_modification`, the bundles of the coarsening of `C`
    -- are its bundles with indices `s j`, and its modifications are the composites in `h₄`.
    exact h₄

/-- **A chain of modifications can be recovered from its coarsening.** Let `V_j` be the intersection
of the `U_l` with `s j ≤ l < s (j + 1)`, and suppose that any two of these `U_l` cover `X`, so that
the modifications which are composed take place along disjoint closed subsets. Then forgetting the
bundles whose index is not one of the `s j` is an equivalence. -/
theorem isEquivalence_coarsen (h : IsDisjointMerge s U V) :
    (coarsen (n := n) s h.le).IsEquivalence where
  faithful := h.faithful_coarsen
  full := h.full_coarsen
  essSurj := h.essSurj_coarsen

end IsDisjointMerge
end
end TauCeti.AlgebraicGeometry.ModificationChain
