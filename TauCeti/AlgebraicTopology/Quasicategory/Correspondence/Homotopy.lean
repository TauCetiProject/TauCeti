/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Composition
public import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Homotopies of correspondences

A left homotopy of spans amounts to an equivalence between their apexes commuting
with the two legs up to homotopy. The comparison of apexes is an equivalence because
it is the pullback of an identity. This description uses only simplices of dimension
at most two in the correspondence simplicial set.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial

namespace SSet.corr

open HomotopyCategory

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} {x y : (corr C E) _⦋0⦌}

/-- The apex of the span underlying a correspondence. -/
def apex (f : (corr C E).Edge x y) : C _⦋0⦌ := C.δ 1 (fstLeg f.edge)

/-- The left leg as an edge with specified endpoints. -/
def fstEdge (f : (corr C E).Edge x y) : C.Edge (apex f) (obj x) :=
  Edge.mk (fstLeg f.edge) rfl (span f).fst_eq

/-- The right leg as an edge with specified endpoints. -/
def sndEdge (f : (corr C E).Edge x y) : C.Edge (apex f) (obj y) :=
  Edge.mk (sndLeg f.edge) (src_fstLeg _).symm (span f).snd_eq

@[simp]
lemma fstEdge_edge (f : (corr C E).Edge x y) : (fstEdge f).edge = fstLeg f.edge := rfl

@[simp]
lemma sndEdge_edge (f : (corr C E).Edge x y) : (sndEdge f).edge = sndLeg f.edge := rfl

lemma fstLeg_id (x : (corr C E) _⦋0⦌) :
    fstLeg (Edge.id x).edge = (Edge.id (obj x)).edge := by
  change yonedaEquiv (left ≫ shape.map (SimplexCategory.σ 0) ≫ x.val) = _
  rw [val_eq_const x, comp_const, comp_const, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]

lemma sndLeg_id (x : (corr C E) _⦋0⦌) :
    sndLeg (Edge.id x).edge = (Edge.id (obj x)).edge := by
  change yonedaEquiv (right ≫ shape.map (SimplexCategory.σ 0) ≫ x.val) = _
  rw [val_eq_const x, comp_const, comp_const, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]

variable [Quasicategory C] {f g : (corr C E).Edge x y}

/-- Read off the equivalence of apexes from a homotopy of correspondences. -/
lemma exists_equivalence_of_homotopyL (t : Edge.HomotopyL f g) :
    ∃ e : C.Edge (apex g) (apex f), e.IsEquivalence ∧
      homMk e ≫ homMk (fstEdge f) = homMk (fstEdge g) ∧
      homMk e ≫ homMk (sndEdge f) = homMk (sndEdge g) := by
  let p := pullback t.simplex
  have h₁ : (square.edgeSnd p 1).edge = (Edge.id (obj y)).edge := by
    rw [edgeSnd_one, t.d₀, fstLeg_id]
  have h₂ : (square.edgeFst p 1).edge = (sndEdge f).edge := by
    rw [edgeFst_one, t.d₂, sndEdge_edge]
  obtain ⟨l, hl, hl', hl''⟩ := fstLeg_comp t.simplex
  obtain ⟨r, hr, hr', hr''⟩ := sndLeg_comp t.simplex
  rw [t.d₂] at hl'
  rw [t.d₁] at hl'' hr''
  rw [t.d₀, sndLeg_id] at hr'
  have hs : square.vertex p 0 0 = apex g := by
    rw [← (square.edgeSnd p 0).src_eq, ← hl, apex, ← hl'']
    exact (δ_comp_δ_self_apply (i := 1) l).symm
  let e := (square.edgeSnd p 0).ofEq hs
    (show _ = apex f by rw [← (square.edgeFst p 1).src_eq, h₂, (sndEdge f).src_eq])
  let d := (square.edgeFst p 0).ofEq hs
    (show _ = obj y by rw [← (square.edgeSnd p 1).src_eq, h₁, (Edge.id _).src_eq])
  refine ⟨e, ?_, homMk_comp_homMk (.mk l hl hl' hl''), ?_⟩
  · have h := (square.isPullbackSquare_flip_iff p).mpr (isPullbackSquare t.simplex)
    have hi := (Edge.isEquivalence_iff_of_edge_eq
      ((square.edgeFst_flip_edge p 1).trans h₁)).mpr (Edge.isEquivalence_id _)
    exact (Edge.isEquivalence_iff_of_edge_eq (e' := e) (square.edgeFst_flip_edge p 0)).mp
      ((square.isPullbackSquare_iff_isEquivalence_edgeFst hi).mp h)
  · rw [← square.homMk_comp_homMk_eq_of_edge_eq p (f := d) (g := Edge.id (obj y))
      (f' := e) (g' := sndEdge f) rfl h₁ rfl h₂]
    exact homMk_comp_homMk (.mk r hr hr' hr'')

/-- An equivalence of apexes over the two endpoints gives an actual homotopy triangle
of correspondences. -/
lemma nonempty_homotopyL_of_equivalence (hE : IsGeometricSetup C E)
    {e : C.Edge (apex g) (apex f)} (he : e.IsEquivalence)
    (hl : homMk e ≫ homMk (fstEdge f) = homMk (fstEdge g))
    (hr : homMk e ≫ homMk (sndEdge f) = homMk (sndEdge g)) :
    Nonempty (Edge.HomotopyL f g) := by
  obtain ⟨l⟩ := (homMk_comp_homMk_eq_iff _ _ _).mp hl
  obtain ⟨r⟩ := (homMk_comp_homMk_eq_iff _ _ _).mp hr
  let d := Edge.CompStruct.compId (sndEdge g)
  obtain ⟨p, -, -, ha, hb, hc, hd⟩ := d.exists_square r
  have hp : IsPullbackSquare p := by
    rw [← square.isPullbackSquare_flip_iff]
    have hi := (Edge.isEquivalence_iff_of_edge_eq
      ((square.edgeFst_flip_edge p 1).trans hb)).mpr (Edge.isEquivalence_id _)
    exact (square.isPullbackSquare_iff_isEquivalence_edgeFst hi).mpr
      ((Edge.isEquivalence_iff_of_edge_eq ((square.edgeFst_flip_edge p 0).trans hc)).mpr he)
  obtain ⟨t, ⟨h₂, h₀, -, hL, hR⟩, -⟩ := existsUnique_two hE hp
    (a := f.edge) (b := (Edge.id y).edge) hd (hb.trans (fstLeg_id y).symm)
    (l := l.simplex) (r := d.simplex) (l.d₂.trans hc.symm) l.d₀ (d.d₂.trans ha.symm)
    (d.d₀.trans (sndLeg_id y).symm)
  refine ⟨.mk t h₂ h₀ (edge_ext ?_ ?_)⟩
  · change yonedaEquiv (left ≫ shape.map (SimplexCategory.δ 1) ≫ t.val) = _
    rw [left_δ_one_assoc, stdSimplex.yonedaEquiv_δ_comp, hL, l.d₁, fstEdge_edge]
  · change yonedaEquiv (right ≫ shape.map (SimplexCategory.δ 1) ≫ t.val) = _
    rw [right_δ_one_assoc, stdSimplex.yonedaEquiv_δ_comp, hR, d.d₁, sndEdge_edge]

/-- Left homotopy of correspondences is exactly isomorphism of the two spans
in the homotopy category of the original quasicategory. -/
theorem nonempty_homotopyL_iff (hE : IsGeometricSetup C E) :
    Nonempty (Edge.HomotopyL f g) ↔
      ∃ i : mk (apex g) ≅ mk (apex f),
        i.hom ≫ homMk (fstEdge f) = homMk (fstEdge g) ∧
        i.hom ≫ homMk (sndEdge f) = homMk (sndEdge g) := by
  constructor
  · rintro ⟨t⟩
    obtain ⟨e, he, hl, hr⟩ := exists_equivalence_of_homotopyL t
    have := he.isIso_homotopyCategoryHomMk
    exact ⟨asIso (homMk e), hl, hr⟩
  · rintro ⟨i, hl, hr⟩
    obtain ⟨e, he⟩ := HomotopyCategory.homMk_surjective i.hom
    rw [← he] at hl hr
    apply nonempty_homotopyL_of_equivalence hE _ hl hr
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, he]
    infer_instance

/-- In particular, isomorphic spans determine the same morphism in the homotopy
category of correspondences. -/
lemma homMk_eq_of_iso (hE : IsGeometricSetup C E) (i : mk (apex g) ≅ mk (apex f))
    (hl : i.hom ≫ homMk (fstEdge f) = homMk (fstEdge g))
    (hr : i.hom ≫ homMk (sndEdge f) = homMk (sndEdge g)) : homMk f = homMk g := by
  obtain ⟨t⟩ := (nonempty_homotopyL_iff hE).mpr ⟨i, hl, hr⟩
  simpa using homMk_comp_homMk t

/-- Every morphism in the homotopy category is represented by a single correspondence. -/
theorem homMk_surjective (hE : IsGeometricSetup C E) :
    Function.Surjective (homMk : (corr C E).Edge x y → (mk x ⟶ mk y)) := by
  suffices ∀ {a b : (corr C E).HomotopyCategory} (k : a ⟶ b),
      ∃ e : (corr C E).Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b),
        homMk e = k from fun k ↦ this k
  intro a b k
  induction k using hom_rec with
  | homMk e => exact ⟨e, rfl⟩
  | @comp u _ w k l hk hl =>
    obtain ⟨a, ha⟩ := hk
    obtain ⟨b, hb⟩ := hl
    obtain ⟨t, ht, hu⟩ := exists_two hE (a.tgt_eq.trans b.src_eq.symm)
    let c : (corr C E).Edge (HomotopyCategory.objEquiv u) (HomotopyCategory.objEquiv w) :=
      Edge.mk ((corr C E).δ 1 t)
        (by rw [← a.src_eq, ← ht]; exact δ_comp_δ_self_apply (i := 1) t)
        (by rw [← b.tgt_eq, ← hu]; exact (δ_comp_δ_self_apply (i := 0) t).symm)
    exact ⟨c, (homMk_comp_homMk (.mk t ht hu rfl : Edge.CompStruct a b c)).symm.trans
      (by rw [ha, hb]; rfl)⟩

end SSet.corr
