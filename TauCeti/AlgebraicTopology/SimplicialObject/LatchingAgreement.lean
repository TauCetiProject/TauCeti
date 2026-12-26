/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import TauCeti.AlgebraicTopology.SimplicialObject.MatchingLifts
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Extending diagrams to the union with the degenerate simplices

Given a map of simplicial spaces and an extension on the preceding level, the
extension prescribes values on every degeneracy. A degenerate simplex is determined
among degenerate simplices by its faces. Consequently the prescriptions agree where
different degeneracies coincide. We glue them to the original map over the union of
its source and the degenerate simplices.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

private lemma sigma_eq_of_faces_of_lt {X : SSet.{u}} {n : ℕ} {x y : X _⦋n⦌}
    {i j : Fin (n + 1)} (hij : i < j)
    (h : ∀ k, X.δ k (X.σ i x) = X.δ k (X.σ j y)) : X.σ i x = X.σ j y := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last ((hij.trans_le (Fin.le_last j)).ne)
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (((Fin.zero_le _).trans_lt hij).ne')
    have hle : i ≤ j := Fin.castSucc_lt_succ_iff.mp hij
    have hx := h i.castSucc.castSucc
    rw [δ_comp_σ_self_apply, δ_comp_σ_of_le_apply (Fin.castSucc_le_castSucc_iff.mpr hle)] at hx
    have hy := h j.succ.castSucc
    rw [hx, σ_comp_σ_apply hle, δ_comp_σ_self_apply, δ_comp_σ_self_apply] at hy
    rw [hx, σ_comp_σ_apply hle, hy]

/-- Among degenerate simplices the list of faces determines the simplex. -/
public lemma sigma_eq_of_faces {X : SSet.{u}} {n : ℕ} {x y : X _⦋n⦌}
    {i j : Fin (n + 1)} (h : ∀ k, X.δ k (X.σ i x) = X.δ k (X.σ j y)) :
    X.σ i x = X.σ j y := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact sigma_eq_of_faces_of_lt hij h
  · have e := h i.castSucc
    rw [δ_comp_σ_self_apply, δ_comp_σ_self_apply] at e
    rw [e]
  · exact (sigma_eq_of_faces_of_lt hij (fun k ↦ (h k).symm)).symm

end SSet

namespace CategoryTheory.SimplicialObject

variable {X Y Z : SimplicialObject SSet.{u}} {n : ℕ}

private lemma degenerate_agreement (a : Y _⦋n⦌ ⟶ Z _⦋n⦌)
    (h : ∀ (i : Fin (n + 1)) (j : Fin (n + 2)),
      Y.σ i ≫ Y.δ j ≫ a = a ≫ Z.σ i ≫ Z.δ j)
    (i j : Fin (n + 1)) (r : SimplexCategoryᵒᵖ) (y z : (Y _⦋n⦌).obj r)
    (e : (Y.σ i).app r y = (Y.σ j).app r z) :
    (a ≫ Z.σ i).app r y = (a ≫ Z.σ j).app r z := by
  apply SSet.sigma_eq_of_faces (X := Z ⋙ (evaluation _ _).obj r) (x := a.app r y)
    (y := a.app r z) (i := i) (j := j)
  intro k
  have he : (Y.σ i ≫ Y.δ k ≫ a).app r y = (Y.σ j ≫ Y.δ k ≫ a).app r z := by
    rw [NatTrans.comp_app, types_comp_apply, e]
    rfl
  rw [h i k, h j k] at he
  exact he

variable (f : X ⟶ Y) (g : X ⟶ Z) [Mono f]

private lemma source_agreement (a : Y _⦋n⦌ ⟶ Z _⦋n⦌)
    (ha : f.app (op ⦋n⦌) ≫ a = g.app (op ⦋n⦌))
    (i : Fin (n + 1)) (r : SimplexCategoryᵒᵖ)
    (x : (X _⦋n + 1⦌).obj r) (y : (Y _⦋n⦌).obj r)
    (e : (f.app (op ⦋n + 1⦌)).app r x = (Y.σ i).app r y) :
    (g.app (op ⦋n + 1⦌)).app r x = (a ≫ Z.σ i).app r y := by
  let w := (X.δ i.castSucc).app r x
  have hw : (f.app (op ⦋n⦌)).app r w = y := by
    have h : X.δ i.castSucc ≫ f.app _ = f.app _ ≫ Y.δ i.castSucc := f.naturality _
    change (X.δ i.castSucc ≫ f.app _).app r x = y
    rw [h, NatTrans.comp_app, types_comp_apply, e]
    exact congr($(Y.δ_comp_σ_self (i := i)).app r y)
  have eq : (X.σ i).app r w = x := by
    apply (mono_iff_injective ((f.app (op ⦋n + 1⦌)).app r)).mp inferInstance
    have h : X.σ i ≫ f.app _ = f.app _ ≫ Y.σ i := f.naturality _
    rw [e, ← hw]
    exact congr($(h).app r w)
  have h : X.σ i ≫ g.app _ = g.app _ ≫ Z.σ i := g.naturality _
  rw [← ha] at h
  rw [← eq, ← hw]
  exact congr($(h).app r w)

private def piece (X Y : SimplicialObject SSet.{u}) (n : ℕ) :
    Option (Fin (n + 1)) → SSet.{u}
  | none => X _⦋n + 1⦌
  | some _ => Y _⦋n⦌

private def inclusion (n : ℕ) : ∀ i, piece X Y n i ⟶ Y _⦋n + 1⦌
  | none => f.app _
  | some i => Y.σ i

private def value (a : Y _⦋n⦌ ⟶ Z _⦋n⦌) : ∀ i, piece X Y n i ⟶ Z _⦋n + 1⦌
  | none => g.app _
  | some i => a ≫ Z.σ i

private lemma agree (a : Y _⦋n⦌ ⟶ Z _⦋n⦌)
    (ha : f.app (op ⦋n⦌) ≫ a = g.app (op ⦋n⦌))
    (h : ∀ (i : Fin (n + 1)) (j : Fin (n + 2)),
      Y.σ i ≫ Y.δ j ≫ a = a ≫ Z.σ i ≫ Z.δ j)
    (i j : Option (Fin (n + 1))) (r : SimplexCategoryᵒᵖ)
    (x : (piece X Y n i).obj r) (y : (piece X Y n j).obj r)
    (e : (inclusion f n i).app r x = (inclusion f n j).app r y) :
    (value g a i).app r x = (value g a j).app r y := by
  cases i <;> cases j
  · have eh : x = y := (mono_iff_injective ((f.app (op ⦋n + 1⦌)).app r)).mp inferInstance e
    rw [eh]
  · exact source_agreement f g a ha _ r x y e
  · exact (source_agreement f g a ha _ r y x e.symm).symm
  · exact degenerate_agreement a h _ _ r x y e

omit [Mono f] in
private lemma value_face (a : Y _⦋n⦌ ⟶ Z _⦋n⦌)
    (ha : f.app (op ⦋n⦌) ≫ a = g.app (op ⦋n⦌))
    (h : ∀ (i : Fin (n + 1)) (j : Fin (n + 2)),
      Y.σ i ≫ Y.δ j ≫ a = a ≫ Z.σ i ≫ Z.δ j)
    (j : Fin (n + 2)) (i : Option (Fin (n + 1))) :
    inclusion f n i ≫ Y.δ j ≫ a = value g a i ≫ Z.δ j := by
  cases i with
  | none =>
    have e : X.δ j ≫ f.app _ = f.app _ ≫ Y.δ j := f.naturality _
    change f.app _ ≫ Y.δ j ≫ a = g.app _ ≫ Z.δ j
    rw [← Category.assoc, ← e, Category.assoc, ha]
    exact g.naturality _
  | some i =>
    change Y.σ i ≫ Y.δ j ≫ a = (a ≫ Z.σ i) ≫ Z.δ j
    rw [Category.assoc, h]

/-- Extend the map over a fixed base by one degree, imposing the prescribed values on the given
subspace and on all degenerate simplices before applying the matching condition. -/
public theorem HasRelativeMatchingLifts.extend_degree {W : SimplicialObject SSet.{u}} {p : Z ⟶ W}
    (hp : HasRelativeMatchingLifts p) (w : Y ⟶ W) (e : g ≫ p = f ≫ w)
    (a : Y _⦋n⦌ ⟶ Z _⦋n⦌) (ha : f.app (op ⦋n⦌) ≫ a = g.app (op ⦋n⦌))
    (ha' : a ≫ p.app (op ⦋n⦌) = w.app (op ⦋n⦌))
    (h : ∀ (i : Fin (n + 1)) (j : Fin (n + 2)),
      Y.σ i ≫ Y.δ j ≫ a = a ≫ Z.σ i ≫ Z.δ j)
    (hc : ∀ k : ℕ, k ≤ n → ∀ (s t : ⦋k⦌ ⟶ ⦋n⦌) (j l : Fin (n + 2)),
      s ≫ SimplexCategory.δ j = t ≫ SimplexCategory.δ l →
      (Y.δ j ≫ a) ≫ Z.map s.op = (Y.δ l ≫ a) ≫ Z.map t.op)
    (hw : SSet.IsWeakHomotopyEquivalence
      ((Subfunctor.range (f.app (op ⦋n + 1⦌))) ⊔ ⨆ i, Subfunctor.range (Y.σ i)).ι) :
    ∃ b : Y _⦋n + 1⦌ ⟶ Z _⦋n + 1⦌,
      (f.app (op ⦋n + 1⦌) ≫ b = g.app (op ⦋n + 1⦌) ∧ b ≫ p.app _ = w.app _) ∧
      (∀ i, Y.δ i ≫ a = b ≫ Z.δ i) ∧ ∀ i, Y.σ i ≫ b = a ≫ Z.σ i := by
  obtain ⟨u, hu⟩ :=
    Subfunctor.exists_desc_iSup_range (inclusion f n) (value g a) (agree f g a ha h)
  let L := ⨆ i, Subfunctor.range (inclusion f n i)
  have : SSet.IsWeakHomotopyEquivalence L.ι := by
    unfold L
    rw [iSup_option]
    exact hw
  have ef (j : Fin (n + 2)) : L.ι ≫ Y.δ j ≫ a = u ≫ Z.δ j := by
    apply Subfunctor.hom_ext_iSup_range (f := inclusion f n)
    intro i
    rw [Subfunctor.lift_ι_assoc, ← Category.assoc _ u, hu]
    exact value_face f g a ha h j i
  have ew : u ≫ p.app (op ⦋n + 1⦌) = L.ι ≫ w.app _ := by
    apply Subfunctor.hom_ext_iSup_range (f := inclusion f n)
    intro i
    rw [Subfunctor.lift_ι_assoc, ← Category.assoc _ u, hu]
    cases i with
    | none => exact NatTrans.congr_app e _
    | some i =>
      change (a ≫ Z.σ i) ≫ p.app _ = Y.σ i ≫ w.app _
      rw [Category.assoc, σ_naturality, ← Category.assoc, ha', σ_naturality]
  have eb (j : Fin (n + 2)) : (Y.δ j ≫ a) ≫ p.app _ = w.app _ ≫ W.δ j := by
    rw [Category.assoc, ha', δ_naturality]
  obtain ⟨b, hb, hb', hb''⟩ := hp.lift L.ι n u (fun i ↦ Y.δ i ≫ a) hc ef (w.app _) ew eb
  have he (i : Option (Fin (n + 1))) : inclusion f n i ≫ b = value g a i := by
    rw [← hu, ← hb, Subfunctor.lift_ι_assoc]
  exact ⟨b, ⟨he none, hb''⟩, fun i ↦ (hb' i).symm, fun i ↦ he (some i)⟩

open Limits

/-- Extend the map by one degree, imposing the prescribed values on the given
subspace and on all degenerate simplices before applying the matching condition. -/
public theorem HasMatchingLifts.extend_degree (hz : HasMatchingLifts Z)
    (a : Y _⦋n⦌ ⟶ Z _⦋n⦌) (ha : f.app (op ⦋n⦌) ≫ a = g.app (op ⦋n⦌))
    (h : ∀ (i : Fin (n + 1)) (j : Fin (n + 2)),
      Y.σ i ≫ Y.δ j ≫ a = a ≫ Z.σ i ≫ Z.δ j)
    (hc : ∀ k : ℕ, k ≤ n → ∀ (s t : ⦋k⦌ ⟶ ⦋n⦌) (j l : Fin (n + 2)),
      s ≫ SimplexCategory.δ j = t ≫ SimplexCategory.δ l →
      (Y.δ j ≫ a) ≫ Z.map s.op = (Y.δ l ≫ a) ≫ Z.map t.op)
    (hw : SSet.IsWeakHomotopyEquivalence
      ((Subfunctor.range (f.app (op ⦋n + 1⦌))) ⊔ ⨆ i, Subfunctor.range (Y.σ i)).ι) :
    ∃ b : Y _⦋n + 1⦌ ⟶ Z _⦋n + 1⦌, f.app (op ⦋n + 1⦌) ≫ b = g.app (op ⦋n + 1⦌) ∧
      (∀ i, Y.δ i ≫ a = b ≫ Z.δ i) ∧ ∀ i, Y.σ i ≫ b = a ≫ Z.σ i := by
  have ht : IsTerminal ((⊤_ (SimplicialObject SSet.{u})) _⦋n⦌) :=
    IsTerminal.isTerminalObj ((evaluation _ _).obj (op ⦋n⦌)) _ terminalIsTerminal
  obtain ⟨b, ⟨hb, _⟩, hb'⟩ := hz.toRelative.extend_degree f g (terminal.from Y)
    (terminal.hom_ext _ _) a ha (ht.hom_ext _ _) h hc hw
  exact ⟨b, hb, hb'⟩

end CategoryTheory.SimplicialObject
