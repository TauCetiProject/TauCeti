/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramVertices
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# Contraction of relative diagram anima

Suppose an indexing simplicial set retracts onto the prescribed boundary,
with a homotopy from the retraction to the identity relative to the boundary.
If its components are inverted by the allowed diagrams, precomposition gives
an actual simplicial contraction of the diagram anima onto the retracted diagram.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.diagramAnima

variable {A X C K : SSet.{u}} {i : A ⟶ X} {a : A ⟶ C} {P : (X ⟶ C) → Prop}
  [Quasicategory C]

/-- In an invertible family it suffices to test a moving edge at its initial parameter. -/
lemma IsFamily.invertible_pair {s : X ⊗ K ⟶ C} (h : IsFamily i a P s)
    (x : X _⦋1⦌) (k : K _⦋1⦌)
    (hx : (Edge.mk' ((lift (𝟙 X) (const (K.δ 1 k)) ≫ s).app _ x)).IsEquivalence) :
    (Edge.mk' (s.app _ (x, k))).IsEquivalence := by
  have hc {B D : SSet.{u}} (b : B _⦋0⦌) (e : D _⦋1⦌) :
      B.σ 0 b = (const b).app _ e := by
    rw [σ_zero_eq_yonedaEquiv_const]
    rfl
  rw [Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' (s.app _ (x, k)))
      (e' := (Edge.mk' ((x, k) : (X ⊗ K) _⦋1⦌)).map s)
      rfl, Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  apply Edge.isIso_homotopyCategoryHomMk_map_mk'_tensor
  · rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
      ← Edge.isEquivalence_mk'_edge_iff, Edge.map_edge, Edge.mk'_edge, hc _ x]
    exact hx
  · rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
      ← Edge.isEquivalence_mk'_edge_iff, Edge.map_edge, Edge.mk'_edge, hc _ k]
    exact h.invertible _ _

omit [Quasicategory C] in
private lemma objects_of_ends {q : X ⊗ (K ⊗ Δ[1]) ⟶ C}
    (h₀ : IsFamily i a P (X ◁ ι₀ ≫ q)) (h₁ : IsFamily i a P (X ◁ ι₁ ≫ q)) :
    ∀ z : (K ⊗ Δ[1] : SSet) _⦋0⦌, P (lift (𝟙 X) (const z) ≫ q) := by
  rintro ⟨z, t⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases j
  · have h := h₀.objects z
    rw [lift_whiskerLeft_assoc, const_comp] at h
    exact h
  · have h := h₁.objects z
    rw [lift_whiskerLeft_assoc, const_comp] at h
    exact h

/-- Contract the diagram anima by retraction of the indexing shape. -/
theorem exists_contraction (r : X ⟶ A) (hr : i ≫ r = 𝟙 _)
    (H : Homotopy (r ≫ i) (𝟙 X)) (hH : i ▷ Δ[1] ≫ H.h = fst _ _ ≫ i)
    (hP : P (r ≫ a))
    (he : ∀ f : X ⟶ C, i ≫ f = a → P f → ∀ x : X _⦋0⦌,
      (Edge.mk' (f.app _ (H.h.app _ (verticalEdge x)))).IsEquivalence) :
    ∃ z : (diagramAnima i a P) _⦋0⦌,
      (obj₀Equiv i a P z).val = r ≫ a ∧ Nonempty (Homotopy (const z) (𝟙 _)) := by
  let Z := diagramAnima i a P
  let z := (obj₀Equiv i a P).symm ⟨r ≫ a, by rw [← Category.assoc, hr, Category.id_comp], hP⟩
  have hz : (obj₀Equiv i a P z).val = r ≫ a :=
    congrArg Subtype.val ((obj₀Equiv i a P).apply_symm_apply _)
  let s := homEquiv i a P (𝟙 Z)
  let q : X ⊗ (Z ⊗ Δ[1]) ⟶ C :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H.h) (snd _ _ ≫ fst _ _) ≫ s.val
  have h₀ : X ◁ ι₀ ≫ q = (homEquiv i a P (const z : Z ⟶ Z)).val := by
    unfold q
    rw [homEquiv_const, hz, comp_lift_assoc, comp_lift_assoc, whiskerLeft_fst,
      whiskerLeft_snd_assoc, ι₀_snd, comp_const, lift_const_zero_eq_comp_ι₀, Category.assoc,
      H.h₀, whiskerLeft_snd_assoc, ι₀_fst, Category.comp_id]
    have hw := congrArg (lift (fst X Z ≫ r) (snd X Z) ≫ ·) s.property.fixed
    rw [lift_whiskerRight_assoc, lift_fst_assoc, Category.assoc] at hw
    exact hw
  have h₁ : X ◁ ι₁ ≫ q = s.val := by
    unfold q
    rw [comp_lift_assoc, comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, ι₁_snd,
      comp_const, lift_const_one_eq_comp_ι₁, Category.assoc, H.h₁, Category.comp_id,
      whiskerLeft_snd_assoc, ι₁_fst, Category.comp_id, lift_fst_snd, Category.id_comp]
  have hq : IsFamily i a P q := by
    refine ⟨?_, objects_of_ends (h₀.symm ▸ (homEquiv _ _ _ _).property)
      (h₁.symm ▸ s.property), ?_⟩
    · ext n w
      obtain ⟨b, k, t⟩ := w
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app hH n) ((b, t) : (A ⊗ Δ[1] : SSet).obj n)
      change H.h.app _ (i.app _ b, t) = i.app _ b at h
      change s.val.app _ (H.h.app _ (i.app _ b, t), k) = a.app _ b
      rw [h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s.property.fixed n)
        ((b, k) : (A ⊗ Z : SSet).obj n)
    · rintro x ⟨k, t⟩
      apply s.property.invertible_pair (H.h.app _ ((const x).app _ t, t)) k
      let f := lift (𝟙 X) (const (Z.δ 1 k)) ≫ s.val
      have hf : i ≫ f = a := by
        have hw := congrArg (lift (𝟙 A) (const (Z.δ 1 k)) ≫ ·) s.property.fixed
        rw [lift_whiskerRight_assoc, Category.id_comp, lift_fst_assoc, Category.id_comp] at hw
        unfold f
        rwa [comp_lift_assoc, Category.comp_id, comp_const]
      have ht : Subcomplex.range (lift (const x) (𝟙 Δ[1]) ≫ H.h ≫ f) ≤ C.core := by
        rw [range_le_core_iff_isEquivalence_yonedaEquiv, yonedaEquiv_comp,
          yonedaEquiv_lift_const_id]
        exact he f hf (s.property.objects _) x
      exact (range_le_core_iff _).1 ht t
  let g := (homEquiv i a P).symm ⟨q, hq⟩
  have hg : (homEquiv i a P g).val = q :=
    congrArg Subtype.val ((homEquiv i a P).apply_symm_apply _)
  refine ⟨z, hz, ⟨.mk' g ?_ ?_⟩⟩
  · apply (homEquiv i a P).injective
    apply Subtype.ext
    rw [homEquiv_comp, hg, h₀]
  · apply (homEquiv i a P).injective
    apply Subtype.ext
    rw [homEquiv_comp, hg, h₁]

/-- Relative diagram anima which invert a deformation retraction are weakly contractible. -/
theorem isWeaklyContractible_of_retraction (r : X ⟶ A) (hr : i ≫ r = 𝟙 _)
    (H : Homotopy (r ≫ i) (𝟙 X)) (hH : i ▷ Δ[1] ≫ H.h = fst _ _ ≫ i)
    (hP : P (r ≫ a))
    (he : ∀ f : X ⟶ C, i ≫ f = a → P f → ∀ x : X _⦋0⦌,
      (Edge.mk' (f.app _ (H.h.app _ (verticalEdge x)))).IsEquivalence) :
    IsWeaklyContractible (diagramAnima i a P) := by
  obtain ⟨_, _, ⟨T⟩⟩ := exists_contraction r hr H hH hP he
  exact IsWeaklyContractible.of_homotopy T

end SSet.diagramAnima
