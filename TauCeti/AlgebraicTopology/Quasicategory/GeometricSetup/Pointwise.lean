/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Morphism

/-!
# Pointwise geometric setups

Right cancellation implies the diagonal axiom, by cancelling a projection against the
diagonal. This makes it possible to check the axioms of a geometric setup on a family
of functors that jointly detect admissibility and compute admissible pullbacks.
-/

public section

universe u v

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)}

lemma square.edgeFst_comp_edge {D : SSet.{u}} (s : Δ[1] ⊗ Δ[1] ⟶ C)
    (f : C ⟶ D) (b : Fin 2) :
    (square.edgeFst (s ≫ f) b).edge = f.app _ (square.edgeFst s b).edge := by
  rw [square.edgeFst_edge, square.edgeFst_edge, ← Category.assoc, yonedaEquiv_comp]

/-- A constructor using right cancellation in place of the diagonal axiom. -/
theorem IsGeometricSetup.of_rightCancellation
    (he : ∀ {x y} (f : C.Edge x y), f.IsEquivalence → f.edge ∈ E)
    (hm : ∀ {x y z} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z},
      Edge.CompStruct f g h → f.edge ∈ E → g.edge ∈ E → h.edge ∈ E)
    (hp : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, yonedaEquiv (horn₂₂.ι₁₂ ≫ q) ∈ E →
      ∃ s, square.cospan s = q ∧ IsPullbackSquare s)
    (hb : ∀ {s : Δ[1] ⊗ Δ[1] ⟶ C}, IsPullbackSquare s →
      (square.edgeFst s 1).edge ∈ E → (square.edgeFst s 0).edge ∈ E)
    (hr : ∀ {x y z} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z},
      Edge.CompStruct f g h → g.edge ∈ E → h.edge ∈ E → f.edge ∈ E) :
    IsGeometricSetup C E where
  mem_of_isEquivalence := he
  mem_of_compStruct := hm
  exists_isPullbackSquare := hp
  mem_of_isPullbackSquare := hb
  diagonal_mem {f} hf {c} hc η := by
    let D := square.diagonal (yonedaEquiv.symm f)
    let s := square.coneIso.inv ≫ (slice.objEquiv c).val
    have hs : square.cospan s = square.cospan D := by
      unfold s
      rw [square.cospan_def, Iso.hom_inv_id_assoc, (slice.objEquiv c).property]
    have hc' : slice.objEquiv.symm ⟨_, (square.cospan_def _).symm.trans hs⟩ = c :=
      (Equiv.symm_apply_eq _).2 (Subtype.ext (Iso.hom_inv_id_assoc _ _))
    have hpb := (isPullbackSquare_iff_isLimit hs).mpr (by rwa [hc'])
    apply hr (slice.legCompStruct η (horn.const 0 2 0 _))
    · have H : (slice.objEquiv c).val = square.coneIso.hom ≫ s :=
        (Iso.hom_inv_id_assoc _ _).symm
      rw [square.leg_horn_const_zero_edge H]
      apply hb hpb
      rw [square.edgeFst_edge, ← square.ι_zero_comp_cospan, hs, square.ι_zero_comp_cospan,
        ← square.edgeFst_edge, square.edgeFst_diagonal_one_edge, Equiv.apply_symm_apply]
      exact hf
    · rw [square.leg_horn_const_zero_edge (square.objEquiv_cone _),
        square.edgeFst_diagonal_zero_edge, ← Edge.id_edge]
      exact he _ (Edge.isEquivalence_id _)

variable {ι : Type v} {X : ι → SSet.{u}} (p : ∀ i, C ⟶ X i) (F : ∀ i, Set (X i _⦋1⦌))

/-- A morphism is admissible if all its components are admissible. -/
def pointwiseEdges : Set (C _⦋1⦌) := {f | ∀ i, (p i).app (op ⦋1⦌) f ∈ F i}

variable {p F}

@[simp]
lemma mem_pointwiseEdges {f : C _⦋1⦌} :
    f ∈ pointwiseEdges p F ↔ ∀ i, (p i).app (op ⦋1⦌) f ∈ F i := Iff.rfl

/-- Pullback preservation along the pointwise class makes every component functor a
morphism of setups. -/
lemma isGeometricSetupHom_of_pointwise (i : ι)
    (h : ∀ s : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare s →
      (square.edgeFst s 1).edge ∈ pointwiseEdges p F → IsPullbackSquare (s ≫ p i)) :
    IsGeometricSetupHom (pointwiseEdges p F) (F i) (p i) where
  mapsTo _ hf := hf i
  isPullbackSquare hs hf := h _ hs hf

/-- A geometric setup computed pointwise. Only pullbacks along admissible edges
need to exist and be preserved. -/
theorem isGeometricSetup_pointwise [∀ i, Quasicategory (X i)]
    (hF : ∀ i, IsGeometricSetup (X i) (F i))
    (hp : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, yonedaEquiv (horn₂₂.ι₁₂ ≫ q) ∈ pointwiseEdges p F →
      ∃ s, square.cospan s = q ∧ IsPullbackSquare s)
    (hm : ∀ i, IsGeometricSetupHom (pointwiseEdges p F) (F i) (p i)) :
    IsGeometricSetup C (pointwiseEdges p F) := by
  refine .of_rightCancellation ?_ ?_ hp ?_ ?_
  · exact fun f h i ↦ (hF i).mem_of_isEquivalence _ (h.map (p i))
  · exact fun s hf hg i ↦ (hF i).mem_of_compStruct (s.map (p i)) (hf i) (hg i)
  · intro s hs h i
    rw [← square.edgeFst_comp_edge]
    apply (hF i).mem_of_isPullbackSquare ((hm i).isPullbackSquare hs h)
    rw [square.edgeFst_comp_edge]
    exact h i
  · exact fun s hg hh i ↦ (hF i).mem_of_postcomp (s.map (p i)) (hg i) (hh i)

end SSet
