/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Functors
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Factorization of a correspondence

Each span factors through its apex as the composite of its reversed left leg and its
admissible right leg. A witness is obtained from the constant pullback at the apex.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet.corr

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- Every span is the composite of its reversed left leg and its admissible right leg,
witnessed by a correspondence triangle whose middle square is constant at the apex. -/
theorem exists_factorization (hE : IsGeometricSetup C E) (s : (corr C E) _⦋1⦌) :
    ∃ t : (corr C E) _⦋2⦌,
      (corr C E).δ 2 t = (contravariant hE).app _ (opObjEquiv.symm (fstLeg s)) ∧
      (corr C E).δ 0 t = (covariant E).app _
        ⟨sndLeg s, (hE.mem_wideSubcategory_one_iff _).mpr (sndLeg_mem s)⟩ ∧
      (corr C E).δ 1 t = s ∧ pullback t = const (C.δ 1 (fstLeg s)) := by
  let p : Δ[1] ⊗ Δ[1] ⟶ C := const (C.δ 1 (fstLeg s))
  have hp : IsPullbackSquare p := square.isPullbackSquare_snd_comp (const _)
  have hf (i : Fin 2) : (square.edgeFst p i).edge = C.σ 0 (C.δ 1 (fstLeg s)) := by
    rw [square.edgeFst_edge, σ_zero_eq_yonedaEquiv_const, comp_const]
  have hg (i : Fin 2) : (square.edgeSnd p i).edge = C.σ 0 (C.δ 1 (fstLeg s)) := by
    rw [square.edgeSnd_edge, σ_zero_eq_yonedaEquiv_const, comp_const]
  let a := (contravariant hE).app _ (opObjEquiv.symm (fstLeg s))
  let b := (covariant E).app (Opposite.op ⦋1⦌)
    ⟨sndLeg s, (hE.mem_wideSubcategory_one_iff _).mpr (sndLeg_mem s)⟩
  let l := Edge.CompStruct.idComp (Edge.mk' (fstLeg s))
  let r := Edge.CompStruct.idComp (Edge.mk' (sndLeg s))
  obtain ⟨t, ⟨h₂, h₀, ht, hl, hr⟩, -⟩ :=
    existsUnique_two hE hp (a := a) (b := b)
      (by rw [hf, sndLeg_contravariant, Equiv.apply_symm_apply])
      (by rw [hg, fstLeg_covariant, src_fstLeg])
      (l := l.simplex) (r := r.simplex)
      (by rw [hg]; exact l.d₂) (by rw [fstLeg_contravariant, Equiv.apply_symm_apply]; exact l.d₀)
      (by rw [hf, src_fstLeg]; exact r.d₂) (by rw [sndLeg_covariant]; exact r.d₀)
  refine ⟨t, h₂, h₀, edge_ext ?_ ?_, ht⟩
  · change yonedaEquiv (left ≫ shape.map (SimplexCategory.δ 1) ≫ t.val) = _
    rw [left_δ_one_assoc, stdSimplex.yonedaEquiv_δ_comp, hl]
    exact l.d₁
  · change yonedaEquiv (right ≫ shape.map (SimplexCategory.δ 1) ≫ t.val) = _
    rw [right_δ_one_assoc, stdSimplex.yonedaEquiv_δ_comp, hr]
    exact r.d₁

/-- In the opposite order, an admissible arrow followed by a reversed arrow is
represented by the two projections of any pullback of those arrows. -/
theorem exists_baseChange (hE : IsGeometricSetup C E) {p : Δ[1] ⊗ Δ[1] ⟶ C}
    (hp : IsPullbackSquare p) (he : (square.edgeFst p 1).edge ∈ E) :
    ∃ t : (corr C E) _⦋2⦌,
      (corr C E).δ 2 t = (covariant E).app _
        ⟨(square.edgeFst p 1).edge, (hE.mem_wideSubcategory_one_iff _).mpr he⟩ ∧
      (corr C E).δ 0 t = (contravariant hE).app _
        (opObjEquiv.symm (square.edgeSnd p 1).edge) ∧
      fstLeg ((corr C E).δ 1 t) = (square.edgeSnd p 0).edge ∧
      sndLeg ((corr C E).δ 1 t) = (square.edgeFst p 0).edge ∧ pullback t = p := by
  let a := (covariant E).app (Opposite.op ⦋1⦌)
    ⟨(square.edgeFst p 1).edge, (hE.mem_wideSubcategory_one_iff _).mpr he⟩
  let b := (contravariant hE).app _ (opObjEquiv.symm (square.edgeSnd p 1).edge)
  let l := Edge.CompStruct.compId (square.edgeSnd p 0)
  let r := Edge.CompStruct.compId (square.edgeFst p 0)
  obtain ⟨t, ⟨h₂, h₀, ht, hl, hr⟩, -⟩ :=
    existsUnique_two hE hp (a := a) (b := b)
      (by rw [sndLeg_covariant])
      (by rw [fstLeg_contravariant, Equiv.apply_symm_apply])
      l.d₂ (by rw [fstLeg_covariant]; simp) r.d₂ (by simp [b])
  refine ⟨t, h₂, h₀, ?_, ?_, ht⟩
  · change yonedaEquiv (left ≫ shape.map (SimplexCategory.δ 1) ≫ t.val) = _
    rw [left_δ_one_assoc, stdSimplex.yonedaEquiv_δ_comp, hl, l.d₁]
  · change yonedaEquiv (right ≫ shape.map (SimplexCategory.δ 1) ≫ t.val) = _
    rw [right_δ_one_assoc, stdSimplex.yonedaEquiv_δ_comp, hr, r.d₁]

end SSet.corr
