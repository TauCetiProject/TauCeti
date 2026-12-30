/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Symmetries of the walking isomorphism

A simplex is a list of vertices. Complementing each vertex exchanges the endpoints,
and reversing the list at the same time identifies the opposite interval with the interval.
-/

@[expose] public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet.coherentIso

/-- Complement every vertex of a simplex. -/
def flipVertices (n : ℕ) :
    coherentIso.{u} _⦋n⦌ ≃ coherentIso.{u} _⦋n⦌ :=
  Codiscrete.equivFun.trans ((Equiv.arrowCongr (Equiv.refl _)
    (Equiv.ulift.trans ((Equiv.swap false true).trans Equiv.ulift.symm))).trans
      Codiscrete.equivFun.symm)

/-- The involution which interchanges the two objects. -/
def swap : coherentIso.{u} ≅ coherentIso.{u} :=
  NatIso.ofComponents (fun n ↦ (flipVertices n.unop.len).toIso) (by intros; rfl)

@[simp] lemma swap_x₀ : swap.hom.app _ x₀ = x₁.{u} := rfl
@[simp] lemma swap_x₁ : swap.hom.app _ x₁ = x₀.{u} := rfl

/-- The order reversing symmetry of the interval. -/
def opIso : coherentIso.{u}.op ≅ coherentIso.{u} :=
  NatIso.ofComponents (fun n ↦ ((opObjEquiv (X := coherentIso) (n := n)).trans
    (Codiscrete.equivFun.trans ((Equiv.arrowCongr (Fin.revPerm)
      (Equiv.refl _)).trans (Codiscrete.equivFun.symm.trans
        (flipVertices n.unop.len))))).toIso) (by
    intro m n f
    ext x k
    change Equiv.swap false true (((opObjEquiv x).obj (f.unop.toOrderHom k.rev.rev).rev).as.down) =
      Equiv.swap false true (((opObjEquiv x).obj (f.unop.toOrderHom k).rev).as.down)
    rw [Fin.rev_rev])

@[simp] lemma opIso_x₀ : opIso.hom.app _ (opObjEquiv.symm x₀) = x₁.{u} := rfl
@[simp] lemma opIso_x₁ : opIso.hom.app _ (opObjEquiv.symm x₁) = x₀.{u} := rfl

/-- The two endpoint inclusions jointly embed the boundary in the walking isomorphism. -/
instance : Mono (coprod.desc (yonedaEquiv.symm x₀.{u}) (yonedaEquiv.symm x₁)) := by
  let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ (∂Δ[1] : SSet) :=
    coprod.desc (boundary.ι 1) (boundary.ι 0)
  let r : (∂Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet) ⨿ Δ[0] :=
    boundary.descOne (yonedaEquiv coprod.inl) (yonedaEquiv coprod.inr)
  have hir : i ≫ r = 𝟙 _ := by
    apply coprod.hom_ext <;> simp [i, r, ← yonedaEquiv_symm_zero]
  have : Mono i := mono_of_mono_fac hir
  have he : coprod.desc (yonedaEquiv.symm x₀.{u}) (yonedaEquiv.symm x₁) =
      i ≫ ∂Δ[1].ι ≫ edgeInclusion := by
    apply coprod.hom_ext
    · simp only [i, coprod.inl_desc, coprod.inl_desc_assoc, boundary.ι_ι_assoc]
      rw [← yonedaEquiv.symm_apply_apply edgeInclusion, yonedaEquiv_edgeInclusion]
      exact hom.δ_one_yonedaEquiv_symm.symm
    · simp only [i, coprod.inr_desc, coprod.inr_desc_assoc, boundary.ι_ι_assoc]
      rw [← yonedaEquiv.symm_apply_apply edgeInclusion, yonedaEquiv_edgeInclusion]
      exact hom.δ_zero_yonedaEquiv_symm.symm
  rw [he]
  infer_instance

open CartesianMonoidalCategory

/-- The projection of a cylinder with interval the walking isomorphism is a
trivial Kan fibration. -/
theorem rlp_monomorphisms_snd (X : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet).rlp (snd coherentIso X) := by
  intro A B i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have := rlp_monomorphisms_of_isTerminal (terminal.from _) terminalIsTerminal i hi
  have t : CommSq (a ≫ fst _ _) i (terminal.from coherentIso) (terminal.from B) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  refine ⟨⟨{ l := lift t.lift b, fac_left := ?_, fac_right := by simp }⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, t.fac_left]
  · rw [Category.assoc, lift_snd, sq.w]

end SSet.coherentIso
