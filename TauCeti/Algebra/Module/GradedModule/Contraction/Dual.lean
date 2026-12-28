/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Contraction.Basic
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic

/-!
# The contraction of a dual

Let `M` be graded by an additive group `ι`, such that the dual of `M` has only finitely many nonzero
pieces and so is graded, and let `f : κ →+ ι` be a homomorphism of additive groups. The contraction
along `f` of the dual of `M` is the dual of the contraction of `M`: a functional in the contraction
is determined by its restriction to the contraction of `M`, and every functional on the contraction
of `M` extends by zero on the other pieces. For injective `f` this isomorphism preserves degrees.

The pieces of `M` need not be finitely generated or projective.

## Main definitions

* `TauCeti.InternalGrading.contractDualEquiv`: the isomorphism, by restriction of functionals.

## Main results

* `TauCeti.InternalGrading.mem_contractSubmodule_dual_iff`: the contraction of the dual consists of
  the functionals that vanish on the pieces with degree outside the range of `f`.
* `TauCeti.InternalGrading.contractDualEquiv_mem_dualPiece_iff`: the effect on degrees.

## References

* M. Gros, M. Kaneda, *Un scindage du morphisme de Frobenius quantique*, arXiv:1302.2437v2, §6,
  Proposition 6.4, for the contraction of a module that is the sum of its weight spaces. The
  comparison with the dual is not taken from there; the proof here is direct.
-/

public section

namespace TauCeti.InternalGrading

variable {R M ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  [AddGroup ι] [AddGroup κ] (G : InternalGrading R M ι) (hD : {p | G.dualPiece p ≠ ⊥}.Finite)
  (f : κ →+ ι)

/-- A functional lies in the contraction of the dual along `f` exactly when it vanishes on every
piece whose degree is not in the range of `f`. -/
theorem mem_contractSubmodule_dual_iff {φ : Module.Dual R M} :
    φ ∈ (G.dual hD).contractSubmodule f ↔ ∀ i ∉ Set.range f, ∀ x ∈ G.piece i, φ x = 0 := by
  have hneg {i : ι} (hi : i ∉ Set.range f) : -i ∉ Set.range f := fun ⟨j, hj⟩ =>
    hi ⟨-j, by rw [map_neg, hj, neg_neg]⟩
  rw [mem_contractSubmodule_iff]
  refine ⟨fun h i hi x hx => ?_, fun h i hi => LinearMap.ext fun x => ?_⟩
  · rw [← G.dual_decompose_apply_of_mem_piece hD φ hx, h _ (hneg hi), LinearMap.zero_apply]
  · rw [dual_decompose_apply, LinearMap.zero_apply]
    exact h _ (hneg hi) _ (SetLike.coe_mem _)

/-- **The contraction of a dual** is the dual of the contraction, by restriction of functionals. -/
noncomputable def contractDualEquiv :
    (G.dual hD).contractSubmodule f ≃ₗ[R] Module.Dual R (G.contractSubmodule f) where
  __ := (G.contractSubmodule f).subtype.dualMap.domRestrict ((G.dual hD).contractSubmodule f)
  invFun ψ := ⟨ψ ∘ₗ G.contractProj f, (G.mem_contractSubmodule_dual_iff hD f).2 fun i hi x hx => by
    rw [LinearMap.comp_apply, G.contractProj_of_notMem_range hi hx, map_zero]⟩
  left_inv φ := Subtype.ext <| G.linearMap_ext fun i x hx => by
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      exact congrArg (fun y : G.contractSubmodule f => (φ : Module.Dual R M) y)
        (G.contractProj_coe f ⟨x, G.piece_le_contractSubmodule f j hx⟩)
    · rw [(G.mem_contractSubmodule_dual_iff hD f).1 φ.property i hi x hx, LinearMap.comp_apply,
        G.contractProj_of_notMem_range hi hx, map_zero]
  right_inv ψ := LinearMap.ext fun x => congrArg ψ (G.contractProj_coe f x)

@[simp]
theorem contractDualEquiv_apply_apply (φ : (G.dual hD).contractSubmodule f)
    (x : G.contractSubmodule f) :
    G.contractDualEquiv hD f φ x = (φ : Module.Dual R M) x :=
  (rfl)

/-- The inverse isomorphism extends a functional by the projection of `M` onto its contraction. -/
@[simp]
theorem coe_contractDualEquiv_symm_apply (ψ : Module.Dual R (G.contractSubmodule f)) :
    ((G.contractDualEquiv hD f).symm ψ : Module.Dual R M) = ψ ∘ₗ G.contractProj f :=
  (rfl)

/-- For injective `f`, the isomorphism from the contraction of the dual to the dual of the
contraction preserves degrees. -/
theorem contractDualEquiv_mem_dualPiece_iff [DecidableEq κ] (hf : Function.Injective f)
    {φ : (G.dual hD).contractSubmodule f} {j : κ} :
    G.contractDualEquiv hD f φ ∈ (G.contract hf).dualPiece j ↔
      φ ∈ ((G.dual hD).contract hf).piece j := by
  rw [mem_contract_piece, dual_piece, mem_dualPiece_iff, mem_dualPiece_iff]
  refine ⟨fun h i x hx hi => ?_, fun h l x hx hl => ?_⟩
  · by_cases hr : i ∈ Set.range f
    · obtain ⟨l, rfl⟩ := hr
      exact h l ⟨x, G.piece_le_contractSubmodule f l hx⟩ ((G.mem_contract_piece hf).2 hx)
        fun hl => hi (by rw [hl, map_neg])
    · exact (G.mem_contractSubmodule_dual_iff hD f).1 φ.property i hr x hx
  · exact h (f l) x ((G.mem_contract_piece hf).1 hx) fun h' => hl (hf (by rw [h', map_neg]))

end TauCeti.InternalGrading
