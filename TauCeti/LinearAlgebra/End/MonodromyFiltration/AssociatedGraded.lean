/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.AssociatedGraded
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Primitive
import TauCeti.Algebra.DirectSum.Shift

/-!
# The endomorphism induced on the associated graded of a monodromy filtration

Let `F` be a filtration of a module, lowered by two steps by an endomorphism `N`, and let
`gr = ⨁ a, gr_a` be its associated graded module. This file defines the endomorphism `Y` of `gr`
induced by `N`, which sends `gr_a` to `gr_{a - 2}` by `Module.End.gradedPieceMap`. For a monodromy
filtration centred at `c`, it is the lowering operator of the `𝔰𝔩₂`-action on `gr` constructed in
`TauCeti.LinearAlgebra.End.MonodromyFiltration.Sl2`: it lowers the weight, for the weight
operator `TauCeti.associatedGradedWeight F c`, by two, and it vanishes only when `N` does.

## Main definitions

* `Module.End.associatedGradedMap`: the endomorphism `Y` of `⨁ a, gr_a` induced by an
  endomorphism `N` lowering a filtration by two steps.

## Main results

* `Module.End.associatedGradedMap_lof`, `Module.End.associatedGradedMap_apply` and
  `Module.End.associatedGradedMap_pow_lof`: `Y` and its powers on the summands, and the
  components of `Y`.
* `Module.End.associatedGradedWeight_mul_associatedGradedMap_sub_mul`: the `𝔰𝔩₂` relation
  `H Y - Y H = -2 Y` for the weight operator `H`.
* `Module.End.IsMonodromyFiltration.associatedGradedMap_eq_zero_iff`: the induced `Y` vanishes
  only when `N` does.

## Implementation notes

`Y` is the shift `DirectSum.shiftLinearMap` by `-2` along the maps `gr_a → gr_{a - 2}`. Its
components are described, as for `Module.End.gradedPiecePowMap`, with the equation between the
degrees as a hypothesis, so that compositions never need to transport a class along an equality
of degrees.
-/

public section

open Submodule TauCeti DirectSum

namespace Module.End

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {N : Module.End R V}
  {F : ℤ → Submodule R V}

variable (N) in
/-- The endomorphism of the associated graded module `⨁ a, gr_a` of a filtration `F` induced by
an endomorphism `N` lowering `F` by two steps: it sends `gr_a` to `gr_{a - 2}` by
`Module.End.gradedPieceMap`. It is the shift of the direct sum by `-2`; the degree `a - 2` is
`a + -2` by the definition of subtraction of integers. -/
noncomputable def associatedGradedMap (hF : ∀ a, (F a).map N ≤ F (a - 2)) :
    Module.End R (⨁ a, GradedPiece F a) :=
  shiftLinearMap (-2) (N.gradedPieceMap hF)

variable (hF : ∀ a, (F a).map N ≤ F (a - 2))

/-- The induced endomorphism of the associated graded sends the summand `gr_a` to `gr_{a - 2}`
by `Module.End.gradedPieceMap`. -/
@[simp]
theorem associatedGradedMap_lof (a : ℤ) (z : GradedPiece F a) :
    N.associatedGradedMap hF (lof R ℤ (fun b => GradedPiece F b) a z) =
      lof R ℤ (fun b => GradedPiece F b) (a - 2) (N.gradedPieceMap hF a z) :=
  shiftLinearMap_lof (-2) _ a z

/-- The component in degree `b` of the induced endomorphism of the associated graded is the map
induced by `N` on the component in degree `a = b + 2`. -/
theorem associatedGradedMap_apply (g : ⨁ a, GradedPiece F a) {a b : ℤ} (hab : a - 2 * 1 = b) :
    N.associatedGradedMap hF g b = N.gradedPiecePowMap hF 1 hab (g a) := by
  obtain rfl : b = a - 2 := by omega
  rw [gradedPiecePowMap_one]
  exact shiftLinearMap_apply_add (-2) _ g a

/-- The powers of the endomorphism of the associated graded induced by `N` are induced by the
powers of `N`: `Y ^ k` sends the summand `gr_a` to `gr_{a - 2 k}` by
`Module.End.gradedPiecePowMap`. -/
theorem associatedGradedMap_pow_lof (k : ℕ) {a b : ℤ} (hab : a - 2 * k = b) (z : GradedPiece F a) :
    (N.associatedGradedMap hF ^ k) (lof R ℤ (fun b => GradedPiece F b) a z) =
      lof R ℤ (fun b => GradedPiece F b) b (N.gradedPiecePowMap hF k hab z) := by
  induction k generalizing b with
  | zero =>
    obtain rfl : b = a := by simpa using hab.symm
    rw [pow_zero, _root_.one_apply_eq_self, gradedPiecePowMap_zero, LinearMap.id_apply]
  | succ k ih =>
    obtain rfl : b = a - 2 * k - 2 := by push_cast at hab; omega
    rw [pow_succ', _root_.mul_apply_eq_comp, ih rfl, associatedGradedMap_lof,
      ← gradedPiecePowMap_one hF,
      gradedPiecePowMap_apply_gradedPiecePowMap hF (add_comm 1 k) _ _ hab]

/-- **The `𝔰𝔩₂` relation `[H, Y] = -2 Y` on the associated graded**: the endomorphism induced by
`N` lowers the weight by two, for the weight operator centred at any `c`. -/
theorem associatedGradedWeight_mul_associatedGradedMap_sub_mul (c : ℤ) :
    associatedGradedWeight F c * N.associatedGradedMap hF -
      N.associatedGradedMap hF * associatedGradedWeight F c =
        -(2 • N.associatedGradedMap hF) := by
  refine DirectSum.linearMap_ext R fun a => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    _root_.mul_apply_eq_comp, associatedGradedMap_lof, associatedGradedWeight_lof, map_zsmul]
  module

namespace IsMonodromyFiltration

variable {c : ℤ} (hF : N.IsMonodromyFiltration c F)

/-- The endomorphism of the associated graded induced by `N` vanishes only when `N` does. -/
theorem associatedGradedMap_eq_zero_iff : N.associatedGradedMap hF.map_le = 0 ↔ N = 0 := by
  constructor
  · intro hY
    -- `N` lowers the filtration by three steps, so every graded piece other than `gr_c`
    -- vanishes, the filtration jumps from `⊥` to `⊤` at the centre, and `N` kills everything.
    have h3 : ∀ a, ∀ x ∈ F a, N x ∈ F (a - 3) := by
      intro a x hx
      have := LinearMap.congr_fun hY (lof R ℤ (fun b => GradedPiece F b) a
        (Submodule.Quotient.mk ⟨x, hx⟩))
      rw [associatedGradedMap_lof, LinearMap.zero_apply, lof_eq_of, ← (of _ (a - 2)).map_zero,
        (of_injective (a - 2)).eq_iff, gradedPieceMap_mk,
        Submodule.Subquotient.mk_eq_zero_iff] at this
      simpa [show a - 2 - 1 = a - 3 by ring] using this
    obtain ⟨hbot, htop⟩ := hF.eq_bot_and_eq_top_of_le fun a ha => by
      rcases lt_or_gt_of_ne ha with ha | ha
      · rw [← hF.map_sup_of_lt ha]
        exact sup_le (map_le_iff_le_comap.2 fun x hx => by
          simpa [show a + 2 - 3 = a - 1 by ring] using h3 _ x hx) le_rfl
      · rw [← hF.inf_comap_of_lt ha]
        exact le_inf le_rfl fun x hx => h3 a x hx
    refine LinearMap.ext fun x => ?_
    have hx : N x ∈ F (c - 2) := hF.map_le c (mem_map_of_mem (htop ▸ mem_top))
    rw [LinearMap.zero_apply, ← mem_bot R, ← hbot]
    exact hF.monotone (by omega) hx
  · rintro rfl
    refine DirectSum.linearMap_ext R fun a => LinearMap.ext fun z => ?_
    induction z using Submodule.Quotient.induction_on with | _ x
    rw [LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.comp_apply, associatedGradedMap_lof,
      gradedPieceMap_mk, (Submodule.Subquotient.mk_eq_zero_iff _).2 (by simp), map_zero]

end IsMonodromyFiltration

end Module.End
