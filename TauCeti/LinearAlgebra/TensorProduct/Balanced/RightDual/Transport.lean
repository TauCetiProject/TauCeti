/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-!
# Transport of base-valued right duals

Changing the coefficient algebra and the right module transports a functional by the
inverse map on arguments and the forward map on values.

## Source

Adapted from the unpublished `RelativeRightDualTransport.lean` by The Tau Ceti
contributors (Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public section

namespace AlgEquiv

open TauCeti TauCeti.BimoduleRightDual
open scoped TauCeti.BimoduleRightDual

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section Functional

variable {k S B V W : Type*} [CommSemiring k] [Semiring S] [Semiring B]
  [Algebra k S] [Algebra k B] [AddCommMonoid V] [AddCommMonoid W]
  [Module Sᵐᵒᵖ V] [Module Bᵐᵒᵖ W]
  (b : S ≃ₐ[k] B) (e : V ≃+ W)
  (hr : ∀ (s : S) v, e (MulOpposite.op s • v) = MulOpposite.op (b s) • e v)

/-- Transport a right-linear functional along compatible coefficient and module equivalences. -/
def bimoduleRightDualCongr : BimoduleRightDual S V ≃ₗ[k] BimoduleRightDual B W := by
  let a : V ≃ₛₗ[RingHomClass.toRingHom (RingEquiv.op b.toRingEquiv)] W :=
    { __ := e.toEquiv, map_smul' := fun s v ↦ hr s.unop v, map_add' := e.map_add }
  let c : S ≃ₛₗ[RingHomClass.toRingHom (RingEquiv.op b.toRingEquiv)] B :=
    { __ := b.toEquiv
      map_add' := b.map_add
      map_smul' := fun s x ↦ by
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.smul_eq_mul_unop]
        -- The opposite ring map sends s to the opposite of b applied to s.unop.
        exact b.map_mul x s.unop }
  have hc (r : k) (x : S) : c (r • x) = r • c x :=
    -- The semilinear map c has the same underlying function as b.
    b.toLinearEquiv.map_smul r x
  exact
    { __ := a.arrowCongrAddEquiv c
      map_smul' := fun r f ↦ by
        ext w
        -- Expose the additive equivalence behind the structure's toFun field.
        change a.arrowCongrAddEquiv c (r • f) w = r • a.arrowCongrAddEquiv c f w
        simp only [LinearEquiv.arrowCongrAddEquiv_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearMap.smul_apply, hc] }

/-- Evaluate the transported functional by pulling back its argument and mapping its value. -/
@[simp]
theorem bimoduleRightDualCongr_apply (f : BimoduleRightDual S V) (w : W) :
    bimoduleRightDualCongr b e hr f w = b (f (e.symm w)) := (rfl)

/-- Evaluate the inverse transport using the inverse map on coefficients. -/
@[simp]
theorem bimoduleRightDualCongr_symm_apply (g : BimoduleRightDual B W) (v : V) :
    (bimoduleRightDualCongr b e hr).symm g v = b.symm (g (e v)) := (rfl)

/-- Transport respects left multiplication on the values of a right-linear functional. -/
@[simp]
theorem bimoduleRightDualCongr_smul (s : S) (f : BimoduleRightDual S V) :
    bimoduleRightDualCongr b e hr (s • f) = b s • bimoduleRightDualCongr b e hr f := by
  ext w
  simp only [bimoduleRightDualCongr_apply, LinearMap.smul_apply, smul_eq_mul, map_mul]

section Bimodule

variable [Module S V] [Module B W] [SMulCommClass S Sᵐᵒᵖ V] [SMulCommClass B Bᵐᵒᵖ W]

/-- Transport respects the action on functionals given by precomposition with left scalars. -/
theorem bimoduleRightDualCongr_op_smul (hl : ∀ (s : S) v, e (s • v) = b s • e v)
    (s : S) (f : BimoduleRightDual S V) :
    bimoduleRightDualCongr b e hr (MulOpposite.op s • f) =
      MulOpposite.op (b s) • bimoduleRightDualCongr b e hr f := by
  ext w
  have he : e.symm (b s • w) = s • e.symm w := e.injective (by simp [hl])
  simp only [bimoduleRightDualCongr_apply, op_smul_apply, he]

end Bimodule

end Functional

section Pairing

variable {k S B X Y X' Y' : Type*} [CommRing k] [Ring S] [Ring B] [Algebra k S] [Algebra k B]
  [AddCommGroup X] [Module k X] [Module Sᵐᵒᵖ X] [IsScalarTower k Sᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y] [Module S Y] [Module Sᵐᵒᵖ Y]
  [IsScalarTower k S Y] [IsScalarTower k Sᵐᵒᵖ Y] [SMulCommClass S Sᵐᵒᵖ Y]
  [AddCommGroup X'] [Module k X'] [Module Bᵐᵒᵖ X'] [IsScalarTower k Bᵐᵒᵖ X']
  [AddCommGroup Y'] [Module k Y'] [Module B Y'] [Module Bᵐᵒᵖ Y']
  [IsScalarTower k B Y'] [IsScalarTower k Bᵐᵒᵖ Y'] [SMulCommClass B Bᵐᵒᵖ Y']
  (b : S ≃ₐ[k] B) (e : X ≃ₗ[k] X') (j : Y ≃ₗ[k] Y')
  (he : ∀ (s : S) x, e (MulOpposite.op s • x) = MulOpposite.op (b s) • e x)
  (hjₗ : ∀ (s : S) y, j (s • y) = b s • j y)
  (hjᵣ : ∀ (s : S) y, j (MulOpposite.op s • y) = MulOpposite.op (b s) • j y)

local notation "D" => BimoduleRightDual
local notation "C" => BalancedTensorProduct.congrAlong b.toEquiv e j he hjₗ
local notation "Cdual" => BalancedTensorProduct.congrAlong b.toEquiv
  (b.bimoduleRightDualCongr j.toAddEquiv hjᵣ) (b.bimoduleRightDualCongr e.toAddEquiv he)
  (b.bimoduleRightDualCongr_op_smul j.toAddEquiv hjᵣ hjₗ)
  (b.bimoduleRightDualCongr_smul e.toAddEquiv he)

/-- Ordered evaluation commutes with transport on both factors and their right duals. -/
theorem tensorMap_bimoduleRightDualCongr
    (z : BalancedTensorProduct k S (D S Y) (D S X))
    (r : BalancedTensorProduct k S X Y) :
    tensorMap k B X' Y' (Cdual z) (C r) = b (tensorMap k S X Y z r) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht f g =>
    induction r using BalancedTensorProduct.induction_on with
    | ht x y =>
      rw [BalancedTensorProduct.congrAlong_tmul, BalancedTensorProduct.congrAlong_tmul,
        tensorMap_tmul_tmul, tensorMap_tmul_tmul]
      rw [bimoduleRightDualCongr_apply, bimoduleRightDualCongr_apply]
      simp only [LinearEquiv.coe_toAddEquiv, ← LinearEquiv.coe_toAddEquiv_symm,
        LinearEquiv.coe_addEquiv_apply, LinearEquiv.symm_apply_apply, ← hjₗ]
    | ha a c ha hc => simp only [map_add, ha, hc]
  | ha a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc]

end Pairing

end AlgEquiv
