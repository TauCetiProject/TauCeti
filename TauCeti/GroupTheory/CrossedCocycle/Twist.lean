/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
import Mathlib.Tactic.Group

/-!
# Twisting a semidirect product by a crossed cocycle

Let a monoid `Γ` act on a group `H` through `α : Γ →* MulAut H`, and let `c` be a crossed cocycle
for `α`. The **twisted action** `c.twistAction` lets `γ` act by `x ↦ c γ * α γ x * (c γ)⁻¹`. When
`Γ` is a group, it is the action of `Γ` on `H` by conjugation by the splitting `γ ↦ (c γ, γ)` of
`H ⋊[α] Γ`. Hence the twisted semidirect product is isomorphic to the original one: for every
action `ψ` equal to the twisted action,

`(x, γ) ↦ (x * (c γ)⁻¹, γ) : H ⋊[α] Γ ≃* H ⋊[ψ] Γ`.

The isomorphism is `GroupExtension.Splitting.semidirectProductMulEquiv` of the splitting attached
to `c`, inverted.

The special case used to compare two forms of an L-group is a homomorphism `c : Γ →* H` whose
values are fixed by the action `α`. It is a crossed cocycle (`TauCeti.CrossedCocycle.ofMonoidHom`)
whose twisted action is `γ ↦ α γ ∘ Ad (c γ)` (`TauCeti.CrossedCocycle.twistAction_ofMonoidHom`).
For the dual group `H = G^∨` with its pinned Galois action `α`, a half Tate character `ε` with
`ε² = cycl` and `c = (2ρ) ∘ ε`, the Galois action on `G^∨` obtained by Tannakian descent from the
Satake category is `α γ ∘ Ad (c γ)` (Richarz, Proposition 5.6, where `Ad (c γ)` appears as
`Ad χ(γ)` for the image `χ = ρ ∘ cycl` of `c` in the adjoint group), so the map
`(g, γ) ↦ (g * (c γ)⁻¹, γ)` identifies the L-group for the pinned action with the L-group for the
geometric action. The map `(g, γ) ↦ (Ad (c γ)⁻¹ g, γ)` of Richarz, Corollary 5.8, is not
multiplicative in general: on `(g, γ) * (1, γ')`, its value and the product of its values differ
by conjugation by `c γ'` in the first coordinate.

## Main definitions

* `TauCeti.CrossedCocycle.twistAction`: the action `γ ↦ Ad (c γ) ∘ α γ` twisted by `c`.
* `TauCeti.CrossedCocycle.divEquiv`: division by `c`, `c' ↦ (γ ↦ c' γ * (c γ)⁻¹)`, is a bijection
  from the crossed cocycles for `α` onto the crossed cocycles for the twisted action.
* `TauCeti.CrossedCocycle.twistEquiv`: the bijection `d ↦ d * c` from the crossed cocycles for the
  twisted action onto the crossed cocycles for `α`.
* `TauCeti.CrossedCocycle.semidirectProductTwistEquiv`: the isomorphism
  `(x, γ) ↦ (x * (c γ)⁻¹, γ)` from `H ⋊[α] Γ` to the semidirect product for the twisted action.

## Main results

* `TauCeti.CrossedCocycle.toSplitting_conjAct`: the twisted action is conjugation by the
  splitting attached to `c`.
* `TauCeti.CrossedCocycle.twistAction_smul`: gauge by `h` conjugates the twisted action by `h`.
* `TauCeti.CrossedCocycle.divEquiv_smul`: division by `c` commutes with gauge.
* `TauCeti.CrossedCocycle.twistAction_eq_twistAction_iff`: two crossed cocycles have the same
  twisted action exactly when the quotients of their values are central in `H`.
* `TauCeti.CrossedCocycle.semidirectProductTwistEquiv_symm_apply_eq_mul`: the isomorphisms for two
  crossed cocycles with the same twisted action differ by these central elements.
* `TauCeti.CrossedCocycle.twistAction_ofMonoidHom`: for a homomorphism with fixed values, the
  twisted action is `γ ↦ α γ * MulAut.conj (c γ)`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.3 (twisting by a cocycle).
* T. Richarz, *A new approach to the geometric Satake equivalence*, Doc. Math. 19 (2014),
  209–246, Proposition 5.6 and Corollary 5.8.
-/

public section

namespace TauCeti.CrossedCocycle

open SemidirectProduct

variable {Γ H : Type*} [Group H]

/-! ### The twisted action -/

section Monoid

variable [Monoid Γ] {α : Γ →* MulAut H}

/-- The action of `Γ` on `H` **twisted** by a crossed cocycle `c`: `γ` acts by
`x ↦ c γ * α γ x * (c γ)⁻¹`, that is, by `Ad (c γ) ∘ α γ`. -/
def twistAction (c : CrossedCocycle α) : Γ →* MulAut H where
  toFun γ := MulAut.conj (c γ) * α γ
  map_one' := by ext; simp
  map_mul' γ δ := by ext; simp [c.apply_mul, mul_assoc]

@[simp]
theorem twistAction_apply (c : CrossedCocycle α) (γ : Γ) (x : H) :
    c.twistAction γ x = c γ * α γ x * (c γ)⁻¹ :=
  (rfl)

/-- Twisting by the unit crossed cocycle does not change the action. -/
@[simp]
theorem twistAction_one : (1 : CrossedCocycle α).twistAction = α :=
  MonoidHom.ext fun γ ↦ MulEquiv.ext fun x ↦ by simp

/-- The twisted actions of two crossed cocycles agree exactly when the quotients of their values are
central in `H`. -/
theorem twistAction_eq_twistAction_iff {c c' : CrossedCocycle α} :
    c.twistAction = c'.twistAction ↔ ∀ γ, c γ / c' γ ∈ Subgroup.center H := by
  refine MonoidHom.ext_iff.trans (forall_congr' fun γ ↦ ?_)
  have h (d : CrossedCocycle α) : d.twistAction γ = MulAut.conj (d γ) * α γ :=
    MulEquiv.ext fun x ↦ by simp
  rw [h, h, mul_left_inj, ← div_eq_one, ← map_div, MulEquiv.ext_iff, Subgroup.mem_center_iff]
  exact forall_congr' fun x ↦ by
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul, eq_comm]

/-- Gauge by `h` conjugates the twisted action by `h`: twisting by gauge-equivalent crossed
cocycles gives actions that differ by an inner automorphism of `H`. -/
theorem twistAction_smul (h : H) (c : CrossedCocycle α) (γ : Γ) :
    (h • c).twistAction γ = MulAut.conj h * c.twistAction γ * (MulAut.conj h)⁻¹ :=
  MulEquiv.ext fun x ↦ by simp [mul_assoc]

/-- For a homomorphism with values fixed by `α`, the twisted action is `α γ ∘ Ad (c γ)`; the two
orders of composition agree because `α γ` fixes `c γ`. -/
theorem twistAction_ofMonoidHom (c : Γ →* H) (hc : ∀ γ δ, α γ (c δ) = c δ) (γ : Γ) :
    (ofMonoidHom c hc).twistAction γ = α γ * MulAut.conj (c γ) :=
  MulEquiv.ext fun x ↦ by simp [hc]

/-! ### Division by a crossed cocycle -/

/-- **Division by a crossed cocycle.** The map `c' ↦ (γ ↦ c' γ * (c γ)⁻¹)` is a bijection from the
crossed cocycles for `α` onto the crossed cocycles for the action twisted by `c`. -/
def divEquiv (c : CrossedCocycle α) : CrossedCocycle α ≃ CrossedCocycle c.twistAction where
  toFun c' := ⟨fun γ ↦ c' γ * (c γ)⁻¹, fun γ δ ↦ by
    rw [c'.apply_mul, c.apply_mul, twistAction_apply, _root_.map_mul, _root_.map_inv]
    group⟩
  invFun n := ⟨fun γ ↦ n γ * c γ, fun γ δ ↦ by
    rw [n.apply_mul, c.apply_mul, twistAction_apply, _root_.map_mul]
    group⟩
  left_inv c' := ext fun γ ↦ by simp
  right_inv n := ext fun γ ↦ by simp

@[simp]
theorem divEquiv_apply_apply (c c' : CrossedCocycle α) (γ : Γ) :
    c.divEquiv c' γ = c' γ * (c γ)⁻¹ :=
  (rfl)

@[simp]
theorem divEquiv_symm_apply_apply (c : CrossedCocycle α) (n : CrossedCocycle c.twistAction)
    (γ : Γ) : c.divEquiv.symm n γ = n γ * c γ :=
  (rfl)

/-- Division of a crossed cocycle by itself is the unit cocycle. -/
@[simp]
theorem divEquiv_self (c : CrossedCocycle α) : c.divEquiv c = 1 :=
  ext fun γ ↦ by simp

/-- Twisting by the unit crossed cocycle of the twisted action gives back `c`. -/
@[simp]
theorem divEquiv_symm_one (c : CrossedCocycle α) : c.divEquiv.symm 1 = c :=
  ext fun γ ↦ by simp

/-- Twisting by `c` and then by `c'` is twisting once by the product `c.divEquiv.symm c'`. -/
@[simp]
theorem twistAction_divEquiv_symm (c : CrossedCocycle α) (c' : CrossedCocycle c.twistAction) :
    (c.divEquiv.symm c').twistAction = c'.twistAction :=
  MonoidHom.ext fun γ ↦ MulEquiv.ext fun x ↦ by simp [mul_assoc]

/-- **Division commutes with gauge.** -/
@[simp]
theorem divEquiv_smul (c c' : CrossedCocycle α) (h : H) :
    c.divEquiv (h • c') = h • c.divEquiv c' :=
  ext fun γ ↦ by simp [mul_assoc]

end Monoid

/-! ### Crossed cocycles for the twisted action -/

section TwistEquiv

variable [Monoid Γ] {α : Γ →* MulAut H} (c : CrossedCocycle α)

/-- **Twisting of crossed cocycles.** Multiplication by `c` is a bijection `d ↦ (γ ↦ d γ * c γ)`
from the crossed cocycles for the action twisted by `c` onto the crossed cocycles for `α`. -/
def twistEquiv : CrossedCocycle c.twistAction ≃ CrossedCocycle α where
  toFun d :=
    { toFun γ := d γ * c γ
      map_mul' γ δ := by simp [d.apply_mul, c.apply_mul, mul_assoc] }
  invFun c' :=
    { toFun γ := c' γ * (c γ)⁻¹
      map_mul' γ δ := by simp [c'.apply_mul, c.apply_mul, mul_assoc] }
  left_inv d := ext fun γ ↦ by simp only [coe_mk, mul_inv_cancel_right]
  right_inv c' := ext fun γ ↦ by simp only [coe_mk, inv_mul_cancel_right]

@[simp]
theorem twistEquiv_apply (d : CrossedCocycle c.twistAction) (γ : Γ) :
    c.twistEquiv d γ = d γ * c γ :=
  (rfl)

@[simp]
theorem twistEquiv_symm_apply (c' : CrossedCocycle α) (γ : Γ) :
    c.twistEquiv.symm c' γ = c' γ * (c γ)⁻¹ :=
  (rfl)

/-- The unit crossed cocycle for the twisted action corresponds to `c`. -/
@[simp]
theorem twistEquiv_one : c.twistEquiv 1 = c :=
  ext fun γ ↦ by simp

/-- The bijection commutes with the gauge action of `H`. -/
@[simp]
theorem twistEquiv_smul (h : H) (d : CrossedCocycle c.twistAction) :
    c.twistEquiv (h • d) = h • c.twistEquiv d :=
  ext fun γ ↦ by simp [mul_assoc]

end TwistEquiv

/-! ### The twisted semidirect product -/

section Group

variable [Group Γ] {α : Γ →* MulAut H}

/-- The twisted action is the conjugation action of `Γ` on `H` through the splitting
`γ ↦ (c γ, γ)` of `H ⋊[α] Γ`. -/
@[simp]
theorem toSplitting_conjAct (c : CrossedCocycle α) : c.toSplitting.conjAct = c.twistAction :=
  MonoidHom.ext fun γ ↦ MulEquiv.ext fun x ↦ (inl_injective (φ := α)) <| by
    rw [← toGroupExtension_inl, GroupExtension.Splitting.inl_conjAct, toGroupExtension_inl]
    ext <;> simp [toSplitting_apply]

/-- The isomorphism `(x, γ) ↦ (x * (c γ)⁻¹, γ)` from `H ⋊[α] Γ` to the semidirect product for an
action `ψ` equal to the action twisted by the crossed cocycle `c`. It is the inverse of
`GroupExtension.Splitting.semidirectProductMulEquiv` for the splitting `γ ↦ (c γ, γ)`. -/
noncomputable def semidirectProductTwistEquiv (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) : H ⋊[α] Γ ≃* H ⋊[ψ] Γ :=
  c.toSplitting.semidirectProductMulEquiv.symm.trans <|
    congr (.refl H) (.refl Γ) fun γ ↦ MulEquiv.ext fun x ↦ by simp [hψ]

@[simp]
theorem semidirectProductTwistEquiv_left (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (x : H ⋊[α] Γ) :
    (c.semidirectProductTwistEquiv hψ x).left = x.left * (c x.right)⁻¹ := by
  have h := congrArg SemidirectProduct.left
    (c.toSplitting.inl_semidirectProductMulEquiv_symm_left x)
  simp only [toGroupExtension_inl, toGroupExtension_rightHom, left_inl] at h
  simp [semidirectProductTwistEquiv, h, toSplitting_apply]

@[simp]
theorem semidirectProductTwistEquiv_right (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (x : H ⋊[α] Γ) :
    (c.semidirectProductTwistEquiv hψ x).right = x.right := by
  simp [semidirectProductTwistEquiv, toGroupExtension_rightHom]

@[simp]
theorem semidirectProductTwistEquiv_symm_left (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (x : H ⋊[ψ] Γ) :
    ((c.semidirectProductTwistEquiv hψ).symm x).left = x.left * c x.right := by
  simp [semidirectProductTwistEquiv, toGroupExtension_inl, toSplitting_apply]

@[simp]
theorem semidirectProductTwistEquiv_symm_right (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (x : H ⋊[ψ] Γ) :
    ((c.semidirectProductTwistEquiv hψ).symm x).right = x.right := by
  simp [semidirectProductTwistEquiv, toGroupExtension_inl, toSplitting_apply]

/-- **Two crossed cocycles with the same twisted action.** The inverse twisting isomorphism for `c'`
is the one for `c` multiplied by the elements `c' γ / c γ`, which are central in `H` by
`TauCeti.CrossedCocycle.twistAction_eq_twistAction_iff`. -/
theorem semidirectProductTwistEquiv_symm_apply_eq_mul (c c' : CrossedCocycle α)
    {ψ : Γ →* MulAut H} (hψ : ∀ γ, ψ γ = c.twistAction γ) (hψ' : ∀ γ, ψ γ = c'.twistAction γ)
    (x : H ⋊[ψ] Γ) :
    (c'.semidirectProductTwistEquiv hψ').symm x =
      inl (c' x.right / c x.right) * (c.semidirectProductTwistEquiv hψ).symm x := by
  have h := Subgroup.mem_center_iff.mp (twistAction_eq_twistAction_iff.mp
    (MonoidHom.ext fun γ ↦ (hψ' γ).symm.trans (hψ γ)) x.right) x.left
  rw [div_eq_mul_inv] at h
  ext <;> simp [div_eq_mul_inv, ← mul_assoc, ← h]

/-- The twisting isomorphism is the identity on the normal subgroup `H`. -/
@[simp]
theorem semidirectProductTwistEquiv_inl (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (x : H) :
    c.semidirectProductTwistEquiv hψ (inl x) = inl x := by
  ext <;> simp

/-- The twisting isomorphism sends the splitting `γ ↦ (c γ, γ)` to the canonical splitting. -/
@[simp]
theorem semidirectProductTwistEquiv_toSplitting (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) (γ : Γ) :
    c.semidirectProductTwistEquiv hψ (c.toSplitting γ) = inr γ := by
  ext <;> simp

/-- The twisting isomorphism commutes with the projections to `Γ`. -/
@[simp]
theorem rightHom_comp_semidirectProductTwistEquiv (c : CrossedCocycle α) {ψ : Γ →* MulAut H}
    (hψ : ∀ γ, ψ γ = c.twistAction γ) :
    rightHom.comp (c.semidirectProductTwistEquiv hψ : H ⋊[α] Γ →* H ⋊[ψ] Γ) = rightHom :=
  MonoidHom.ext fun x ↦ by simp

/-- Twisting the semidirect product by `c` and then by `c'` is the same as twisting it once by
the product `c.divEquiv.symm c'`. -/
theorem semidirectProductTwistEquiv_divEquiv_symm (c : CrossedCocycle α)
    (c' : CrossedCocycle c.twistAction) {ψ : Γ →* MulAut H} (hψ : ∀ γ, ψ γ = c'.twistAction γ) :
    (c.divEquiv.symm c').semidirectProductTwistEquiv (ψ := ψ)
        (fun γ ↦ (hψ γ).trans (DFunLike.congr_fun (twistAction_divEquiv_symm c c').symm γ)) =
      (c.semidirectProductTwistEquiv (ψ := c.twistAction) fun _ ↦ rfl).trans
        (c'.semidirectProductTwistEquiv hψ) := by
  refine MulEquiv.ext fun x ↦ ?_
  ext <;> simp [mul_assoc]

end Group

end TauCeti.CrossedCocycle
