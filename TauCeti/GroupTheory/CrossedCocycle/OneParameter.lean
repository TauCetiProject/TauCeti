/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Twist

/-!
# Multiplication of a crossed cocycle by the image of another cocycle

Let `c` be a crossed cocycle for an action `α` of `Γ` on `H`. Let `Γ` act on a group `A`
by `χ`, let `u : A → H` be a homomorphism with `c γ * α γ (u a) * (c γ)⁻¹ = u (χ γ a)`, and let `τ`
be a crossed cocycle for `χ`. Then `γ ↦ u (τ γ) * c γ` is a crossed cocycle for `α`. If `A` is
commutative, `u` remains equivariant for the action twisted by `c.mulMap u hu τ`. The operation
with `τ⁻¹` then inverts the operation with `τ`.

In the theory of Langlands parameters, `Γ` is the Weil group, `A` is the additive group of the
coefficients, `χ` is the character `w ↦ q ^ (-deg w)`, `u a = exp (a N)` for the monodromy `N`, and
`τ` extends the `ℓ`-adic tame character. The operation with `τ⁻¹` removes the monodromy from a
parameter `φ`: it gives `φ₀ w = exp (-τ w N) * φ w`, which is trivial exactly where
`φ w = exp (τ w N)`. The extension `τ` depends on a Frobenius element, that is, on a section of the
projection of `Γ` to the unramified quotient: `TauCeti.CrossedCocycle.ofKer` gives the unique
extension that is trivial on the chosen section.

## Main definitions

* `TauCeti.CrossedCocycle.mulMap`: the crossed cocycle `γ ↦ u (τ γ) * c γ`.

## Main results

* `TauCeti.CrossedCocycle.mulMap_mulMap`: the operations with `τ` and `τ'` compose to the operation
  with `τ' * τ`.
* `TauCeti.CrossedCocycle.mulMap_inv_apply_eq_one_iff`: the result is trivial exactly where `c`
  agrees with `u ∘ τ`.
* `TauCeti.CrossedCocycle.smul_mulMap`: compatibility with gauge.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.5 and the construction before it](https://arxiv.org/abs/2102.13459)
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.3.
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Monoid Γ] [Group H] {α : Γ →* MulAut H}

/-! ### Multiplication by the image of a crossed cocycle -/

section MulMap

variable {A : Type*} [Group A] {χ : Γ →* MulAut A}

/-- The crossed cocycle `γ ↦ u (τ γ) * c γ`, for a crossed cocycle `τ` with values in a group `A`
and a homomorphism `u : A → H` that is equivariant for the action twisted by `c`. It is the inverse
of division by `c` from `TauCeti.GroupTheory.CrossedCocycle.Twist`, applied to `u ∘ τ`. -/
def mulMap (c : CrossedCocycle α) (u : A →* H) (hu : ∀ γ a, u (χ γ a) = c.twistAction γ (u a))
    (τ : CrossedCocycle χ) : CrossedCocycle α :=
  c.divEquiv.symm (τ.map u hu)

variable (c : CrossedCocycle α) (u : A →* H) (hu : ∀ γ a, u (χ γ a) = c.twistAction γ (u a))
  (τ : CrossedCocycle χ)

/-- The operation is the inverse of the bijection `TauCeti.CrossedCocycle.divEquiv`, applied to the
image of `τ` under `u`. -/
theorem mulMap_def : c.mulMap u hu τ = c.divEquiv.symm (τ.map u hu) :=
  (rfl)

@[simp]
theorem mulMap_apply (γ : Γ) : c.mulMap u hu τ γ = u (τ γ) * c γ := by
  rw [mulMap_def, divEquiv_symm_apply_apply, map_apply]

@[simp]
theorem mulMap_one : c.mulMap u hu 1 = c :=
  ext fun γ ↦ by simp

/-- Gauge by `h` replaces `u` by its conjugate by `h`. -/
theorem smul_mulMap (h : H) :
    h • c.mulMap u hu τ = (h • c).mulMap ((MulAut.conj h).toMonoidHom.comp u)
      (fun γ a ↦ by simp [hu, mul_assoc]) τ :=
  ext fun γ ↦ by simp [mul_assoc]

end MulMap

section MulMapComm

variable {A : Type*} [CommGroup A] {χ : Γ →* MulAut A} (c : CrossedCocycle α) (u : A →* H)
  (hu : ∀ γ a, u (χ γ a) = c.twistAction γ (u a)) (τ τ' : CrossedCocycle χ)

/-- The homomorphism `u` is also equivariant for the action twisted by `γ ↦ u (τ γ) * c γ`, because
`A` is commutative. -/
theorem map_eq_twistAction_mulMap (γ : Γ) (a : A) :
    u (χ γ a) = (c.mulMap u hu τ).twistAction γ (u a) := by
  have h := ((Commute.all (τ γ) (χ γ a)).map u).mul_inv_cancel
  rw [twistAction_apply, mulMap_apply, mul_inv_rev, ← h, hu, twistAction_apply]
  simp [mul_assoc]

/-- Multiplication by `u ∘ τ` and then by `u ∘ τ'` is multiplication by `u ∘ (τ' * τ)`. -/
@[simp]
theorem mulMap_mulMap :
    (c.mulMap u hu τ).mulMap u (c.map_eq_twistAction_mulMap u hu τ) τ' = c.mulMap u hu (τ' * τ) :=
  ext fun γ ↦ by simp [mul_assoc]

/-- The crossed cocycle `γ ↦ u (τ γ)⁻¹ * c γ` is trivial exactly where `c` agrees with `u ∘ τ`. -/
theorem mulMap_inv_apply_eq_one_iff (γ : Γ) : c.mulMap u hu τ⁻¹ γ = 1 ↔ c γ = u (τ γ) := by
  rw [mulMap_apply, inv_apply, map_inv, inv_mul_eq_one, eq_comm]

end MulMapComm

end TauCeti.CrossedCocycle
