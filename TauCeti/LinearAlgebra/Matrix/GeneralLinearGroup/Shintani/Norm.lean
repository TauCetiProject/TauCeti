/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot

/-!
# Shintani twisted norms in general linear groups

For an extension of fields `k ⊆ k'` and `σ : k' ≃ₐ[k] k'`, the *Shintani norm* of `δ ∈ GL_n(k')`
is the twisted norm `Nm_σ(δ) := δ · σ(δ) ⋯ σ^(ord σ - 1)(δ)` (`AlgEquiv.shintaniNorm`). Inside the
semidirect product `GL_n(k') ⋊ Aut_k(k')`, it is realized by the `orderOf σ`-th power
`(inl δ * inr σ) ^ orderOf σ = inl (σ.shintaniNorm δ)`, and it transforms by conjugation under
`σ`-twisted conjugation on `GL_n(k')`.

## Main definitions

* `AlgEquiv.shintaniNorm`: the Shintani norm `Nm_σ(δ)` of `δ ∈ GL_n(k')` along `σ : k' ≃ₐ[k] k'`.

## Main results

* `AlgEquiv.shintaniNorm_def`: unfolding `AlgEquiv.shintaniNorm` in terms of
  `MonoidHom.twistedNorm`.
* `AlgEquiv.inl_mul_inr_pow_orderOf_eq_shintaniNorm`: realization as
  `(inl δ * inr σ) ^ orderOf σ = inl (σ.shintaniNorm δ)` in `GL_n(k') ⋊ Aut_k(k')`.
* `AlgEquiv.shintaniNorm_twisted_conj`: covariance of `σ.shintaniNorm` under `σ`-twisted
  conjugation.
-/

public section

namespace AlgEquiv

open Matrix SemidirectProduct TauCeti

variable {k k' n : Type*} [Field k] [Field k'] [Algebra k k'] [Fintype n] [DecidableEq n]

/-- The *Shintani norm* `Nm_σ(δ) := δ · σ(δ) ⋯ σ^(ord σ - 1)(δ)` of `δ ∈ GL_n(k')` along
`σ : k' ≃ₐ[k] k'`. -/
noncomputable def shintaniNorm (σ : k' ≃ₐ[k] k') (δ : GL n k') : GL n k' :=
  MonoidHom.twistedNorm (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom (orderOf σ) δ

/-- Unfolding lemma for `AlgEquiv.shintaniNorm` in terms of `MonoidHom.twistedNorm`. -/
theorem shintaniNorm_def (σ : k' ≃ₐ[k] k') (δ : GL n k') :
    σ.shintaniNorm δ =
      MonoidHom.twistedNorm (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom (orderOf σ) δ :=
  (rfl)

/-- Inside `GL_n(k') ⋊ Aut_k(k')`, `(inl δ * inr σ) ^ orderOf σ = inl (σ.shintaniNorm δ)`. -/
@[simp]
theorem inl_mul_inr_pow_orderOf_eq_shintaniNorm (σ : k' ≃ₐ[k] k') (δ : GL n k') :
    (inl δ * inr σ : GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k')) ^ orderOf σ =
      inl (σ.shintaniNorm δ) := by
  rw [TauCeti.inl_mul_inr_pow, pow_orderOf_eq_one, map_one, mul_one, shintaniNorm_def]

/-- The Shintani norm of a `σ`-twisted conjugate of `δ` is conjugate to `σ.shintaniNorm δ` in
`GL_n(k')`. -/
theorem shintaniNorm_twisted_conj (σ : k' ≃ₐ[k] k') (g δ : GL n k') :
    σ.shintaniNorm (g * δ * (glMapMulAut n k' (k' ≃ₐ[k] k') σ g)⁻¹) =
      g * σ.shintaniNorm δ * g⁻¹ := by
  let a := glMapMulAut n k' (k' ≃ₐ[k] k') σ
  have hpow : (a.toMonoidHom^[orderOf σ]) g = g := by
    have hit : (a.toMonoidHom^[orderOf σ]) g = (a ^ orderOf σ) g := by
      have hperm := congrFun (Equiv.Perm.iterate_eq_pow (MulAut.toPerm (GL n k') a) (orderOf σ)) g
      -- `MulAut.toPerm` wraps `MulEquiv.toEquiv`, which agrees with `toMonoidHom` by definition.
      have hfn : ⇑(MulAut.toPerm (GL n k') a) = ⇑a.toMonoidHom := funext fun _ ↦ rfl
      simpa [hfn, ← map_pow] using hperm
    rw [hit, ← map_pow, pow_orderOf_eq_one, map_one, MulAut.one_apply]
  rw [shintaniNorm_def, shintaniNorm_def]
  exact (MonoidHom.twistedNorm_mul_mul_inv_apply a.toMonoidHom (orderOf σ) g δ).trans (by rw [hpow])

end AlgEquiv
