/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot

/-!
# Twisted norms in general linear groups

For a ring endomorphism `σ : R →+* R` and `c : GL n R`, the iterates of the twisted
multiplication `v ↦ c * σ(v)` on `Matrix n n R` are given by the partial twisted norms
`N_i(c) = c * σ(c) * ⋯ * σ^(i-1)(c)` of `c` under `GeneralLinearGroup.map σ`:
`(v ↦ c * σ(v))^[i] v = N_i(c) * σ^i(v)`. This is the computation behind the classical proof of
Hilbert's Theorem 90 for `GL n`; it is the matrix case of
`MonoidHom.iterate_mul_map_eq_twistedNorm_mul`.

## Main results

* `Matrix.GeneralLinearGroup.iterate_mul_map_eq_twistedNorm_mul_map`: the iterates of
  `v ↦ c * σ(v)` are `v ↦ N_i(c) * σ^i(v)`.
* `Matrix.GeneralLinearGroup.twistedNorm_diagGL_val`: the twisted norm of a diagonal matrix
  `diagGL u` has diagonal entries `∏ l ∈ Finset.range p, (σ ^ l) (u i)`.
* `AlgEquiv.shintaniNorm`, `AlgEquiv.shintaniNorm_def`,
  `AlgEquiv.inl_mul_inr_pow_orderOf_eq_shintaniNorm`, `AlgEquiv.shintaniNorm_twisted_conj`: the
  Shintani twisted norm `Nm_σ(δ)` for `σ ∈ Gal(k'/k)`, its realization as
  `(inl δ * inr σ) ^ orderOf σ` in `GL_n(k') ⋊ Gal(k'/k)`, and its covariance under `σ`-twisted
  conjugation.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The `i`-th iterate of the twisted multiplication `v ↦ c * σ(v)` on `Matrix n n R` is
`v ↦ N_i(c) * σ^i(v)`, where `N_i(c) = c * σ(c) * ⋯ * σ^(i-1)(c)` is the `i`-th twisted norm of
`c` under `GeneralLinearGroup.map σ`. -/
theorem iterate_mul_map_eq_twistedNorm_mul_map (c : GL n R) (σ : R →+* R) (i : ℕ)
    (v : Matrix n n R) :
    (fun w : Matrix n n R ↦ (c : Matrix n n R) * w.map σ)^[i] v =
      ((MonoidHom.twistedNorm (map σ) i c : GL n R) : Matrix n n R) * v.map ⇑(σ ^ i) := by
  -- Entrywise application of `σ`, as a monoid endomorphism of `Matrix n n R`.
  let τ : Matrix n n R →* Matrix n n R := σ.mapMatrix.toMonoidHom
  have hτ (w : Matrix n n R) : τ w = w.map σ := by simp [τ]
  have hτi (w : Matrix n n R) : τ^[i] w = w.map ⇑(σ ^ i) := by
    induction i generalizing w with
    | zero => simp
    | succ i ih =>
      simp [Function.iterate_succ_apply', ih, hτ, Matrix.map_map, pow_succ']
  -- The twisted norm of `c` in `GL n R` is that of its matrix under `τ`.
  have hN : ((MonoidHom.twistedNorm (map σ) i c : GL n R) : Matrix n n R) =
      MonoidHom.twistedNorm τ i (c : Matrix n n R) :=
    MonoidHom.map_twistedNorm (Units.coeHom _) (fun _ ↦ by simp [hτ]) i c
  have hf : (fun w : Matrix n n R ↦ (c : Matrix n n R) * w.map σ) =
      fun w ↦ (c : Matrix n n R) * τ w :=
    funext fun w ↦ by rw [hτ]
  rw [hf, τ.iterate_mul_map_eq_twistedNorm_mul, hN, hτi]

/-- The twisted norm of a diagonal matrix `diagGL u` under `GeneralLinearGroup.map σ` has
diagonal entries `∏ l ∈ Finset.range p, (σ ^ l) (u i)`. -/
@[simp]
theorem twistedNorm_diagGL_val (σ : R →+* R) (p : ℕ) (u : n → Rˣ) :
    ((MonoidHom.twistedNorm (map σ) p (TauCeti.diagGL u) : GL n R) : Matrix n n R) =
      Matrix.diagonal fun i ↦ ∏ l ∈ Finset.range p, (σ ^ l) (u i : R) := by
  let τ : (n → Rˣ) →* (n → Rˣ) :=
    MonoidHom.pi fun i ↦ (Units.map (σ : R →* R)).comp (Pi.evalMonoidHom _ i)
  have hτ (v : n → Rˣ) : τ v = fun i ↦ Units.map (σ : R →* R) (v i) := by ext i; simp [τ]
  have hdiag : MonoidHom.twistedNorm (map σ) p (TauCeti.diagGL u) =
      TauCeti.diagGL (MonoidHom.twistedNorm τ p u) :=
    (MonoidHom.map_twistedNorm TauCeti.diagGL
      (fun v ↦ by simp [TauCeti.map_diagGL, hτ]) p u).symm
  rw [hdiag, TauCeti.diagGL_coe]
  congr 1; ext i
  have heval : ((Units.coeHom R).comp (Pi.evalMonoidHom (fun _ : n ↦ Rˣ) i))
      (MonoidHom.twistedNorm τ p u) =
      MonoidHom.twistedNorm (σ : R →* R) p (u i : R) :=
    MonoidHom.map_twistedNorm ((Units.coeHom R).comp (Pi.evalMonoidHom (fun _ : n ↦ Rˣ) i))
      (fun v ↦ by simp [hτ]) p u
  simpa [MonoidHom.twistedNorm_ringHom_eq_prod_pow] using heval

end Matrix.GeneralLinearGroup

namespace AlgEquiv

open Matrix SemidirectProduct TauCeti

section ShintaniNorm

variable {k k' n : Type*} [Field k] [Field k'] [Algebra k k'] [Fintype n] [DecidableEq n]

/-- The *Shintani norm* `Nm_σ(δ) := δ · σ(δ) ⋯ σ^(ord σ - 1)(δ)` of `δ ∈ GL_n(k')` along
`σ ∈ Gal(k'/k)`. -/
noncomputable def shintaniNorm (σ : k' ≃ₐ[k] k') (δ : GL n k') : GL n k' :=
  MonoidHom.twistedNorm (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom (orderOf σ) δ

/-- Unfolding lemma for `shintaniNorm` in terms of `MonoidHom.twistedNorm`. -/
theorem shintaniNorm_def (σ : k' ≃ₐ[k] k') (δ : GL n k') :
    σ.shintaniNorm δ =
      MonoidHom.twistedNorm (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom (orderOf σ) δ :=
  (rfl)

/-- Inside `GL_n(k') ⋊ Gal(k'/k)`, `(inl δ * inr σ) ^ orderOf σ = inl (σ.shintaniNorm δ)`. -/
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
  have hit (m : ℕ) : ((glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom^[m]) g =
      (glMapMulAut n k' (k' ≃ₐ[k] k') σ ^ m) g := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', MulAut.mul_apply, MulEquiv.coe_toMonoidHom]
  have hpow : ((glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom^[orderOf σ]) g = g := by
    rw [hit, ← map_pow, pow_orderOf_eq_one, map_one, MulAut.one_apply]
  rw [shintaniNorm_def, shintaniNorm_def]
  exact (MonoidHom.twistedNorm_mul_mul_inv_apply
    (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom (orderOf σ) g δ).trans (by rw [hpow])

end ShintaniNorm

end AlgEquiv
