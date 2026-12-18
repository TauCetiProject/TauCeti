/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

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
  `Matrix.GeneralLinearGroup.diagonal u` has diagonal entries `∏ l ∈ Finset.range p, (σ ^ l) (u i)`.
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

/-- The twisted norm of a diagonal matrix `Matrix.GeneralLinearGroup.diagonal u` under
`GeneralLinearGroup.map σ` has
diagonal entries `∏ l ∈ Finset.range p, (σ ^ l) (u i)`. -/
@[simp]
theorem twistedNorm_diagGL_val (σ : R →+* R) (p : ℕ) (u : n → Rˣ) :
    ((MonoidHom.twistedNorm (map σ) p (Matrix.GeneralLinearGroup.diagonal u) : GL n R) : Matrix
        n n R) =
      Matrix.diagonal fun i ↦ ∏ l ∈ Finset.range p, (σ ^ l) (u i : R) := by
  let τ : (n → Rˣ) →* (n → Rˣ) :=
    MonoidHom.pi fun i ↦ (Units.map (σ : R →* R)).comp (Pi.evalMonoidHom _ i)
  have hτ (v : n → Rˣ) : τ v = fun i ↦ Units.map (σ : R →* R) (v i) := by ext i; simp [τ]
  have hdiag : MonoidHom.twistedNorm (map σ) p (Matrix.GeneralLinearGroup.diagonal u) =
      Matrix.GeneralLinearGroup.diagonal (MonoidHom.twistedNorm τ p u) :=
    (MonoidHom.map_twistedNorm Matrix.GeneralLinearGroup.diagonal
      (fun v ↦ by simp [TauCeti.map_diagGL, hτ]) p u).symm
  rw [hdiag, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  congr 1; ext i
  have heval : ((Units.coeHom R).comp (Pi.evalMonoidHom (fun _ : n ↦ Rˣ) i))
      (MonoidHom.twistedNorm τ p u) =
      MonoidHom.twistedNorm (σ : R →* R) p (u i : R) :=
    MonoidHom.map_twistedNorm ((Units.coeHom R).comp (Pi.evalMonoidHom (fun _ : n ↦ Rˣ) i))
      (fun v ↦ by simp [hτ]) p u
  simpa [MonoidHom.twistedNorm_ringHom_eq_prod_pow] using heval

end Matrix.GeneralLinearGroup
