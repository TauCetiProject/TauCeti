/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Determinant
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.LinearFirst

/-!
# Gram matrices in the linear-first convention

For a signed hermitian space `(V, k)` over a commutative ring `K` with involution `σ`, the
linear-first form `h = LinearMap.flip k`, `h(x, y) = k(y, x)`, has as Gram matrix in a basis
`b` the transpose `Gᵀ` of the Gram matrix `G` of `k`. Since `k` is `ε`-hermitian this is
`ε σ(G)`: `σ(G)` for a hermitian form and `-σ(G)` for a skew-hermitian one, not the conjugate
`σ(G)` in general. The Gram determinants of `k` and `h` agree, so the two conventions give the
same determinant classes.

## Main statements

* `TauCeti.SignedHermitianSpace.toMatrix₂_flip_form`: the Gram matrix of `h` is `Gᵀ`.
* `TauCeti.SignedHermitianSpace.toMatrix₂_flip_form_eq_smul_map`: it is `ε σ(G)`.
* `TauCeti.SignedHermitianSpace.det_toMatrix₂_flip_form`: the Gram determinants agree.
-/

public section

open Matrix Module

namespace TauCeti

namespace SignedHermitianSpace

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {σ : K →+* K} {ε : ℤˣ}
  (H : SignedHermitianSpace K V σ ε) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)

/-- The Gram matrix of the linear-first form `h(x, y) = k(y, x)` is the transpose of the Gram
matrix of `k`. -/
theorem toMatrix₂_flip_form :
    LinearMap.toMatrix₂ b b H.form.flip = (LinearMap.toMatrix₂ b b H.form)ᵀ := by
  ext i j
  simp

/-- The Gram matrix of the linear-first form is `ε σ(G)`, for `G` the Gram matrix of `k`: the
conjugate `σ(G)` for a hermitian form and its negative for a skew-hermitian form. -/
theorem toMatrix₂_flip_form_eq_smul_map :
    LinearMap.toMatrix₂ b b H.form.flip = ε • (LinearMap.toMatrix₂ b b H.form).map σ := by
  ext i j
  rw [LinearMap.toMatrix₂_apply, LinearMap.flip_apply, H.form_swap (b i) (b j)]
  simp

/-- The Gram determinants of a signed hermitian space and of its linear-first form agree. -/
theorem det_toMatrix₂_flip_form :
    (LinearMap.toMatrix₂ b b H.form.flip).det = (LinearMap.toMatrix₂ b b H.form).det := by
  rw [toMatrix₂_flip_form, det_transpose]

end SignedHermitianSpace

end TauCeti
