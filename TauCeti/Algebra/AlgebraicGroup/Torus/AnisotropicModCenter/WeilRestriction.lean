/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Regular
public import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.AnisotropicModCenter.Representation

/-!
# The multiplicative group of a finite extension is anisotropic modulo the center of `GL_n`

Let `K/k` be a finite extension of fields of degree `n`, which may be inseparable. A basis of `K`
over `k` gives a homomorphism `Res_{K/k} 𝔾ₘ → GL_n`, the regular representation
(`TauCeti.Algebra.WeilRestriction.multiplicativeGroupComodule`), which on points over `k` is the
action of `K^×` on `K ≃ kⁿ`. This file proves that it is anisotropic modulo the center
(`BialgHom.IsAnisotropicModCenter`). If `K/k` is separable, then `Res_{K/k} 𝔾ₘ` is a maximal torus
of `GL_n`, and the statement is that it is elliptic.

The proof is that multiplication by elements of `K` commutes with the action of the group, and that
no subspace of `K` other than `0` and `K` is stable under all these multiplications.

## Main results

* `TauCeti.Algebra.WeilRestriction.isAnisotropicModCenter_multiplicativeGroupComodule`:
  `Res_{K/k} 𝔾ₘ → GL_n` is anisotropic modulo the center.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
-/

public section

open scoped LaurentPolynomial

universe u

namespace TauCeti.Algebra.WeilRestriction

/-- **`K^×` is elliptic in `GL_n`.** Let `K/k` be a finite extension of fields and `b` a basis of
`K` over `k` with `n` elements. The homomorphism `Res_{K/k} 𝔾ₘ → GL_n` given by the regular
representation and `b` is anisotropic modulo the center. The extension may be inseparable. -/
theorem isAnisotropicModCenter_multiplicativeGroupComodule {k K : Type u} [Field k] [Field K]
    [Algebra k K] [Module.Finite k K] {n : ℕ} (b : Module.Basis (Fin n) k K) :
    letI := multiplicativeGroupComodule k K
    (Comodule.coordinateBialgHom (H := WeilRestriction k K K[T;T⁻¹]) b).IsAnisotropicModCenter := by
  let _ := multiplicativeGroupComodule k K
  refine Comodule.isAnisotropicModCenter_coordinateBialgHom b fun W hW ↦ ?_
  refine or_iff_not_imp_left.2 fun hne ↦ Submodule.eq_top_iff'.2 fun y ↦ ?_
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 hne
  have h : multiplicativeGroupMulLeft k (y * x⁻¹) x ∈ W := hW (multiplicativeGroupMulLeft k _) hx
  rwa [multiplicativeGroupMulLeft_apply, inv_mul_cancel_right₀ hx0] at h

end TauCeti.Algebra.WeilRestriction
