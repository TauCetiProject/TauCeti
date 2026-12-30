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
# The multiplicative group of a finite algebra is anisotropic modulo the center of `GL_n`

Let `B` be a commutative algebra over a commutative ring `A` with a basis of `n` elements, for
instance a finite field extension of degree `n`, which may be inseparable. The basis gives a
homomorphism `Res_{B/A} 𝔾ₘ → GL_n`, the regular representation
(`TauCeti.Algebra.WeilRestriction.multiplicativeGroupComodule`), which on points over `A` is the
action of `Bˣ` on `B ≃ Aⁿ`. This file proves that it is anisotropic modulo the center
(`BialgHom.IsAnisotropicModCenter`) if `0` and `1` are the only idempotents of `B`. If `B/A` is a
separable field extension, then `Res_{B/A} 𝔾ₘ` is a maximal torus of `GL_n`, and the statement is
that it is elliptic.

The proof is that multiplication by elements of `B` commutes with the action of the group, and that
`B` is not the direct sum of two nonzero ideals. In contrast, `Res_{B/A} 𝔾ₘ` is the diagonal torus
of `GL_n` for `B = Aⁿ`.

## Main results

* `TauCeti.Algebra.WeilRestriction.isAnisotropicModCenter_multiplicativeGroupComodule`:
  `Res_{B/A} 𝔾ₘ → GL_n` is anisotropic modulo the center.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
-/

public section

open scoped LaurentPolynomial

universe u

namespace TauCeti.Algebra.WeilRestriction

/-- **`K^×` is elliptic in `GL_n`.** Let `B` be a commutative `A`-algebra whose only idempotents are
`0` and `1`, for instance a finite extension `K` of a field, which may be inseparable. Let `b` be a
basis of `B` over `A` with `n` elements. The homomorphism `Res_{B/A} 𝔾ₘ → GL_n` given by the regular
representation and `b` is anisotropic modulo the center. -/
theorem isAnisotropicModCenter_multiplicativeGroupComodule {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Module.Projective A B]
    (hB : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) {n : ℕ} (b : Module.Basis (Fin n) A B) :
    letI := multiplicativeGroupComodule A B
    (Comodule.coordinateBialgHom (H := WeilRestriction A B B[T;T⁻¹]) b).IsAnisotropicModCenter := by
  let _ := multiplicativeGroupComodule A B
  refine Comodule.isAnisotropicModCenter_coordinateBialgHom b fun W W' h hW hW' ↦ ?_
  -- `W` and `W'` are ideals of `B`
  have hmul (x : B) {y : B} (hy : y ∈ W) : x * y ∈ W := by
    simpa using hW (multiplicativeGroupMulLeft A x) hy
  have hmul' (x : B) {y : B} (hy : y ∈ W') : x * y ∈ W' := by
    simpa using hW' (multiplicativeGroupMulLeft A x) hy
  -- write `1 = e + e'`, then `e` is idempotent
  obtain ⟨e, he, e', he', hee'⟩ :=
    Submodule.mem_sup.1 (h.sup_eq_top.ge (Submodule.mem_top (x := 1)))
  have h0 : e * e' = 0 :=
    Submodule.disjoint_def.1 h.disjoint _ (mul_comm e' e ▸ hmul e' he) (hmul' e he')
  have hidem : IsIdempotentElem e := by
    rw [IsIdempotentElem, ← add_zero (e * e), ← h0, ← mul_add, hee', mul_one]
  obtain rfl | rfl := hB e hidem
  · have hW'top : W' = ⊤ := Submodule.eq_top_iff'.2 fun x ↦ by
      rw [zero_add] at hee'
      simpa [hee'] using hmul' x he'
    exact .inl (eq_bot_of_isCompl_top (hW'top ▸ h))
  · exact .inr (Submodule.eq_top_iff'.2 fun x ↦ by simpa using hmul x he)

end TauCeti.Algebra.WeilRestriction
