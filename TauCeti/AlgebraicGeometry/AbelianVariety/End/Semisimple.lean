/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.InnerInverse
import TauCeti.RingTheory.Localization.TensorProduct
import TauCeti.RingTheory.Semisimple.Regular

/-!
# The endomorphism algebra of an abelian variety is semisimple

Let `A` be an abelian variety over a field. This file shows that its endomorphism algebra
`End⁰(A) = ℚ ⊗ End(A)` is a semisimple ring. It is also finite-dimensional over `ℚ`, as
homomorphism groups are finitely generated over `ℤ` by
`TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite`; instance search finds both facts.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.isSemisimpleRing_end0`: the endomorphism algebra of an
  abelian variety is semisimple.

## The proof

By Poincaré reducibility, every homomorphism `f` of abelian varieties has a homomorphism `g` in the
other direction with `f ∘ g ∘ f = n f` for some `n ≠ 0`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_comp_comp_eq_zpow`). After inverting `n`, every
element `a` of `End⁰(A)` satisfies `a b a = a` for some `b`. A finite-dimensional algebra with this
property is semisimple. No decomposition of `A` into simple abelian varieties is needed.

## References

* D. Mumford, *Abelian Varieties*, §19, Corollary 2 of Theorem 1.
* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §10, Proposition 10.1 and the discussion
  after Remark 10.2.
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

/-- **The endomorphism algebra of an abelian variety is semisimple.** For every abelian variety `A`
over a field, the ring `End0 A = ℚ ⊗ End A` is semisimple. -/
instance isSemisimpleRing_end0 (A : AbelianVariety K) : IsSemisimpleRing (End0 A) := by
  have : IsArtinianRing (End0 A) := .of_finite ℚ (End0 A)
  refine IsArtinianRing.isSemisimpleRing_of_forall_exists_mul_mul_eq_self fun a ↦ ?_
  -- Write `a = n⁻¹ ⊗ x`, and choose `y` with `x * y * x = m • x`. Then `b = (n / m) ⊗ y` will do.
  obtain ⟨n, x, hn, rfl⟩ := exists_eq_inv_natCast_tmul a
  obtain ⟨g, m, hm, hg⟩ := exists_comp_comp_eq_zpow x.toHom
  have hy : x * End.ofHom g * x = m • x :=
    End.ext (by simpa [End.toHom_zsmul, -zsmul_eq_mul] using hg)
  refine ⟨((n : ℚ) / m) ⊗ₜ End.ofHom g, ?_⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hy,
    ← TensorProduct.smul_tmul, zsmul_eq_mul]
  congr 1
  field_simp

end TauCeti.AlgebraicGeometry.AbelianVariety
