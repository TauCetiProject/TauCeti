/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.RationalDegree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Simple.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.RingTheory.Norm.MultiplicativeForm
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# The degree and the regular norm on the endomorphisms of a simple abelian variety

Let `A` be a simple abelian variety of dimension `g`, so that `End⁰ A = ℚ ⊗ End A` is a division
algebra, of dimension `m` over `ℚ`. The degree `deg : End⁰ A → ℚ` is multiplicative and a
homogeneous polynomial function of degree `2g`
(`TauCeti.AlgebraicGeometry.AbelianVariety.End.exists_isHomogeneous_eval_eq_degRat`), and so is the
regular norm `N`, the determinant of left multiplication on `End⁰ A`, with degree `m`. Two such
functions `δ₁`, `δ₂`, of degrees `d₁`, `d₂`, on a division algebra of finite dimension satisfy
`δ₁ x ^ d₂ = δ₂ x ^ d₁` (`MonoidHom.apply_pow_eq_apply_pow`). For the degree and the norm this is
`MonoidHom.apply_pow_finrank_eq_norm_pow`, which gives

`deg x ^ m = N(x) ^ (2g)`,

that is, `deg x = |N(x)| ^ (2g / m)`. This converts bounds on regular norms of endomorphisms, which
come from geometry of numbers in `End⁰ A`, into bounds on degrees.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.End.degRat_pow_finrank_eq_norm_pow`: on `End⁰ A`,
  `deg x ^ m = N(x) ^ (2g)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.deg_pow_finrank_eq_norm_pow`: the same for an
  endomorphism `f ∈ End A`, with `m` the rank of `End A` and the regular norm over `ℤ`.

## References

* D. W. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math.
  IHÉS 81 (1995), proof of Lemma 4.2.
* J. S. Milne, [*Abelian Varieties*, course notes, §10, Proposition 10.23](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52).
-/

public section

open Module

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A : AbelianVariety K}

/-- **Comparison of the degree with the regular norm.** For a simple abelian variety `A` of
dimension `g`, with rational endomorphism algebra `End⁰ A` of dimension `m` over `ℚ`, every
`x ∈ End⁰ A` satisfies `deg x ^ m = N(x) ^ (2g)`, where `N` is the regular norm, the determinant of
left multiplication on `End⁰ A`. -/
theorem End.degRat_pow_finrank_eq_norm_pow (hA : IsSimple A) {g : ℕ} (hg : A.dim = g)
    (x : End0 A) : End.degRat A x ^ finrank ℚ (End0 A) = Algebra.norm ℚ x ^ (2 * g) := by
  have : IsDomain (End0 A) := by
    let := hA.divisionRingEnd0
    infer_instance
  exact MonoidHom.apply_pow_finrank_eq_norm_pow (End.degRat A)
    (fun _ e ↦ End.exists_isHomogeneous_eval_eq_degRat hg e) x

/-- **Comparison of the degree of an endomorphism with its regular norm.** For a simple abelian
variety `A` of dimension `g`, with `End A` of rank `m`, every endomorphism `f` satisfies
`deg f ^ m = N(f) ^ (2g)`, where `N` is the regular norm over `ℤ`, the determinant of left
multiplication on `End A`. -/
theorem deg_pow_finrank_eq_norm_pow (hA : IsSimple A) {g : ℕ} (hg : A.dim = g) (f : End A) :
    (deg f.toHom : ℤ) ^ finrank ℤ (End A) = Algebra.norm ℤ f ^ (2 * g) := by
  have h := End.degRat_pow_finrank_eq_norm_pow hA hg (1 ⊗ₜ f)
  rw [End.degRat_one_tmul, Algebra.norm_baseChange_tmul, finrank_baseChange] at h
  rw [← Int.cast_natCast (R := ℚ), eq_intCast, ← Int.cast_pow, ← Int.cast_pow, Int.cast_inj] at h
  exact h

end TauCeti.AlgebraicGeometry.AbelianVariety
