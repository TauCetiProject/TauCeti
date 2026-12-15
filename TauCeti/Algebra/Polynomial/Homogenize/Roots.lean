/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Roots of a homogeneous substitution

For a matrix `M` with rows `(α, β)` and `(γ, δ)`, `Polynomial.homogSubst p n M` is the polynomial
`(γ X + δ) ^ n p((α X + β)/(γ X + δ))`, the transform of `p` by the Möbius map
`y ↦ (α y + β)/(γ y + δ)`. This file factors it when `p` splits, and reads off its roots:

* `Polynomial.homogSubst_eq_C_mul_pow_mul_prod`: if `p = c ∏ (X - x)` over a domain and
  `natDegree p ≤ n`, the substitution is `c (γ X + δ) ^ (n - natDegree p)` times the product of
  the affine forms `(α - x γ) X + (β - x δ)`, the substitutions of the factors `X - x`;
* `Polynomial.roots_homogSubst_natDegree`: if moreover the coefficients are a field and
  `α ≠ x γ` for every root `x` of `p`, the roots of the substitution in degree `natDegree p` are
  the images `(x δ - β)/(α - x γ)` of the roots of `p` under the inverse Möbius map, with
  multiplicity.

With the matrix `[[b, a], [1, 1]]` the substitution is the transform
`(1 + y) ^ n p((a + b y)/(1 + y))` whose sign variations bound the roots of `p` between `a` and
`b` (Basu–Pollack–Roy, Proposition 10.27). `Polynomial.roots_map_homogSubst_natDegree_eq_map_div`
says that, when `b` is not a root, the roots of this transform in a field `L` over which `p`
splits are the images of the roots of `p` in `L` under `z ↦ (z - a)/(b - z)`. This is how the
theorem of three circles locates the roots of the transform.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer,
  2006, Proposition 10.27, p. 361, and the proof of Theorem 10.44, pp. 371–372.
-/

public section

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R] [IsDomain R]

/-- If `p` has as many roots as its degree, `p = c ∏ (X - x)`, then its homogeneous substitution
along `M` in degree `n ≥ natDegree p` is `c (M₁₀ X + M₁₁) ^ (n - natDegree p)` times the product
over the roots `x` of `p` of the affine forms `(M₀₀ - x M₁₀) X + (M₀₁ - x M₁₁)`. -/
theorem homogSubst_eq_C_mul_pow_mul_prod {p : R[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    (hroots : p.roots.card = p.natDegree) (M : Matrix (Fin 2) (Fin 2) R) :
    p.homogSubst n M = C p.leadingCoeff * (C (M 1 0) * X + C (M 1 1)) ^ (n - p.natDegree) *
      (p.roots.map fun x ↦ C (M 0 0 - x * M 1 0) * X + C (M 0 1 - x * M 1 1)).prod := by
  rw [homogSubst_eq_aeval, homogenize_eq_C_mul_X_pow_mul_prod hn hroots]
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_multiset_prod,
    Multiset.map_map, Function.comp_def, map_sub, algebraMap_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 2
  exact Multiset.map_congr rfl fun x _ ↦ by ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- **Roots of a homogeneous substitution.** If `p` has as many roots as its degree and
`M₀₀ ≠ x M₁₀` at every root `x` of `p`, then the roots of the homogeneous substitution of `p`
along `M` in degree `natDegree p` are the images `(x M₁₁ - M₀₁)/(M₀₀ - x M₁₀)` of the roots `x`
of `p`, counted with multiplicity. -/
theorem roots_homogSubst_natDegree {p : K[X]} (hroots : p.roots.card = p.natDegree)
    {M : Matrix (Fin 2) (Fin 2) K} (hM : ∀ x ∈ p.roots, M 0 0 - x * M 1 0 ≠ 0) :
    (p.homogSubst p.natDegree M).roots =
      p.roots.map fun x ↦ (x * M 1 1 - M 0 1) / (M 0 0 - x * M 1 0) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [homogSubst_eq_C_mul_pow_mul_prod le_rfl hroots, Nat.sub_self, pow_zero, mul_one,
    roots_C_mul _ (leadingCoeff_ne_zero.mpr hp), roots_multiset_prod, Multiset.bind_map]
  · refine (Multiset.bind_congr fun x hx ↦ ?_).trans (Multiset.bind_singleton _ _)
    rw [roots_C_mul_X_add_C _ (hM x hx)]
    congr 1
    ring
  · simp only [Multiset.mem_map, not_exists, not_and]
    intro x hx h
    have h1 := degree_linear (b := M 0 1 - x * M 1 1) (hM x hx)
    rw [h, degree_zero] at h1
    exact WithBot.bot_ne_coe h1

/-- **Roots of the interval transform.** Let `φ : K →+* L` be a homomorphism of fields such that
`f` has as many roots in `L` as its degree. If `b` is not a root of `f` in `L`, the roots in `L` of
the transform `(1 + y) ^ n f((a + b y)/(1 + y))`, `n = natDegree f`, are the images of the roots
of `f` in `L` under the Möbius map `z ↦ (z - a)/(b - z)`, counted with multiplicity. -/
theorem roots_map_homogSubst_natDegree_eq_map_div {L : Type*} [Field L] (φ : K →+* L)
    {f : K[X]} (hroots : (f.map φ).roots.card = f.natDegree) {a b : K}
    (hb : φ b ∉ (f.map φ).roots) :
    ((f.homogSubst f.natDegree !![b, a; 1, 1]).map φ).roots =
      (f.map φ).roots.map fun z ↦ (z - φ a) / (φ b - z) := by
  rw [map_homogSubst, ← natDegree_map (p := f) φ,
    roots_homogSubst_natDegree (hroots.trans (natDegree_map φ).symm)]
  · exact Multiset.map_congr rfl fun z _ ↦ by simp
  · intro z hz hz0
    have hzb : φ b = z := by simpa [sub_eq_zero] using hz0
    exact hb (hzb ▸ hz)

end Field

end Polynomial
