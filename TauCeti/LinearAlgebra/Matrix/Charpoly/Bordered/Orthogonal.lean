/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Bordered.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.SkewSymmetric
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Matrix.DotProduct

/-!
# Common eigenvalues of a skew-symmetric bordered matrix and its leading block

The orthogonal Gan–Gross–Prasad pair over an algebraically closed field has the standard model
`SO(k^ι) ⊂ SO(k^ι ⊕ k)` for the dot product, with `e = Pi.single (Sum.inr ()) 1` the last basis
vector, `V_H = {v | v (Sum.inr ()) = 0}` its orthogonal complement, and the Lie algebra the
skew-symmetric matrices `x`, `xᵀ = -x`. The projection `x ↦ x_H` to the Lie algebra of the smaller
group takes the leading block `x.toBlocks₁₁`.

The eigenvalue multiset `ev(x)` of Nelson–Venkatesh is the root multiset of
`Matrix.ggpSpectralPolynomial x`: the characteristic polynomial, divided by `X` in odd size to
remove the eigenvalue `0` that every skew-symmetric matrix of odd size has over a domain in which
`2 ≠ 0` (`Matrix.X_mul_ggpSpectralPolynomial`). Away from `0` it has the roots of the characteristic
polynomial; `0` is a root exactly when it is at least a double root of the characteristic
polynomial, which over an algebraically closed field means that the kernel contains a nonzero
isotropic vector
(`Matrix.isRoot_ggpSpectralPolynomial_zero_iff_exists_mulVec_eq_zero_and_dotProduct_self_eq_zero`).

The main result is the orthogonal case of [NV21, Lemma 14.4]: `c` lies in `ev(x) ∩ ev(x_H)` if and
only if `x` has an isotropic eigenvector in `V_H` with eigenvalue `c` or `-c`
(`Matrix.isRoot_ggpSpectralPolynomial_and_isRoot_ggpSpectralPolynomial_toBlocks₁₁_iff`). For
`c ≠ 0` this follows from the unitary case
`Matrix.isRoot_charpoly_and_isRoot_charpoly_toBlocks₁₁_iff`, since a left eigenvector of `x` for
`c` is an eigenvector for `-c` and eigenvectors for nonzero eigenvalues are isotropic. For `c = 0`,
take isotropic kernel vectors `a` of `x` and `b` of `x_H`. Either `a` lies in `V_H`, or the
extension `w` of `b` by zero lies in the kernel of `x`: `x w` is a multiple of `e`, and pairing it
with `a` shows that the multiple vanishes. Over an algebraically closed field the spectral
polynomials of `x` and `x_H` are therefore coprime exactly when `x` has no isotropic eigenvector
in `V_H` (`Matrix.isCoprime_ggpSpectralPolynomial_toBlocks₁₁_iff`). Nelson and Venkatesh show that
this condition characterizes the elements `x` whose `SO(k^ι)`-orbit is closed with finite
stabilizer [NV21, Theorem 14.2]; that equivalence is not proved here.

## Main definitions

* `Matrix.ggpSpectralPolynomial`: the characteristic polynomial, divided by `X` in odd size.

## Main results

* `Matrix.ggpSpectralPolynomial_monic`, `Matrix.natDegree_ggpSpectralPolynomial`,
  `Matrix.ggpSpectralPolynomial_units_conj`: the spectral polynomial of a matrix of size `m` is
  monic of degree `2⌊m/2⌋` and invariant under conjugation.
* `Matrix.X_mul_ggpSpectralPolynomial`: over a domain in which `2 ≠ 0`, a skew-symmetric matrix
  of odd size has characteristic polynomial `X` times its spectral polynomial.
* `Matrix.isRoot_ggpSpectralPolynomial_iff_of_ne_zero`,
  `Matrix.isRoot_ggpSpectralPolynomial_zero_iff_exists_mulVec_eq_zero_and_dotProduct_self_eq_zero`:
  the roots of the spectral polynomial.
* `Matrix.isRoot_ggpSpectralPolynomial_and_isRoot_ggpSpectralPolynomial_toBlocks₁₁_iff`: common
  roots of the spectral polynomials of `x` and `x_H` are eigenvalues of isotropic eigenvectors in
  `V_H`, up to sign. Its two cases are
  `Matrix.isRoot_ggpSpectralPolynomial_and_isRoot_ggpSpectralPolynomial_toBlocks₁₁_iff_of_ne_zero`,
  which holds over every domain in which `2 ≠ 0`, and
  `Matrix.isRoot_ggpSpectralPolynomial_and_isRoot_ggpSpectralPolynomial_toBlocks₁₁_zero_iff`.
* `Matrix.isCoprime_ggpSpectralPolynomial_toBlocks₁₁_iff`: coprimality of the two spectral
  polynomials.

## References

* P. D. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math.
  **226** (2021), 1–209: §13.4.1 and §14, Lemma 14.4.
-/

public section

open Polynomial

namespace Matrix

variable {n R K ι : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable [CommRing R] {x : Matrix n n R}

/-- The spectral polynomial of a square matrix of size `m`, whose roots are the eigenvalue multiset
`ev(x)` of Nelson–Venkatesh for an element `x` of an orthogonal Lie algebra: the characteristic
polynomial when `m` is even, and the characteristic polynomial divided by `X` when `m` is odd,
removing the eigenvalue `0` that every skew-symmetric matrix of odd size has over a domain in which
`2 ≠ 0` (`Matrix.X_mul_ggpSpectralPolynomial`). -/
noncomputable def ggpSpectralPolynomial (x : Matrix n n R) : R[X] :=
  if Even (Fintype.card n) then x.charpoly else x.charpoly /ₘ X

/-- In even size the spectral polynomial is the characteristic polynomial. -/
@[simp]
theorem ggpSpectralPolynomial_of_even (h : Even (Fintype.card n)) :
    x.ggpSpectralPolynomial = x.charpoly := by
  simp [ggpSpectralPolynomial, h]

/-- In odd size the spectral polynomial is the characteristic polynomial divided by `X`. -/
@[simp]
theorem ggpSpectralPolynomial_of_odd (h : Odd (Fintype.card n)) :
    x.ggpSpectralPolynomial = x.charpoly /ₘ X := by
  simp [ggpSpectralPolynomial, Nat.not_even_iff_odd.2 h]

/-- The spectral polynomial is monic. -/
theorem ggpSpectralPolynomial_monic (x : Matrix n n R) : x.ggpSpectralPolynomial.Monic := by
  nontriviality R
  rcases Nat.even_or_odd (Fintype.card n) with h | h
  · rw [ggpSpectralPolynomial_of_even h]
    exact charpoly_monic x
  · rw [ggpSpectralPolynomial_of_odd h]
    refine (leadingCoeff_divByMonic_of_monic monic_X ?_).trans (charpoly_monic x)
    rw [degree_X, charpoly_degree_eq_dim]
    exact_mod_cast h.pos

/-- The spectral polynomial of a square matrix of size `m` has degree `2⌊m/2⌋`. -/
@[simp]
theorem natDegree_ggpSpectralPolynomial [Nontrivial R] (x : Matrix n n R) :
    x.ggpSpectralPolynomial.natDegree = 2 * (Fintype.card n / 2) := by
  rcases Nat.even_or_odd (Fintype.card n) with h | h
  · rw [ggpSpectralPolynomial_of_even h, charpoly_natDegree_eq_dim,
      Nat.two_mul_div_two_of_even h]
  · rw [ggpSpectralPolynomial_of_odd h, natDegree_divByMonic _ monic_X, charpoly_natDegree_eq_dim,
      natDegree_X]
    obtain ⟨k, hk⟩ := h
    omega

/-- The spectral polynomial is invariant under conjugation. -/
@[simp]
theorem ggpSpectralPolynomial_units_conj (M : (Matrix n n R)ˣ) (x : Matrix n n R) :
    (M.val * x * M.val⁻¹).ggpSpectralPolynomial = x.ggpSpectralPolynomial := by
  simp [ggpSpectralPolynomial]

variable [IsDomain R] [NeZero (2 : R)]

/-- Over a domain in which `2 ≠ 0`, a skew-symmetric matrix of odd size has characteristic
polynomial `X` times its spectral polynomial. -/
theorem X_mul_ggpSpectralPolynomial (hx : xᵀ = -x) (h : Odd (Fintype.card n)) :
    X * x.ggpSpectralPolynomial = x.charpoly := by
  have hk := (even_rootMultiplicity_zero_charpoly_iff_of_transpose_eq_neg hx).not.2
    (Nat.not_even_iff_odd.2 h)
  rw [Nat.not_even_iff_odd] at hk
  -- `mul_divByMonic_eq_iff_isRoot` is stated for the root factor `X - C a`, so write `X` as
  -- `X - C 0`.
  rw [ggpSpectralPolynomial_of_odd h, show (X : R[X]) = X - C 0 by simp,
    mul_divByMonic_eq_iff_isRoot, ← rootMultiplicity_pos (charpoly_monic x).ne_zero]
  exact hk.pos

/-- Away from `0`, the spectral polynomial of a skew-symmetric matrix has the same roots as the
characteristic polynomial. -/
theorem isRoot_ggpSpectralPolynomial_iff_of_ne_zero (hx : xᵀ = -x) {c : R} (hc : c ≠ 0) :
    x.ggpSpectralPolynomial.IsRoot c ↔ x.charpoly.IsRoot c := by
  rcases Nat.even_or_odd (Fintype.card n) with h | h
  · rw [ggpSpectralPolynomial_of_even h]
  · conv_rhs => rw [← X_mul_ggpSpectralPolynomial hx h]
    simp [hc]

/-- `0` is a root of the spectral polynomial of a skew-symmetric matrix exactly when it is at least
a double root of the characteristic polynomial. -/
theorem isRoot_ggpSpectralPolynomial_zero_iff_X_sq_dvd_charpoly (hx : xᵀ = -x) :
    x.ggpSpectralPolynomial.IsRoot 0 ↔ X ^ 2 ∣ x.charpoly := by
  rcases Nat.even_or_odd (Fintype.card n) with h | h
  · have hev := (even_rootMultiplicity_zero_charpoly_iff_of_transpose_eq_neg hx).2 h
    have hp := (charpoly_monic x).ne_zero
    -- `le_rootMultiplicity_iff` is stated for the root factor `X - C a`, so write `X` as `X - C 0`.
    rw [ggpSpectralPolynomial_of_even h, ← rootMultiplicity_pos hp,
      show (X : R[X]) = X - C 0 by simp, ← le_rootMultiplicity_iff hp]
    obtain ⟨k, hk⟩ := hev
    omega
  · -- `dvd_iff_isRoot` is stated for the root factor `X - C a`, so write `X` as `X - C 0`.
    rw [← X_mul_ggpSpectralPolynomial hx h, pow_two, mul_dvd_mul_iff_left X_ne_zero,
      show (X : R[X]) = X - C 0 by simp, dvd_iff_isRoot]

end CommRing

section Field

variable [Field K] [NeZero (2 : K)]

/-- Over an algebraically closed field, `0` is a root of the spectral polynomial of a skew-symmetric
matrix exactly when its kernel contains a nonzero vector isotropic for the dot product. -/
theorem isRoot_ggpSpectralPolynomial_zero_iff_exists_mulVec_eq_zero_and_dotProduct_self_eq_zero
    [IsAlgClosed K] {x : Matrix n n K} (hx : xᵀ = -x) :
    x.ggpSpectralPolynomial.IsRoot 0 ↔ ∃ v, v ≠ 0 ∧ x *ᵥ v = 0 ∧ v ⬝ᵥ v = 0 := by
  rw [isRoot_ggpSpectralPolynomial_zero_iff_X_sq_dvd_charpoly hx,
    X_sq_dvd_charpoly_iff_exists_mulVec_eq_zero_and_dotProduct_self_eq_zero hx]

end Field

section Bordered

variable [Fintype ι] [DecidableEq ι]

section CommRing

variable [CommRing R] [IsDomain R] [NeZero (2 : R)] {x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R}

/-- Nelson–Venkatesh, Lemma 14.4, orthogonal case, for a nonzero eigenvalue: over any domain in
which `2 ≠ 0`, a nonzero `c` is a root of the spectral polynomials of both a skew-symmetric `x` and
its leading block if and only if `x` has an eigenvector with eigenvalue `c` or `-c` that vanishes
on the last coordinate and is isotropic for the dot product. -/
theorem isRoot_ggpSpectralPolynomial_and_isRoot_ggpSpectralPolynomial_toBlocks₁₁_iff_of_ne_zero
    (hx : xᵀ = -x) {c : R} (hc : c ≠ 0) :
    x.ggpSpectralPolynomial.IsRoot c ∧ x.toBlocks₁₁.ggpSpectralPolynomial.IsRoot c ↔
      ∃ v, v ≠ 0 ∧ v (Sum.inr ()) = 0 ∧ v ⬝ᵥ v = 0 ∧ (x *ᵥ v = c • v ∨ x *ᵥ v = -c • v) := by
  rw [isRoot_ggpSpectralPolynomial_iff_of_ne_zero hx hc,
    isRoot_ggpSpectralPolynomial_iff_of_ne_zero (transpose_toBlocks₁₁_of_transpose_eq_neg hx) hc,
    isRoot_charpoly_and_isRoot_charpoly_toBlocks₁₁_iff]
  -- A left eigenvector of the skew-symmetric `x` for `c` is an eigenvector for `-c`.
  have hvec (w : ι ⊕ Unit → R) : w ᵥ* x = c • w ↔ x *ᵥ w = -c • w := by
    rw [vecMul_eq_neg_mulVec_of_transpose_eq_neg hx, neg_smul, neg_eq_iff_eq_neg]
  constructor
  · rintro (⟨v, hv₀, hve, hv⟩ | ⟨w, hw₀, hwe, hw⟩)
    · exact ⟨v, hv₀, hve,
        dotProduct_self_eq_zero_of_transpose_eq_neg_of_mulVec_eq_smul hx hc hv, Or.inl hv⟩
    · rw [hvec] at hw
      exact ⟨w, hw₀, hwe, dotProduct_self_eq_zero_of_transpose_eq_neg_of_mulVec_eq_smul hx
        (neg_ne_zero.2 hc) hw, Or.inr hw⟩
  · rintro ⟨v, hv₀, hve, -, hv | hv⟩
    · exact Or.inl ⟨v, hv₀, hve, hv⟩
    · exact Or.inr ⟨v, hv₀, hve, (hvec v).2 hv⟩

end CommRing

section Field

variable [Field K] [NeZero (2 : K)] {x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K}

/-- Nelson–Venkatesh, Lemma 14.4, orthogonal case, for the eigenvalue `0`: over an algebraically
closed field in which `2 ≠ 0`, `0` is a root of the spectral polynomials of both a skew-symmetric
`x` and its leading block if and only if the kernel of `x` contains a nonzero vector that vanishes
on the last coordinate and is isotropic for the dot product. -/
theorem isRoot_ggpSpectralPolynomial_and_isRoot_ggpSpectralPolynomial_toBlocks₁₁_zero_iff
    [IsAlgClosed K] (hx : xᵀ = -x) :
    x.ggpSpectralPolynomial.IsRoot 0 ∧ x.toBlocks₁₁.ggpSpectralPolynomial.IsRoot 0 ↔
      ∃ v, v ≠ 0 ∧ v (Sum.inr ()) = 0 ∧ v ⬝ᵥ v = 0 ∧ x *ᵥ v = 0 := by
  -- On `V_H` the dot product is that of the restriction to `ι`.
  have dotProduct_comp_inl_self {v : ι ⊕ Unit → K} (hv : v (Sum.inr ()) = 0) :
      (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) = v ⬝ᵥ v := by
    simp [dotProduct, Fintype.sum_sum_type, hv]
  rw [isRoot_ggpSpectralPolynomial_zero_iff_exists_mulVec_eq_zero_and_dotProduct_self_eq_zero hx,
    isRoot_ggpSpectralPolynomial_zero_iff_exists_mulVec_eq_zero_and_dotProduct_self_eq_zero
      (transpose_toBlocks₁₁_of_transpose_eq_neg hx)]
  constructor
  · rintro ⟨⟨a, ha₀, ha, haa⟩, ⟨b, hb₀, hb, hbb⟩⟩
    by_cases hae : a (Sum.inr ()) = 0
    · exact ⟨a, ha₀, hae, haa, ha⟩
    -- Otherwise extend `b` by zero to `w`. Then `x w` is a multiple of the last basis vector,
    -- and pairing with the kernel vector `a`, which does not vanish there, kills it.
    set w : ι ⊕ Unit → K := Sum.elim b 0
    have hwH : w ∘ Sum.inr = 0 := Sum.elim_comp_inr _ _
    have hxw (j : ι) : (x *ᵥ w) (Sum.inl j) = 0 := by
      have := congrFun (toBlocks₁₁_mulVec_comp_inl x hwH) j
      rw [Sum.elim_comp_inl, hb] at this
      exact this.symm
    have hpair : a ⬝ᵥ (x *ᵥ w) = 0 := by
      rw [dotProduct_mulVec_of_transpose_eq_neg hx, ha, zero_dotProduct, neg_zero]
    have hβ : (x *ᵥ w) (Sum.inr ()) = 0 := by
      simp only [dotProduct, Fintype.sum_sum_type, hxw, mul_zero, Finset.sum_const_zero,
        zero_add, Finset.univ_unique, Finset.sum_singleton] at hpair
      exact (mul_eq_zero.1 hpair).resolve_left hae
    refine ⟨w, fun h => hb₀ (funext fun j => congrFun h (Sum.inl j)), rfl, ?_, ?_⟩
    · rw [← dotProduct_comp_inl_self (v := w) rfl, Sum.elim_comp_inl, hbb]
    · funext j
      rcases j with j | ⟨⟩
      · exact hxw j
      · exact hβ
  · rintro ⟨v, hv₀, hve, hvv, hv⟩
    have hvH : v ∘ Sum.inr = 0 := funext fun _ => hve
    refine ⟨⟨v, hv₀, hv, hvv⟩, v ∘ Sum.inl, fun h => hv₀ ?_, ?_, ?_⟩
    · rw [← Sum.elim_comp_inl_inr v, h, hvH, Sum.elim_zero_zero]
    · rw [toBlocks₁₁_mulVec_comp_inl x hvH, hv, Pi.zero_comp]
    · rw [dotProduct_comp_inl_self hve, hvv]

/-- **Common eigenvalues for orthogonal Gan–Gross–Prasad pairs** (Nelson–Venkatesh, Lemma 14.4,
orthogonal case). Let `x` be skew-symmetric of size `ι ⊕ Unit` over an algebraically closed field
in which `2 ≠ 0`. Then `c` is a root of the spectral polynomials of both `x` and its leading block
`x.toBlocks₁₁` if and only if `x` has an eigenvector with eigenvalue `c` or `-c` that vanishes on
the last coordinate and is isotropic for the dot product. -/
theorem isRoot_ggpSpectralPolynomial_and_isRoot_ggpSpectralPolynomial_toBlocks₁₁_iff
    [IsAlgClosed K] (hx : xᵀ = -x) (c : K) :
    x.ggpSpectralPolynomial.IsRoot c ∧ x.toBlocks₁₁.ggpSpectralPolynomial.IsRoot c ↔
      ∃ v, v ≠ 0 ∧ v (Sum.inr ()) = 0 ∧ v ⬝ᵥ v = 0 ∧ (x *ᵥ v = c • v ∨ x *ᵥ v = -c • v) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using isRoot_ggpSpectralPolynomial_and_isRoot_ggpSpectralPolynomial_toBlocks₁₁_zero_iff hx
  · exact isRoot_ggpSpectralPolynomial_and_isRoot_ggpSpectralPolynomial_toBlocks₁₁_iff_of_ne_zero
      hx hc

/-- **Disjoint spectra for orthogonal Gan–Gross–Prasad pairs.** Over an algebraically closed field
in which `2 ≠ 0`, the spectral polynomials of a skew-symmetric `x` of size `ι ⊕ Unit` and of its
leading block `x.toBlocks₁₁` are coprime if and only if `x` has no eigenvector that vanishes on the
last coordinate and is isotropic for the dot product. -/
theorem isCoprime_ggpSpectralPolynomial_toBlocks₁₁_iff [IsAlgClosed K] (hx : xᵀ = -x) :
    IsCoprime x.ggpSpectralPolynomial x.toBlocks₁₁.ggpSpectralPolynomial ↔
      ∀ (c : K) (v : ι ⊕ Unit → K), x *ᵥ v = c • v → v (Sum.inr ()) = 0 → v ⬝ᵥ v = 0 →
        v = 0 := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K]
  simp only [coe_aeval_eq_eval, ← IsRoot.def, ← not_and_or,
    isRoot_ggpSpectralPolynomial_and_isRoot_ggpSpectralPolynomial_toBlocks₁₁_iff hx]
  constructor
  · intro h c v hv hve hvv
    by_contra hv₀
    exact h c ⟨v, hv₀, hve, hvv, Or.inl hv⟩
  · rintro h c ⟨v, hv₀, hve, hvv, hv | hv⟩
    · exact hv₀ (h c v hv hve hvv)
    · exact hv₀ (h (-c) v hv hve hvv)

end Field

end Bordered

end Matrix
