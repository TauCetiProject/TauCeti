/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarTwist
public import TauCeti.NumberTheory.NumberField.CMType.WeightJumps
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RepresentationTheory.Intertwining.Transport
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MonicCoeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.RepresentationTheory.Character.OfGL

/-!
# Twisted Weyl representations and their characters

Let `E` be a CM field with a CM type `Φ` and `κ` a weight: a dominant weight `κ_v` of `GL_a` at
each infinite place `v`. Let `p` be a predicate on the infinite places. The **extended
embedding** sends `z ∈ GL_a(E)` to the family whose component at `v` is `Φ_v(z)` if `p v`, and the
inverse transpose of the conjugate `conj Φ_v(z)` otherwise; on the unitary group both are
`Φ_v(z)`. The **twisted Weyl representation** `ξ` is the representation of weight `κ` (the
products of Schur matrices `TauCeti.DualWeylModule.prodSchurRep` of the polynomial parts of the
`κ_v`, twisted by powers of the determinants) along the extended embedding, times the `-m`-th power
of the norm of the determinant.

For `y` with separable characteristic polynomial and `m` so large that `m` plus each jump of `κ` is
nonnegative, Weyl's character formula computes `tr ξ(y⁻¹)` as a product over the embeddings
`σ : E → ℂ` of integer polynomials `q_σ` in the coefficients of `σ(char y)`: above each place `v`
one of `q_{Φ_v}`, `q_{conj Φ_v}` is `((-1) ^ a c_0) ^ m`, which is `(-c_0) ^ m` for odd `a`, and
the other is the Schur polynomial whose exponents are `m` plus the jumps of `κ` at that embedding
(`TauCeti.CMType.weightJumps`, as the vector `TauCeti.CMType.weightExponent`).

## Main definitions

* `TauCeti.CMType.extendedEmbedding Φ p`: the extended embedding `GL_a(E) → ∏_v GL_a(ℂ)`.
* `TauCeti.normDetInvPow E a m`: the character `z ↦ (∏_σ σ(det z))⁻¹ ^ m` of `GL_a(E)`.
* `TauCeti.CMType.twistedWeylHom`, `TauCeti.CMType.twistedWeylMatrix`,
  `TauCeti.CMType.twistedWeylRep`: the twisted Weyl representation, as the scalar twist
  (`MonoidHom.scalarTwist`) by `normDetInvPow` of the representation of weight `κ` along the
  extended embedding, as matrices and on `TauCeti.DualWeylModule.WeylCoord`.
* `TauCeti.CMType.twistedWeylCoeffPoly Φ κ p m σ`: the polynomial `q_σ`.

## Main results

* `TauCeti.CMType.twistedWeylMatrix_apply`: the matrices of the twisted Weyl representation.
* `TauCeti.CMType.twistedWeylCoeffPoly_of_iff`,
  `TauCeti.CMType.twistedWeylCoeffPoly_of_not_iff`: the two values of `q_σ`.
* `TauCeti.CMType.trace_twistedWeylRep_inv`: the character formula above.
* `TauCeti.prod_pow_mul_eq_aeval_monicAlternantQuotient_of_inv`,
  `TauCeti.prod_pow_mul_eq_aeval_monicAlternantQuotient`: Weyl's character formula for one factor,
  at eigenvalues `r⁻¹` or `r`, rewritten in the coefficients of `∏ (X - r t)`.

## Provenance

Adapted from `New.Variety.mul_trace_weylRep_eq_prod_rootCoeffEval`,
`New.Variety.extendedEmbedding`, `New.Variety.twistedWeylMatrix`, `New.Variety.twistedWeylRep`,
`New.Variety.trace_twistedWeylRep_inv`, `New.Variety.coeffSystemPoly`,
`New.Variety.trace_twistedWeylRep_inv_eq_prod_rootCoeffEval`, `New.Variety.det_inv_rev_zpow` and
`New.Variety.mul_det_alternant_eq_rootCoeffEval_mul_vandermonde` in
`src/Lib/Shimura/Transfer/WeightOccurs.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. Here the
weight is a `TauCeti.EmbeddingWeight`, the representation of weight `κ` is
`TauCeti.DualWeylModule.prodSchurRep` of the polynomial parts and determinant shifts of the `κ_v`,
Weyl's formula is `TauCeti.DualWeylModule.trace_schurRep_mul_det_of_isRoot_charpoly`, and the
exponents of the Schur polynomials are indexed directly by the jumps
(`TauCeti.CMType.weightJumps`). There the inverted eigenvalues are reversed; here the exponents
absorb the order of the columns.
-/

public section

open Matrix Polynomial NumberField Finset

namespace TauCeti

/-! ### Weyl alternants against Schur polynomials in the coefficients -/

section Alternant

variable {K : Type*} [Field K] {a : ℕ}

/-- The cast of `a - 1 - b` for `b : Fin a`. -/
private theorem natCast_sub_one_sub (b : Fin a) : ((a - 1 - b : ℕ) : ℤ) = a - 1 - b := by
  have := b.isLt
  omega

/-- **The alternant identity at inverted eigenvalues.** Let `r` be injective and let the units `x`
be `r⁻¹`. If `χ · det (x_i ^ (a - 1 - b)) = det (x_i ^ (e + ρ_b + a - 1 - b))`, as in Weyl's
character formula, and `l_b = m + b - (e + ρ_b)`, then `(∏ r) ^ m · χ` is the Schur polynomial
`monicAlternantQuotient ℤ l` at the coefficients of `∏ (X - r t)`. -/
theorem prod_pow_mul_eq_aeval_monicAlternantQuotient_of_inv {r : Fin a → K}
    (hinj : Function.Injective r) {x : Fin a → Kˣ} (hx : ∀ i, (x i : K) = (r i)⁻¹) {e : ℤ}
    {ρ l : Fin a → ℕ} {m : ℕ} (hl : ∀ b, (l b : ℤ) = m + b - (e + ρ b)) {χ : K}
    (hχ : χ * (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det) :
    (∏ i, r i) ^ m * χ =
      MvPolynomial.aeval (fun i : Fin a ↦ (∏ t, (X - C (r t))).coeff i)
        (monicAlternantQuotient ℤ l) := by
  have hr (i : Fin a) : r i ≠ 0 := fun h ↦ (x i).ne_zero (by rw [hx, h, _root_.inv_zero])
  set P := ∏ i, r i
  set W := (of fun i b : Fin a ↦ r i ^ ((b : ℤ) - (e + ρ b))).det
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hr i
  -- Both alternants in `x = r⁻¹` are `P ^ (1 - a)` times alternants in `r`.
  have hV' : (of fun i b : Fin a ↦ r i ^ ((b : ℕ) : ℤ)).det = (vandermonde r).det := by
    congr 1
    ext i b
    simp
  have hD : (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      P ^ (-((a : ℤ) - 1)) * (vandermonde r).det := by
    rw [← hV', ← det_of_zpow_add hr]
    congr 1
    ext i b
    rw [of_apply, of_apply, hx, ← zpow_natCast, _root_.inv_zpow', natCast_sub_one_sub]
    congr 1
    ring
  have hA : (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det =
      P ^ (-((a : ℤ) - 1)) * W := by
    rw [← det_of_zpow_add hr]
    congr 1
    ext i b
    rw [of_apply, of_apply, Units.val_zpow_eq_zpow_val, hx, _root_.inv_zpow', Nat.cast_add,
      natCast_sub_one_sub]
    congr 1
    ring
  have hS := aeval_coeff_monicAlternantQuotient_mul_det_vandermonde (R₀ := ℤ) hr (l := l) (m := m)
    (k := fun b ↦ (b : ℤ) - (e + ρ b)) fun b ↦ by rw [hl]; ring
  have hV : (vandermonde r).det ≠ 0 := det_vandermonde_ne_zero_iff.2 hinj
  refine mul_right_cancel₀ (mul_ne_zero (zpow_ne_zero (-((a : ℤ) - 1)) hP) hV) ?_
  rw [hD, hA] at hχ
  linear_combination P ^ m * hχ - P ^ (-((a : ℤ) - 1)) * hS

/-- **The alternant identity at the eigenvalues themselves.** Let `r` be injective and let the
units `x` be `r`. If `χ · det (x_i ^ (a - 1 - b)) = det (x_i ^ (e + ρ_b + a - 1 - b))`, as in Weyl's
character formula, and `l_j = m + e + ρ_{a-1-j} + j`, then `(∏ r) ^ m · χ` is the Schur polynomial
`monicAlternantQuotient ℤ l` at the coefficients of `∏ (X - r t)`. -/
theorem prod_pow_mul_eq_aeval_monicAlternantQuotient {r : Fin a → K}
    (hinj : Function.Injective r) {x : Fin a → Kˣ} (hx : ∀ i, (x i : K) = r i) {e : ℤ}
    {ρ l : Fin a → ℕ} {m : ℕ} (hl : ∀ j, (l j : ℤ) = m + (e + ρ j.rev) + j) {χ : K}
    (hχ : χ * (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det) :
    (∏ i, r i) ^ m * χ =
      MvPolynomial.aeval (fun i : Fin a ↦ (∏ t, (X - C (r t))).coeff i)
        (monicAlternantQuotient ℤ l) := by
  set P := ∏ i, r i
  set W := (of fun i j : Fin a ↦ r i ^ (e + ρ j.rev + (j : ℤ))).det
  -- Reversing the columns turns both alternants into alternants with increasing exponents.
  have hD : (of fun i b : Fin a ↦ (x i : K) ^ (a - 1 - (b : ℕ))).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a)) : ℤ) : K) * (vandermonde r).det := by
    rw [← det_permute']
    congr 1
    ext i b
    simp only [submatrix_apply, of_apply, id, vandermonde_apply, Fin.revPerm_apply, Fin.val_rev,
      hx]
    congr 1
    omega
  have hA : (of fun i b : Fin a ↦ ((x i ^ (e + ((ρ b + (a - 1 - b) : ℕ) : ℤ)) : Kˣ) : K)).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a)) : ℤ) : K) * W := by
    rw [← det_permute']
    congr 1
    ext i b
    simp only [submatrix_apply, of_apply, id, Units.val_zpow_eq_zpow_val, hx, Fin.revPerm_apply,
      Fin.rev_rev, Fin.val_rev]
    congr 1
    have := b.isLt
    omega
  set s := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a)) : ℤ) : K)
  have hS := aeval_coeff_monicAlternantQuotient_mul_det_vandermonde (R₀ := ℤ)
    (fun i ↦ hx i ▸ (x i).ne_zero) (l := l) (m := m)
    (k := fun j ↦ e + ρ j.rev + (j : ℤ)) fun j ↦ by rw [hl]; ring
  have hs : s ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin a))) with h | h <;>
      simp [s, h]
  have hV : (vandermonde r).det ≠ 0 := det_vandermonde_ne_zero_iff.2 hinj
  refine mul_right_cancel₀ (mul_ne_zero hs hV) ?_
  rw [hD, hA] at hχ
  linear_combination P ^ m * hχ - s * hS

end Alternant

/-- The character `z ↦ (∏_σ σ(det z))⁻¹ ^ m` of `GL_a(E)`: the `-m`-th power of the norm of the
determinant, with the product over the complex embeddings `σ` of `E`. -/
noncomputable def normDetInvPow (E : Type*) [Field E] [NumberField E] (a m : ℕ) :
    GL (Fin a) E →* ℂˣ :=
  (∏ σ : E →+* ℂ, (Units.map σ.toMonoidHom).comp GeneralLinearGroup.det)⁻¹ ^ m

/-- The value of `normDetInvPow E a m` at `z` is the `m`-th power of `∏_σ σ(det z⁻¹)`. -/
@[simp]
theorem coe_normDetInvPow_apply {E : Type*} [Field E] [NumberField E] {a : ℕ} (m : ℕ)
    (z : GL (Fin a) E) :
    (normDetInvPow E a m z : ℂ) =
      (∏ σ : E →+* ℂ, σ ((z⁻¹ : GL (Fin a) E) : Matrix (Fin a) (Fin a) E).det) ^ m := by
  simp [normDetInvPow]

namespace CMType

variable {E : Type*} [Field E] (Φ : CMType E) {a : ℕ}

/-! ### The twisted Weyl representation -/

/-- The **extended embedding** `GL_a(E) → ∏_v GL_a(ℂ)`: the component at `v` is `Φ_v(z)` if `p v`,
and the inverse transpose of the conjugate `conj Φ_v(z)` otherwise. On unitary `z` both are
`Φ_v(z)`. -/
noncomputable def extendedEmbedding (p : InfinitePlace E → Prop) [DecidablePred p] :
    GL (Fin a) E →* InfinitePlace E → GL (Fin a) ℂ :=
  MonoidHom.pi fun v ↦ if p v then GeneralLinearGroup.map (Φ.embedding v) else
    GeneralLinearGroup.inverseTranspose.toMonoidHom.comp
      (GeneralLinearGroup.map (star (Φ.embedding v)))

/-- The components of the extended embedding. -/
theorem extendedEmbedding_apply (p : InfinitePlace E → Prop) [DecidablePred p]
    (z : GL (Fin a) E) (v : InfinitePlace E) :
    Φ.extendedEmbedding p z v = if p v then GeneralLinearGroup.map (Φ.embedding v) z else
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map (star (Φ.embedding v)) z) := by
  rw [extendedEmbedding, MonoidHom.pi_apply]
  split_ifs <;> rfl

/-- If `p v`, the component of the extended embedding at `v` is `Φ_v(z)`. -/
theorem extendedEmbedding_apply_of_pos {p : InfinitePlace E → Prop} [DecidablePred p]
    (z : GL (Fin a) E) {v : InfinitePlace E} (hv : p v) :
    Φ.extendedEmbedding p z v = GeneralLinearGroup.map (Φ.embedding v) z := by
  rw [Φ.extendedEmbedding_apply, ite_eq_left hv]

/-- If not `p v`, the component of the extended embedding at `v` is the inverse transpose of
`conj Φ_v(z)`. -/
theorem extendedEmbedding_apply_of_neg {p : InfinitePlace E → Prop} [DecidablePred p]
    (z : GL (Fin a) E) {v : InfinitePlace E} (hv : ¬ p v) :
    Φ.extendedEmbedding p z v =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map (star (Φ.embedding v)) z) := by
  rw [Φ.extendedEmbedding_apply, ite_eq_right hv]

/-- The components of the extended embedding of the scalar matrix `u` are the scalar matrices
`Φ_v(u)` if `p v`, and `(conj Φ_v(u))⁻¹` otherwise. -/
theorem extendedEmbedding_scalar (p : InfinitePlace E → Prop) [DecidablePred p] (u : Eˣ)
    (v : InfinitePlace E) :
    Φ.extendedEmbedding p (GeneralLinearGroup.scalar (Fin a) u) v =
      GeneralLinearGroup.scalar (Fin a) (if p v then Units.map (Φ.embedding v : E →* ℂ) u else
        (Units.map ((star (Φ.embedding v) : E →+* ℂ) : E →* ℂ) u)⁻¹) := by
  rw [Φ.extendedEmbedding_apply]
  split_ifs
  · exact GeneralLinearGroup.map_scalar _ u
  · apply Units.ext
    rw [GeneralLinearGroup.coe_inverseTranspose, GeneralLinearGroup.map_scalar, ← map_inv,
      GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, diagonal_transpose]

variable (κ : EmbeddingWeight (InfinitePlace E) a)

/-! ### The polynomials in the coefficients -/

open scoped Classical in
/-- The polynomial `q_σ` in the coefficients `c_0, …, c_{a-1}` of a monic polynomial of degree
`a`: the Schur polynomial with exponents `m + weightExponent Φ κ σ` if `σ` is the embedding above
`v = InfinitePlace.mk σ` that `extendedEmbedding Φ p` reads directly (`σ = Φ_v` with `p v`, or
`σ = conj Φ_v` without), and `((-1) ^ a c_0) ^ m` otherwise. -/
noncomputable def twistedWeylCoeffPoly [NeZero a] (p : InfinitePlace E → Prop) (m : ℕ)
    (σ : E →+* ℂ) : MvPolynomial (Fin a) ℤ :=
  if (σ ∈ Φ ↔ p (InfinitePlace.mk σ)) then
    monicAlternantQuotient ℤ fun j ↦ (m + Φ.weightExponent κ σ j).toNat
  else ((-1) ^ a * MvPolynomial.X 0) ^ m

/-- At the embedding above `v = InfinitePlace.mk σ` that `extendedEmbedding Φ p` reads directly,
`twistedWeylCoeffPoly` is the Schur polynomial with exponents `m + weightExponent Φ κ σ`. -/
theorem twistedWeylCoeffPoly_of_iff [NeZero a] {p : InfinitePlace E → Prop} (m : ℕ) {σ : E →+* ℂ}
    (h : σ ∈ Φ ↔ p (InfinitePlace.mk σ)) :
    Φ.twistedWeylCoeffPoly κ p m σ =
      monicAlternantQuotient ℤ fun j ↦ (m + Φ.weightExponent κ σ j).toNat :=
  ite_eq_left h

/-- At the other embedding above `InfinitePlace.mk σ`, `twistedWeylCoeffPoly` is
`((-1) ^ a c_0) ^ m`. -/
theorem twistedWeylCoeffPoly_of_not_iff [NeZero a] {p : InfinitePlace E → Prop} (m : ℕ)
    {σ : E →+* ℂ} (h : ¬ (σ ∈ Φ ↔ p (InfinitePlace.mk σ))) :
    Φ.twistedWeylCoeffPoly κ p m σ = ((-1) ^ a * MvPolynomial.X 0) ^ m :=
  ite_eq_right h

/-- For odd `a`, the value `((-1) ^ a c_0) ^ m` of `twistedWeylCoeffPoly` is `(-c_0) ^ m`. -/
theorem twistedWeylCoeffPoly_of_not_iff_of_odd [NeZero a] (ha : Odd a)
    {p : InfinitePlace E → Prop} (m : ℕ) {σ : E →+* ℂ} (h : ¬ (σ ∈ Φ ↔ p (InfinitePlace.mk σ))) :
    Φ.twistedWeylCoeffPoly κ p m σ = (-MvPolynomial.X 0) ^ m := by
  rw [Φ.twistedWeylCoeffPoly_of_not_iff κ m h, ha.neg_one_pow, neg_one_mul]

/-! ### Roots of the characteristic polynomial -/

/-- If `p v`, the component at `v` of the extended embedding of `y⁻¹` is `Φ_v(y⁻¹)`, whose
characteristic polynomial has the inverses of the roots of `Φ_v(char y)` as roots. -/
private theorem isRoot_charpoly_extendedEmbedding_inv_of_pos (p : InfinitePlace E → Prop)
    [DecidablePred p] {y : GL (Fin a) E} {v : InfinitePlace E} (hv : p v) {r : Fin a → ℂ}
    (hr : (y : Matrix (Fin a) (Fin a) E).charpoly.map (Φ.embedding v) = ∏ t, (X - C (r t)))
    (hne : ∀ t, r t ≠ 0) (i : Fin a) :
    ((Φ.extendedEmbedding p y⁻¹ v : GL (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ).charpoly.IsRoot
      (((Units.mk0 (r i) (hne i))⁻¹ : ℂˣ) : ℂ) := by
  rw [Φ.extendedEmbedding_apply_of_pos _ hv, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
    GeneralLinearGroup.map_inv, ← spectrum.inv_mem_iff (r := Units.mk0 (r i) (hne i))
      (a := GeneralLinearGroup.map (Φ.embedding v) y),
    Matrix.mem_spectrum_iff_isRoot_charpoly, GeneralLinearGroup.val_map_apply]
  exact isRoot_charpoly_map_of_eq_prod_X_sub_C hr i

/-- If not `p v`, the component at `v` of the extended embedding of `y⁻¹` is the transpose of
`conj Φ_v(y)`, whose characteristic polynomial has the roots of `(conj Φ_v)(char y)`. -/
private theorem isRoot_charpoly_extendedEmbedding_inv_of_neg (p : InfinitePlace E → Prop)
    [DecidablePred p] {y : GL (Fin a) E} {v : InfinitePlace E} (hv : ¬ p v) {r : Fin a → ℂ}
    (hr : (y : Matrix (Fin a) (Fin a) E).charpoly.map (star (Φ.embedding v)) =
      ∏ t, (X - C (r t)))
    (hne : ∀ t, r t ≠ 0) (i : Fin a) :
    ((Φ.extendedEmbedding p y⁻¹ v : GL (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ).charpoly.IsRoot
      ((Units.mk0 (r i) (hne i) : ℂˣ) : ℂ) := by
  rw [Φ.extendedEmbedding_apply_of_neg _ hv, GeneralLinearGroup.coe_inverseTranspose,
    charpoly_transpose, ← GeneralLinearGroup.map_inv, inv_inv, GeneralLinearGroup.val_map_apply]
  exact isRoot_charpoly_map_of_eq_prod_X_sub_C hr i

/-! ### The representation -/

variable [NumberField E] [DecidableEq (InfinitePlace E)]
  [∀ v, DecidableEq (BoundedSSYT a (κ v).detShiftShape)]

/-- The **twisted Weyl representation** as a homomorphism to the general linear group: the
representation of weight `κ` (`TauCeti.DualWeylModule.prodSchurRep` of the polynomial parts and
determinant shifts of the `κ_v`) along the extended embedding, twisted by the scalar character
`normDetInvPow E a m`. -/
noncomputable def twistedWeylHom (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ) :
    GL (Fin a) E →* GL (∀ v : InfinitePlace E, BoundedSSYT a (κ v).detShiftShape) ℂ :=
  (normDetInvPow E a m).scalarTwist
    ((DualWeylModule.prodSchurRep (N := fun _ ↦ a) (fun v ↦ (κ v).detShiftShape)
      (fun v ↦ (κ v).detShift)).comp (Φ.extendedEmbedding p))

/-- The matrices of the twisted Weyl representation `twistedWeylHom`. -/
noncomputable def twistedWeylMatrix (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ) :
    GL (Fin a) E →* Matrix (∀ v : InfinitePlace E, BoundedSSYT a (κ v).detShiftShape)
      (∀ v : InfinitePlace E, BoundedSSYT a (κ v).detShiftShape) ℂ :=
  (Units.coeHom _).comp (Φ.twistedWeylHom κ p m)

/-- The matrix underlying `twistedWeylHom` is `twistedWeylMatrix`. -/
@[simp]
theorem coe_twistedWeylHom_apply (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ)
    (z : GL (Fin a) E) :
    (Φ.twistedWeylHom κ p m z : Matrix _ _ ℂ) = Φ.twistedWeylMatrix κ p m z :=
  (rfl)

/-- The matrix of the twisted Weyl representation at `z`: the representation of weight `κ` at the
extended embedding of `z`, times the `m`-th power of `∏_σ σ(det z⁻¹)`. -/
theorem twistedWeylMatrix_apply (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ)
    (z : GL (Fin a) E) :
    Φ.twistedWeylMatrix κ p m z =
      (∏ σ : E →+* ℂ, σ ((z⁻¹ : GL (Fin a) E) : Matrix (Fin a) (Fin a) E).det) ^ m •
        (DualWeylModule.prodSchurRep (N := fun _ ↦ a) (fun v ↦ (κ v).detShiftShape)
          (fun v ↦ (κ v).detShift) (Φ.extendedEmbedding p z) : Matrix _ _ ℂ) := by
  rw [← coe_twistedWeylHom_apply, twistedWeylHom, MonoidHom.coe_scalarTwist_apply,
    MonoidHom.comp_apply, coe_normDetInvPow_apply]

/-- The **twisted Weyl representation** of `GL_a(E)` on the coordinate space
`TauCeti.DualWeylModule.WeylCoord` of the weight `κ`, given by `twistedWeylMatrix`. -/
noncomputable def twistedWeylRep (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ) :
    Representation ℂ (GL (Fin a) E)
      (DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ a) fun v ↦ (κ v).detShiftShape) :=
  (Representation.ofGL (Φ.twistedWeylHom κ p m)).transport
    (DualWeylModule.WeylCoord.toCoords _ _).symm

/-- `z` acts in `twistedWeylRep` on coordinates by the matrix `twistedWeylMatrix z`. -/
@[simp]
theorem coords_twistedWeylRep_apply (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ)
    (z : GL (Fin a) E)
    (x : DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ a) fun v ↦ (κ v).detShiftShape) :
    (Φ.twistedWeylRep κ p m z x).coords = Φ.twistedWeylMatrix κ p m z *ᵥ x.coords := by
  simp [twistedWeylRep, Representation.transport_apply]

/-- The trace of `twistedWeylRep z` is the trace of the matrix `twistedWeylMatrix z`. -/
theorem trace_twistedWeylRep (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ)
    (z : GL (Fin a) E) :
    LinearMap.trace ℂ _ (Φ.twistedWeylRep κ p m z) =
      Matrix.trace (Φ.twistedWeylMatrix κ p m z) := by
  rw [← coe_twistedWeylHom_apply, ← Representation.character_ofGL_apply,
    Representation.char_iso (Representation.transportEquiv
      (Representation.ofGL (Φ.twistedWeylHom κ p m)) (DualWeylModule.WeylCoord.toCoords _ _).symm)]
  -- `Representation.character` is by definition the trace of the action.
  rfl

/-! ### The character -/

/-- **The character of the twisted Weyl representation.** Let `y ∈ GL_a(E)` have separable
characteristic polynomial, and let `m` plus each jump of `κ` be nonnegative. The trace of
`twistedWeylRep Φ κ p m` at `y⁻¹` is the product over the embeddings `σ` of the values of
`twistedWeylCoeffPoly Φ κ p m σ` at the coefficients of `σ(char y)`. -/
theorem trace_twistedWeylRep_inv [NeZero a] (p : InfinitePlace E → Prop) [DecidablePred p] {m : ℕ}
    (hm : ∀ σ j, 0 ≤ (m : ℤ) + Φ.weightExponent κ σ j) {y : GL (Fin a) E}
    (hy : (y : Matrix (Fin a) (Fin a) E).charpoly.Separable) :
    LinearMap.trace ℂ _ (Φ.twistedWeylRep κ p m y⁻¹) = ∏ σ : E →+* ℂ, MvPolynomial.aeval
      (fun i : Fin a ↦ ((y : Matrix (Fin a) (Fin a) E).charpoly.map σ).coeff i)
      (Φ.twistedWeylCoeffPoly κ p m σ) := by
  classical
  choose r hinj hr hdet using fun σ : E →+* ℂ ↦
    exists_injective_charpoly_map_eq_prod_X_sub_C (φ := σ) hy.map
  have hne (σ : E →+* ℂ) (t : Fin a) : r σ t ≠ 0 :=
    prod_ne_zero_iff.1 (hdet σ ▸ (map_ne_zero σ).2 (isUnit_iff_isUnit_det _ |>.1 y.isUnit).ne_zero)
      t (mem_univ t)
  rw [trace_twistedWeylRep]
  simp only [twistedWeylMatrix_apply, inv_inv, trace_smul, smul_eq_mul,
    DualWeylModule.trace_prodSchurRep_eq_prodSchurChar, DualWeylModule.prodSchurChar_def]
  rw [Φ.prod_ringHom_eq_prod_infinitePlace (fun σ ↦ σ (y : Matrix (Fin a) (Fin a) E).det),
    Φ.prod_ringHom_eq_prod_infinitePlace, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [hdet, hdet, mul_pow, hr, hr]
  have hmem : Φ.embedding v ∈ Φ := Φ.embedding_mem v
  have hstar : star (Φ.embedding v) ∉ Φ := by simp [Φ.star_mem_iff, hmem]
  have hmk : InfinitePlace.mk (Φ.embedding v) = v := Φ.mk_embedding v
  have hmk' : InfinitePlace.mk (star (Φ.embedding v)) = v := by
    rw [InfinitePlace.mk_conjugate_eq, hmk]
  have hρ := (κ v).natCast_rowLen_detShiftShape_add_detShift
  by_cases hv : p v
  · -- At `v` the component is `Φ_v(y⁻¹)`: its eigenvalues are the inverses of the `r (Φ_v)`.
    set σ := Φ.embedding v
    have hroot := Φ.isRoot_charpoly_extendedEmbedding_inv_of_pos p hv (hr σ) (hne σ)
    have hχ := DualWeylModule.trace_schurRep_mul_det_of_isRoot_charpoly (κ v).detShiftShape
      (κ v).colLen_zero_detShiftShape_le (κ v).detShift hroot
    rw [Φ.twistedWeylCoeffPoly_of_iff κ m (by simp [σ, hmem, hmk, hv]),
      Φ.twistedWeylCoeffPoly_of_not_iff κ m (by simp [σ, hstar, hmk', hv]),
      aeval_coeff_prod_neg_one_pow_mul_X_zero_pow, mul_right_comm]
    congr 1
    refine prod_pow_mul_eq_aeval_monicAlternantQuotient_of_inv (hinj σ)
      (fun i ↦ by rw [Units.val_inv_eq_inv_val, Units.val_mk0]) (fun b ↦ ?_) hχ
    rw [Int.toNat_of_nonneg (hm _ _), Φ.weightExponent_of_mem κ hmem, hmk, ← hρ b]
    ring
  · -- At `v` the component is the transpose of `conj Φ_v(y)`, with eigenvalues the `r (conj Φ_v)`.
    set σ := star (Φ.embedding v)
    have hroot := Φ.isRoot_charpoly_extendedEmbedding_inv_of_neg p hv (hr σ) (hne σ)
    have hχ := DualWeylModule.trace_schurRep_mul_det_of_isRoot_charpoly (κ v).detShiftShape
      (κ v).colLen_zero_detShiftShape_le (κ v).detShift hroot
    rw [Φ.twistedWeylCoeffPoly_of_not_iff κ m (by simp [hmem, hmk, hv]),
      Φ.twistedWeylCoeffPoly_of_iff κ m (by simp [σ, hstar, hmk', hv]),
      aeval_coeff_prod_neg_one_pow_mul_X_zero_pow, mul_assoc]
    congr 1
    refine prod_pow_mul_eq_aeval_monicAlternantQuotient (hinj σ) (fun i ↦ Units.val_mk0 _)
      (fun j ↦ ?_) hχ
    rw [Int.toNat_of_nonneg (hm _ _), Φ.weightExponent_of_notMem κ hstar, hmk', ← hρ]
    ring

end CMType

end TauCeti
