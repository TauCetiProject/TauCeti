/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `GL` occurs in the statements below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- `FiniteDimensional` and `finrank` occur in the count of isomorphisms.
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
-- `qPochhammer` occurs in the statement of the density identity.
public import TauCeti.Algebra.Ring.QPochhammer.Basic
-- Non-public: `Matrix.card_GL_field` is what the two factorizations below are read off, in the
-- proofs only.
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
-- Non-public: `fromRows` and `toRows₁` split a matrix with invertible top block.
import Mathlib.Data.Matrix.ColumnRowPartitioned
-- Non-public: `LinearEquiv.ofFinrankEq` identifies an `n`-dimensional space with `Fⁿ`.
import Mathlib.LinearAlgebra.Dimension.Free
-- Non-public: `geom_sum_mul_of_one_le` rewrites `q ^ (i + 1) - 1` as a geometric sum.
import Mathlib.Algebra.Ring.GeomSum
-- Non-public: the determinant surjection transfers vanishing cardinality for infinite fields.
import Mathlib.SetTheory.Cardinal.NatCard
-- Non-public: the density identity clears denominators.
import Mathlib.Tactic.FieldSimp
-- Non-public: the count along a local surjection is the unit count of the matrix rings.
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RingTheory.LocalRing.RingHom.Basic
-- Non-public: `Finset.prod_range_add_sub_eq` reverses the factors `q ^ i - 1`.
import TauCeti.Algebra.BigOperators.Finset.Range
-- Non-public: `Nat.pow_sub_pow_eq_pow_mul_pow_sub_one` factors each difference `q ^ n - q ^ i`.
import TauCeti.Data.Nat.Pow
-- Non-public: cast the finite-field order product to the coefficient field.
import TauCeti.Data.Nat.Cast.Basic
-- Non-public: the divisibility results use extension by the identity and block unipotents.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# The order of general linear groups

## Over a field

Mathlib's `Matrix.card_GL_field` gives `|GL n 𝔽_q| = ∏ i, (qⁿ - qⁱ)`, a product of differences.
Writing each difference as `qⁱ (qⁿ⁻ⁱ - 1)` gives the closed form of `TauCeti.natCard_GL`,
`|GLₙ(𝔽)| = q ^ (n.choose 2) · ∏_{i = 1}^{n} (q ^ i - 1)`: the order of the upper-unitriangular
group times its index. In size two the product reads `(q² - 1)(q² - q)`, and every index
computation in `GL₂` divides it by the order of a subgroup, so what is wanted there is the
factored form `(q - 1)² · q · (q + 1)`, where the natural subtraction has already been carried
out. It is recorded here in the two associations the two maximal tori call for: the split torus
has order `(q - 1)²` and the non-split one `q² - 1`.

The formulas use `q = Nat.card F` and require no chosen enumeration or finiteness assumption.
For an infinite field, both the field and its general linear group have `Nat.card` equal to zero,
so the same identities hold.

Dividing `Matrix.card_GL_field` by the `q^{n²}` matrices gives the proportion of invertible
matrices, `∏_{i=0}^{n-1} (q^n - q^i) / q^{n²} = ∏_{i=1}^n (1 - q^{-i})`, the q-Pochhammer product
`(q⁻¹; q⁻¹)_n`; the identity behind this holds for any nonzero `q` in a field.

Squaring the prime-to-characteristic part of the finite general linear group order and dividing
by its order gives `q^n` times this density, a common normalization for squared character degrees.

## Along a local surjection

A surjective ring homomorphism `f : R →+* S` that reflects units (`IsLocalHom f`), such as the
reduction `ℤ/pᵏ → 𝔽_p`, multiplies the order of `GL n` by `|ker f| ^ (n²)`: an `n × n` matrix is
invertible exactly when its image is, and the entrywise map on matrices is a surjective local
homomorphism whose kernel is the matrices with entries in `ker f`.

## Matrices with invertible top block

Over any semiring, a `(ι ⊕ κ) × ι` matrix whose top square block is invertible is that block, as a
unit, together with an arbitrary lower block, so such matrices number
`|GL ι L| · |L| ^ (|ι| · |κ|)`.

## Main results

* `Matrix.natCard_GL_eq_natCard_ker_pow_mul`: `|GL n R| = |ker f| ^ (n²) · |GL n S|` for a
  surjective local homomorphism `f : R →+* S`.
* `TauCeti.natCard_GL`: `|GL n 𝔽_q| = q ^ (|n|.choose 2) · ∏_{i = 1}^{|n|} (q ^ i - 1)`.
* `TauCeti.natCard_GL_of_unique`: `|GL n 𝔽_q| = q - 1` when `n` has exactly one element.
* `TauCeti.natCard_GL_eq_ite`: over an infinite field, `Nat.card (GL n F)` is `1` if `n` is empty
  and `0` otherwise.
* `TauCeti.natCard_GL_eq_mul_qFactorial`:
  `|GL n 𝔽_q| = q ^ (|n|.choose 2) · (q - 1) ^ |n| · [|n|]_q!`, the number of bases adapted to one
  complete flag times the number of complete flags.
* `TauCeti.natCard_pow_sub_one_dvd_natCard_GL`: `q ^ d - 1` divides `|GL n 𝔽_q|` for
  `1 ≤ d ≤ |n|`.
* `TauCeti.natCast_natCard_GL`: the cast form of `natCard_GL` in any commutative ring.
* `TauCeti.natCard_GL_fin_succ`: `|GLₙ₊₁(𝔽_q)| = |GLₙ(𝔽_q)| · q ^ n · (q ^ (n + 1) - 1)`.
* `TauCeti.natCard_GL_fin_add`:
  `|GLₘ₊ₙ(𝔽_q)| = (∏_{i<m} (q ^ (m + n) - q ^ i)) · q ^ (m n) · |GLₙ(𝔽_q)|`.
* `TauCeti.natCard_linearEquiv_eq_natCard_GL`: two `n`-dimensional spaces have `|GLₙ|` linear
  isomorphisms between them.
* `TauCeti.natCard_GL_fin_two`: `|GL₂(𝔽_q)| = (q - 1)² · q(q + 1)`.
* `TauCeti.natCard_GL_fin_two_eq_sq_sub_one_mul`: `|GL₂(𝔽_q)| = (q² - 1) · q(q - 1)`.
* `TauCeti.natCard_GL_fin_two_of_card_eq_two`: `|GL₂(𝔽₂)| = 6`.
* `TauCeti.natCard_GL_fin_three_of_card_eq_two`: `|GL₃(𝔽₂)| = 168`.
* `TauCeti.prod_range_pow_sub_pow_div_pow`: `∏_{i=0}^{n-1} (q^n - q^i) / q^{n²} = (q⁻¹; q⁻¹)_n`
  in a field, the proportion of invertible matrices over `𝔽_q`.
* `TauCeti.sq_prod_range_pow_sub_one_div_natCard_GL`: the squared prime-to-characteristic factor
  divided by the group order is `q^n` times the invertible-matrix density.
* `TauCeti.natCard_pi_GL_le`: the number of matrix tuples bounds the order of a product of
  general linear groups.
* `TauCeti.natCard_matrix_dvd_natCard_GL_sum`: the upper block unipotent matrices embed the
  additive group of `m × k` matrices in `GL (m ⊕ k) R`, so `#M_{m×k}(R)` divides `#GL_{m⊕k}(R)`.
* `Function.Embedding.natCard_pi_GL_dvd`: enlarging the matrix indices increases the order of
  a product of general linear groups by an integer factor.
* `Matrix.natCard_isUnit_toRows₁`: the `(ι ⊕ κ) × ι` matrices with invertible top square block
  number `|GL ι L| · |L| ^ (|ι| · |κ|)`.
-/

public section

namespace TauCeti

variable (F : Type*) [Field F]

/-- **The order of `GL n` over a field**: for a finite index type `n` and a field `𝔽` with `q`
elements, `|GL n 𝔽| = q ^ (|n|.choose 2) · ∏_{i = 1}^{|n|} (q ^ i - 1)`, the order of the
upper-unitriangular group times its index. For an infinite field both sides are `1` when `n` is
empty and `0` otherwise. -/
theorem natCard_GL {n : Type*} [Fintype n] [DecidableEq n] :
    Nat.card (GL n F) = Nat.card F ^ (Fintype.card n).choose 2 *
      ∏ i ∈ Finset.range (Fintype.card n), (Nat.card F ^ (i + 1) - 1) := by
  rw [Nat.card_congr (Matrix.GeneralLinearGroup.reindex F (Fintype.equivFin n)).toEquiv]
  set m := Fintype.card n
  rcases finite_or_infinite F with _ | hF
  · let := Fintype.ofFinite F
    rw [Matrix.card_GL_field, Fin.prod_univ_eq_prod_range
      (fun i => (Fintype.card F ^ m - Fintype.card F ^ i : ℕ)) m, ← Nat.card_eq_fintype_card]
    have hfactor : ∀ i ∈ Finset.range m, Nat.card F ^ m - Nat.card F ^ i =
        Nat.card F ^ i * (Nat.card F ^ (m - i) - 1) := fun i hi =>
      Nat.pow_sub_pow_eq_pow_mul_pow_sub_one (Finset.mem_range_le hi)
    have hsum : ∏ i ∈ Finset.range m, Nat.card F ^ i = Nat.card F ^ m.choose 2 := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id m, Nat.choose_two_right]
    have hreflect : ∏ i ∈ Finset.range m, (Nat.card F ^ (m - i) - 1) =
        ∏ i ∈ Finset.range m, (Nat.card F ^ (i + 1) - 1) := by
      simpa using Finset.prod_range_add_sub_eq (fun j => Nat.card F ^ j - 1) 0 m
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, hsum, hreflect]
  · cases m with
    | zero => simp
    | succ m =>
      have hcard : Nat.card (GL (Fin (m + 1)) F) = 0 :=
        Finite.card_eq_zero_of_surjective Matrix.GeneralLinearGroup.det_surjective
          (by simp [Nat.card_units])
      rw [hcard, Nat.card_eq_zero_of_infinite (α := F)]
      simp

/-- The order of `GL n` over a field with `q` elements is `q - 1` when `n` has exactly one element.
For an infinite field both sides are `0`. -/
theorem natCard_GL_of_unique {n : Type*} [Unique n] [Fintype n] [DecidableEq n] :
    Nat.card (GL n F) = Nat.card F - 1 := by
  simp [natCard_GL]

/-- Over an infinite field, `Nat.card (GL n F)` is `1` if `n` is empty and `0` otherwise. -/
theorem natCard_GL_eq_ite [Infinite F] {n : Type*} [Fintype n] [DecidableEq n] :
    Nat.card (GL n F) = if Fintype.card n = 0 then 1 else 0 := by
  split_ifs with hn <;> simp [natCard_GL, hn]

/-- **The order of the general linear group and complete flags.** For a finite index type `n` and a
field with `q` elements, `|GL n F| = q ^ (|n|.choose 2) * (q - 1) ^ |n| * [|n|]_q!`: the number of
bases adapted to one complete flag times the number of complete flags. For an infinite field both
sides are `1` when `n` is empty and `0` otherwise. -/
theorem natCard_GL_eq_mul_qFactorial {n : Type*} [Fintype n] [DecidableEq n] :
    Nat.card (GL n F) = Nat.card F ^ (Fintype.card n).choose 2 *
      (Nat.card F - 1) ^ Fintype.card n * qFactorial (Nat.card F) (Fintype.card n) := by
  have hgeom (i : ℕ) : Nat.card F ^ (i + 1) - 1 =
      (Nat.card F - 1) * ∑ j ∈ Finset.range (i + 1), Nat.card F ^ j := by
    rcases Nat.eq_zero_or_pos (Nat.card F) with h | h
    · simp [h]
    · rw [mul_comm, geom_sum_mul_of_one_le h]
  rw [natCard_GL, qFactorial_def, Finset.prod_congr rfl fun i _ ↦ hgeom i, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, mul_assoc]

/-- For a field `F` with `q` elements and `1 ≤ d ≤ |n|`, `q ^ d - 1` divides `|GL n F|`: it is
one of the factors of `natCard_GL`. For an infinite field both sides are `0`. -/
theorem natCard_pow_sub_one_dvd_natCard_GL {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ Fintype.card n) :
    Nat.card F ^ d - 1 ∣ Nat.card (GL n F) := by
  rw [natCard_GL]
  refine Dvd.dvd.mul_left ?_ _
  have := Finset.dvd_prod_of_mem (fun i ↦ Nat.card F ^ (i + 1) - 1)
    (Finset.mem_range.2 (show d - 1 < Fintype.card n by omega))
  rwa [Nat.sub_add_cancel hd] at this

/-- **The order of `GL n` over a finite field, cast into a commutative ring**:
`(Nat.card (GL n F) : R) = q ^ (|n|.choose 2) · ∏_{i = 1}^{|n|} (q ^ i - 1)` where
`q = (Nat.card F : R)`. -/
theorem natCast_natCard_GL [Finite F] {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] :
    (Nat.card (GL n F) : R) = (Nat.card F : R) ^ (Fintype.card n).choose 2 *
      ∏ i ∈ Finset.range (Fintype.card n), ((Nat.card F : R) ^ (i + 1) - 1) := by
  rw [natCard_GL F]
  push_cast
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow, Nat.cast_one])

/-- **The recursion for the order of `GLₙ` over a field**: for a field `𝔽` with `q` elements,
`|GLₙ₊₁(𝔽)| = |GLₙ(𝔽)| · q ^ n · (q ^ (n + 1) - 1)`. -/
theorem natCard_GL_fin_succ (n : ℕ) :
    Nat.card (GL (Fin (n + 1)) F) =
      Nat.card (GL (Fin n) F) * Nat.card F ^ n * (Nat.card F ^ (n + 1) - 1) := by
  rw [natCard_GL, natCard_GL, Fintype.card_fin, Fintype.card_fin, Finset.prod_range_succ,
    Nat.choose_succ_succ',
    Nat.choose_one_right, pow_add]
  ring

/-- **The order of `GL` along a splitting of the dimension**: for a field `𝔽` with `q` elements,
`|GLₘ₊ₙ(𝔽)| = (∏_{i<m} (q ^ (m + n) - q ^ i)) · q ^ (m n) · |GLₙ(𝔽)|`. The product counts the
injective linear maps from an `m`-dimensional space to an `(m + n)`-dimensional one, and the
remaining factors count the automorphisms extending such a map. -/
theorem natCard_GL_fin_add (m n : ℕ) :
    Nat.card (GL (Fin (m + n)) F) =
      (∏ i : Fin m, (Nat.card F ^ (m + n) - Nat.card F ^ i.val)) *
        Nat.card F ^ (m * n) * Nat.card (GL (Fin n) F) := by
  rcases finite_or_infinite F with _ | hF
  · let := Fintype.ofFinite F
    have h (i : Fin n) : Fintype.card F ^ (m + n) - Fintype.card F ^ (Fin.natAdd m i).val =
        Fintype.card F ^ m * (Fintype.card F ^ n - Fintype.card F ^ i.val) := by
      rw [Fin.val_natAdd, pow_add, pow_add, Nat.mul_sub]
    simp only [Matrix.card_GL_field, Fin.prod_univ_add, h, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.val_castAdd,
      Nat.card_eq_fintype_card, pow_mul, mul_assoc]
  · cases m <;> simp [natCard_GL]

/-- **Isomorphisms between `n`-dimensional spaces.** Two `n`-dimensional vector spaces over `F`
have exactly `|GLₙ(F)|` linear isomorphisms between them. -/
theorem natCard_linearEquiv_eq_natCard_GL {M N : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] [AddCommGroup N] [Module F N] [FiniteDimensional F N] {n : ℕ}
    (hM : Module.finrank F M = n) (hN : Module.finrank F N = n) :
    Nat.card (M ≃ₗ[F] N) = Nat.card (GL (Fin n) F) := by
  let eM : M ≃ₗ[F] (Fin n → F) := LinearEquiv.ofFinrankEq _ _ (by simp [hM])
  let eN : N ≃ₗ[F] (Fin n → F) := LinearEquiv.ofFinrankEq _ _ (by simp [hN])
  let e : (M ≃ₗ[F] N) ≃ ((Fin n → F) ≃ₗ[F] (Fin n → F)) :=
    { toFun g := eM.symm.trans (g.trans eN)
      invFun h := eM.trans (h.trans eN.symm)
      left_inv g := by ext; simp
      right_inv h := by ext; simp }
  exact Nat.card_congr <| e.trans <|
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F _).toEquiv.symm.trans
      Matrix.GeneralLinearGroup.toLin.toEquiv.symm

/-- **The order of `GL₂` over a field**, in the factored form `(q - 1)² · q(q + 1)`: the
first factor is the order of the split torus and the second its index. -/
theorem natCard_GL_fin_two :
    Nat.card (GL (Fin 2) F) =
      (Nat.card F - 1) ^ 2 * (Nat.card F * (Nat.card F + 1)) := by
  rw [natCard_GL F, Fintype.card_fin]
  simp only [Nat.choose_two_right, Finset.prod_range_succ, Finset.prod_range_zero, pow_one,
    Nat.zero_add, Nat.reduceAdd]
  simp_rw [pow_two, mul_self_tsub_one]
  ring

/-- **The order of `GL₂` over a field**, in the factored form `(q² - 1) · q(q - 1)`: the
first factor is the order of the non-split torus and the second its index. -/
theorem natCard_GL_fin_two_eq_sq_sub_one_mul :
    Nat.card (GL (Fin 2) F) =
      (Nat.card F ^ 2 - 1) * (Nat.card F * (Nat.card F - 1)) := by
  rw [natCard_GL_fin_two F]
  simp_rw [pow_two, mul_self_tsub_one]
  ring

variable {F} in
/-- **`GL₂` over a field with two elements has order `6`.** This is `(q - 1)² · q(q + 1)` at
`q = 2`. -/
theorem natCard_GL_fin_two_of_card_eq_two (hF : Nat.card F = 2) :
    Nat.card (GL (Fin 2) F) = 6 := by
  rw [natCard_GL_fin_two F, hF]
  norm_num

variable {F} in
/-- Over a field with two elements, the general linear group in dimension three has order 168. -/
theorem natCard_GL_fin_three_of_card_eq_two (hF : Nat.card F = 2) :
    Nat.card (GL (Fin 3) F) = 168 := by
  rw [natCard_GL_fin_succ F 2, natCard_GL_fin_two_of_card_eq_two hF, hF]
  norm_num

variable {F} in
/-- **The proportion of invertible matrices**, as a q-Pochhammer product: in a field,
`∏_{i=0}^{n-1} (q^n - q^i) / q^{n²} = (q⁻¹; q⁻¹)_n = ∏_{i=1}^n (1 - q^{-i})` for `q ≠ 0`. With
`q = Nat.card F` for a finite field `F`, the left side is `|GL n F| / |M_n(F)|` by
`Matrix.card_GL_field`. -/
theorem prod_range_pow_sub_pow_div_pow {q : F} (hq : q ≠ 0) (n : ℕ) :
    (∏ i ∈ Finset.range n, (q ^ n - q ^ i)) / q ^ (n * n) = qPochhammer q⁻¹ q⁻¹ n := calc
  _ = ∏ i ∈ Finset.range n, (q ^ n - q ^ i) / q ^ n := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
  _ = ∏ i ∈ Finset.range n, (1 - q⁻¹ ^ (n - i)) := Finset.prod_congr rfl fun i hi => by
    rw [inv_pow, ← pow_sub_mul_pow q (Finset.mem_range.1 hi).le]
    field_simp
  _ = qPochhammer q⁻¹ q⁻¹ n := by
    simpa [qPochhammer_self] using Finset.prod_range_add_sub_eq (fun j => 1 - q⁻¹ ^ j) 0 n

/-- Squaring the prime-to-characteristic part of the order of `GLᵣ(𝔽_q)` and dividing by the
full order gives `q^r` times the invertible-matrix density. Over an infinite field, both sides
are `1` in rank zero and `0` in positive rank. -/
theorem sq_prod_range_pow_sub_one_div_natCard_GL (R K : Type*) [Field R] [CharZero R]
    [Field K] {n : Type*} [Fintype n] [DecidableEq n] :
    let q : R := Nat.card K
    let r := Fintype.card n
    (∏ i ∈ Finset.range r, (q ^ (i + 1) - 1)) ^ 2 / (Nat.card (GL n K) : R) =
      q ^ r * qPochhammer q⁻¹ q⁻¹ r := by
  dsimp only
  set q : R := (Nat.card K : R)
  set r := Fintype.card n with hr
  by_cases hK : Infinite K
  · have hq : Nat.card K = 0 := Nat.card_eq_zero_of_infinite
    rw [natCard_GL K, ← hr, hq]
    by_cases h : r = 0 <;> simp [q, h]
  have : Finite K := not_infinite_iff_finite.mp hK
  have hq₀ : q ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := K)).ne'
  have hcard : (Nat.card (GL n K) : R) =
      q ^ r.choose 2 * ∏ i ∈ Finset.range r, (q ^ (i + 1) - 1) := natCast_natCard_GL K
  have hcard₀ : (Nat.card (GL n K) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL n K)).ne'
  have hprod₀ := right_ne_zero_of_mul (hcard ▸ hcard₀)
  rw [hcard]
  field_simp [hq₀, hprod₀]
  rw [prod_pow_succ_sub_one_eq hq₀, pow_add]
  ring_nf

/-- The order of a product of general linear groups is bounded by the number of tuples of
underlying matrices. The coefficient semirings need not be fields. -/
theorem natCard_pi_GL_le {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (R : ι → Type*) [∀ i, Semiring (R i)] [∀ i, Finite (R i)] :
    Nat.card (∀ i, GL n (R i)) ≤ (∏ i, Nat.card (R i)) ^ (Nat.card n ^ 2) := by
  classical
  let f (i : ι) (g : GL n (R i)) : Matrix n n (R i) := g.val
  have hf (i : ι) : Function.Injective (f i) := fun _ _ h ↦ Units.ext h
  calc
    _ ≤ Nat.card (∀ i, Matrix n n (R i)) := Nat.card_le_card_of_injective _ (.piMap hf)
    _ = _ := by simp only [Nat.card_pi, Matrix.card_matrix, ← Finset.prod_pow, pow_two]

/-- The number of `m × k` matrices divides the order of `GL (m ⊕ k) R`: the upper block
unipotent matrices form a subgroup in bijection with them. Both sides are `Nat.card`, which is
`0` for infinite types. Adapted from Tau Ceti PR #49185 by sqrt-of-2. -/
theorem natCard_matrix_dvd_natCard_GL_sum (m k R : Type*) [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] [Ring R] :
    Nat.card (Matrix m k R) ∣ Nat.card (GL (m ⊕ k) R) := by
  rw [← Nat.card_congr (Multiplicative.toAdd (α := Matrix m k R))]
  exact Subgroup.card_dvd_of_injective _ Matrix.upperBlockGLHom_injective

end TauCeti

namespace Function.Embedding

/-- Extending the matrix indices by the identity along `e` gives divisibility of the orders
of the corresponding products of general linear groups. This generalizes
`New.Data.card_GL_dvd_chosenGroupOrder` in lsernau/grh-lean (`72fead1`,
`grh/src/New/UpperBound/Objects/LiftChains.lean`). -/
theorem natCard_pi_GL_dvd {ι n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ↪ m) (R : ι → Type*) [∀ i, Ring (R i)] :
    Nat.card (∀ i, GL n (R i)) ∣ Nat.card (∀ i, GL m (R i)) := by
  exact Subgroup.card_dvd_of_injective (MonoidHom.piMap fun i ↦ e.extendGL (R i))
    (.piMap fun i ↦ e.extendGL_injective (R i))

end Function.Embedding

namespace Matrix

/-- The order of a general linear group over a finite field, as a power of the field order
times the proportion of invertible matrices. The latter is a finite q-Pochhammer product. -/
theorem natCast_natCard_GL_eq_pow_mul_qPochhammer {ι F K : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Field K] (hq : (Nat.card F : K) ≠ 0) :
    let q : K := Nat.card F
    let n := Fintype.card ι
    (Nat.card (GL ι F) : K) = q ^ (n * n) * TauCeti.qPochhammer q⁻¹ q⁻¹ n := by
  intro q n
  have : Finite F := Nat.finite_of_card_ne_zero fun h ↦ hq (by rw [h, Nat.cast_zero])
  let e : ι ≃ Fin n := Fintype.equivFin ι
  have hcard := Nat.card_congr (Matrix.GeneralLinearGroup.reindex F e).toEquiv
  let := Fintype.ofFinite F
  have hq' : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [hcard, Matrix.card_GL_field, Nat.cast_prod_pow_sub_pow hq',
    Fin.prod_univ_eq_prod_range (fun i ↦ (Fintype.card F : K) ^ n - (Fintype.card F : K) ^ i),
    ← Nat.card_eq_fintype_card]
  exact ((div_eq_iff (pow_ne_zero _ hq)).mp
    (TauCeti.prod_range_pow_sub_pow_div_pow hq n)).trans (mul_comm _ _)

/-- **The order of `GL n` along a surjective local homomorphism.** If `f : R →+* S` is surjective
and reflects units, then `|GL n R| = |ker f| ^ (n²) · |GL n S|`: this is the unit count of
`RingHom.natCard_units_eq_natCard_ker_mul` for the entrywise map on matrices. -/
theorem natCard_GL_eq_natCard_ker_pow_mul {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    Nat.card (GL n R) =
      Nat.card (RingHom.ker f) ^ (Fintype.card n * Fintype.card n) * Nat.card (GL n S) := by
  rw [← f.natCard_ker_mapMatrix]
  exact (f.mapMatrix (m := n)).natCard_units_eq_natCard_ker_mul fun M ↦
    ⟨of fun i j ↦ (hf (M i j)).choose, ext fun i j ↦ (hf (M i j)).choose_spec⟩

/-- The number of `(ι ⊕ κ) × ι` matrices over a ring whose top square block is invertible is the
number of invertible `ι × ι` matrices times the number of `κ × ι` matrices. -/
theorem natCard_isUnit_toRows₁ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    (L : Type*) [Semiring L] :
    Nat.card {Y : Matrix (ι ⊕ κ) ι L // IsUnit Y.toRows₁} =
      Nat.card (GL ι L) * Nat.card L ^ (Nat.card ι * Nat.card κ) := by
  -- a matrix with invertible top block is that block, as a unit, and its lower block
  rw [← card_matrix, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun Y ↦ (Y.property.unit, Y.val.toRows₂)
      invFun := fun p ↦ ⟨fromRows p.1 p.2, by simp⟩
      left_inv := fun Y ↦ Subtype.ext ?_
      right_inv := fun p ↦ Prod.ext (Units.ext ?_) ?_ } <;> simp

end Matrix
