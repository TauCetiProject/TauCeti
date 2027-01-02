/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Rat.Lemmas
import TauCeti.Data.Rat.NumDenDvd

/-!
# Analytic and formal Nahm data

A *Nahm sum* is the `q`-series
`f_{A,B,C}(τ) = ∑_{n ∈ ℕ^N} q^{Q(n)} / ((q)_{n_1} ⋯ (q)_{n_N})` attached to the quadratic exponent
`Q(n) = ½ nᵀ A n + B ⬝ᵥ n + C`. This file sets up the data such a sum is built from, in the two
flavours in which it is studied.

* An *analytic* datum consists of a positive definite matrix `A`, a vector `B` and a constant `C`.
  Over `ℝ` this is the input of the convergent sum on the upper half-plane; over `ℚ` it is a
  *rational* analytic datum, the input of the arithmetic statements, and `NahmDatum.toReal`
  interprets it as a real one.
* A *formal* datum is only a symmetric integral matrix, possibly singular or indefinite. It is the
  input of the formal Nahm series over `ℚ(q)`. A positive definite formal matrix gives a rational
  analytic datum with `B = 0` and `C = 0`, injectively (`FormalNahmDatum.toNahmDatum`).

Both kinds of data are stable under simultaneous permutation of the coordinates and under block
diagonal sums, and the quadratic exponent is compatible with both operations.

For rational data the file defines the two notions of period of `Q` used in the arithmetic
applications: a *denominator* `d > 0` makes `d Q` integer-valued on integer tuples, and a *strong
period* `D > 0` makes `Q` invariant modulo `ℤ` under coordinatewise congruence modulo `D`. Both
exist and are stable under positive multiples, permutations and block sums, and twice a
denominator is a strong period. A strong period need not be divisible by a denominator: for
`Q(n) = n² / 4` the least denominator is `4`, while `2` is a strong period.

## Main definitions

* `TauCeti.quadraticExponent A B C x`: the quadratic exponent `½ xᵀ A x + B ⬝ᵥ x + C`.
* `TauCeti.NahmDatum K ι`: an analytic Nahm datum over the ordered ring `K`.
* `TauCeti.FormalNahmDatum ι`: a formal Nahm datum, a symmetric integral matrix.
* `TauCeti.IsQuadraticDenominator A B C d`: `d` is a denominator of the quadratic exponent.
* `TauCeti.IsQuadraticStrongPeriod A B C D`: `D` is a strong period of the quadratic exponent.

## Main results

* `TauCeti.quadraticExponent_inv_two_smul_add_transpose`: the quadratic exponent only depends on
  the symmetric part of `A`.
* `TauCeti.quadraticExponent_smul_add`: the quadratic exponent on a residue class.
* `TauCeti.quadraticExponent_fromBlocks`: a block diagonal sum adds quadratic exponents.
* `TauCeti.exists_isQuadraticDenominator`: every rational quadratic exponent has a denominator.
* `TauCeti.IsQuadraticDenominator.isQuadraticStrongPeriod_two_mul`: twice a denominator is a
  strong period, for every rational matrix, symmetric or not.
* `TauCeti.IsQuadraticDenominator.intCast_num_mul_quadraticExponent`: for a denominator `d` and an
  integer tuple `n`, the number `d Q(n)` is equal to its numerator.
* `TauCeti.IsQuadraticDenominator.num_mul_quadraticExponent_modEq`: for odd `m`, the integer
  `d Q(n)` modulo `m` depends only on `n` modulo `m`.
* `TauCeti.IsQuadraticStrongPeriod.num_mul_quadraticExponent_modEq`: the numerator of `d Q(n)`
  modulo `d` depends only on `n` modulo a strong period.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, arXiv:1812.07690,
  §3 and Remark 3.2.
* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and
  Nahm's conjecture*, arXiv:1712.04887, §7.1.
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §1.6.
-/

public section

open Matrix

namespace TauCeti

variable {ι κ K : Type*}

/-! ### The quadratic exponent -/

section QuadraticExponent

variable [Fintype ι] [Fintype κ] [Field K]

/-- The quadratic exponent `Q(x) = ½ xᵀ A x + B ⬝ᵥ x + C` of a Nahm sum. Its values at integer
tuples are the exponents of `q` in the Nahm sum. The matrix `A` need not be symmetric; only its
symmetric part matters (`quadraticExponent_inv_two_smul_add_transpose`). -/
def quadraticExponent (A : Matrix ι ι K) (B : ι → K) (C : K) (x : ι → K) : K :=
  x ⬝ᵥ A *ᵥ x / 2 + B ⬝ᵥ x + C

variable (A : Matrix ι ι K) (B : ι → K) (C : K)

theorem quadraticExponent_def (x : ι → K) :
    quadraticExponent A B C x = x ⬝ᵥ A *ᵥ x / 2 + B ⬝ᵥ x + C :=
  (rfl)

@[simp]
theorem quadraticExponent_zero : quadraticExponent A B C 0 = C := by
  simp [quadraticExponent_def]

/-- Without coordinates the quadratic exponent is the constant `C`. -/
@[simp]
theorem quadraticExponent_of_isEmpty [IsEmpty ι] (x : ι → K) : quadraticExponent A B C x = C := by
  simp [quadraticExponent_def, dotProduct]

/-- The quadratic exponent of a sum: `Q(x + y) = Q(x) + Q(y) - C + ½ (xᵀ A y + yᵀ A x)`. -/
theorem quadraticExponent_add (x y : ι → K) :
    quadraticExponent A B C (x + y) =
      quadraticExponent A B C x + quadraticExponent A B C y - C +
        (x ⬝ᵥ A *ᵥ y + y ⬝ᵥ A *ᵥ x) / 2 := by
  simp only [quadraticExponent_def, mulVec_add, dotProduct_add, add_dotProduct]
  ring

/-- The quadratic exponent along a line: `Q(c x) = c² (xᵀ A x) / 2 + c (B ⬝ᵥ x) + C`. -/
theorem quadraticExponent_smul (c : K) (x : ι → K) :
    quadraticExponent A B C (c • x) = c ^ 2 * (x ⬝ᵥ A *ᵥ x) / 2 + c * (B ⬝ᵥ x) + C := by
  simp only [quadraticExponent_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

omit A in
/-- The quadratic exponent on a residue class: for a symmetric matrix `A`,
`Q(c x + y) = c² Q'(x) + Q(y)`, where `Q'` has the same matrix `A`, the linear part
`c⁻¹ (A y + B)` and the constant `0`. -/
theorem quadraticExponent_smul_add [NeZero (2 : K)] {A : Matrix ι ι K} (hA : A.IsSymm) (c : K)
    (x y : ι → K) :
    quadraticExponent A B C (c • x + y) =
      c ^ 2 * quadraticExponent A (c⁻¹ • (A *ᵥ y + B)) 0 x + quadraticExponent A B C y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h₁ : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := hA.dotProduct_mulVec_comm
  have h₂ : A *ᵥ y ⬝ᵥ x = x ⬝ᵥ A *ᵥ y := dotProduct_comm _ _
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  simp only [quadraticExponent_def, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, h₁, h₂]
  field_simp
  ring

/-- Scaling a quadratic exponent by `c` and subtracting `b` times the coordinate sum gives a
quadratic exponent again: `c Q(x) - b ∑ i, x i` is the quadratic exponent of `(c A, c B - b, c C)`.
-/
theorem mul_quadraticExponent_sub_mul_sum (c b : K) (x : ι → K) :
    c * quadraticExponent A B C x - b * ∑ i, x i =
      quadraticExponent (c • A) (c • B - fun _ ↦ b) (c * C) x := by
  rw [quadraticExponent_def, quadraticExponent_def, Matrix.smul_mulVec, dotProduct_smul,
    sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have : (fun _ : ι ↦ b) ⬝ᵥ x = b * ∑ i, x i := by simp [dotProduct, Finset.mul_sum]
  rw [this]
  ring

/-- Scaling `A`, `B` and `C` scales the quadratic exponent. -/
theorem quadraticExponent_smul_smul_mul (c : K) (x : ι → K) :
    quadraticExponent (c • A) (c • B) (c * C) x = c * quadraticExponent A B C x := by
  simpa [← Pi.zero_def] using (mul_quadraticExponent_sub_mul_sum A B C c 0 x).symm

/-- Transposing `A` does not change the quadratic exponent. -/
@[simp]
theorem quadraticExponent_transpose (x : ι → K) :
    quadraticExponent Aᵀ B C x = quadraticExponent A B C x := by
  simp [quadraticExponent_def, dotProduct_transpose_mulVec]

/-- The quadratic exponent only depends on the symmetric part `(A + Aᵀ) / 2` of `A`. -/
theorem quadraticExponent_inv_two_smul_add_transpose (x : ι → K) :
    quadraticExponent ((2 : K)⁻¹ • (A + Aᵀ)) B C x = quadraticExponent A B C x := by
  simp only [quadraticExponent_def, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
    dotProduct_transpose_mulVec, smul_eq_mul]
  rcases eq_or_ne (2 : K) 0 with h2 | h2
  · simp [div_eq_mul_inv, h2]
  · field_simp
    ring

/-- Simultaneous permutation of the coordinates of `A`, `B` and `x` does not change the quadratic
exponent. -/
theorem quadraticExponent_submatrix (e : κ ≃ ι) (x : ι → K) :
    quadraticExponent (A.submatrix e e) (B ∘ e) C (x ∘ e) = quadraticExponent A B C x := by
  simp only [quadraticExponent_def, submatrix_mulVec_equiv, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id, comp_equiv_dotProduct_comp_equiv]

/-- The quadratic exponent of a block diagonal sum is the sum of the two quadratic exponents. -/
theorem quadraticExponent_fromBlocks (A' : Matrix κ κ K) (B' : κ → K) (C' : K) (x : ι → K)
    (x' : κ → K) :
    quadraticExponent (fromBlocks A 0 0 A') (Sum.elim B B') (C + C') (Sum.elim x x') =
      quadraticExponent A B C x + quadraticExponent A' B' C' x' := by
  simp only [quadraticExponent_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim]
  ring

/-- The quadratic exponent commutes with ring homomorphisms between fields. -/
theorem quadraticExponent_map {L : Type*} [Field L] (f : K →+* L) (x : ι → K) :
    quadraticExponent (A.map f) (f ∘ B) (f C) (f ∘ x) = f (quadraticExponent A B C x) := by
  have hmv : A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := funext fun i ↦ (RingHom.map_mulVec f A x i).symm
  simp [quadraticExponent_def, hmv, RingHom.map_dotProduct, map_div₀, map_ofNat]

end QuadraticExponent

/-! ### Analytic Nahm data -/

/-- An *analytic Nahm datum* over an ordered ring `K`: a positive definite matrix `A`, a vector `B`
and a constant `C`, the data of the quadratic exponent `Q(n) = ½ nᵀ A n + B ⬝ᵥ n + C` of a Nahm
sum. Over `K = ℝ` this is an analytic datum; over `K = ℚ` it is a rational analytic datum, whose
real interpretation is `NahmDatum.toReal`. Over a ring with trivial star, such as `ℝ` or `ℚ`,
positive definiteness includes symmetry of `A` (`NahmDatum.isSymm`). -/
@[ext]
structure NahmDatum (K ι : Type*) [Ring K] [PartialOrder K] [StarRing K] where
  /-- The matrix of the quadratic part of the exponent. -/
  A : Matrix ι ι K
  /-- The linear part of the exponent. -/
  B : ι → K
  /-- The constant part of the exponent. -/
  C : K
  /-- The matrix `A` is positive definite. -/
  posDef : A.PosDef

namespace NahmDatum

section Ring

variable [Ring K] [PartialOrder K] [StarRing K]

/-- Over a ring with trivial star, the matrix of a Nahm datum is symmetric. -/
theorem isSymm [TrivialStar K] (D : NahmDatum K ι) : D.A.IsSymm :=
  D.posDef.isHermitian.isSymm

/-- Simultaneous permutation of the coordinates of a Nahm datum along `e : ι ≃ κ`. -/
@[expose, simps -fullyApplied]
def reindex (e : ι ≃ κ) (D : NahmDatum K ι) : NahmDatum K κ where
  A := Matrix.reindex e e D.A
  B := D.B ∘ e.symm
  C := D.C
  posDef := D.posDef.submatrix e.symm.injective

@[simp]
theorem reindex_refl (D : NahmDatum K ι) : D.reindex (Equiv.refl ι) = D := by
  ext <;> simp

theorem reindex_trans {ν : Type*} (e : ι ≃ κ) (e' : κ ≃ ν) (D : NahmDatum K ι) :
    D.reindex (e.trans e') = (D.reindex e).reindex e' := by
  ext <;> simp

/-- The block diagonal sum of two Nahm data, on the disjoint union of their coordinates: its
matrix is `fromBlocks D.A 0 0 D'.A` and its constant is `D.C + D'.C`. -/
@[expose, simps -fullyApplied]
def blockSum [AddLeftMono K] (D : NahmDatum K ι) (D' : NahmDatum K κ) : NahmDatum K (ι ⊕ κ) where
  A := fromBlocks D.A 0 0 D'.A
  B := Sum.elim D.B D'.B
  C := D.C + D'.C
  posDef := posDef_fromBlocks_zero₁₂_zero₂₁_iff.2 ⟨D.posDef, D'.posDef⟩

end Ring

section Field

variable [Fintype ι] [Fintype κ] [Field K] [PartialOrder K] [StarRing K]

theorem quadraticExponent_reindex (e : ι ≃ κ) (D : NahmDatum K ι) (x : ι → K) :
    quadraticExponent (D.reindex e).A (D.reindex e).B (D.reindex e).C (x ∘ e.symm) =
      quadraticExponent D.A D.B D.C x := by
  simpa using quadraticExponent_submatrix D.A D.B D.C e.symm x

theorem quadraticExponent_blockSum [AddLeftMono K] (D : NahmDatum K ι) (D' : NahmDatum K κ)
    (x : ι → K) (x' : κ → K) :
    quadraticExponent (D.blockSum D').A (D.blockSum D').B (D.blockSum D').C (Sum.elim x x') =
      quadraticExponent D.A D.B D.C x + quadraticExponent D'.A D'.B D'.C x' :=
  quadraticExponent_fromBlocks ..

end Field

section toReal

/-- The real analytic datum underlying a rational analytic datum. -/
@[expose, simps -fullyApplied]
noncomputable def toReal (D : NahmDatum ℚ ι) : NahmDatum ℝ ι where
  A := D.A.map (↑)
  B := (↑) ∘ D.B
  C := D.C
  posDef := Matrix.posDef_map_ratCast_iff.2 D.posDef

theorem toReal_injective :
    Function.Injective (toReal : NahmDatum ℚ ι → NahmDatum ℝ ι) := by
  intro D D' h
  have hA := congrArg NahmDatum.A h
  have hB := congrArg NahmDatum.B h
  have hC := congrArg NahmDatum.C h
  simp only [toReal_A, toReal_C, Rat.cast_inj] at hA hC
  ext i j
  · simpa using congrFun (congrFun hA i) j
  · simpa using congrFun hB i
  · exact hC

@[simp]
theorem toReal_inj {D D' : NahmDatum ℚ ι} : D.toReal = D'.toReal ↔ D = D' :=
  toReal_injective.eq_iff

theorem quadraticExponent_toReal [Fintype ι] (D : NahmDatum ℚ ι) (x : ι → ℚ) :
    quadraticExponent D.toReal.A D.toReal.B D.toReal.C (Rat.cast ∘ x : ι → ℝ) =
      ((quadraticExponent D.A D.B D.C x : ℚ) : ℝ) :=
  quadraticExponent_map D.A D.B D.C (Rat.castHom ℝ) x

theorem toReal_reindex (e : ι ≃ κ) (D : NahmDatum ℚ ι) :
    (D.reindex e).toReal = D.toReal.reindex e := by
  ext <;> simp

theorem toReal_blockSum (D : NahmDatum ℚ ι) (D' : NahmDatum ℚ κ) :
    (D.blockSum D').toReal = D.toReal.blockSum D'.toReal := by
  ext (i | i) (j | j) <;> simp

end toReal

end NahmDatum

/-! ### Formal Nahm data -/

/-- A *formal Nahm datum*: a symmetric integral matrix `A`, the input of the formal Nahm series
over `ℚ(q)`. Negative entries and singular matrices are allowed; a positive definite formal
matrix gives a rational analytic datum by `FormalNahmDatum.toNahmDatum`. -/
@[ext]
structure FormalNahmDatum (ι : Type*) where
  /-- The integral matrix of the formal datum. -/
  A : Matrix ι ι ℤ
  /-- The matrix `A` is symmetric. -/
  isSymm : A.IsSymm

namespace FormalNahmDatum

/-- Simultaneous permutation of the coordinates of a formal Nahm datum along `e : ι ≃ κ`. -/
@[expose, simps -fullyApplied]
def reindex (e : ι ≃ κ) (F : FormalNahmDatum ι) : FormalNahmDatum κ where
  A := Matrix.reindex e e F.A
  isSymm := F.isSymm.submatrix e.symm

@[simp]
theorem reindex_refl (F : FormalNahmDatum ι) : F.reindex (Equiv.refl ι) = F := by
  ext; simp

theorem reindex_trans {ν : Type*} (e : ι ≃ κ) (e' : κ ≃ ν) (F : FormalNahmDatum ι) :
    F.reindex (e.trans e') = (F.reindex e).reindex e' := by
  ext; simp

/-- The block diagonal sum of two formal Nahm data, with matrix `fromBlocks F.A 0 0 F'.A`. -/
@[expose, simps -fullyApplied]
def blockSum (F : FormalNahmDatum ι) (F' : FormalNahmDatum κ) : FormalNahmDatum (ι ⊕ κ) where
  A := fromBlocks F.A 0 0 F'.A
  isSymm := F.isSymm.fromBlocks (by simp) F'.isSymm

/-- The rational analytic datum with matrix `F.A` and `B = 0`, `C = 0` attached to a positive
definite formal Nahm datum. There is no such datum for a matrix that is not positive definite. -/
@[expose, simps -fullyApplied]
def toNahmDatum (F : FormalNahmDatum ι) (hF : F.A.PosDef) : NahmDatum ℚ ι where
  A := F.A.map (↑)
  B := 0
  C := 0
  posDef := Matrix.posDef_map_intCast_iff.2 hF

/-- Passing from positive definite formal data to analytic data is injective. -/
@[simp]
theorem toNahmDatum_inj {F G : FormalNahmDatum ι} (hF : F.A.PosDef) (hG : G.A.PosDef) :
    F.toNahmDatum hF = G.toNahmDatum hG ↔ F = G := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  ext i j
  simpa using congrFun (congrFun (congrArg NahmDatum.A h) i) j

theorem toNahmDatum_reindex (e : ι ≃ κ) (F : FormalNahmDatum ι) (hF : F.A.PosDef)
    (hF' : (F.reindex e).A.PosDef) :
    (F.reindex e).toNahmDatum hF' = (F.toNahmDatum hF).reindex e := by
  ext <;> simp

theorem toNahmDatum_blockSum (F : FormalNahmDatum ι) (F' : FormalNahmDatum κ)
    (hF : F.A.PosDef) (hF' : F'.A.PosDef) (h : (F.blockSum F').A.PosDef) :
    (F.blockSum F').toNahmDatum h = (F.toNahmDatum hF).blockSum (F'.toNahmDatum hF') := by
  ext (i | i) (j | j) <;> simp

end FormalNahmDatum

/-! ### Denominators and strong periods of rational quadratic exponents -/

section Rational

variable [Fintype ι] [Fintype κ]

/-- `d` is a *denominator* of the rational quadratic exponent `Q = quadraticExponent A B C`:
`d > 0` and `d Q(n)` is an integer for every integer tuple `n`. Denominators need not be minimal,
and the matrix `A` need not be symmetric. -/
structure IsQuadraticDenominator (A : Matrix ι ι ℚ) (B : ι → ℚ) (C : ℚ) (d : ℕ) : Prop where
  /-- A denominator is positive. -/
  pos : 0 < d
  /-- `d Q(n)` is an integer for every integer tuple `n`. -/
  exists_intCast_eq (n : ι → ℤ) : ∃ k : ℤ, (k : ℚ) = d * quadraticExponent A B C (Int.cast ∘ n)

/-- `D` is a *strong period* of the rational quadratic exponent `Q = quadraticExponent A B C`:
`D > 0` and `Q(n + D u) - Q(n)` is an integer for all integer tuples `n` and `u`, so that `Q`
modulo `ℤ` only depends on `n` modulo `D`. A strong period need not be divisible by a
denominator. -/
structure IsQuadraticStrongPeriod (A : Matrix ι ι ℚ) (B : ι → ℚ) (C : ℚ) (D : ℕ) : Prop where
  /-- A strong period is positive. -/
  pos : 0 < D
  /-- `Q(n + D u) - Q(n)` is an integer for all integer tuples `n` and `u`. -/
  exists_intCast_eq (n u : ι → ℤ) : ∃ k : ℤ,
    (k : ℚ) = quadraticExponent A B C (Int.cast ∘ (n + D • u)) -
      quadraticExponent A B C (Int.cast ∘ n)

variable {A : Matrix ι ι ℚ} {B : ι → ℚ} {C : ℚ} {d D : ℕ}

/-- If `q.den ∣ m`, then `m q` is an integer. -/
private theorem natCast_mul_mem_bot_of_den_dvd {q : ℚ} {m : ℕ} (h : q.den ∣ m) :
    (m : ℚ) * q ∈ (⊥ : Subring ℚ) := by
  obtain ⟨z, hz⟩ := (Rat.den_dvd_iff_exists_mul_intCast_eq q m).1 (Int.natCast_dvd_natCast.2 h)
  exact Subring.mem_bot.2 ⟨z, by rw [← hz]; push_cast; ring⟩

/-- `quadraticExponent_submatrix` at an integer tuple. -/
private theorem quadraticExponent_submatrix_intCast (e : κ ≃ ι) (v : ι → ℤ) :
    quadraticExponent (A.submatrix e e) (B ∘ e) C (Int.cast ∘ v ∘ e) =
      quadraticExponent A B C (Int.cast ∘ v) := by
  rw [← Function.comp_assoc, quadraticExponent_submatrix]

/-- `quadraticExponent_fromBlocks` at an integer tuple on `ι ⊕ κ`. -/
private theorem quadraticExponent_fromBlocks_intCast (A' : Matrix κ κ ℚ) (B' : κ → ℚ) (C' : ℚ)
    (v : ι ⊕ κ → ℤ) :
    quadraticExponent (fromBlocks A 0 0 A') (Sum.elim B B') (C + C') (Int.cast ∘ v) =
      quadraticExponent A B C (Int.cast ∘ v ∘ Sum.inl) +
        quadraticExponent A' B' C' (Int.cast ∘ v ∘ Sum.inr) := by
  rw [← quadraticExponent_fromBlocks, ← Function.comp_assoc, ← Function.comp_assoc,
    Sum.elim_comp_inl_inr]

/-- Every rational quadratic exponent has a denominator. -/
theorem exists_isQuadraticDenominator (A : Matrix ι ι ℚ) (B : ι → ℚ) (C : ℚ) :
    ∃ d, IsQuadraticDenominator A B C d := by
  -- `2 m` is a denominator, where `m` is the product of the denominators of all the entries.
  set m : ℕ := (∏ i, ∏ j, (A i j).den) * (∏ i, (B i).den) * C.den with hm
  have hdvdA (i j : ι) : (A i j).den ∣ m := by
    have := (Finset.dvd_prod_of_mem (fun j ↦ (A i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i ↦ ∏ j, (A i j).den) (Finset.mem_univ i))
    exact this.trans ⟨(∏ i, (B i).den) * C.den, by rw [hm]; ring⟩
  have hdvdB (i : ι) : (B i).den ∣ 2 * m := by
    have := Finset.dvd_prod_of_mem (fun i ↦ (B i).den) (Finset.mem_univ i)
    exact this.trans ⟨2 * (∏ i, ∏ j, (A i j).den) * C.den, by rw [hm]; ring⟩
  have hdvdC : C.den ∣ 2 * m := ⟨2 * (∏ i, ∏ j, (A i j).den) * ∏ i, (B i).den, by rw [hm]; ring⟩
  refine ⟨2 * m, ⟨by positivity, fun n ↦ Subring.mem_bot.1 ?_⟩⟩
  have hsplit : ((2 * m : ℕ) : ℚ) * quadraticExponent A B C (Int.cast ∘ n) =
      ∑ i, ∑ j, (n i : ℚ) * (n j : ℚ) * ((m : ℚ) * A i j) +
        ∑ i, (n i : ℚ) * (((2 * m : ℕ) : ℚ) * B i) + ((2 * m : ℕ) : ℚ) * C := by
    rw [quadraticExponent_def, mul_add, mul_add]
    congr 1
    congr 1
    · rw [show ∀ X : ℚ, ((2 * m : ℕ) : ℚ) * (X / 2) = m * X from fun X ↦ by push_cast; ring]
      simp only [dotProduct, mulVec, Function.comp_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [dotProduct, Function.comp_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  refine add_mem (add_mem ?_ ?_) (natCast_mul_mem_bot_of_den_dvd hdvdC)
  · refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
    exact mul_mem (mul_mem (Subring.mem_bot.2 ⟨n i, rfl⟩) (Subring.mem_bot.2 ⟨n j, rfl⟩))
      (natCast_mul_mem_bot_of_den_dvd (hdvdA i j))
  · refine sum_mem fun i _ ↦ ?_
    exact mul_mem (Subring.mem_bot.2 ⟨n i, rfl⟩) (natCast_mul_mem_bot_of_den_dvd (hdvdB i))

namespace IsQuadraticDenominator

/-- A positive multiple of a denominator is a denominator. -/
theorem of_dvd (h : IsQuadraticDenominator A B C d) {d' : ℕ} (hdd' : d ∣ d') (hd' : 0 < d') :
    IsQuadraticDenominator A B C d' := by
  obtain ⟨t, rfl⟩ := hdd'
  refine ⟨hd', fun n ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.exists_intCast_eq n
  exact ⟨t * k, by push_cast; rw [hk]; ring⟩

/-- If `d` is a denominator of `Q` and `m > 0`, then `m d` is a denominator of `(a / m) Q` for every
integer `a`. -/
theorem intCast_div_smul (h : IsQuadraticDenominator A B C d) (a : ℤ) {m : ℕ} (hm : 0 < m) :
    IsQuadraticDenominator ((a / m : ℚ) • A) ((a / m : ℚ) • B) (a / m * C) (m * d) := by
  refine ⟨Nat.mul_pos hm h.pos, fun n ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.exists_intCast_eq n
  refine ⟨a * k, ?_⟩
  rw [quadraticExponent_smul_smul_mul]
  push_cast
  rw [hk]
  field_simp

/-- If `d` is a denominator of `Q`, then `d (Q(n + t u) - Q(n))` is an integer-valued polynomial
in the integer `t`: it is `t p + t (t - 1) / 2 q` for integers `p` and `q` which do not depend on
`t`. -/
theorem exists_mul_quadraticExponent_add_smul_sub_eq (h : IsQuadraticDenominator A B C d)
    (n u : ι → ℤ) : ∃ p q : ℤ, ∀ t : ℤ,
      (d : ℚ) * (quadraticExponent A B C (Int.cast ∘ (n + t • u)) -
        quadraticExponent A B C (Int.cast ∘ n)) = t * p + t * (t - 1) / 2 * q := by
  -- `p` and `q` are the first and the second difference at `t = 0`.
  obtain ⟨k₀, hk₀⟩ := h.exists_intCast_eq n
  obtain ⟨k₁, hk₁⟩ := h.exists_intCast_eq (n + (1 : ℤ) • u)
  obtain ⟨k₂, hk₂⟩ := h.exists_intCast_eq (n + (2 : ℤ) • u)
  refine ⟨k₁ - k₀, k₂ - 2 * k₁ + k₀, fun t ↦ ?_⟩
  have hcast (t : ℤ) : (Int.cast ∘ (n + t • u) : ι → ℚ) =
      Int.cast ∘ n + (t : ℚ) • (Int.cast ∘ u) := by
    ext i; simp
  rw [hcast, quadraticExponent_add, quadraticExponent_smul] at hk₁ hk₂
  rw [hcast, quadraticExponent_add, quadraticExponent_smul]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hk₁ hk₂ ⊢
  push_cast at hk₁ hk₂ ⊢
  rw [hk₀, hk₁, hk₂]
  ring

/-- Twice a denominator is a strong period. This holds for every rational matrix, symmetric or
not. -/
theorem isQuadraticStrongPeriod_two_mul (h : IsQuadraticDenominator A B C d) :
    IsQuadraticStrongPeriod A B C (2 * d) := by
  refine ⟨by have := h.pos; omega, fun n u ↦ ?_⟩
  obtain ⟨p, q, hpq⟩ := h.exists_mul_quadraticExponent_add_smul_sub_eq n u
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
  refine ⟨2 * p + (2 * d - 1) * q, mul_left_cancel₀ hd ?_⟩
  rw [← natCast_zsmul, hpq]
  push_cast
  ring

/-- Simultaneous permutation of the coordinates preserves denominators. -/
theorem submatrix_iff (e : κ ≃ ι) :
    IsQuadraticDenominator (A.submatrix e e) (B ∘ e) C d ↔ IsQuadraticDenominator A B C d := by
  refine ⟨fun h ↦ ⟨h.pos, fun n ↦ ?_⟩, fun h ↦ ⟨h.pos, fun n ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := h.exists_intCast_eq (n ∘ e)
    rw [quadraticExponent_submatrix_intCast] at hk
    exact ⟨k, hk⟩
  · obtain ⟨k, hk⟩ := h.exists_intCast_eq (n ∘ e.symm)
    have hn : n = (n ∘ e.symm) ∘ e := by ext; simp
    rw [hn, quadraticExponent_submatrix_intCast]
    exact ⟨k, hk⟩

/-- A common denominator of two quadratic exponents is a denominator of their block diagonal
sum. -/
theorem fromBlocks {A' : Matrix κ κ ℚ} {B' : κ → ℚ} {C' : ℚ} (h : IsQuadraticDenominator A B C d)
    (h' : IsQuadraticDenominator A' B' C' d) :
    IsQuadraticDenominator (fromBlocks A 0 0 A') (Sum.elim B B') (C + C') d := by
  refine ⟨h.pos, fun n ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.exists_intCast_eq (n ∘ Sum.inl)
  obtain ⟨k', hk'⟩ := h'.exists_intCast_eq (n ∘ Sum.inr)
  refine ⟨k + k', ?_⟩
  rw [quadraticExponent_fromBlocks_intCast]
  push_cast
  linear_combination hk + hk'

/-- If `d` is a denominator of `Q`, then the rational number `d Q(n)` is equal to its numerator. -/
theorem intCast_num_mul_quadraticExponent (h : IsQuadraticDenominator A B C d) (n : ι → ℤ) :
    ((d * quadraticExponent A B C (Int.cast ∘ n)).num : ℚ) =
      d * quadraticExponent A B C (Int.cast ∘ n) := by
  obtain ⟨k, hk⟩ := h.exists_intCast_eq n
  rw [← hk, Rat.num_intCast]

/-- The denominator of the rational number `Q(n)` divides every denominator of `Q`. -/
theorem den_quadraticExponent_dvd (h : IsQuadraticDenominator A B C d) (n : ι → ℤ) :
    (quadraticExponent A B C (Int.cast ∘ n)).den ∣ d := by
  obtain ⟨k, hk⟩ := h.exists_intCast_eq n
  refine Int.natCast_dvd_natCast.1 ((Rat.den_dvd_iff_exists_mul_intCast_eq _ d).2 ⟨k, ?_⟩)
  rw [hk, mul_comm]
  push_cast
  ring

/-- If `d` is a denominator of `Q` and `m` is odd, then the integer `d Q(n)` modulo `m` depends only
on `n` modulo `m`. For even `m` this fails: take `Q(n) = n (n + 1) / 2`, `d = 1` and `m = 2`. -/
theorem num_mul_quadraticExponent_modEq (h : IsQuadraticDenominator A B C d) {m : ℕ} (hm : Odd m)
    {n n' : ι → ℤ} (hn : ∀ i, n i ≡ n' i [ZMOD m]) :
    (d * quadraticExponent A B C (Int.cast ∘ n)).num ≡
      (d * quadraticExponent A B C (Int.cast ∘ n')).num [ZMOD m] := by
  choose u hu using fun i ↦ (hn i).dvd
  obtain rfl : n' = n + (m : ℤ) • u := funext fun i ↦ by simp [← hu]
  obtain ⟨p, q, hpq⟩ := h.exists_mul_quadraticExponent_add_smul_sub_eq n u
  obtain ⟨j, hj⟩ := hm
  refine Int.modEq_iff_dvd.2 ⟨p + j * q, ?_⟩
  have key := hpq m
  rw [mul_sub, ← h.intCast_num_mul_quadraticExponent n,
    ← h.intCast_num_mul_quadraticExponent (n + (m : ℤ) • u)] at key
  have hj' : (m : ℚ) = 2 * j + 1 := by exact_mod_cast hj
  refine Int.cast_injective (α := ℚ) ?_
  push_cast at key ⊢
  linear_combination key + (m : ℚ) * q / 2 * hj'

end IsQuadraticDenominator

/-- Every rational quadratic exponent has a strong period. -/
theorem exists_isQuadraticStrongPeriod (A : Matrix ι ι ℚ) (B : ι → ℚ) (C : ℚ) :
    ∃ D, IsQuadraticStrongPeriod A B C D :=
  let ⟨_, h⟩ := exists_isQuadraticDenominator A B C
  ⟨_, h.isQuadraticStrongPeriod_two_mul⟩

/-- If `D` is a strong period of `Q`, then for every natural number `d` the numerator of `d Q(n)`
modulo `d` depends only on `n` modulo `D`. If `d` is a denominator, then this numerator is `d Q(n)`
(`TauCeti.IsQuadraticDenominator.intCast_num_mul_quadraticExponent`). -/
theorem IsQuadraticStrongPeriod.num_mul_quadraticExponent_modEq
    (h : IsQuadraticStrongPeriod A B C D) (d : ℕ) {n n' : ι → ℤ} (hn : ∀ i, n i ≡ n' i [ZMOD D]) :
    (d * quadraticExponent A B C (Int.cast ∘ n)).num ≡
      (d * quadraticExponent A B C (Int.cast ∘ n')).num [ZMOD d] := by
  choose u hu using fun i ↦ (hn i).dvd
  obtain rfl : n' = n + D • u := funext fun i ↦ by simp [← hu]
  obtain ⟨k, hk⟩ := h.exists_intCast_eq n u
  set x := (d : ℚ) * quadraticExponent A B C (Int.cast ∘ n)
  have hx : (d : ℚ) * quadraticExponent A B C (Int.cast ∘ (n + D • u)) = x + (d * k : ℤ) := by
    push_cast
    rw [hk]
    ring
  rw [hx, Rat.add_intCast_num]
  exact Int.modEq_iff_dvd.2 ⟨k * x.den, by ring⟩

/-- The constant `C` does not affect the strong-period condition. -/
theorem isQuadraticStrongPeriod_congr_const (C' : ℚ) :
    IsQuadraticStrongPeriod A B C D ↔ IsQuadraticStrongPeriod A B C' D := by
  have key (C₁ C₂ : ℚ) (x y : ι → ℚ) :
      quadraticExponent A B C₁ x - quadraticExponent A B C₁ y =
        quadraticExponent A B C₂ x - quadraticExponent A B C₂ y := by
    simp only [quadraticExponent_def]; ring
  exact ⟨fun h ↦ ⟨h.pos, fun n u ↦ by simpa only [key C C'] using h.exists_intCast_eq n u⟩,
    fun h ↦ ⟨h.pos, fun n u ↦ by simpa only [key C' C] using h.exists_intCast_eq n u⟩⟩

namespace IsQuadraticStrongPeriod

/-- A positive multiple of a strong period is a strong period. -/
theorem of_dvd (h : IsQuadraticStrongPeriod A B C D) {D' : ℕ} (hDD' : D ∣ D') (hD' : 0 < D') :
    IsQuadraticStrongPeriod A B C D' := by
  obtain ⟨t, rfl⟩ := hDD'
  refine ⟨hD', fun n u ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.exists_intCast_eq n (t • u)
  exact ⟨k, by rw [hk, mul_smul]⟩

/-- Simultaneous permutation of the coordinates preserves strong periods. -/
theorem submatrix_iff (e : κ ≃ ι) :
    IsQuadraticStrongPeriod (A.submatrix e e) (B ∘ e) C D ↔ IsQuadraticStrongPeriod A B C D := by
  refine ⟨fun h ↦ ⟨h.pos, fun n u ↦ ?_⟩, fun h ↦ ⟨h.pos, fun n u ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := h.exists_intCast_eq (n ∘ e) (u ∘ e)
    have hnu : n ∘ e + D • u ∘ e = (n + D • u) ∘ e := by rw [Pi.add_comp, Pi.smul_comp]
    rw [hnu, quadraticExponent_submatrix_intCast, quadraticExponent_submatrix_intCast] at hk
    exact ⟨k, hk⟩
  · obtain ⟨k, hk⟩ := h.exists_intCast_eq (n ∘ e.symm) (u ∘ e.symm)
    have hnu : n ∘ e.symm + D • u ∘ e.symm = (n + D • u) ∘ e.symm := by
      rw [Pi.add_comp, Pi.smul_comp]
    have hv (v : κ → ℤ) : v = (v ∘ e.symm) ∘ e := by ext; simp
    rw [hnu, ← quadraticExponent_submatrix_intCast e, ← quadraticExponent_submatrix_intCast e,
      ← hv, ← hv] at hk
    exact ⟨k, hk⟩

/-- A common strong period of two quadratic exponents is a strong period of their block diagonal
sum. -/
theorem fromBlocks {A' : Matrix κ κ ℚ} {B' : κ → ℚ} {C' : ℚ} (h : IsQuadraticStrongPeriod A B C D)
    (h' : IsQuadraticStrongPeriod A' B' C' D) :
    IsQuadraticStrongPeriod (fromBlocks A 0 0 A') (Sum.elim B B') (C + C') D := by
  refine ⟨h.pos, fun n u ↦ ?_⟩
  obtain ⟨k, hk⟩ := h.exists_intCast_eq (n ∘ Sum.inl) (u ∘ Sum.inl)
  obtain ⟨k', hk'⟩ := h'.exists_intCast_eq (n ∘ Sum.inr) (u ∘ Sum.inr)
  refine ⟨k + k', ?_⟩
  rw [quadraticExponent_fromBlocks_intCast, quadraticExponent_fromBlocks_intCast, Pi.add_comp,
    Pi.smul_comp, Pi.add_comp, Pi.smul_comp]
  push_cast
  linear_combination hk + hk'

end IsQuadraticStrongPeriod

/-! For `Q(n) = n² / 4` on one coordinate, `2` is a strong period, since
`Q(n + 2 u) - Q(n) = n u + u²`, but not a denominator, since `2 Q(1) = 1 / 2`; the least
denominator is `4`. -/

example : IsQuadraticStrongPeriod !![(1 / 2 : ℚ)] 0 0 2 :=
  ⟨two_pos, fun n u ↦ ⟨n 0 * u 0 + u 0 ^ 2, by
    norm_num [quadraticExponent_def, dotProduct, mulVec]
    ring⟩⟩

example : ¬ IsQuadraticDenominator !![(1 / 2 : ℚ)] 0 0 2 := by
  intro h
  obtain ⟨k, hk⟩ := h.exists_intCast_eq 1
  have hQ : quadraticExponent !![(1 / 2 : ℚ)] 0 0 (Int.cast ∘ (1 : Fin 1 → ℤ)) = 1 / 4 := by
    norm_num [quadraticExponent_def, dotProduct, mulVec]
  have hk2 : ((k * 2 : ℤ) : ℚ) = 1 := by
    rw [hQ] at hk
    push_cast
    linear_combination 2 * hk
  have hk2' : k * 2 = 1 := by exact_mod_cast hk2
  omega

end Rational

end TauCeti
