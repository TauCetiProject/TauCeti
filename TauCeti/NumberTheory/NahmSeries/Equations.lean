/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Analysis.SpecialFunctions.Pow.PositiveRootLift.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# Nahm equations and the Nahm discriminant

For a square matrix `A` indexed by a finite type `ι`, the *Nahm equations* are
`1 - x i = ∏ j, x j ^ A i j`. They come in two forms.

* The *unsigned* equations `TauCeti.NahmEq A x` are for a real matrix `A` and a point `x` of the
  open unit cube `(0, 1) ^ ι`, with real powers. By a lemma of Vlasenko and Zwegers, for positive
  definite `A` they have exactly one solution (`TauCeti.existsUnique_nahmEq`, in
  `TauCeti.NumberTheory.NahmSeries.PositiveSolution`); its Bloch class and dilogarithm value
  control the asymptotics of the Nahm sum `∑ₙ q ^ (nᵀ A n / 2 + B n + C) / ((q)_{n₁} ⋯ (q)_{n_N})`.
  In logarithmic form the equations read `log (1 - x) = A (log x)`
  (`TauCeti.nahmEq_iff_log_one_sub_eq`).
* The *signed* equations `TauCeti.SignedNahmEq A ε z` are for an integral matrix `A`, a vector of
  signs `ε : ι → ℤˣ` and a point `z` with unit coordinates in any commutative ring:
  `1 - z i = ε i * ∏ j, z j ^ A i j`. Coordinates are units, so negative exponents make sense.
  The formal Nahm series of `A` uses the signs `TauCeti.nahmSign A i = (-1) ^ A i i`.

The *Nahm discriminant* `δ_A(z) = (∏ j, z j ^ (-A j j)) * det (diag (1 - z) * A + diag z)` is
`TauCeti.nahmDiscriminant`; a solution is nondegenerate when `δ_A(z)` is a unit, and such
solutions are bundled as `TauCeti.NondegenerateNahmSolution`, functorial in the coefficient ring.
On the open unit cube `δ_A(x)` factors through the matrix `H = A + diag (x / (1 - x))`
(`TauCeti.nahmHessian`), which is positive definite when `A` is. Consequently the positive real
solution of the unsigned equations of a positive definite integral matrix is nondegenerate.

## Main definitions

* `TauCeti.NahmEq`: the unsigned Nahm equations on the open unit cube.
* `TauCeti.SignedNahmEq`: the signed Nahm equations on unit coordinates.
* `TauCeti.nahmSign`: the formal sign vector `(-1) ^ A i i`.
* `TauCeti.nahmDiscriminant`: the Nahm discriminant of unit coordinates.
* `TauCeti.nahmHessian`: the matrix `A + diag (x / (1 - x))`.
* `TauCeti.NondegenerateNahmSolution`: a signed solution with unit discriminant.

## Main results

* `TauCeti.nahmEq_reindex_iff`, `TauCeti.signedNahmEq_reindex_iff`,
  `TauCeti.nahmDiscriminant_reindex`, `TauCeti.nahmHessian_reindex`: covariance under permutations
  of the coordinates.
* `TauCeti.nahmEq_fromBlocks_iff`: the unsigned equations of a block sum are those of the blocks.
* `TauCeti.nahmHessian_fromBlocks`: the matrix `H` of a block matrix.
* `TauCeti.nahmDiscriminant_fromBlocks_zero₂₁`: the discriminant of a block triangular matrix is the
  product of the discriminants of the diagonal blocks.
* `TauCeti.nahmEq_iff_log_one_sub_eq`: the unsigned equations in logarithmic form, and
  `TauCeti.nahmEq_exp_neg_iff`: the same for `x = exp (-s)`.
* `TauCeti.NahmEq.one_sub_pow_eq`: if `M = d A` is integral, a solution satisfies
  `(1 - x i) ^ d = ∏ j, x j ^ M i j`, with integer powers.
* `TauCeti.NahmEq.one_sub_positiveRootLift_pow_eq`: if `M = d A` is integral with `d ≠ 0`, the
  positive root lift `y` of a solution solves the coherent equations
  `1 - y i ^ d = ∏ j, y j ^ M i j`, with integer powers.
* `TauCeti.SignedNahmEq.map`, `TauCeti.nahmDiscriminant_map`: naturality in ring homomorphisms.
* `TauCeti.NondegenerateNahmSolution.map_injective`: injective ring maps distinguish solutions.
* `TauCeti.SignedNahmEq.isUnit_one_sub`: each `1 - z i` of a signed solution is a unit.
* `TauCeti.nahmEq_map_intCast_iff`: for an integral matrix the unsigned equations are the signed
  equations with all signs `1`, on the open unit cube.
* `TauCeti.signedNahmEq_nahmSign_iff`: for even diagonal entries the formal signs are all `1`.
* `TauCeti.nahmDiscriminant_eq_mul_det_nahmHessian`, `TauCeti.posDef_nahmHessian`,
  `TauCeti.nahmDiscriminant_pos`: the discriminant on the open unit cube is a positive multiple
  of `det H`, and is positive for a positive definite integral matrix.
* `TauCeti.posDef_nahmHessian_of_posSemidef`: on the open unit cube `H` is positive definite
  already for positive semidefinite `A`.
* `TauCeti.NahmEq.toNondegenerateNahmSolution`: a solution of the unsigned equations of a
  positive definite integral matrix is a nondegenerate signed solution.

The file closes with the rank-one examples: `x = 1 / 2` for `A = 1`, the golden solution
`x = φ⁻¹` for `A = 2` with `δ = φ + 2`, the solution `x = 1 - φ⁻¹ = φ⁻²` for `A = 1 / 2`, and
solutions over `ZMod 5` that distinguish the signed from the unsigned equations and show that a
solution can be degenerate.

## References

* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  Conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.1.
* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §1.6, equations (34), (36), (41).
* M. Vlasenko, S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), Lemma 2.1.
-/

public section

open Matrix

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The unsigned equations -/

/-- The unsigned Nahm equations `1 - x i = ∏ j, x j ^ A i j` for a real matrix `A`, on the open
unit cube `0 < x i < 1`, with real powers. -/
def NahmEq (A : Matrix ι ι ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, 0 < x i ∧ x i < 1) ∧ ∀ i, 1 - x i = ∏ j, x j ^ A i j

theorem nahmEq_iff {A : Matrix ι ι ℝ} {x : ι → ℝ} :
    NahmEq A x ↔ (∀ i, 0 < x i ∧ x i < 1) ∧ ∀ i, 1 - x i = ∏ j, x j ^ A i j :=
  Iff.rfl

namespace NahmEq

variable {A : Matrix ι ι ℝ} {x : ι → ℝ}

theorem pos (h : NahmEq A x) (i : ι) : 0 < x i :=
  (h.1 i).1

theorem lt_one (h : NahmEq A x) (i : ι) : x i < 1 :=
  (h.1 i).2

theorem one_sub_eq (h : NahmEq A x) (i : ι) : 1 - x i = ∏ j, x j ^ A i j :=
  h.2 i

end NahmEq

/-- The unsigned Nahm equations are covariant under a simultaneous permutation of the rows and
columns of `A` and of the coordinates of `x`. -/
theorem nahmEq_reindex_iff (e : ι ≃ κ) {A : Matrix ι ι ℝ} {x : ι → ℝ} :
    NahmEq (A.submatrix e.symm e.symm) (x ∘ e.symm) ↔ NahmEq A x := by
  have hprod (i : ι) : ∏ j, x (e.symm j) ^ A i (e.symm j) = ∏ j, x j ^ A i j :=
    e.symm.prod_comp fun j ↦ x j ^ A i j
  simp only [nahmEq_iff, Function.comp_apply, submatrix_apply, hprod]
  exact and_congr (e.symm.forall_congr_right (q := fun i ↦ 0 < x i ∧ x i < 1))
    (e.symm.forall_congr_right (q := fun i ↦ 1 - x i = ∏ j, x j ^ A i j))

/-- The unsigned Nahm equations of a block sum are the unsigned Nahm equations of the blocks. -/
theorem nahmEq_fromBlocks_iff {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} {x : ι ⊕ κ → ℝ} :
    NahmEq (fromBlocks A 0 0 D) x ↔ NahmEq A (x ∘ Sum.inl) ∧ NahmEq D (x ∘ Sum.inr) := by
  simp [nahmEq_iff, Fintype.prod_sum_type, and_and_and_comm]

/-- With no coordinates the unsigned Nahm equations hold vacuously. -/
@[simp]
theorem nahmEq_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : NahmEq A x :=
  ⟨isEmptyElim, isEmptyElim⟩

/-- **The logarithmic form of the unsigned Nahm equations.** On the open unit cube the equations
`1 - x i = ∏ j, x j ^ A i j` are equivalent to `log (1 - x i) = ∑ j, A i j * log (x j)`, a linear
relation between the vectors `log (1 - x)` and `log x`. -/
theorem nahmEq_iff_log_one_sub_eq {A : Matrix ι ι ℝ} {x : ι → ℝ} :
    NahmEq A x ↔ (∀ i, 0 < x i ∧ x i < 1) ∧
      ∀ i, Real.log (1 - x i) = (A *ᵥ fun j ↦ Real.log (x j)) i := by
  refine and_congr_right fun hx ↦ forall_congr' fun i ↦ ?_
  have hpow (j : ι) : 0 < x j ^ A i j := Real.rpow_pos_of_pos (hx j).1 _
  rw [← Real.log_injOn_pos.eq_iff (sub_pos.2 (hx i).2) (Finset.prod_pos fun j _ ↦ hpow j),
    Real.log_prod fun j _ ↦ (hpow j).ne']
  simp only [Real.log_rpow (hx _).1, mulVec, dotProduct]

/-- **Monomials in the unsigned equations.** If `x` solves the unsigned Nahm equations of `A`, then
`∏ i, (1 - x i) ^ s i = ∏ j, x j ^ (s A) j` for every real vector `s`. -/
theorem NahmEq.prod_one_sub_rpow {A : Matrix ι ι ℝ} {x : ι → ℝ} (h : NahmEq A x) (s : ι → ℝ) :
    ∏ i, (1 - x i) ^ s i = ∏ j, x j ^ (s ᵥ* A) j := by
  have hpow (i j : ι) : 0 ≤ x j ^ A i j := Real.rpow_nonneg (h.pos j).le _
  simp only [h.one_sub_eq, ← Real.finsetProd_rpow _ _ fun j _ ↦ hpow _ j,
    ← Real.rpow_mul (h.pos _).le, vecMul, dotProduct, Real.rpow_sum_of_pos (h.pos _)]
  rw [Finset.prod_comm]
  simp only [mul_comm]

/-- **The unsigned Nahm equations in the exponential coordinate.** The point `x = exp (-s)` solves
the unsigned Nahm equations of `A` exactly when `s` lies in the open positive orthant and
`A s + log (1 - exp (-s)) = 0`. -/
theorem nahmEq_exp_neg_iff {A : Matrix ι ι ℝ} {s : ι → ℝ} :
    NahmEq A (fun i ↦ Real.exp (-s i)) ↔
      (∀ i, 0 < s i) ∧ ∀ i, (A *ᵥ s) i + Real.log (1 - Real.exp (-s i)) = 0 := by
  have hs : (fun i ↦ -s i) = -s := (Pi.neg_def s).symm
  simp only [nahmEq_iff_log_one_sub_eq, Real.exp_pos, Real.exp_lt_one_iff, Left.neg_neg_iff,
    true_and, Real.log_exp, hs, mulVec_neg, Pi.neg_apply, eq_neg_iff_add_eq_zero, add_comm]

/-- **The positive root lift of a solution solves the coherent equations.** If `x` solves the
unsigned Nahm equations of `A` and `M = d A` is integral for some `d ≠ 0`, then
`y = positiveRootLift d x` solves `1 - y i ^ d = ∏ j, y j ^ M i j`, with integer powers. -/
theorem NahmEq.one_sub_positiveRootLift_pow_eq {A : Matrix ι ι ℝ} {x : ι → ℝ} (h : NahmEq A x)
    {d : ℕ} (hd : d ≠ 0) {M : Matrix ι ι ℤ} (hM : M.map ((↑) : ℤ → ℝ) = (d : ℝ) • A) (i : ι) :
    1 - positiveRootLift d x i ^ d = ∏ j, positiveRootLift d x j ^ M i j := by
  rw [positiveRootLift_pow hd (h.pos i).le, h.one_sub_eq i]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hij : (M i j : ℝ) = d * A i j := by simpa using congrFun (congrFun hM i) j
  rw [← Real.rpow_intCast, hij, Real.rpow_natCast_mul (positiveRootLift_nonneg (h.pos j).le),
    positiveRootLift_pow hd (h.pos j).le]

/-- **Powers of the unsigned equations.** If `x` solves the unsigned Nahm equations of `A` and
`M = d A` is integral, then `(1 - x i) ^ d = ∏ j, x j ^ M i j`, with integer powers. -/
theorem NahmEq.one_sub_pow_eq {A : Matrix ι ι ℝ} {x : ι → ℝ} (h : NahmEq A x) {d : ℕ}
    {M : Matrix ι ι ℤ} (hM : M.map ((↑) : ℤ → ℝ) = (d : ℝ) • A) (i : ι) :
    (1 - x i) ^ d = ∏ j, x j ^ M i j := by
  rw [h.one_sub_eq i, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hij : (M i j : ℝ) = A i j * d := by
    simpa [mul_comm] using congrFun (congrFun hM i) j
  rw [← Real.rpow_intCast, hij, Real.rpow_mul_natCast (h.pos j).le]

/-! ### The signed equations -/

section Signed

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The signed Nahm equations `1 - z i = ε i * ∏ j, z j ^ A i j` for an integral matrix `A`, a
vector of signs `ε` and a point `z` with unit coordinates in a commutative ring `R`. Integer
powers, including negative ones, are taken in the unit group `Rˣ`. -/
def SignedNahmEq (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → Rˣ) : Prop :=
  ∀ i, 1 - (z i : R) = ((ε i : ℤ) : R) * ((∏ j, z j ^ A i j : Rˣ) : R)

theorem signedNahmEq_iff {A : Matrix ι ι ℤ} {ε : ι → ℤˣ} {z : ι → Rˣ} :
    SignedNahmEq A ε z ↔ ∀ i, 1 - (z i : R) = ((ε i : ℤ) : R) * ((∏ j, z j ^ A i j : Rˣ) : R) :=
  Iff.rfl

variable {A : Matrix ι ι ℤ} {ε : ι → ℤˣ} {z : ι → Rˣ}

/-- The `i`-th signed Nahm equation at the image of `z` under `f` is the image under `f` of the
`i`-th equation at `z`. -/
private theorem signedNahmEq_map_apply_iff (f : R →+* S) (i : ι) :
    (1 - (Units.map (f : R →* S) (z i) : S) =
        ((ε i : ℤ) : S) * ((∏ j, Units.map (f : R →* S) (z j) ^ A i j : Sˣ) : S)) ↔
      f (1 - (z i : R)) = f (((ε i : ℤ) : R) * ((∏ j, z j ^ A i j : Rˣ) : R)) := by
  have hu : ∏ j, Units.map (f : R →* S) (z j) ^ A i j =
      Units.map (f : R →* S) (∏ j, z j ^ A i j) := by
    simp [map_prod, map_zpow]
  simp only [hu, Units.coe_map, MonoidHom.coe_ofClass, map_sub, map_one, map_mul, map_intCast]

/-- Each coordinate `1 - z i` of a solution of the signed Nahm equations is a unit. -/
theorem SignedNahmEq.isUnit_one_sub (h : SignedNahmEq A ε z) (i : ι) :
    IsUnit (1 - (z i : R)) := by
  rw [h i]
  exact ((ε i).isUnit.map (Int.castRingHom R)).mul (Units.isUnit _)

/-- A ring homomorphism maps solutions of the signed Nahm equations to solutions. -/
theorem SignedNahmEq.map (f : R →+* S) (h : SignedNahmEq A ε z) :
    SignedNahmEq A ε fun i ↦ Units.map (f : R →* S) (z i) :=
  fun i ↦ (signedNahmEq_map_apply_iff f i).2 (congrArg f (h i))

/-- An injective ring homomorphism reflects the signed Nahm equations. -/
theorem signedNahmEq_map_iff {f : R →+* S} (hf : Function.Injective f) :
    (SignedNahmEq A ε fun i ↦ Units.map (f : R →* S) (z i)) ↔ SignedNahmEq A ε z :=
  ⟨fun h i ↦ hf ((signedNahmEq_map_apply_iff f i).1 (h i)), SignedNahmEq.map f⟩

/-- The signed Nahm equations are covariant under a simultaneous permutation of the rows and
columns of `A` and of the coordinates of `ε` and `z`. -/
theorem signedNahmEq_reindex_iff (e : ι ≃ κ) :
    SignedNahmEq (A.submatrix e.symm e.symm) (ε ∘ e.symm) (z ∘ e.symm) ↔ SignedNahmEq A ε z := by
  have hprod (i : ι) : ∏ j, z (e.symm j) ^ A i (e.symm j) = ∏ j, z j ^ A i j :=
    e.symm.prod_comp fun j ↦ z j ^ A i j
  simp only [signedNahmEq_iff, Function.comp_apply, submatrix_apply, hprod]
  exact e.symm.forall_congr_right
    (q := fun i ↦ 1 - (z i : R) = ((ε i : ℤ) : R) * ((∏ j, z j ^ A i j : Rˣ) : R))

/-- With no coordinates the signed Nahm equations hold vacuously. -/
@[simp]
theorem signedNahmEq_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → Rˣ) :
    SignedNahmEq A ε z :=
  isEmptyElim

/-- For an integral matrix, the unsigned Nahm equations at a point with unit coordinates are the
signed Nahm equations with all signs equal to `1`, together with the open unit cube condition. -/
theorem nahmEq_map_intCast_iff {A : Matrix ι ι ℤ} {z : ι → ℝˣ} :
    NahmEq (A.map ((↑) : ℤ → ℝ)) (fun i ↦ (z i : ℝ)) ↔
      (∀ i, 0 < (z i : ℝ) ∧ (z i : ℝ) < 1) ∧ SignedNahmEq A 1 z := by
  simp [nahmEq_iff, signedNahmEq_iff, Real.rpow_intCast, Units.coe_prod,
    Units.val_zpow_eq_zpow_val]

/-- The sign vector `ε i = (-1) ^ A i i` of the formal Nahm series of an integral matrix `A`. -/
def nahmSign (A : Matrix ι ι ℤ) (i : ι) : ℤˣ :=
  (-1) ^ A i i

omit [Fintype ι] in
theorem nahmSign_apply (i : ι) : nahmSign A i = (-1) ^ A i i :=
  (rfl)

omit [Fintype ι] in
theorem nahmSign_eq_one_of_even {i : ι} (h : Even (A i i)) : nahmSign A i = 1 :=
  h.neg_one_zpow

omit [Fintype ι] in
theorem nahmSign_eq_neg_one_of_odd {i : ι} (h : Odd (A i i)) : nahmSign A i = -1 :=
  h.neg_one_zpow

/-- When every diagonal entry of `A` is even, the formally signed Nahm equations are the signed
equations with all signs `1`. -/
theorem signedNahmEq_nahmSign_iff (h : ∀ i, Even (A i i)) :
    SignedNahmEq A (nahmSign A) z ↔ SignedNahmEq A 1 z := by
  have : nahmSign A = 1 := funext fun i ↦ nahmSign_eq_one_of_even (h i)
  rw [this]

end Signed

/-! ### The Nahm discriminant -/

section Discriminant

variable [DecidableEq ι] [DecidableEq κ] {R S : Type*} [CommRing R] [CommRing S]

/-- The Nahm discriminant `δ_A(z) = (∏ j, z j ^ (-A j j)) * det (diag (1 - z) * A + diag z)` of
an integral matrix `A` at a point `z` with unit coordinates. -/
def nahmDiscriminant (A : Matrix ι ι ℤ) (z : ι → Rˣ) : R :=
  ((∏ j, z j ^ (-A j j) : Rˣ) : R) *
    (diagonal (fun i ↦ 1 - (z i : R)) * A.map ((↑) : ℤ → R) + diagonal fun i ↦ (z i : R)).det

theorem nahmDiscriminant_def (A : Matrix ι ι ℤ) (z : ι → Rˣ) :
    nahmDiscriminant A z = ((∏ j, z j ^ (-A j j) : Rˣ) : R) *
      (diagonal (fun i ↦ 1 - (z i : R)) * A.map ((↑) : ℤ → R) + diagonal fun i ↦ (z i : R)).det :=
  (rfl)

/-- The Nahm discriminant commutes with ring homomorphisms. -/
theorem nahmDiscriminant_map (f : R →+* S) (A : Matrix ι ι ℤ) (z : ι → Rˣ) :
    nahmDiscriminant A (fun i ↦ Units.map (f : R →* S) (z i)) = f (nahmDiscriminant A z) := by
  have hu : ∏ j, Units.map (f : R →* S) (z j) ^ (-A j j) =
      Units.map (f : R →* S) (∏ j, z j ^ (-A j j)) := by
    simp [map_prod, map_zpow]
  rw [nahmDiscriminant_def, nahmDiscriminant_def, map_mul, f.map_det, hu]
  congr 2
  ext i j
  simp [RingHom.mapMatrix_apply, diagonal_apply, apply_ite f]

/-- The Nahm discriminant is invariant under a simultaneous permutation of the rows and columns
of `A` and of the coordinates of `z`. -/
@[simp]
theorem nahmDiscriminant_reindex (e : ι ≃ κ) (A : Matrix ι ι ℤ) (z : ι → Rˣ) :
    nahmDiscriminant (A.submatrix e.symm e.symm) (z ∘ e.symm) = nahmDiscriminant A z := by
  have hprod : ∏ j, z (e.symm j) ^ (-A (e.symm j) (e.symm j)) = ∏ j, z j ^ (-A j j) :=
    e.symm.prod_comp fun j ↦ z j ^ (-A j j)
  have hmat : diagonal (fun i ↦ 1 - ((z ∘ e.symm) i : R)) *
      (A.submatrix e.symm e.symm).map ((↑) : ℤ → R) +
      diagonal (fun i ↦ ((z ∘ e.symm) i : R)) =
      reindex e e (diagonal (fun i ↦ 1 - (z i : R)) * A.map ((↑) : ℤ → R) +
        diagonal fun i ↦ (z i : R)) := by
    ext i j
    simp [diagonal_apply, e.symm.injective.eq_iff]
  rw [nahmDiscriminant_def, nahmDiscriminant_def, hmat, det_reindex_self]
  simp only [Function.comp_apply, submatrix_apply, hprod]

/-- With no coordinates the Nahm discriminant is `1`. -/
@[simp]
theorem nahmDiscriminant_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℤ) (z : ι → Rˣ) :
    nahmDiscriminant A z = 1 := by
  simp [nahmDiscriminant_def]

/-- For a block upper triangular matrix the Nahm discriminant is the product of the Nahm
discriminants of the two diagonal blocks. In particular it is multiplicative for block diagonal
sums. -/
@[simp]
theorem nahmDiscriminant_fromBlocks_zero₂₁ (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ)
    (D : Matrix κ κ ℤ) (z : ι ⊕ κ → Rˣ) :
    nahmDiscriminant (fromBlocks A B 0 D) z =
      nahmDiscriminant A (z ∘ Sum.inl) * nahmDiscriminant D (z ∘ Sum.inr) := by
  have hdiag (f : ι ⊕ κ → R) :
      diagonal f = fromBlocks (diagonal (f ∘ Sum.inl)) 0 0 (diagonal (f ∘ Sum.inr)) := by
    rw [fromBlocks_diagonal, Sum.elim_comp_inl_inr]
  simp only [nahmDiscriminant_def, hdiag, fromBlocks_map, fromBlocks_multiply, fromBlocks_add,
    Matrix.map_zero _ Int.cast_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    det_fromBlocks_zero₂₁, Fintype.prod_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
    Units.val_mul, Function.comp_def]
  ring

/-- For `A = 0` the Nahm discriminant is the product of the coordinates. -/
@[simp]
theorem nahmDiscriminant_zero_left (z : ι → Rˣ) :
    nahmDiscriminant (0 : Matrix ι ι ℤ) z = ∏ j, (z j : R) := by
  simp [nahmDiscriminant_def]

/-- For `A = 1` the Nahm discriminant is the inverse of the product of the coordinates. -/
@[simp]
theorem nahmDiscriminant_one_left (z : ι → Rˣ) :
    nahmDiscriminant (1 : Matrix ι ι ℤ) z = (((∏ j, z j)⁻¹ : Rˣ) : R) := by
  simp [nahmDiscriminant_def, diagonal_add]

/-- In rank one the Nahm discriminant is `z ^ (-a) * ((1 - z) * a + z)`, where `a` is the single
entry of `A`. -/
theorem nahmDiscriminant_of_unique [Unique ι] (A : Matrix ι ι ℤ) (z : ι → Rˣ) :
    nahmDiscriminant A z = ((z default ^ (-A default default) : Rˣ) : R) *
      ((1 - (z default : R)) * (A default default : R) + (z default : R)) := by
  simp [nahmDiscriminant_def, det_unique]

end Discriminant

/-! ### The matrix `A + diag (x / (1 - x))` -/

section Hessian

variable [DecidableEq ι] {K : Type*} [Field K]

/-- The matrix `H = A + diag (x / (1 - x))`. In the coordinates `x i = exp (-s i)` it is the
Hessian of `s ↦ sᵀ A s / 2 + ∑ i, Li₂ (exp (-s i))`, whose minimum on the positive orthant is the
positive solution of the unsigned Nahm equations. -/
def nahmHessian (A : Matrix ι ι K) (x : ι → K) : Matrix ι ι K :=
  A + diagonal fun i ↦ x i / (1 - x i)

omit [Fintype ι] in
theorem nahmHessian_def (A : Matrix ι ι K) (x : ι → K) :
    nahmHessian A x = A + diagonal fun i ↦ x i / (1 - x i) :=
  (rfl)

omit [Fintype ι] in
/-- The matrix `A + diag (x / (1 - x))` is covariant under a simultaneous permutation of the
coordinates. -/
@[simp]
theorem nahmHessian_reindex {κ : Type*} [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι K)
    (x : ι → K) :
    nahmHessian (A.submatrix e.symm e.symm) (x ∘ e.symm) =
      (nahmHessian A x).submatrix e.symm e.symm := by
  ext i j
  simp [nahmHessian_def, diagonal_apply]

omit [Fintype ι] in
/-- For a block matrix the diagonal term of `A + diag (x / (1 - x))` only changes the diagonal
blocks. -/
@[simp]
theorem nahmHessian_fromBlocks {κ : Type*} [DecidableEq κ] (A : Matrix ι ι K) (B : Matrix ι κ K)
    (C : Matrix κ ι K) (D : Matrix κ κ K) (x : ι → K) (y : κ → K) :
    nahmHessian (fromBlocks A B C D) (Sum.elim x y) =
      fromBlocks (nahmHessian A x) B C (nahmHessian D y) := by
  ext (i | i) (j | j) <;> simp [nahmHessian_def, diagonal_apply]

/-- Away from `x i = 1`, `det (diag (1 - x) * A + diag x) = (∏ i, (1 - x i)) * det H`. -/
theorem det_diagonal_one_sub_mul_add_diagonal (A : Matrix ι ι K) {x : ι → K}
    (hx : ∀ i, x i ≠ 1) :
    (diagonal (fun i ↦ 1 - x i) * A + diagonal x).det =
      (∏ i, (1 - x i)) * (nahmHessian A x).det := by
  have hdiag : diagonal x = diagonal (fun i ↦ 1 - x i) * diagonal fun i ↦ x i / (1 - x i) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 (hx i).symm)]
  rw [hdiag, ← mul_add, det_mul, det_diagonal, nahmHessian_def]

omit [Fintype ι] in
/-- On the closed unit cube `H = A + diag (x / (1 - x))` is positive definite when `A` is. -/
theorem posDef_nahmHessian {A : Matrix ι ι ℝ} (hA : A.PosDef) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : (nahmHessian A x).PosDef :=
  hA.add_posSemidef <| PosSemidef.diagonal fun i ↦ div_nonneg (hx i).1 (sub_nonneg.2 (hx i).2)

omit [Fintype ι] in
/-- On the open unit cube `H = A + diag (x / (1 - x))` is positive definite when `A` is positive
semidefinite, over any ordered field with a compatible star structure. -/
theorem posDef_nahmHessian_of_posSemidef [LinearOrder K] [IsOrderedRing K] [StarRing K]
    [StarOrderedRing K] {A : Matrix ι ι K} (hA : A.PosSemidef) {x : ι → K}
    (hx : ∀ i, 0 < x i ∧ x i < 1) : (nahmHessian A x).PosDef :=
  PosDef.posSemidef_add hA <| PosDef.diagonal fun i ↦ div_pos (hx i).1 (sub_pos.2 (hx i).2)

/-- On the closed unit cube `det H > 0` when `A` is positive definite. -/
theorem det_nahmHessian_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : 0 < (nahmHessian A x).det :=
  (posDef_nahmHessian hA hx).det_pos

/-- Away from `z i = 1`, the Nahm discriminant is
`(∏ j, z j ^ (-A j j)) * (∏ i, (1 - z i)) * det H`. -/
theorem nahmDiscriminant_eq_mul_det_nahmHessian (A : Matrix ι ι ℤ) {z : ι → Kˣ}
    (hz : ∀ i, (z i : K) ≠ 1) :
    nahmDiscriminant A z = ((∏ j, z j ^ (-A j j) : Kˣ) : K) * (∏ i, (1 - (z i : K))) *
      (nahmHessian (A.map ((↑) : ℤ → K)) fun i ↦ (z i : K)).det := by
  rw [nahmDiscriminant_def, det_diagonal_one_sub_mul_add_diagonal _ hz, mul_assoc]

/-- On the open unit cube the Nahm discriminant of a positive definite integral matrix is
positive. -/
theorem nahmDiscriminant_pos {A : Matrix ι ι ℤ} (hA : (A.map ((↑) : ℤ → ℝ)).PosDef)
    {z : ι → ℝˣ} (hz : ∀ i, 0 < (z i : ℝ) ∧ (z i : ℝ) < 1) : 0 < nahmDiscriminant A z := by
  rw [nahmDiscriminant_eq_mul_det_nahmHessian A fun i ↦ (hz i).2.ne]
  refine mul_pos (mul_pos ?_ ?_) (det_nahmHessian_pos hA fun i ↦ ⟨(hz i).1.le, (hz i).2.le⟩)
  · simpa [Units.coe_prod, Units.val_zpow_eq_zpow_val] using
      Finset.prod_pos fun j _ ↦ zpow_pos (hz j).1 (-A j j)
  · exact Finset.prod_pos fun i _ ↦ sub_pos.2 (hz i).2

end Hessian

/-! ### Nondegenerate solutions -/

/-- A nondegenerate solution of the signed Nahm equations of `A` with signs `ε` in a commutative
ring `R`: unit coordinates satisfying the equations whose Nahm discriminant is a unit. Over a
field the last condition says that the discriminant is nonzero. -/
@[ext]
structure NondegenerateNahmSolution [DecidableEq ι] (A : Matrix ι ι ℤ) (ε : ι → ℤˣ)
    (R : Type*) [CommRing R] where
  /-- The unit coordinates of the solution. -/
  coord : ι → Rˣ
  /-- The coordinates satisfy the signed Nahm equations. -/
  signedNahmEq : SignedNahmEq A ε coord
  /-- The Nahm discriminant of the coordinates is a unit. -/
  isUnit_nahmDiscriminant : IsUnit (nahmDiscriminant A coord)

namespace NondegenerateNahmSolution

variable [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℤ} {ε : ι → ℤˣ}
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- The image of a nondegenerate solution under a ring homomorphism. -/
def map (f : R →+* S) (s : NondegenerateNahmSolution A ε R) : NondegenerateNahmSolution A ε S where
  coord i := Units.map (f : R →* S) (s.coord i)
  signedNahmEq := s.signedNahmEq.map f
  isUnit_nahmDiscriminant := by
    rw [nahmDiscriminant_map]
    exact s.isUnit_nahmDiscriminant.map f

@[simp]
theorem coord_map (f : R →+* S) (s : NondegenerateNahmSolution A ε R) (i : ι) :
    (s.map f).coord i = Units.map (f : R →* S) (s.coord i) :=
  (rfl)

/-- An injective ring homomorphism sends distinct nondegenerate solutions to distinct solutions. -/
theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map f : NondegenerateNahmSolution A ε R →
      NondegenerateNahmSolution A ε S) := by
  intro t u he
  apply NondegenerateNahmSolution.ext
  funext i
  apply Units.map_injective (f := (f : R →* S)) hf
  simpa only [coord_map] using congrArg (fun v ↦ v.coord i) he

@[simp]
theorem map_id (s : NondegenerateNahmSolution A ε R) : s.map (RingHom.id R) = s := by
  ext i
  simp

theorem map_comp (g : S →+* T) (f : R →+* S) (s : NondegenerateNahmSolution A ε R) :
    s.map (g.comp f) = (s.map f).map g := by
  ext i
  simp

/-- Nondegenerate solutions correspond under a simultaneous permutation of the rows and columns
of `A` and of the coordinates of `ε` and of the solutions. The permuted matrix
`A.submatrix e.symm e.symm` is `Matrix.reindex e e A`. -/
def reindex (e : ι ≃ κ) :
    NondegenerateNahmSolution A ε R ≃
      NondegenerateNahmSolution (A.submatrix e.symm e.symm) (ε ∘ e.symm) R where
  toFun s :=
    { coord := s.coord ∘ e.symm
      signedNahmEq := by
        rw [signedNahmEq_reindex_iff]
        exact s.signedNahmEq
      isUnit_nahmDiscriminant := by
        rw [nahmDiscriminant_reindex]
        exact s.isUnit_nahmDiscriminant }
  invFun s :=
    { coord := s.coord ∘ e
      signedNahmEq := by
        rw [← signedNahmEq_reindex_iff e]
        simpa [Function.comp_def] using s.signedNahmEq
      isUnit_nahmDiscriminant := by
        rw [← nahmDiscriminant_reindex e]
        simpa [Function.comp_def] using s.isUnit_nahmDiscriminant }
  left_inv s := by
    ext i
    simp
  right_inv s := by
    ext i
    simp

@[simp]
theorem coord_reindex (e : ι ≃ κ) (s : NondegenerateNahmSolution A ε R) (i : κ) :
    (reindex e s).coord i = s.coord (e.symm i) :=
  (rfl)

@[simp]
theorem coord_reindex_symm (e : ι ≃ κ)
    (s : NondegenerateNahmSolution (A.submatrix e.symm e.symm) (ε ∘ e.symm) R) (i : ι) :
    ((reindex e).symm s).coord i = s.coord (e i) :=
  (rfl)

end NondegenerateNahmSolution

/-- A solution of the unsigned Nahm equations of a positive definite integral matrix `A` is a
nondegenerate solution of the signed equations with all signs `1`. -/
noncomputable def NahmEq.toNondegenerateNahmSolution [DecidableEq ι] {A : Matrix ι ι ℤ}
    (hA : (A.map ((↑) : ℤ → ℝ)).PosDef) {x : ι → ℝ} (h : NahmEq (A.map ((↑) : ℤ → ℝ)) x) :
    NondegenerateNahmSolution A 1 ℝ where
  coord i := Units.mk0 (x i) (h.pos i).ne'
  signedNahmEq := (nahmEq_map_intCast_iff.1 (by simpa using h)).2
  isUnit_nahmDiscriminant := (nahmDiscriminant_pos hA fun i ↦ by simpa using h.1 i).ne'.isUnit

@[simp]
theorem NahmEq.val_coord_toNondegenerateNahmSolution [DecidableEq ι] {A : Matrix ι ι ℤ}
    (hA : (A.map ((↑) : ℤ → ℝ)).PosDef) {x : ι → ℝ} (h : NahmEq (A.map ((↑) : ℤ → ℝ)) x)
    (i : ι) : ((h.toNondegenerateNahmSolution hA).coord i : ℝ) = x i :=
  (rfl)

/-! ### Examples in rank one -/

section Examples

open scoped goldenRatio

/-- For `A = 1` the unsigned Nahm equation `1 - x = x` has the solution `x = 1 / 2`. -/
theorem nahmEq_one_half : NahmEq !![(1 : ℝ)] fun _ ↦ 1 / 2 := by
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩
  fin_cases i
  norm_num

/-- For `A = 2` the unsigned Nahm equation `1 - x = x ^ 2` has the solution `x = φ⁻¹`, the
inverse of the golden ratio. -/
theorem nahmEq_two_goldenRatio_inv : NahmEq !![(2 : ℝ)] fun _ ↦ φ⁻¹ := by
  refine ⟨fun _ ↦ ⟨inv_pos.2 Real.goldenRatio_pos,
    inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio⟩, fun i ↦ ?_⟩
  fin_cases i
  simpa [Real.rpow_two] using inv_goldenRatio_sq.symm

/-- For `A = 1 / 2` the unsigned Nahm equation `1 - x = x ^ (1 / 2)` has the solution
`x = 1 - φ⁻¹ = φ⁻²`, whose square root is `φ⁻¹`. -/
theorem nahmEq_half_one_sub_goldenRatio_inv : NahmEq !![(1 / 2 : ℝ)] fun _ ↦ 1 - φ⁻¹ := by
  have h0 : 0 < φ⁻¹ := inv_pos.2 Real.goldenRatio_pos
  refine ⟨fun _ ↦ ⟨sub_pos.2 (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio),
    sub_lt_self 1 h0⟩, fun i ↦ ?_⟩
  fin_cases i
  simp only [Fin.prod_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
  rw [← Real.sqrt_eq_rpow, sqrt_one_sub_inv_goldenRatio]
  ring

/-- The Nahm discriminant of `A = 2` at the golden solution `z = φ⁻¹` is `φ + 2 = (5 + √5) / 2`;
in particular it differs from `det A = 2`. -/
theorem nahmDiscriminant_two_goldenRatio_inv :
    nahmDiscriminant !![(2 : ℤ)]
      (fun _ ↦ Units.mk0 φ⁻¹ (inv_ne_zero Real.goldenRatio_ne_zero)) = φ + 2 := by
  -- `φ` is reducible to `(1 + √5) / 2`; argue from `φ ^ 2 = φ + 1` for an opaque `t` instead.
  have key (t : ℝ) (ht : t ^ 2 = t + 1) (h0 : t ≠ 0) :
      t⁻¹ ^ (-2 : ℤ) * ((1 - t⁻¹) * 2 + t⁻¹) = t + 2 := by
    rw [_root_.inv_zpow', neg_neg, zpow_two]
    field_simp
    linear_combination 2 * ht
  rw [nahmDiscriminant_of_unique, Units.val_zpow_eq_zpow_val]
  simpa using key φ Real.goldenRatio_sq Real.goldenRatio_ne_zero

/-- Over `ZMod 5`, `z = 3` solves the formally signed equation `1 - z = -z ^ 3` of `A = 3`. -/
theorem signedNahmEq_three_nahmSign_zmod_five :
    SignedNahmEq !![(3 : ℤ)] (nahmSign !![(3 : ℤ)])
      fun _ ↦ ZMod.unitOfCoprime 3 (by norm_num : Nat.Coprime 3 5) := by
  intro i
  fin_cases i
  decide

/-- Over `ZMod 5`, `z = 3` does not solve the unsigned equation `1 - z = z ^ 3` of `A = 3`. -/
theorem not_signedNahmEq_three_one_zmod_five :
    ¬SignedNahmEq !![(3 : ℤ)] 1
      fun _ ↦ ZMod.unitOfCoprime 3 (by norm_num : Nat.Coprime 3 5) := by
  intro h
  have := h 0
  revert this
  decide

/-- Over `ZMod 5`, `z = 2` solves the equation `1 - z = z ^ 2` of `A = 2`. -/
theorem signedNahmEq_two_zmod_five :
    SignedNahmEq !![(2 : ℤ)] 1
      fun _ ↦ ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 5) := by
  intro i
  fin_cases i
  decide

/-- Over `ZMod 5` the solution `z = 2` of the equation of `A = 2` is degenerate: its Nahm
discriminant `z⁻² (2 - z)` vanishes. -/
theorem nahmDiscriminant_two_zmod_five :
    nahmDiscriminant !![(2 : ℤ)]
      (fun _ ↦ ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 5)) = 0 := by
  rw [nahmDiscriminant_of_unique]
  decide

end Examples

end TauCeti
