/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.NumberTheory.NahmSeries.Equations
public import TauCeti.RingTheory.Derivation.LogDeriv
import TauCeti.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.MvPowerSeries.Lagrange.Solution

/-!
# The deformed solution of the signed Nahm equations

Let `A` be an integral matrix with index set `ι`, and let `R` be a commutative ring. The *deformed
Nahm equations* are the equations

`1 - z i = (-1) ^ A i i * t i * ∏ j, z j ^ A i j`

for power series `z i` in the variables `t i`, with coefficients in `R`. At `t = 1` they are the
signed Nahm equations `TauCeti.SignedNahmEq` with the signs `TauCeti.nahmSign A` of the formal Nahm
series `TauCeti.formalNahmSeries`. Unlike those, they have exactly one solution over every `R` and
for every `A`: the *deformed Nahm solution* `TauCeti.deformedNahmSolution R A`, whose coordinates
are power series with constant coefficient `1`. Negative exponents make sense since such series are
units. The *deformed Nahm discriminant* is the Nahm discriminant of this solution, again a power
series with constant coefficient `1`.

For symmetric `A` the products over the rows and the columns of `A` agree. In that case the deformed
solution describes shift ratios of the formal Nahm series `F` at roots of unity: the `m`-step shift
ratio in the `j`-th variable, `F(t 1, …, q ^ m * t j, …) / F(t)`, which is the product of `m`
consecutive one-step shift ratios, takes at a primitive `m`-th root of unity `q` the value `z j` at
the variables `t i ^ m`. The characterization `TauCeti.eq_subst_deformedNahmSolution_iff` is
therefore stated for any power series `s i` that can be substituted for the variables.

## Main definitions

* `TauCeti.deformedNahmSolution R A`: the solution of the deformed Nahm equations, as a tuple of
  units of the power series ring.
* `TauCeti.deformedNahmDiscriminant R A`: its Nahm discriminant.

## Main results

* `TauCeti.one_sub_deformedNahmSolution`, `TauCeti.eq_deformedNahmSolution_iff`: existence and
  uniqueness.
* `TauCeti.eq_subst_deformedNahmSolution_iff`: the equations with `s i` in place of `t i` have a
  unique solution, obtained by substituting `s` into the deformed solution.
* `TauCeti.coeff_single_add_deformedNahmSolution`,
  `TauCeti.coeff_deformedNahmSolution_of_apply_eq_zero`: the recursion for the coefficients.
* `TauCeti.coeff_single_deformedNahmSolution`,
  `TauCeti.coeff_single_add_single_deformedNahmSolution`: the coefficients of degree one, and those
  of degree two, which are the entries of `A` up to signs.
* `TauCeti.X_mul_pderiv_one_sub_deformedNahmSolution`: the logarithmic differential of the
  equations.
* `TauCeti.deformedNahmSolution_one_sub`: the solution for `1 - A` is the inverse of that for `A`.
* `TauCeti.map_deformedNahmSolution`, `TauCeti.deformedNahmSolution_submatrix`,
  `TauCeti.deformedNahmSolution_fromBlocks_inl`, `TauCeti.deformedNahmSolution_fromBlocks_inr`:
  coefficient maps, permutations of the coordinates and block diagonal sums, with the corresponding
  statements for the discriminant.
* `TauCeti.constantCoeff_deformedNahmDiscriminant`: the discriminant has constant coefficient `1`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §1.6, (34) and (36), and §2.4, (76)–(77).
-/

public section

open Matrix MvPowerSeries

namespace TauCeti

variable {ι κ σ R S : Type*} [Fintype ι] [Fintype κ] [CommRing R] [CommRing S]

/-! ### Existence and uniqueness -/

/-- The family `φ` for which `z = 1 + f` solves the deformed Nahm equations exactly when
`f i = X i * φ i (f)` for every `i`. -/
private noncomputable def deformedNahmKernel (R : Type*) [CommRing R] (A : Matrix ι ι ℤ) (i : ι) :
    MvPowerSeries ι R :=
  -(((nahmSign A i : ℤ) : MvPowerSeries ι R) *
    ((∏ j, oneAddX R j ^ A i j : (MvPowerSeries ι R)ˣ) : MvPowerSeries ι R))

/-- The **deformed Nahm solution** of an integral matrix `A` over a commutative ring `R`: the unique
tuple `z` of units of the power series ring with
`1 - z i = (-1) ^ A i i * X i * ∏ j, z j ^ A i j` for every `i`. -/
noncomputable def deformedNahmSolution (R : Type*) [CommRing R] (A : Matrix ι ι ℤ) (i : ι) :
    (MvPowerSeries ι R)ˣ :=
  (isUnit_iff_constantCoeff.2 (by simp) :
    IsUnit (1 + lagrangeSolution (deformedNahmKernel R A) i)).unit

private theorem val_deformedNahmSolution (A : Matrix ι ι ℤ) (i : ι) :
    (deformedNahmSolution R A i : MvPowerSeries ι R) =
      1 + lagrangeSolution (deformedNahmKernel R A) i :=
  IsUnit.unit_spec _

/-- The coordinates of the deformed Nahm solution have constant coefficient `1`. -/
@[simp]
theorem constantCoeff_deformedNahmSolution (A : Matrix ι ι ℤ) (i : ι) :
    constantCoeff (deformedNahmSolution R A i : MvPowerSeries ι R) = 1 := by
  simp [val_deformedNahmSolution]

/-- The inverses of the coordinates have constant coefficient `1`. -/
@[simp]
theorem constantCoeff_inv_deformedNahmSolution (A : Matrix ι ι ℤ) (i : ι) :
    constantCoeff (((deformedNahmSolution R A i)⁻¹ : (MvPowerSeries ι R)ˣ) : MvPowerSeries ι R) =
      1 := by
  have h := congrArg constantCoeff (deformedNahmSolution R A i).mul_inv
  rwa [map_mul, constantCoeff_deformedNahmSolution, one_mul, map_one] at h

/-- Products of integer powers of the coordinates have constant coefficient `1`. -/
theorem constantCoeff_prod_deformedNahmSolution_zpow (A : Matrix ι ι ℤ) (a : ι → ℤ) :
    constantCoeff ((∏ i, deformedNahmSolution R A i ^ a i : (MvPowerSeries ι R)ˣ) :
      MvPowerSeries ι R) = 1 := by
  have h (i : ι) : Units.map ((constantCoeff : MvPowerSeries ι R →+* R) : MvPowerSeries ι R →* R)
      (deformedNahmSolution R A i) = 1 := by
    ext
    simp
  rw [← MonoidHom.coe_ofClass, ← Units.coe_map, map_prod]
  simp [h]

/-- Substituting `z - 1` into the family `deformedNahmKernel`. -/
private theorem subst_deformedNahmKernel [Algebra R S] (A : Matrix ι ι ℤ)
    {z : ι → (MvPowerSeries σ S)ˣ} (hz : HasSubst fun i ↦ (z i : MvPowerSeries σ S) - 1) (i : ι) :
    (deformedNahmKernel R A i).subst (fun i ↦ (z i : MvPowerSeries σ S) - 1) =
      -(((nahmSign A i : ℤ) : MvPowerSeries σ S) *
        ((∏ j, z j ^ A i j : (MvPowerSeries σ S)ˣ) : MvPowerSeries σ S)) := by
  have hunit (j : ι) : Units.map (substAlgHom (R := R) hz : MvPowerSeries ι R →* MvPowerSeries σ S)
      (oneAddX R j) = z j := by
    ext1
    rw [Units.coe_map, val_oneAddX, MonoidHom.coe_ofClass, map_add, map_one, substAlgHom_X,
      add_sub_cancel]
  have hprod : substAlgHom (R := R) hz
      ((∏ j, oneAddX R j ^ A i j : (MvPowerSeries ι R)ˣ) : MvPowerSeries ι R) =
        ((∏ j, z j ^ A i j : (MvPowerSeries σ S)ˣ) : MvPowerSeries σ S) := by
    rw [← MonoidHom.coe_ofClass, ← Units.coe_map, map_prod]
    simp only [map_zpow, hunit]
  rw [← substAlgHom_apply hz, deformedNahmKernel, map_neg, map_mul, map_intCast, hprod]

variable (R) in
/-- **The deformed Nahm equations with general parameters.** Let `s i` be power series, in any
variables and over any `R`-algebra, that can be substituted into power series: since there are
finitely many, this means that their constant coefficients are nilpotent. The equations
`1 - z i = (-1) ^ A i i * s i * ∏ j, z j ^ A i j` have exactly one solution in units, obtained by
substituting `s` into the deformed Nahm solution. -/
theorem eq_subst_deformedNahmSolution_iff [Algebra R S] (A : Matrix ι ι ℤ)
    {s : ι → MvPowerSeries σ S} (hs : HasSubst s) {z : ι → (MvPowerSeries σ S)ˣ} :
    (∀ i, (z i : MvPowerSeries σ S) =
        (deformedNahmSolution R A i : MvPowerSeries ι R).subst s) ↔
      ∀ i, 1 - (z i : MvPowerSeries σ S) = ((nahmSign A i : ℤ) : MvPowerSeries σ S) * s i *
        ((∏ j, z j ^ A i j : (MvPowerSeries σ S)ˣ) : MvPowerSeries σ S) := by
  have hval (i : ι) : (deformedNahmSolution R A i : MvPowerSeries ι R).subst s =
      1 + (lagrangeSolution (deformedNahmKernel R A) i).subst s := by
    rw [val_deformedNahmSolution, ← substAlgHom_apply hs, map_add, map_one, substAlgHom_apply]
  have key := eq_subst_lagrangeSolution_iff (φ := deformedNahmKernel R A)
    (f := fun i ↦ (z i : MvPowerSeries σ S) - 1) hs
  -- In both directions `z - 1` can be substituted, because of the factors `s i`.
  have hz : (HasSubst fun i ↦ (z i : MvPowerSeries σ S) - 1) →
      ((∀ i, (z i : MvPowerSeries σ S) - 1 =
          s i * (deformedNahmKernel R A i).subst fun i ↦ (z i : MvPowerSeries σ S) - 1) ↔
        ∀ i, 1 - (z i : MvPowerSeries σ S) = ((nahmSign A i : ℤ) : MvPowerSeries σ S) * s i *
          ((∏ j, z j ^ A i j : (MvPowerSeries σ S)ˣ) : MvPowerSeries σ S)) := by
    refine fun h0 ↦ forall_congr' fun i ↦ ?_
    rw [subst_deformedNahmKernel A h0, ← neg_inj, neg_sub, mul_neg, neg_neg, mul_left_comm,
      ← mul_assoc]
  simp only [hval, ← sub_eq_iff_eq_add', ← funext_iff (f := fun i ↦ (z i : MvPowerSeries σ S) - 1)]
  rw [key]
  refine ⟨fun h ↦ (hz ?_).1 h, fun h ↦ (hz ?_).2 h⟩
  · rw [funext h]
    exact hs.mul_right _
  · have h' (i : ι) : (z i : MvPowerSeries σ S) - 1 = s i * -(((nahmSign A i : ℤ) :
        MvPowerSeries σ S) * ((∏ j, z j ^ A i j : (MvPowerSeries σ S)ˣ) : MvPowerSeries σ S)) := by
      linear_combination -h i
    rw [funext h']
    exact hs.mul_right _

/-- **Characterization of the deformed Nahm solution** by the deformed Nahm equations. -/
theorem eq_deformedNahmSolution_iff {A : Matrix ι ι ℤ} {z : ι → (MvPowerSeries ι R)ˣ} :
    z = deformedNahmSolution R A ↔
      ∀ i, 1 - (z i : MvPowerSeries ι R) = ((nahmSign A i : ℤ) : MvPowerSeries ι R) * X i *
        ((∏ j, z j ^ A i j : (MvPowerSeries ι R)ˣ) : MvPowerSeries ι R) := by
  rw [← eq_subst_deformedNahmSolution_iff R A HasSubst.X, funext_iff]
  simp only [subst_self, id_eq, Units.ext_iff]

/-- The deformed Nahm solution satisfies the deformed Nahm equations. -/
theorem one_sub_deformedNahmSolution (A : Matrix ι ι ℤ) (i : ι) :
    1 - (deformedNahmSolution R A i : MvPowerSeries ι R) =
      ((nahmSign A i : ℤ) : MvPowerSeries ι R) * X i *
        ((∏ j, deformedNahmSolution R A j ^ A i j : (MvPowerSeries ι R)ˣ) : MvPowerSeries ι R) :=
  eq_deformedNahmSolution_iff.1 rfl i

/-- A ring homomorphism maps the deformed Nahm equations to equations in the target ring. -/
private theorem one_sub_ringHom_deformedNahmSolution (f : MvPowerSeries ι R →+* S)
    (A : Matrix ι ι ℤ) (i : ι) :
    1 - (Units.map (f : MvPowerSeries ι R →* S) (deformedNahmSolution R A i) : S) =
      ((nahmSign A i : ℤ) : S) * f (X i) *
        ((∏ j, Units.map (f : MvPowerSeries ι R →* S) (deformedNahmSolution R A j) ^ A i j : Sˣ) :
          S) := by
  simp only [← map_zpow, ← map_prod, Units.coe_map, MonoidHom.coe_ofClass]
  rw [← map_one f, ← map_sub, one_sub_deformedNahmSolution, map_mul, map_mul, map_intCast]

/-! ### The coefficients -/

/-- **The recursion for the coefficients.** The coefficient of `X i * X ^ n` in the `i`-th
coordinate of the deformed Nahm solution is, up to the sign `-(-1) ^ A i i`, the coefficient of
`X ^ n` in `∏ j, z j ^ A i j`, which involves only coefficients of `z` of total degree at most that
of `n`. -/
theorem coeff_single_add_deformedNahmSolution (A : Matrix ι ι ℤ) (i : ι) (n : ι →₀ ℕ) :
    coeff (Finsupp.single i 1 + n) (deformedNahmSolution R A i : MvPowerSeries ι R) =
      -((nahmSign A i : ℤ) : R) * coeff n
        ((∏ j, deformedNahmSolution R A j ^ A i j : (MvPowerSeries ι R)ˣ) : MvPowerSeries ι R) := by
  classical
  have hn : Finsupp.single i 1 + n ≠ 0 := fun h ↦ by simpa using DFunLike.congr_fun h i
  have h := congrArg (coeff (Finsupp.single i 1 + n)) (one_sub_deformedNahmSolution (R := R) A i)
  rw [map_sub, coeff_one, ite_eq_right hn, zero_sub, ← map_intCast (C (σ := ι) (R := R)), mul_assoc,
    coeff_C_mul, X_def, coeff_add_monomial_mul, one_mul] at h
  rw [neg_mul, ← h, neg_neg]

/-- The `i`-th coordinate of the deformed Nahm solution is `1` plus a multiple of `X i`: it has no
other monomials in which `X i` does not occur. -/
theorem coeff_deformedNahmSolution_of_apply_eq_zero (A : Matrix ι ι ℤ) {i : ι} {n : ι →₀ ℕ}
    (hn : n ≠ 0) (hi : n i = 0) :
    coeff n (deformedNahmSolution R A i : MvPowerSeries ι R) = 0 := by
  classical
  have hdvd : X i ∣ 1 - (deformedNahmSolution R A i : MvPowerSeries ι R) := by
    rw [one_sub_deformedNahmSolution]
    exact (dvd_mul_left _ _).mul_right _
  simpa [coeff_one, hn] using X_dvd_iff.1 hdvd n hi

/-- The coefficients of degree one of the deformed Nahm solution. -/
theorem coeff_single_deformedNahmSolution [DecidableEq ι] (A : Matrix ι ι ℤ) (i j : ι) :
    coeff (Finsupp.single i 1) (deformedNahmSolution R A j : MvPowerSeries ι R) =
      if i = j then -((nahmSign A j : ℤ) : R) else 0 := by
  split_ifs with h
  · subst h
    have h := coeff_single_add_deformedNahmSolution (R := R) A i 0
    rwa [add_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_prod_deformedNahmSolution_zpow,
      mul_one] at h
  · exact coeff_deformedNahmSolution_of_apply_eq_zero A (by simp) (by simp [h])

/-! ### The logarithmic differential -/

/-- The series `1 - z i` is not a zero divisor: it is `X i` times a unit. -/
theorem one_sub_deformedNahmSolution_mem_nonZeroDivisors (A : Matrix ι ι ℤ) (i : ι) :
    1 - (deformedNahmSolution R A i : MvPowerSeries ι R) ∈ nonZeroDivisors (MvPowerSeries ι R) := by
  rw [one_sub_deformedNahmSolution]
  exact mul_mem (mul_mem ((nahmSign A i).isUnit.map (Int.castRingHom _)).mem_nonZeroDivisors
    X_mem_nonZeroDivisors) (Units.isUnit _).mem_nonZeroDivisors

/-- The logarithmic derivative of a product of integer powers of the deformed Nahm solution. -/
private theorem logDeriv_prod_deformedNahmSolution_zpow
    (D : Derivation R (MvPowerSeries ι R) (MvPowerSeries ι R)) (A : Matrix ι ι ℤ) (j : ι) :
    D.logDeriv (.ofMul (∏ i, deformedNahmSolution R A i ^ A j i)) =
      ∑ i, (A j i : MvPowerSeries ι R) * D.logDeriv (.ofMul (deformedNahmSolution R A i)) := by
  simp only [ofMul_prod, map_sum, ofMul_zpow, map_zsmul, zsmul_eq_mul]

/-- **The logarithmic differential of the deformed Nahm equations.** For the Euler operator
`θ k = X k * ∂ k`, applying `θ k` to the `j`-th equation and dividing by its right hand side gives
`θ k (1 - z j) = (1 - z j) * (δ j k + ∑ i, A j i * (θ k (z i) / z i))`. -/
theorem X_mul_pderiv_one_sub_deformedNahmSolution [DecidableEq ι] (A : Matrix ι ι ℤ) (j k : ι) :
    X k * pderiv k (1 - (deformedNahmSolution R A j : MvPowerSeries ι R)) =
      (1 - (deformedNahmSolution R A j : MvPowerSeries ι R)) *
        ((if j = k then 1 else 0) + ∑ i, (A j i : MvPowerSeries ι R) *
          ((X k : MvPowerSeries ι R) • pderiv k).logDeriv
            (.ofMul (deformedNahmSolution R A i))) := by
  set D : Derivation R (MvPowerSeries ι R) (MvPowerSeries ι R) :=
    (X k : MvPowerSeries ι R) • pderiv k with hD
  have hX : D (X j) = X j * if j = k then 1 else 0 := by
    rw [hD, _root_.smul_apply, pderiv_X, smul_eq_mul, Pi.single_apply]
    split_ifs with h <;> simp [h]
  set P := ∏ i, deformedNahmSolution R A i ^ A j i with hP
  have hP' : D P = P * D.logDeriv (.ofMul P) := (D.val_smul_logDeriv P).symm
  rw [← logDeriv_prod_deformedNahmSolution_zpow, ← smul_eq_mul (X k), ← _root_.smul_apply, ← hD,
    one_sub_deformedNahmSolution, ← hP, mul_assoc, Derivation.leibniz, Derivation.map_intCast,
    Derivation.leibniz, hP', hX]
  simp only [smul_eq_mul]
  ring

/-- **The coefficients of degree two.** The coefficient of `X i * X j` in the `j`-th coordinate of
the deformed Nahm solution is `A j i`, up to the signs of the coordinates `i` and `j`. -/
theorem coeff_single_add_single_deformedNahmSolution (A : Matrix ι ι ℤ) (i j : ι) :
    coeff (Finsupp.single j 1 + Finsupp.single i 1)
        (deformedNahmSolution R A j : MvPowerSeries ι R) =
      ((nahmSign A j * nahmSign A i : ℤˣ) : ℤ) * (A j i : R) := by
  classical
  -- The coefficient of `X i` is the constant coefficient of the derivative in `X i`.
  have hcoeff (f : MvPowerSeries ι R) :
      coeff (Finsupp.single i 1) f = constantCoeff (pderiv i f) := by
    simp [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  rw [coeff_single_add_deformedNahmSolution, hcoeff, ← (pderiv i).val_smul_logDeriv,
    logDeriv_prod_deformedNahmSolution_zpow, smul_eq_mul, map_mul,
    constantCoeff_prod_deformedNahmSolution_zpow, one_mul, map_sum, Finset.sum_eq_single i]
  · rw [Derivation.logDeriv_apply, smul_eq_mul, map_mul, map_mul, map_intCast, ← hcoeff,
      constantCoeff_inv_deformedNahmSolution, coeff_single_deformedNahmSolution, ite_eq_left rfl]
    push_cast
    ring
  · intro k _ hk
    rw [Derivation.logDeriv_apply, smul_eq_mul, map_mul, map_mul, ← hcoeff,
      coeff_single_deformedNahmSolution, ite_eq_right hk.symm, mul_zero, mul_zero]
  · simp

/-! ### Coefficient maps, permutations and block sums -/

/-- The deformed Nahm solution commutes with coefficient homomorphisms. -/
@[simp]
theorem map_deformedNahmSolution (f : R →+* S) (A : Matrix ι ι ℤ) (i : ι) :
    map f (deformedNahmSolution R A i : MvPowerSeries ι R) = deformedNahmSolution S A i := by
  have h : (fun i ↦ Units.map
      ((map f : MvPowerSeries ι R →+* MvPowerSeries ι S) : MvPowerSeries ι R →* MvPowerSeries ι S)
      (deformedNahmSolution R A i)) = deformedNahmSolution S A :=
    eq_deformedNahmSolution_iff.2 fun i ↦ by rw [one_sub_ringHom_deformedNahmSolution, map_X]
  simp [← h]

private theorem deformedNahmSolution_submatrix_eq_comp (A : Matrix ι ι ℤ) (e : ι ≃ κ) :
    deformedNahmSolution R (A.submatrix e.symm e.symm) =
      (fun i ↦ Units.map ((rename (R := R) e).toRingHom : MvPowerSeries ι R →* MvPowerSeries κ R)
        (deformedNahmSolution R A i)) ∘ e.symm := by
  refine (eq_deformedNahmSolution_iff.2 fun k ↦ ?_).symm
  have hprod := e.symm.prod_comp fun j ↦
    Units.map ((rename (R := R) e).toRingHom : MvPowerSeries ι R →* MvPowerSeries κ R)
      (deformedNahmSolution R A j) ^ A (e.symm k) j
  simp only [submatrix_apply, nahmSign_apply, Function.comp_apply, hprod]
  rw [one_sub_ringHom_deformedNahmSolution, nahmSign_apply]
  simp

/-- Permuting the coordinates of `A` permutes the coordinates of the deformed Nahm solution and
renames its variables. -/
theorem deformedNahmSolution_submatrix (A : Matrix ι ι ℤ) (e : ι ≃ κ) (k : κ) :
    (deformedNahmSolution R (A.submatrix e.symm e.symm) k : MvPowerSeries κ R) =
      rename e (deformedNahmSolution R A (e.symm k) : MvPowerSeries ι R) := by
  simp [deformedNahmSolution_submatrix_eq_comp]

private theorem deformedNahmSolution_fromBlocks (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    deformedNahmSolution R (fromBlocks A 0 0 B) =
      Sum.elim
        (fun i ↦ Units.map ((rename (R := R) (Function.Embedding.inl : ι ↪ ι ⊕ κ)).toRingHom :
          MvPowerSeries ι R →* MvPowerSeries (ι ⊕ κ) R) (deformedNahmSolution R A i))
        fun k ↦ Units.map ((rename (R := R) (Function.Embedding.inr : κ ↪ ι ⊕ κ)).toRingHom :
          MvPowerSeries κ R →* MvPowerSeries (ι ⊕ κ) R) (deformedNahmSolution R B k) := by
  refine (eq_deformedNahmSolution_iff.2 ?_).symm
  rintro (i | k) <;>
  · simp only [Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, nahmSign_apply]
    rw [one_sub_ringHom_deformedNahmSolution, nahmSign_apply]
    simp

/-- The coordinates of the deformed Nahm solution of a block diagonal sum in the first block. -/
@[simp]
theorem deformedNahmSolution_fromBlocks_inl (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (i : ι) :
    (deformedNahmSolution R (fromBlocks A 0 0 B) (.inl i) : MvPowerSeries (ι ⊕ κ) R) =
      rename Function.Embedding.inl (deformedNahmSolution R A i : MvPowerSeries ι R) := by
  simp [deformedNahmSolution_fromBlocks]

/-- The coordinates of the deformed Nahm solution of a block diagonal sum in the second block. -/
@[simp]
theorem deformedNahmSolution_fromBlocks_inr (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (k : κ) :
    (deformedNahmSolution R (fromBlocks A 0 0 B) (.inr k) : MvPowerSeries (ι ⊕ κ) R) =
      rename Function.Embedding.inr (deformedNahmSolution R B k : MvPowerSeries κ R) := by
  simp [deformedNahmSolution_fromBlocks]

/-! ### The matrices `0` and `1` -/

/-- For `A = 0` the deformed Nahm solution is `z i = 1 - X i`. -/
@[simp]
theorem deformedNahmSolution_zero (i : ι) :
    (deformedNahmSolution R (0 : Matrix ι ι ℤ) i : MvPowerSeries ι R) = 1 - X i := by
  have h := one_sub_deformedNahmSolution (R := R) (0 : Matrix ι ι ℤ) i
  simp only [nahmSign_apply, Matrix.zero_apply, _root_.zpow_zero, Units.val_one, Int.cast_one,
    one_mul, Finset.prod_const_one, mul_one] at h
  rw [← h, sub_sub_cancel]

/-- **Duality.** The deformed Nahm solution for `1 - A` is the inverse of the one for `A`. -/
theorem deformedNahmSolution_one_sub [DecidableEq ι] (A : Matrix ι ι ℤ) (i : ι) :
    deformedNahmSolution R (1 - A) i = (deformedNahmSolution R A i)⁻¹ := by
  refine congrFun (eq_deformedNahmSolution_iff (z := fun i ↦ (deformedNahmSolution R A i)⁻¹).2
    fun i ↦ ?_).symm i
  have hsign : nahmSign (1 - A) i = -nahmSign A i := by
    rw [nahmSign_apply, nahmSign_apply, Matrix.sub_apply, one_apply_eq, _root_.zpow_sub, zpow_one,
      ← _root_.zpow_neg, neg_one_mul]
    rcases (A i i).even_or_odd with h | h <;> simp [h.neg_one_zpow]
  have hprod : ∏ j, (deformedNahmSolution R A j)⁻¹ ^ (1 - A) i j =
      (deformedNahmSolution R A i)⁻¹ * ∏ j, deformedNahmSolution R A j ^ A i j := by
    simp only [Matrix.sub_apply, _root_.zpow_sub, _root_.inv_zpow, inv_inv,
      Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [one_apply_ne' hj]) (by simp), one_apply_eq,
      zpow_one]
  have h := one_sub_deformedNahmSolution (R := R) A i
  rw [hsign, hprod, Units.val_mul, Units.val_neg, Int.cast_neg]
  linear_combination -((deformedNahmSolution R A i)⁻¹ : (MvPowerSeries ι R)ˣ).val * h -
    (deformedNahmSolution R A i).inv_mul

/-- For `A = 1` the deformed Nahm solution is `z i = (1 - X i)⁻¹`. -/
@[simp]
theorem inv_deformedNahmSolution_one [DecidableEq ι] (i : ι) :
    (((deformedNahmSolution R (1 : Matrix ι ι ℤ) i)⁻¹ : (MvPowerSeries ι R)ˣ) :
      MvPowerSeries ι R) = 1 - X i := by
  rw [← sub_zero (1 : Matrix ι ι ℤ), deformedNahmSolution_one_sub, inv_inv,
    deformedNahmSolution_zero]

/-! ### The deformed discriminant -/

section Discriminant

variable [DecidableEq ι] [DecidableEq κ]

/-- The **deformed Nahm discriminant** of an integral matrix `A`: the Nahm discriminant
`(∏ j, z j ^ (-A j j)) * det (diag (1 - z) * A + diag z)` of the deformed Nahm solution `z`. -/
noncomputable def deformedNahmDiscriminant (R : Type*) [CommRing R] (A : Matrix ι ι ℤ) :
    MvPowerSeries ι R :=
  nahmDiscriminant A (deformedNahmSolution R A)

theorem deformedNahmDiscriminant_def (A : Matrix ι ι ℤ) :
    deformedNahmDiscriminant R A = nahmDiscriminant A (deformedNahmSolution R A) :=
  (rfl)

/-- The deformed Nahm discriminant has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_deformedNahmDiscriminant (A : Matrix ι ι ℤ) :
    constantCoeff (deformedNahmDiscriminant R A) = 1 := by
  have h : (fun i ↦ Units.map ((constantCoeff : MvPowerSeries ι R →+* R) : MvPowerSeries ι R →* R)
      (deformedNahmSolution R A i)) = 1 := by
    ext i
    simp
  rw [deformedNahmDiscriminant_def, ← nahmDiscriminant_map, h]
  simp [nahmDiscriminant_def]

/-- The deformed Nahm discriminant is a unit. -/
theorem isUnit_deformedNahmDiscriminant (A : Matrix ι ι ℤ) :
    IsUnit (deformedNahmDiscriminant R A) :=
  isUnit_iff_constantCoeff.2 (by simp)

/-- The deformed Nahm discriminant commutes with coefficient homomorphisms. -/
@[simp]
theorem map_deformedNahmDiscriminant (f : R →+* S) (A : Matrix ι ι ℤ) :
    map f (deformedNahmDiscriminant R A) = deformedNahmDiscriminant S A := by
  rw [deformedNahmDiscriminant_def, deformedNahmDiscriminant_def, ← nahmDiscriminant_map]
  congr 1
  ext1 i
  ext1
  simp

/-- Permuting the coordinates of `A` renames the variables of the deformed Nahm discriminant. -/
theorem deformedNahmDiscriminant_submatrix (A : Matrix ι ι ℤ) (e : ι ≃ κ) :
    deformedNahmDiscriminant R (A.submatrix e.symm e.symm) =
      rename e (deformedNahmDiscriminant R A) := by
  rw [deformedNahmDiscriminant_def, deformedNahmSolution_submatrix_eq_comp,
    nahmDiscriminant_reindex, nahmDiscriminant_map, deformedNahmDiscriminant_def]
  simp

/-- The deformed Nahm discriminant of a block diagonal sum is the product of the two deformed Nahm
discriminants, in disjoint sets of variables. -/
@[simp]
theorem deformedNahmDiscriminant_fromBlocks (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    deformedNahmDiscriminant R (fromBlocks A 0 0 B) =
      rename Function.Embedding.inl (deformedNahmDiscriminant R A) *
        rename Function.Embedding.inr (deformedNahmDiscriminant R B) := by
  rw [deformedNahmDiscriminant_def, nahmDiscriminant_fromBlocks_zero₂₁,
    deformedNahmSolution_fromBlocks, Sum.elim_comp_inl, Sum.elim_comp_inr, nahmDiscriminant_map,
    nahmDiscriminant_map, deformedNahmDiscriminant_def, deformedNahmDiscriminant_def]
  simp

/-- For `A = 0` the deformed Nahm discriminant is `∏ j, (1 - X j)`. -/
@[simp]
theorem deformedNahmDiscriminant_zero :
    deformedNahmDiscriminant R (0 : Matrix ι ι ℤ) = ∏ j, (1 - X j) := by
  simp [deformedNahmDiscriminant_def]

/-- For `A = 1` the deformed Nahm discriminant is `∏ j, (1 - X j)`. -/
@[simp]
theorem deformedNahmDiscriminant_one :
    deformedNahmDiscriminant R (1 : Matrix ι ι ℤ) = ∏ j, (1 - X j) := by
  rw [deformedNahmDiscriminant_def, nahmDiscriminant_one_left, ← Finset.prod_inv_distrib,
    Units.coe_prod]
  simp

end Discriminant

end TauCeti
