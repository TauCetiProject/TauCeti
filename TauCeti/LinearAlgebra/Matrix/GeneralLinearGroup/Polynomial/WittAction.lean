/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Polynomial.MatrixOperator
public import TauCeti.RingTheory.PowerSeries.Jet.Basic
public import TauCeti.RingTheory.WittVector.Big.Teichmuller
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import TauCeti.RingTheory.WittVector.Big.PowerSeries

/-!
# The action of big Witt vectors on `NK₁`

Let `A` be an algebra over a commutative ring `R`. A big Witt vector `x = (x_1, x_2, …)` over `R`
has the characteristic series `a(t) = ∏_{d ≥ 1} (1 - x_d t ^ d)`, and addition of Witt vectors is
multiplication of these series. The big Witt vectors act on `NK₁(A)` by substitution in the
characteristic series: `x` sends the symbol `[1 - νX]` of a nilpotent matrix `ν` to `[a(νX)]`. The
variable is kept, so the value at `X = 0` is `1`, and only finitely many coefficients of `a`
matter.

We construct the action from operators known to be well defined. The single factor `1 - r t ^ m` is
`det(1 - t f)` for the companion matrix `f` of `t ^ m - r`, so it acts by the operator of `f`
(`TauCeti.algebraicNK1.matrixOperator`). All but finitely many factors act trivially on a given
class, and the action of `x` is the product of the actions of its factors.

This file treats the additive structure of the action. In the additive group `NK₁(A)` the operators
of `x` and `y` add up to that of `x + y`, and the unit acts as the identity. We do not prove here
that the product of two Witt vectors acts by the composite of their operators.

## Main definitions

* `TauCeti.algebraicNK1.wittAction`: the action, as an additive homomorphism from the big Witt
  vectors over `R` to the endomorphisms of the additive group `NK₁(A)`.

## Main results

* `TauCeti.algebraicNK1.coe_wittAction_ofNilpotent`: the symbol law `x • [1 - νX] = [a(νX)]`.
* `TauCeti.algebraicNK1.wittAction_eq_ofMul_matrixOperator`: if the characteristic series of
  `x` is `det(1 - t f)` for a matrix `f`, then `x` acts by the operator of `f`.
* `TauCeti.algebraicNK1.wittAction_teichmuller_ofNilpotent`: the Teichmüller representative of `r`
  sends `[1 - νX]` to `[1 - rνX]`.
* `TauCeti.algebraicNK1.wittAction_one`: the unit acts as the identity.
* `TauCeti.algebraicNK1.exists_forall_wittAction_eq_zero`: each class is annihilated by the Witt
  vectors which vanish on a sufficiently long initial segment `{1, …, N}`.
* `TauCeti.algebraicNK1.map_wittAction`: naturality in `R` and `A`.

## References

* C. A. Weibel, *Mayer–Vietoris sequences and module structures on `NK_*`*, in: Algebraic K-theory,
  Evanston 1980, Lecture Notes in Mathematics 854 (1981), 466–493, §§1–3.
-/

public section

noncomputable section

open Matrix Polynomial

namespace TauCeti.algebraicNK1

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-! ### Finite Euler products -/

/-- The finite Euler product `∏_{d = 1}^k (1 - a_d X ^ d)`, as a polynomial. -/
private def eulerPolynomial (k : ℕ) (a : ℕ → R) : R[X] :=
  ∏ d ∈ Finset.Ioc 0 k, (1 - C (a d) * X ^ d)

private theorem eulerPolynomial_succ (k : ℕ) (a : ℕ → R) :
    eulerPolynomial (k + 1) a = eulerPolynomial k a * (1 - C (a (k + 1)) * X ^ (k + 1)) :=
  Finset.prod_Ioc_succ_top (Nat.zero_le k) _

private theorem coeff_eulerPolynomial {d k : ℕ} (hd : d ≤ k) (a : ℕ → R) :
    (eulerPolynomial k a).coeff d = PowerSeries.coeff d (PowerSeries.tprodOneSubCMulXPow a) := by
  have h : (eulerPolynomial k a : PowerSeries R) = PowerSeries.prodOneSubCMulXPow k a := by
    rw [eulerPolynomial, PowerSeries.prodOneSubCMulXPow_eq_prod, ← coeToPowerSeries.ringHom_apply,
      map_prod]
    simp
  rw [← Polynomial.coeff_coe, h]
  exact (PowerSeries.jet_eq_jet_iff.1 (PowerSeries.jet_tprodOneSubCMulXPow k a) d
    (Nat.lt_succ_of_le hd)).symm

private theorem isUnit_coeff_zero_eulerPolynomial (k : ℕ) (a : ℕ → R) :
    IsUnit ((eulerPolynomial k a).coeff 0) := by
  simp [coeff_eulerPolynomial (Nat.zero_le k)]

/-! ### The factors of the action -/

variable (A) in
/-- The action of the single factor `1 - r t ^ (m + 1)` of a characteristic series: the operator
of the companion matrix of `t ^ (m + 1) - r`. -/
private def factor (m : ℕ) (r : R) : algebraicNK1 A →* algebraicNK1 A :=
  matrixOperator A (Matrix.companion (Pi.single (0 : Fin (m + 1)) r))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem coe_factor_ofNilpotent (m : ℕ) (r : R) {ν : Matrix ι ι A} (hν : IsNilpotent ν)
    {u : GL ι A[X]}
    (hu : (u : Matrix ι ι A[X]) = aeval (ν.map (monomial 1)) (1 - C r * X ^ (m + 1))) :
    (factor A m r (ofNilpotent ν hν) : AlgebraicK1 A[X]) = AlgebraicK1.mkOfFintype A[X] ι u :=
  coe_matrixOperator_ofNilpotent _ hν (by rw [hu, charpolyRev_companion_single])

private theorem coe_prod_factor_ofNilpotent (k : ℕ) (a : ℕ → R) {ν : Matrix ι ι A}
    (hν : IsNilpotent ν) {u : GL ι A[X]}
    (hu : (u : Matrix ι ι A[X]) = aeval (ν.map (monomial 1)) (eulerPolynomial k a)) :
    ((∏ m ∈ Finset.range k, factor A m (a (m + 1)) (ofNilpotent ν hν) : algebraicNK1 A) :
      AlgebraicK1 A[X]) = AlgebraicK1.mkOfFintype A[X] ι u := by
  have hN := Matrix.isNilpotent_map_monomial_one_iff.2 hν
  induction k generalizing u with
  | zero =>
    obtain rfl : u = 1 := Units.ext (by simpa [eulerPolynomial] using hu)
    simp
  | succ k ih =>
    obtain ⟨v, hv⟩ := isUnit_aeval_of_isNilpotent hN (isUnit_coeff_zero_eulerPolynomial k a)
    obtain ⟨w, hw⟩ := isUnit_aeval_of_isNilpotent hN
      (p := 1 - C (a (k + 1)) * X ^ (k + 1)) (by simp)
    obtain rfl : u = v * w := Units.ext (by
      rw [hu, eulerPolynomial_succ, map_mul, Units.val_mul, hv, hw])
    rw [Finset.prod_range_succ, Subgroup.coe_mul, ih hv, coe_factor_ofNilpotent _ _ hν hw, map_mul]

private theorem factor_ofNilpotent_eq_one {ν : Matrix ι ι A} (hν : IsNilpotent ν) {n m : ℕ}
    (hn : ν ^ n = 0) (hm : n ≤ m) (r : R) : factor A m r (ofNilpotent ν hν) = 1 := by
  have h : ν ^ (m + 1) = 0 := pow_eq_zero_of_le (by omega) hn
  ext
  rw [coe_factor_ofNilpotent m r hν (u := 1) (by simp [Matrix.map_monomial_one_pow, h]), map_one,
    OneMemClass.coe_one]

private theorem factor_zero (m : ℕ) : factor A m (0 : R) = 1 := by
  refine hom_ext fun k ν hν ↦ Subtype.ext ?_
  rw [coe_factor_ofNilpotent m 0 hν (u := 1) (by simp), map_one, _root_.one_apply,
    OneMemClass.coe_one]

private theorem map_factor {R' B : Type*} [CommRing R'] [Ring B] [Algebra R' B] (φ : R →+* R')
    (g : A →+* B) (h : ∀ r, g (algebraMap R A r) = algebraMap R' B (φ r)) (m : ℕ) (r : R)
    (z : algebraicNK1 A) : map g (factor A m r z) = factor B m (φ r) (map g z) := by
  rw [factor, map_matrixOperator φ g h, factor]
  congr 1
  exact matrixOperator_eq_of_charpolyRev_eq (by
    simp [charpolyRev_map, charpolyRev_companion_single])

private theorem finite_mulSupport_factor (a : ℕ → R) (z : algebraicNK1 A) :
    (Function.mulSupport fun m ↦ factor A m (a (m + 1)) z).Finite := by
  obtain ⟨k, ν, hν, rfl⟩ := exists_ofNilpotent_eq z
  obtain ⟨n, hn⟩ := id hν
  refine (Finset.range n).finite_toSet.subset fun m hm ↦ ?_
  by_contra h
  exact hm (factor_ofNilpotent_eq_one hν hn (by simpa using h) _)

private theorem coe_finprod_factor_ofNilpotent (a : ℕ → R) {ν : Matrix ι ι A} (hν : IsNilpotent ν)
    {n : ℕ} (hn : ν ^ n = 0) {p : R[X]}
    (hp : ∀ d < n, p.coeff d = PowerSeries.coeff d (PowerSeries.tprodOneSubCMulXPow a))
    {u : GL ι A[X]} (hu : (u : Matrix ι ι A[X]) = aeval (ν.map (monomial 1)) p) :
    ((∏ᶠ m, factor A m (a (m + 1)) (ofNilpotent ν hν) : algebraicNK1 A) : AlgebraicK1 A[X]) =
      AlgebraicK1.mkOfFintype A[X] ι u := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := Finset.range n)]
  · refine coe_prod_factor_ofNilpotent n a _ (hu.trans ?_)
    refine aeval_eq_aeval_of_dvd_sub (r := X ^ n) ?_ (X_pow_dvd_iff.2 fun d hd ↦ ?_)
    · simp [Matrix.map_monomial_one_pow, hn]
    · rw [Polynomial.coeff_sub, hp d hd, coeff_eulerPolynomial hd.le, sub_self]
  · intro m hm
    by_contra h
    exact hm (factor_ofNilpotent_eq_one hν hn (by simpa using h) _)

/-! ### The action -/

variable (A) in
/-- The operator of a big Witt vector. -/
private def wittOperator (x : BigWittVector ⊤ R) : algebraicNK1 A →* algebraicNK1 A where
  toFun z := ∏ᶠ m, factor A m (x.coeff (m + 1)) z
  map_one' := by simp
  map_mul' z w := by
    simp only [map_mul]
    exact finprod_mul_distrib (finite_mulSupport_factor _ z) (finite_mulSupport_factor _ w)

private theorem wittOperator_apply (x : BigWittVector ⊤ R) (z : algebraicNK1 A) :
    wittOperator A x z = ∏ᶠ m, factor A m (x.coeff (m + 1)) z :=
  rfl

private theorem wittOperator_add (x y : BigWittVector ⊤ R) :
    wittOperator A (x + y) = wittOperator A x * wittOperator A y := by
  refine hom_ext fun k ν hν ↦ Subtype.ext ?_
  obtain ⟨n, hn⟩ := id hν
  have hN := Matrix.isNilpotent_map_monomial_one_iff.2 hν
  obtain ⟨u, hu⟩ := isUnit_aeval_of_isNilpotent hN (isUnit_coeff_zero_eulerPolynomial n x.coeff)
  obtain ⟨v, hv⟩ := isUnit_aeval_of_isNilpotent hN (isUnit_coeff_zero_eulerPolynomial n y.coeff)
  have hadd : PowerSeries.tprodOneSubCMulXPow (x + y).coeff =
      PowerSeries.tprodOneSubCMulXPow x.coeff * PowerSeries.tprodOneSubCMulXPow y.coeff := by
    simp only [← BigWitt.coe_powerSeriesEquiv_inv, map_add, toMul_add, Subgroup.coe_mul, mul_inv,
      Units.val_mul]
  rw [_root_.mul_apply, Subgroup.coe_mul, wittOperator_apply, wittOperator_apply,
    wittOperator_apply,
    coe_finprod_factor_ofNilpotent _ hν hn (fun d hd ↦ coeff_eulerPolynomial hd.le _) hu,
    coe_finprod_factor_ofNilpotent _ hν hn (fun d hd ↦ coeff_eulerPolynomial hd.le _) hv,
    coe_finprod_factor_ofNilpotent (x + y).coeff hν hn
      (p := eulerPolynomial n x.coeff * eulerPolynomial n y.coeff) (u := u * v) ?_ ?_, map_mul]
  · intro d hd
    rw [hadd, PowerSeries.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have := Finset.mem_antidiagonal.1 hq
    rw [coeff_eulerPolynomial (by omega), coeff_eulerPolynomial (by omega)]
  · rw [Units.val_mul, hu, hv, map_mul]

variable (R A) in
/-- **The action of big Witt vectors on `NK₁(A)`**, for an algebra `A` over a commutative ring `R`:
the additive homomorphism from the big Witt vectors over `R` to the endomorphisms of the additive
group `NK₁(A)` for which `x` sends `[1 - νX]` to `[a(νX)]`, with `a(t) = ∏_{d ≥ 1} (1 - x_d t ^ d)`
(`TauCeti.algebraicNK1.coe_wittAction_ofNilpotent`). -/
def wittAction : BigWittVector ⊤ R →+ AddMonoid.End (Additive (algebraicNK1 A)) :=
  AddMonoidHom.mk' (fun x ↦ MonoidHom.toAdditive (wittOperator A x)) fun x y ↦ by
    rw [wittOperator_add]
    -- Endomorphisms of `Additive G` are added by multiplying their values in `G`, by definition.
    rfl

-- The evaluation lemma of `wittAction`, which holds by definition. The proofs below use only this.
private theorem toMul_wittAction_apply (x : BigWittVector ⊤ R) (z : Additive (algebraicNK1 A)) :
    (wittAction R A x z).toMul = wittOperator A x z.toMul :=
  rfl

/-- **The symbol law.** Let `a(t) = ∏_{d ≥ 1} (1 - x_d t ^ d)` be the characteristic series of the
big Witt vector `x`, and `ν` a matrix over `A` with `ν ^ n = 0`. Then `x` sends `[1 - νX]` to the
class `[a(νX)]`. Here `a(νX)` is the value at `νX` of any polynomial `p` with the same coefficients
as `a` in degrees below `n`. -/
theorem coe_wittAction_ofNilpotent (x : BigWittVector ⊤ R) {ν : Matrix ι ι A} (hν : IsNilpotent ν)
    {n : ℕ} (hn : ν ^ n = 0) {p : R[X]}
    (hp : ∀ d < n, p.coeff d = PowerSeries.coeff d (PowerSeries.tprodOneSubCMulXPow x.coeff))
    {u : GL ι A[X]} (hu : (u : Matrix ι ι A[X]) = aeval (ν.map (monomial 1)) p) :
    ((wittAction R A x (.ofMul (ofNilpotent ν hν))).toMul : AlgebraicK1 A[X]) =
      AlgebraicK1.mkOfFintype A[X] ι u := by
  rw [toMul_wittAction_apply, toMul_ofMul, wittOperator_apply,
    coe_finprod_factor_ofNilpotent x.coeff hν hn hp hu]

/-- If the characteristic series `∏_{d ≥ 1} (1 - x_d t ^ d)` of the big Witt vector `x` is the
reversed characteristic polynomial `det(1 - t f)` of a matrix `f` over `R`, then `x` acts on
`NK₁(A)` by the operator of `f`. -/
theorem wittAction_eq_ofMul_matrixOperator {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {x : BigWittVector ⊤ R} {f : Matrix κ κ R}
    (h : (f.charpolyRev : PowerSeries R) = PowerSeries.tprodOneSubCMulXPow x.coeff)
    (z : Additive (algebraicNK1 A)) :
    wittAction R A x z = .ofMul (matrixOperator A f z.toMul) := by
  refine Additive.toMul.injective ?_
  rw [toMul_wittAction_apply, toMul_ofMul]
  refine DFunLike.congr_fun (hom_ext fun k ν hν ↦ Subtype.ext ?_) z.toMul
  obtain ⟨n, hn⟩ := id hν
  obtain ⟨u, hu⟩ := isUnit_aeval_of_isNilpotent (Matrix.isNilpotent_map_monomial_one_iff.2 hν)
    (f.coeff_charpolyRev_zero ▸ isUnit_one)
  rw [wittOperator_apply, coe_matrixOperator_ofNilpotent f hν hu,
    coe_finprod_factor_ofNilpotent x.coeff hν hn (fun d _ ↦ by rw [← h, Polynomial.coeff_coe]) hu]

/-- The Teichmüller representative of `r` sends `[1 - νX]` to `[1 - rνX]`. -/
@[simp]
theorem wittAction_teichmuller_ofNilpotent (r : R) {ν : Matrix ι ι A} (hν : IsNilpotent ν) :
    wittAction R A (BigWittVector.teichmuller ⊤ r) (.ofMul (ofNilpotent ν hν)) =
      .ofMul (ofNilpotent (r • ν) (hν.smul r)) := by
  obtain ⟨n, hn⟩ := id hν
  obtain ⟨u, hu⟩ := Matrix.isUnit_one_sub_map_monomial_one_iff.2 (hν.smul r)
  refine Additive.toMul.injective (Subtype.ext ?_)
  rw [toMul_ofMul, coe_ofNilpotent _ hu]
  refine coe_wittAction_ofNilpotent _ hν hn (p := 1 - C r * X) (fun d _ ↦ ?_) ?_
  · rw [← BigWitt.coe_powerSeriesEquiv_inv, BigWitt.powerSeriesEquiv_teichmuller_inv,
      ← Polynomial.coeff_coe]
    simp
  · simp only [hu, map_sub, map_one, map_mul, aeval_C, aeval_X, ← Algebra.smul_def]
    congr 1
    ext i j : 1
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_monomial]

/-- The unit of the big Witt vectors acts as the identity. -/
@[simp]
theorem wittAction_one : wittAction R A 1 = 1 := by
  have h : ((1 : Matrix (Fin 1) (Fin 1) R).charpolyRev : PowerSeries R) =
      PowerSeries.tprodOneSubCMulXPow (1 : BigWittVector ⊤ R).coeff := by
    rw [← map_one (BigWittVector.teichmuller ⊤), ← BigWitt.coe_powerSeriesEquiv_inv,
      BigWitt.powerSeriesEquiv_teichmuller_inv, ← diagonal_one, charpolyRev_diagonal]
    simp
  ext z
  simp [wittAction_eq_ofMul_matrixOperator h]

/-- **Continuity of the action.** Each class of `NK₁(A)` is annihilated by all big Witt vectors
whose restriction to a sufficiently long initial segment `{1, …, N}` vanishes. -/
theorem exists_forall_wittAction_eq_zero (z : Additive (algebraicNK1 A)) :
    ∃ N, ∀ x : BigWittVector ⊤ R, BigWittVector.restrict (T := .Ioc N) le_top x = 0 →
      wittAction R A x z = 0 := by
  obtain ⟨k, ν, hν, h⟩ := exists_ofNilpotent_eq z.toMul
  obtain ⟨n, hn⟩ := id hν
  refine ⟨n, fun x hx ↦ Additive.toMul.injective ?_⟩
  rw [BigWittVector.restrict_eq_zero_iff] at hx
  rw [toMul_wittAction_apply, toMul_zero, wittOperator_apply]
  refine finprod_eq_one_of_forall_eq_one fun m ↦ ?_
  obtain hm | hm := lt_or_ge m n
  · rw [hx (m + 1) (BigWitt.TruncationSet.mem_Ioc.2 ⟨m.succ_pos, hm⟩), factor_zero,
      _root_.one_apply]
  · rw [← h, factor_ofNilpotent_eq_one hν hn hm]

/-- **Naturality of the action.** Let `A` be an `R`-algebra, `B` an `R'`-algebra, and `g : A →+* B`
a ring homomorphism compatible with `φ : R →+* R'`. The induced map `NK₁(A) → NK₁(B)` intertwines
the action of `x` with the action of its image under `φ`. -/
theorem map_wittAction {R' B : Type*} [CommRing R'] [Ring B] [Algebra R' B] (φ : R →+* R')
    (g : A →+* B) (h : ∀ r, g (algebraMap R A r) = algebraMap R' B (φ r)) (x : BigWittVector ⊤ R)
    (z : Additive (algebraicNK1 A)) :
    (map g).toAdditive (wittAction R A x z) =
      wittAction R' B (BigWittVector.map φ x) ((map g).toAdditive z) := by
  refine Additive.toMul.injective ?_
  rw [MonoidHom.toAdditive_apply_apply, toMul_ofMul, toMul_wittAction_apply,
    toMul_wittAction_apply, wittOperator_apply, wittOperator_apply,
    (map g).map_finprod (finite_mulSupport_factor x.coeff z.toMul),
    MonoidHom.toAdditive_apply_apply, toMul_ofMul]
  exact finprod_congr fun m ↦ by rw [map_factor φ g h, BigWittVector.coeff_map]

end TauCeti.algebraicNK1
