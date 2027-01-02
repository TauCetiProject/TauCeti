/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Polynomial.MatrixOperator
public import TauCeti.RingTheory.PowerSeries.Jet.Basic
public import TauCeti.RingTheory.WittVector.Big.Teichmuller
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import TauCeti.RingTheory.Polynomial.Nilpotent
import TauCeti.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.WittVector.Big.PowerSeries

/-!
# The action of big Witt vectors on `NK₁`

Let `A` be an algebra over a commutative ring `R`. A big Witt vector `x = (x_1, x_2, …)` over `R`
has the characteristic series `a(t) = ∏_{d ≥ 1} (1 - x_d t ^ d)`, and addition of Witt vectors is
multiplication of these series. The big Witt vectors act on `NK₁(A)` by substitution in the
characteristic series: `x` sends the symbol `[1 - νX]` of a nilpotent matrix `ν` to `[a(νX)]`. The
variable is kept, so the value at `X = 0` is `1`. Since `νX` is nilpotent, only finitely many
coefficients of `a` matter, and `a(νX)` is the value `PowerSeries.aevalOfPowEqZero` of `a`.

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
* `TauCeti.algebraicNK1.toMul_wittAction_apply`: the action on an arbitrary class, as a finite
  product of operators of companion matrices.
* `TauCeti.algebraicNK1.exists_forall_wittAction_eq_ofMul_matrixOperator`: on a given class, `x`
  acts by the operator of any matrix `f` for which `det(1 - t f)` agrees with the characteristic
  series in sufficiently many low degrees.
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

/-! ### The factors of the action -/

variable (A) in
/-- The action of the single factor `1 - r t ^ (m + 1)` of a characteristic series: the operator
of the companion matrix of `t ^ (m + 1) - r`. -/
private abbrev factor (m : ℕ) (r : R) : algebraicNK1 A →* algebraicNK1 A :=
  matrixOperator A (Matrix.companion (Pi.single (0 : Fin (m + 1)) r))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem coe_factor_ofNilpotent (m : ℕ) (r : R) {ν : Matrix ι ι A} (hν : IsNilpotent ν)
    {u : GL ι A[X]}
    (hu : (u : Matrix ι ι A[X]) = aeval (ν.map (monomial 1)) (1 - C r * X ^ (m + 1))) :
    (factor A m r (ofNilpotent ν hν) : AlgebraicK1 A[X]) = AlgebraicK1.mkOfFintype A[X] ι u :=
  coe_matrixOperator_ofNilpotent _ hν (by rw [hu, charpolyRev_companion_single])

private theorem coe_prod_factor_ofNilpotent (k : ℕ) (a : ℕ → R) {ν : Matrix ι ι A}
    (hν : IsNilpotent ν) {n : ℕ} (hn : ν.map (monomial 1) ^ n = 0) {u : GL ι A[X]}
    (hu : (u : Matrix ι ι A[X]) =
      PowerSeries.aevalOfPowEqZero _ hn (PowerSeries.prodOneSubCMulXPow k a)) :
    ((∏ m ∈ Finset.range k, factor A m (a (m + 1)) (ofNilpotent ν hν) : algebraicNK1 A) :
      AlgebraicK1 A[X]) = AlgebraicK1.mkOfFintype A[X] ι u := by
  induction k generalizing u with
  | zero =>
    obtain rfl : u = 1 := Units.ext (by simpa using hu)
    simp
  | succ k ih =>
    obtain ⟨v, hv⟩ := (PowerSeries.isUnit_iff_constantCoeff (φ := .prodOneSubCMulXPow k a).2
      (by simp)).map (PowerSeries.aevalOfPowEqZero _ hn)
    obtain ⟨w, hw⟩ := isUnit_aeval_of_isNilpotent ⟨n, hn⟩
      (p := 1 - C (a (k + 1)) * X ^ (k + 1)) (by simp)
    obtain rfl : u = w * v := Units.ext (by
      rw [hu, PowerSeries.prodOneSubCMulXPow_succ, map_mul, Units.val_mul, hv, hw,
        ← PowerSeries.smul_eq_C_mul, ← smul_eq_C_mul]
      simp only [map_sub, map_one, map_smul, map_pow, PowerSeries.aevalOfPowEqZero_X, aeval_X])
    rw [Finset.prod_range_succ, Subgroup.coe_mul, ih hv, coe_factor_ofNilpotent _ _ hν hw, map_mul,
      mul_comm]

private theorem factor_ofNilpotent_eq_one {ν : Matrix ι ι A} (hν : IsNilpotent ν) {n m : ℕ}
    (hn : ν.map (monomial 1) ^ n = 0) (hm : n ≤ m) (r : R) :
    factor A m r (ofNilpotent ν hν) = 1 := by
  ext
  rw [coe_factor_ofNilpotent m r hν (u := 1)
    (by simp [pow_eq_zero_of_le (Nat.le_succ_of_le hm) hn]), map_one, OneMemClass.coe_one]

private theorem factor_zero (m : ℕ) : factor A m (0 : R) = 1 := by
  ext k ν hν : 2
  rw [coe_factor_ofNilpotent m 0 hν (u := 1) (by simp), map_one, _root_.one_apply,
    OneMemClass.coe_one]

private theorem map_factor {R' B : Type*} [CommRing R'] [Ring B] [Algebra R' B] (φ : R →+* R')
    (g : A →+* B) (h : ∀ r, g (algebraMap R A r) = algebraMap R' B (φ r)) (m : ℕ) (r : R)
    (z : algebraicNK1 A) : map g (factor A m r z) = factor B m (φ r) (map g z) := by
  rw [map_matrixOperator φ g h]
  congr 1
  exact matrixOperator_eq_of_charpolyRev_eq (by
    simp [charpolyRev_map, charpolyRev_companion_single])

private theorem mulSupport_factor_ofNilpotent_subset (a : ℕ → R) {ν : Matrix ι ι A}
    (hν : IsNilpotent ν) {n : ℕ} (hn : ν.map (monomial 1) ^ n = 0) :
    (Function.mulSupport fun m ↦ factor A m (a (m + 1)) (ofNilpotent ν hν)) ⊆ Finset.range n := by
  intro m hm
  by_contra h
  exact hm (factor_ofNilpotent_eq_one hν hn (by simpa using h) _)

/-- For every sequence `a` of scalars, all but finitely many of the operators of the companion
matrices of `t ^ (m + 1) - a (m + 1)` send a given class of `NK₁(A)` to `1`. -/
theorem finite_mulSupport_matrixOperator_companion_single (a : ℕ → R) (z : algebraicNK1 A) :
    (Function.mulSupport fun m ↦
      matrixOperator A (Matrix.companion (Pi.single (0 : Fin (m + 1)) (a (m + 1)))) z).Finite := by
  obtain ⟨k, ν, hν, rfl⟩ := exists_ofNilpotent_eq z
  obtain ⟨n, hn⟩ := Matrix.isNilpotent_map_monomial_iff.2 hν
  exact (Finset.range n).finite_toSet.subset (mulSupport_factor_ofNilpotent_subset a hν hn)

/-! ### The action -/

variable (A) in
/-- The operator of a big Witt vector. -/
private def wittOperator (x : BigWittVector ⊤ R) : algebraicNK1 A →* algebraicNK1 A where
  toFun z := ∏ᶠ m, factor A m (x.coeff (m + 1)) z
  map_one' := by simp
  map_mul' z w := by
    simp only [map_mul]
    exact finprod_mul_distrib (finite_mulSupport_matrixOperator_companion_single _ z)
      (finite_mulSupport_matrixOperator_companion_single _ w)

private theorem wittOperator_apply (x : BigWittVector ⊤ R) (z : algebraicNK1 A) :
    wittOperator A x z = ∏ᶠ m, factor A m (x.coeff (m + 1)) z :=
  rfl

private theorem coe_wittOperator_ofNilpotent (x : BigWittVector ⊤ R) {ν : Matrix ι ι A}
    (hν : IsNilpotent ν) {n : ℕ} (hn : ν.map (monomial 1) ^ n = 0) {u : GL ι A[X]}
    (hu : (u : Matrix ι ι A[X]) =
      PowerSeries.aevalOfPowEqZero _ hn (PowerSeries.tprodOneSubCMulXPow x.coeff)) :
    (wittOperator A x (ofNilpotent ν hν) : AlgebraicK1 A[X]) =
      AlgebraicK1.mkOfFintype A[X] ι u := by
  rw [wittOperator_apply, finprod_eq_prod_of_mulSupport_subset _
    (mulSupport_factor_ofNilpotent_subset x.coeff hν hn)]
  refine coe_prod_factor_ofNilpotent n x.coeff hν hn (hu.trans ?_)
  -- Modulo `X ^ n` the characteristic series is the product of its first `n` factors.
  rw [PowerSeries.aevalOfPowEqZero_apply, PowerSeries.aevalOfPowEqZero_apply]
  congr 1
  ext d
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split_ifs with hd
  · exact PowerSeries.jet_eq_jet_iff.1 (PowerSeries.jet_tprodOneSubCMulXPow n x.coeff) d
      (Nat.lt_succ_of_lt hd)
  · rfl

private theorem wittOperator_add (x y : BigWittVector ⊤ R) :
    wittOperator A (x + y) = wittOperator A x * wittOperator A y := by
  ext k ν hν : 2
  obtain ⟨n, hn⟩ := Matrix.isNilpotent_map_monomial_iff.2 hν
  have hunit (z : BigWittVector ⊤ R) : IsUnit (PowerSeries.aevalOfPowEqZero _ hn
      (PowerSeries.tprodOneSubCMulXPow z.coeff)) :=
    (PowerSeries.isUnit_iff_constantCoeff.2 (by simp)).map _
  obtain ⟨u, hu⟩ := hunit x
  obtain ⟨v, hv⟩ := hunit y
  have hadd : PowerSeries.tprodOneSubCMulXPow (x + y).coeff =
      PowerSeries.tprodOneSubCMulXPow x.coeff * PowerSeries.tprodOneSubCMulXPow y.coeff := by
    simp only [← BigWitt.coe_powerSeriesEquiv_inv, map_add, toMul_add, Subgroup.coe_mul, mul_inv,
      Units.val_mul]
  rw [_root_.mul_apply, Subgroup.coe_mul, coe_wittOperator_ofNilpotent x hν hn hu,
    coe_wittOperator_ofNilpotent y hν hn hv, ← map_mul]
  exact coe_wittOperator_ofNilpotent _ hν hn (by rw [Units.val_mul, hu, hv, hadd, map_mul])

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

/-- **The action on an arbitrary class.** The big Witt vector `x` acts by the product over `m` of the
operators of the companion matrices of `t ^ (m + 1) - x_{m + 1}`, which correspond to the factors
`1 - x_{m + 1} t ^ (m + 1)` of the characteristic series. Almost all factors of the product are
trivial (`TauCeti.algebraicNK1.finite_mulSupport_matrixOperator_companion_single`). -/
theorem toMul_wittAction_apply (x : BigWittVector ⊤ R) (z : Additive (algebraicNK1 A)) :
    (wittAction R A x z).toMul = ∏ᶠ m, matrixOperator A
      (Matrix.companion (Pi.single (0 : Fin (m + 1)) (x.coeff (m + 1)))) z.toMul :=
  (rfl)

/-- **The symbol law.** Let `a(t) = ∏_{d ≥ 1} (1 - x_d t ^ d)` be the characteristic series of the
big Witt vector `x`, and `ν` a nilpotent matrix over `A`. Then `x` sends `[1 - νX]` to the class
`[a(νX)]` of the value of `a` at the nilpotent matrix `νX`. -/
theorem coe_wittAction_ofNilpotent (x : BigWittVector ⊤ R) {ν : Matrix ι ι A} (hν : IsNilpotent ν)
    {n : ℕ} (hn : ν.map (monomial 1) ^ n = 0) {u : GL ι A[X]}
    (hu : (u : Matrix ι ι A[X]) =
      PowerSeries.aevalOfPowEqZero _ hn (PowerSeries.tprodOneSubCMulXPow x.coeff)) :
    ((wittAction R A x (.ofMul (ofNilpotent ν hν))).toMul : AlgebraicK1 A[X]) =
      AlgebraicK1.mkOfFintype A[X] ι u := by
  rw [toMul_wittAction_apply, ← wittOperator_apply, toMul_ofMul,
    coe_wittOperator_ofNilpotent x hν hn hu]

/-- **Reduction to matrix operators.** For each class `z` of `NK₁(A)` there is an `N` such that a big
Witt vector `x` acts on `z` by the operator of any matrix `f` over `R` whose reversed characteristic
polynomial `det(1 - t f)` agrees with the characteristic series `∏_{d ≥ 1} (1 - x_d t ^ d)` in the
degrees below `N`. -/
theorem exists_forall_wittAction_eq_ofMul_matrixOperator (z : Additive (algebraicNK1 A)) :
    ∃ N, ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] {x : BigWittVector ⊤ R}
      {f : Matrix κ κ R},
      (∀ d < N, f.charpolyRev.coeff d =
        PowerSeries.coeff d (PowerSeries.tprodOneSubCMulXPow x.coeff)) →
      wittAction R A x z = .ofMul (matrixOperator A f z.toMul) := by
  obtain ⟨z, rfl⟩ := Additive.ofMul.surjective z
  obtain ⟨k, ν, hν, rfl⟩ := exists_ofNilpotent_eq z
  obtain ⟨n, hn⟩ := Matrix.isNilpotent_map_monomial_iff.2 hν
  refine ⟨n, fun {κ} _ _ _ x f h ↦ Additive.toMul.injective (Subtype.ext ?_)⟩
  obtain ⟨u, hu⟩ := isUnit_aeval_of_isNilpotent ⟨n, hn⟩ (f.coeff_charpolyRev_zero ▸ isUnit_one)
  rw [toMul_ofMul, toMul_ofMul, coe_matrixOperator_ofNilpotent f hν hu]
  refine coe_wittAction_ofNilpotent x hν hn (hu.trans ?_)
  rw [PowerSeries.aevalOfPowEqZero_apply, PowerSeries.aeval_trunc_eq_aeval_of_pow_eq_zero hn
    fun d hd ↦ (h d hd).symm]

/-- If the characteristic series `∏_{d ≥ 1} (1 - x_d t ^ d)` of the big Witt vector `x` is the
reversed characteristic polynomial `det(1 - t f)` of a matrix `f` over `R`, then `x` acts on
`NK₁(A)` by the operator of `f`. -/
theorem wittAction_eq_ofMul_matrixOperator {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {x : BigWittVector ⊤ R} {f : Matrix κ κ R}
    (h : (f.charpolyRev : PowerSeries R) = PowerSeries.tprodOneSubCMulXPow x.coeff)
    (z : Additive (algebraicNK1 A)) :
    wittAction R A x z = .ofMul (matrixOperator A f z.toMul) := by
  obtain ⟨N, hN⟩ := exists_forall_wittAction_eq_ofMul_matrixOperator (R := R) z
  exact hN fun d _ ↦ by rw [← h, Polynomial.coeff_coe]

/-- The Teichmüller representative of `r` sends `[1 - νX]` to `[1 - rνX]`. -/
@[simp]
theorem wittAction_teichmuller_ofNilpotent (r : R) {ν : Matrix ι ι A} (hν : IsNilpotent ν) :
    wittAction R A (BigWittVector.teichmuller ⊤ r) (.ofMul (ofNilpotent ν hν)) =
      .ofMul (ofNilpotent (r • ν) (hν.smul r)) := by
  obtain ⟨n, hn⟩ := Matrix.isNilpotent_map_monomial_iff.2 hν
  obtain ⟨u, hu⟩ := Matrix.isUnit_one_sub_map_monomial_one_iff.2 (hν.smul r)
  refine Additive.toMul.injective (Subtype.ext ?_)
  rw [toMul_ofMul, coe_ofNilpotent _ hu]
  refine coe_wittAction_ofNilpotent _ hν hn ?_
  rw [hu, ← BigWitt.coe_powerSeriesEquiv_inv, BigWitt.powerSeriesEquiv_teichmuller_inv,
    ← PowerSeries.smul_eq_C_mul, map_sub, map_one, map_smul, PowerSeries.aevalOfPowEqZero_X]
  congr 1
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_monomial]

/-- The unit of the big Witt vectors acts as the identity. -/
@[simp]
theorem wittAction_one : wittAction R A 1 = 1 := by
  ext z
  obtain ⟨z, rfl⟩ := Additive.ofMul.surjective z
  obtain ⟨k, ν, hν, rfl⟩ := exists_ofNilpotent_eq z
  rw [← map_one (BigWittVector.teichmuller ⊤), wittAction_teichmuller_ofNilpotent]
  simp

/-- **Continuity of the action.** Each class of `NK₁(A)` is annihilated by all big Witt vectors
whose restriction to a sufficiently long initial segment `{1, …, N}` vanishes. -/
theorem exists_forall_wittAction_eq_zero (z : Additive (algebraicNK1 A)) :
    ∃ N, ∀ x : BigWittVector ⊤ R, BigWittVector.restrict (T := .Ioc N) le_top x = 0 →
      wittAction R A x z = 0 := by
  obtain ⟨k, ν, hν, h⟩ := exists_ofNilpotent_eq z.toMul
  obtain ⟨n, hn⟩ := Matrix.isNilpotent_map_monomial_iff.2 hν
  refine ⟨n, fun x hx ↦ Additive.toMul.injective ?_⟩
  rw [BigWittVector.restrict_eq_zero_iff] at hx
  rw [toMul_wittAction_apply, toMul_zero]
  refine finprod_eq_one_of_forall_eq_one fun m ↦ ?_
  obtain hm | hm := lt_or_ge m n
  · rw [hx (m + 1) (BigWitt.TruncationSet.mem_Ioc.2 ⟨m.succ_pos, hm⟩)]
    exact DFunLike.congr_fun (factor_zero m) _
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
    toMul_wittAction_apply,
    (map g).map_finprod (finite_mulSupport_matrixOperator_companion_single x.coeff z.toMul),
    MonoidHom.toAdditive_apply_apply, toMul_ofMul]
  exact finprod_congr fun m ↦ by rw [map_factor φ g h, BigWittVector.coeff_map]

end TauCeti.algebraicNK1
