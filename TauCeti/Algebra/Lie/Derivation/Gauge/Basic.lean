/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.BaseChange
public import TauCeti.Algebra.Lie.Derivation.BaseChange
public import TauCeti.Algebra.Lie.InnerAutomorphism
public import TauCeti.RingTheory.Derivation.Matrix.Basic
public import TauCeti.RingTheory.Nilpotent.Exp.Basic
public import TauCeti.RingTheory.PowerSeries.Exp.Basic
public import TauCeti.RingTheory.PowerSeries.Jet.Basic
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Gauge transformations by exponentials in a Lie algebra with derivation

Let `L` be a Lie algebra over a `ℚ`-algebra `K` and let `D` be a derivation of `L`. An element `A`
of `L` is read as the connection `D + A`. If `x ∈ L` is `ad`-nilpotent, the gauge transformation
`exp x` carries `D + A` to the connection `D + D.expGauge x A`, where

`D.expGauge x A = A + ∑ₙ (ad x)ⁿ (⁅x, A⁆ - D x) / (n + 1)!`.

This is `exp (ad x) A - ∑ₙ (ad x)ⁿ (D x) / (n + 1)!` (`LieDerivation.expGauge_eq_expAd_sub`): the
first term is the adjoint action of `exp x`, and the second is the right logarithmic derivative
`D(exp x) (exp x)⁻¹`. The formula is the formal exponential of the infinitesimal gauge action
`A ↦ ⁅x, A⁆ - D x`, and it makes sense without a group whose Lie algebra is `L`. In an associative
algebra whose derivation satisfies the Leibniz rule for products, if `x` itself is nilpotent, and
not only `ad x`, then `exp x` is an element and
`D.expGauge x A = exp x * A * exp (-x) - D (exp x) * exp (-x)`
(`LieDerivation.expGauge_eq_exp_mul_mul_exp_neg_sub`). For a nilpotent matrix `x` over a commutative
differential algebra this is the gauge action `Derivation.matrixGauge` of the unipotent matrix
`exp x` (`Derivation.matrixGauge_nilpotentExpUnit`).

The operators `(A, c) ↦ (⁅x, A⁆ - c • D x, 0)` form a representation of `L` on `L × K`
(`LieDerivation.gaugeRepresentation`), which records the infinitesimal gauge action as a linear one,
and its exponential carries `(A, 1)` to `(D.expGauge x A, 1)`. So `exp (-x)` inverts the gauge
transformation by `exp x`, and the gauge transformations by the exponentials of commuting
`ad`-nilpotent elements compose.

## Main definitions

* `LieDerivation.expGauge`: the gauge transformation by the exponential of an `ad`-nilpotent
  element.
* `LieDerivation.gaugeRepresentation`: the representation of `L` on `L × K` by infinitesimal gauge
  transformations.

## Main results

* `LieDerivation.expGauge_eq_sum`: the series truncated at any length that kills `ad x`, and
  `LieDerivation.expGauge_eq_sum_of_pow_apply_eq_zero`, at any length that kills `⁅x, A⁆ - D x`.
* `LieDerivation.expGauge_mem`: a submodule stable under `ad x` that contains `A` and `⁅x, A⁆ - D x`
  contains the gauge transform.
* `LieDerivation.expGauge_neg_expGauge` and `LieDerivation.expGauge_expGauge_neg`: `exp (-x)`
  inverts the gauge transformation by `exp x`.
* `LieDerivation.expGauge_add_of_lie_eq_zero`: the gauge transformations by the exponentials of
  commuting `ad`-nilpotent elements compose.
* `LieDerivation.zero_expGauge`: for `D = 0` the gauge transformation is `exp (ad x)`.
* `LieDerivation.expGauge_eq_zero_expGauge_sub`: the contribution of `D` is the value of the power
  series `(e^X - 1) / X` at `ad x`, applied to `D x`.
* `LinearMap.map_expGauge_add`: affine maps intertwining gauge transformations.
* `LieHom.map_expGauge`: naturality in the Lie algebra with derivation.
* `Derivation.map_expGauge_of_isNilpotent`: in the extension of scalars `B ⊗ 𝔤` to a differential
  algebra `B`, naturality in `B`.
* `Derivation.expGauge_smul_of_sq_eq_zero`: the gauge transformation by the exponential of `c x` for
  a horizontal `c ∈ B` with `c ^ 2 = 0` is the infinitesimal one.
* `Derivation.expGauge_smul_one_tmul`: in the extension of scalars `B ⊗ 𝔤` to a differential
  algebra, the gauge transformation by a multiple of an element `x` with `[[x, f], x] = 2 x`, for
  example a simple root vector.
* `LieDerivation.expGauge_eq_exp_mul_mul_exp_neg_sub` and `Derivation.matrixGauge_nilpotentExpUnit`:
  the comparisons with associative algebras and with matrices, for a nilpotent element `x` and a
  nilpotent matrix `x`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §1.2.4, (1.2-4), for the gauge action.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036, where gauge transformations of the exponential form are
  used.
-/

public section

open Finset

namespace LieDerivation

section Definition

variable {K L : Type*} [CommRing K] [Algebra ℚ K] [LieRing L] [LieAlgebra K L]
  (D : LieDerivation K L L)

/-- **The gauge transformation by the exponential of an `ad`-nilpotent element.** The connection
`D + A` is carried by `exp x` to `D + D.expGauge x A`, where
`D.expGauge x A = A + ∑ₙ (ad x)ⁿ (⁅x, A⁆ - D x) / (n + 1)!`. If `ad x` is not nilpotent this takes
the junk value `A` (`LieDerivation.expGauge_of_not_isNilpotent`). -/
noncomputable def expGauge (x A : L) : L :=
  A + ∑ n ∈ range (nilpotencyClass (LieAlgebra.ad K L x)),
    algebraMap ℚ K ((n + 1).factorial : ℚ)⁻¹ • (LieAlgebra.ad K L x ^ n) (⁅x, A⁆ - D x)

/-- The series defining `D.expGauge x A` may be truncated at any `N` with `(ad x) ^ N = 0`. -/
theorem expGauge_eq_sum {x : L} {N : ℕ} (hx : LieAlgebra.ad K L x ^ N = 0) (A : L) :
    D.expGauge x A = A + ∑ n ∈ range N,
      algebraMap ℚ K ((n + 1).factorial : ℚ)⁻¹ • (LieAlgebra.ad K L x ^ n) (⁅x, A⁆ - D x) := by
  rw [expGauge]
  congr 1
  refine sum_subset (range_subset_range.2 (csInf_le' hx)) fun n _ hn ↦ ?_
  rw [mem_range, not_lt] at hn
  rw [pow_eq_zero_of_le hn (pow_nilpotencyClass ⟨N, hx⟩), LinearMap.zero_apply, smul_zero]

/-- For an `ad`-nilpotent `x`, the series defining `D.expGauge x A` may be truncated at any `N` for
which `(ad x) ^ N` kills `⁅x, A⁆ - D x`. This `N` may depend on `A`. -/
theorem expGauge_eq_sum_of_pow_apply_eq_zero {x A : L} {N : ℕ}
    (hx : IsNilpotent (LieAlgebra.ad K L x))
    (hN : (LieAlgebra.ad K L x ^ N) (⁅x, A⁆ - D x) = 0) :
    D.expGauge x A = A + ∑ n ∈ range N,
      algebraMap ℚ K ((n + 1).factorial : ℚ)⁻¹ • (LieAlgebra.ad K L x ^ n) (⁅x, A⁆ - D x) := by
  obtain ⟨M, hM⟩ := hx
  rw [D.expGauge_eq_sum (pow_eq_zero_of_le (le_max_right N M) hM)]
  congr 1
  refine (sum_subset (range_subset_range.2 (le_max_left N M)) fun n _ hn ↦ ?_).symm
  rw [Module.End.pow_map_zero_of_le (not_lt.1 (mt mem_range.2 hn)) hN, smul_zero]

/-- If `ad x` is not nilpotent, `D.expGauge x A` takes the junk value `A`. -/
theorem expGauge_of_not_isNilpotent {x : L} (hx : ¬ IsNilpotent (LieAlgebra.ad K L x)) (A : L) :
    D.expGauge x A = A := by
  rw [expGauge, Nat.eq_zero_of_not_pos (mt isNilpotent_of_pos_nilpotencyClass hx), range_zero,
    sum_empty, add_zero]

/-- The gauge transformation by `exp 0` is the identity. -/
@[simp]
theorem expGauge_zero_left (A : L) : D.expGauge 0 A = A := by
  simp [D.expGauge_eq_sum (x := 0) (N := 1) (by simp)]

/-- If `x` is horizontal for the connection `D + A`, that is `D x = ⁅x, A⁆`, then `exp x` fixes this
connection. -/
theorem expGauge_of_apply_eq_lie {x A : L} (h : D x = ⁅x, A⁆) : D.expGauge x A = A := by
  simp [expGauge, h]

/-- A submodule that is stable under the bracket with `x` and contains `A` and `⁅x, A⁆ - D x`
contains the gauge transform of `A` by `exp x`. -/
theorem expGauge_mem {S : Submodule K L} {x A : L} (hx : ∀ y ∈ S, ⁅x, y⁆ ∈ S) (hA : A ∈ S)
    (hxA : ⁅x, A⁆ - D x ∈ S) : D.expGauge x A ∈ S :=
  add_mem hA <| sum_mem fun n _ ↦ S.smul_mem _ <|
    Module.End.pow_apply_mem_of_forall_mem n hx _ hxA

/-- The gauge transformation by `exp x` is the adjoint action `exp (ad x)` minus the right
logarithmic derivative of `exp x`, written as a series in `ad x`. -/
theorem expGauge_eq_expAd_sub [LieAlgebra ℚ L] {x : L} {N : ℕ}
    (hx : LieAlgebra.ad K L x ^ N = 0) (A : L) :
    D.expGauge x A =
      TauCeti.expAd (K := K) x (IsNilpotent.exists_pow_apply_eq_zero ⟨N, hx⟩) A -
        ∑ n ∈ range N, ((n + 1).factorial : ℚ)⁻¹ • (LieAlgebra.ad K L x ^ n) (D x) := by
  have hx' : (LieAlgebra.ad K L x ^ (N + 1)) A = 0 := by
    rw [pow_succ', hx, mul_zero, LinearMap.zero_apply]
  rw [D.expGauge_eq_sum hx, TauCeti.expAd_apply_eq_sum _ hx', sum_range_succ']
  simp only [algebraMap_smul, map_sub, smul_sub, sum_sub_distrib, pow_zero, one_apply_eq_self,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  simp only [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply]
  abel

/-- For the zero derivation, the gauge transformation by `exp x` is the inner automorphism
`exp (ad x)`. -/
theorem zero_expGauge [LieAlgebra ℚ L] {x : L} (hx : IsNilpotent (LieAlgebra.ad K L x)) (A : L) :
    (0 : LieDerivation K L L).expGauge x A =
      TauCeti.expAd (K := K) x hx.exists_pow_apply_eq_zero A := by
  obtain ⟨N, hN⟩ := hx
  simp [expGauge_eq_expAd_sub _ hN]

/-- **The contribution of the derivation to the gauge transformation.** The gauge transformation by
`exp x` for `D` is the one for the zero derivation minus the right logarithmic derivative of
`exp x`, which is the value of the power series `(e^X - 1) / X` at `ad x`, applied to `D x`. For
`[LieAlgebra ℚ L]` the first term is `exp (ad x) A` (`LieDerivation.zero_expGauge`). -/
theorem expGauge_eq_zero_expGauge_sub {x : L} {N : ℕ} (hx : LieAlgebra.ad K L x ^ N = 0) (A : L) :
    D.expGauge x A = (0 : LieDerivation K L L).expGauge x A -
      PowerSeries.aevalOfPowEqZero (LieAlgebra.ad K L x) hx (PowerSeries.expSubOneDivX K)
        (D x) := by
  rw [D.expGauge_eq_sum hx, expGauge_eq_sum _ hx, PowerSeries.aevalOfPowEqZero_apply,
    PowerSeries.aeval_trunc, LinearMap.sum_apply]
  simp only [PowerSeries.coeff_expSubOneDivX, one_div, coe_zero, Pi.zero_apply, sub_zero, map_sub,
    smul_sub, sum_sub_distrib, LinearMap.smul_apply]
  abel

/-- **Affine maps intertwining gauge transformations.** Let `T : L → L'` be linear and `z ∈ L'`, and
let `x ∈ L` and `x' ∈ L'` satisfy `T ⁅x, y⁆ = ⁅x', T y⁆` for all `y` and
`D' x' = T (D x) + ⁅x', z⁆`. Then the affine map `A ↦ T A + z` carries the gauge transform of `A` by
`exp x` to the gauge transform of `T A + z` by `exp x'`.

The map `T` need not preserve brackets. For instance, it may be a homomorphism of Lie algebras
followed by multiplication by a scalar, as in the pullback of connections along a change of
coordinate. -/
theorem _root_.LinearMap.map_expGauge_add {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (T : L →ₗ[K] L') {D : LieDerivation K L L} {D' : LieDerivation K L' L'} {x : L} {x' z : L'}
    (hT : ∀ y, T ⁅x, y⁆ = ⁅x', T y⁆) (hD : D' x' = T (D x) + ⁅x', z⁆)
    (hx : IsNilpotent (LieAlgebra.ad K L x)) (hx' : IsNilpotent (LieAlgebra.ad K L' x')) (A : L) :
    T (D.expGauge x A) + z = D'.expGauge x' (T A + z) := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨N', hN'⟩ := hx'
  have had (n : ℕ) (y : L) :
      T ((LieAlgebra.ad K L x ^ n) y) = (LieAlgebra.ad K L' x' ^ n) (T y) := by
    simpa using LinearMap.congr_fun (Module.End.commute_pow_left_of_commute
      (f := T) (g := LieAlgebra.ad K L x) (g₂ := LieAlgebra.ad K L' x')
      (LinearMap.ext fun y ↦ (hT y).symm) n).symm y
  rw [D.expGauge_eq_sum (pow_eq_zero_of_le (le_max_left N N') hN),
    D'.expGauge_eq_sum (pow_eq_zero_of_le (le_max_right N N') hN'), hD, lie_add,
    add_sub_add_right_eq_sub, add_right_comm]
  simp only [map_add, map_sum, map_smul, had, map_sub, hT]

/-- **Naturality of the gauge transformation.** A homomorphism `g` of Lie algebras that commutes
with the derivations at `x` carries the gauge transform of `A` by `exp x` to that of `g A` by
`exp (g x)`. -/
theorem _root_.LieHom.map_expGauge {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (g : L →ₗ⁅K⁆ L') {D : LieDerivation K L L} {D' : LieDerivation K L' L'} {x : L}
    (hD : D' (g x) = g (D x)) (hx : IsNilpotent (LieAlgebra.ad K L x))
    (hgx : IsNilpotent (LieAlgebra.ad K L' (g x))) (A : L) :
    g (D.expGauge x A) = D'.expGauge (g x) (g A) := by
  simpa using (g : L →ₗ[K] L').map_expGauge_add (z := 0) (by simp) (by simpa using hD) hx hgx A

/-! ### The representation by infinitesimal gauge transformations -/

section Representation

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The representation by infinitesimal gauge transformations.** The element `x` of `L` acts on
`L × K` by `(A, c) ↦ (⁅x, A⁆ - c • D x, 0)`, so that on the affine hyperplane `c = 1` it is the
infinitesimal gauge action `A ↦ ⁅x, A⁆ - D x`. -/
def gaugeRepresentation : L →ₗ⁅K⁆ Module.End K (L × K) where
  toFun x := (LinearMap.inl K L K) ∘ₗ
    ((LieAlgebra.ad K L x).coprod (-(LinearMap.toSpanSingleton K L (D x))))
  map_add' x y := by
    ext <;> simp [add_comm]
  map_smul' c x := by
    ext <;> simp
  map_lie' {x y} := by
    refine LinearMap.ext fun ⟨A, c⟩ ↦ ?_
    simp [Ring.lie_def, smul_sub]
    abel

omit [Algebra ℚ K] in
/-- The infinitesimal gauge transformation by `x`, evaluated at `(A, c)`. -/
@[simp]
theorem gaugeRepresentation_apply_apply (x A : L) (c : K) :
    D.gaugeRepresentation x (A, c) = (⁅x, A⁆ - c • D x, 0) := by
  simp [gaugeRepresentation, sub_eq_add_neg]

omit [Algebra ℚ K] in
/-- The positive powers of an infinitesimal gauge transformation. -/
theorem gaugeRepresentation_pow_succ_apply (x A : L) (c : K) (n : ℕ) :
    (D.gaugeRepresentation x ^ (n + 1)) (A, c) =
      ((LieAlgebra.ad K L x ^ n) (⁅x, A⁆ - c • D x), 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih]; simp [pow_succ']

omit [Algebra ℚ K] in
/-- An `ad`-nilpotent element acts nilpotently by infinitesimal gauge transformations. -/
theorem isNilpotent_gaugeRepresentation {x : L} (hx : IsNilpotent (LieAlgebra.ad K L x)) :
    IsNilpotent (D.gaugeRepresentation x) := by
  obtain ⟨N, hN⟩ := hx
  refine ⟨N + 1, LinearMap.ext fun ⟨A, c⟩ ↦ ?_⟩
  simp [gaugeRepresentation_pow_succ_apply, hN]

/-- **The gauge transformation is the exponential of the infinitesimal one.** -/
theorem exp_gaugeRepresentation_apply [Module ℚ L] {x : L}
    (hx : IsNilpotent (LieAlgebra.ad K L x)) (A : L) :
    IsNilpotent.exp (D.gaugeRepresentation x) (A, 1) = (D.expGauge x A, 1) := by
  obtain ⟨N, hN⟩ := hx
  have hkill : D.gaugeRepresentation x ^ (N + 1) = 0 := LinearMap.ext fun ⟨A, c⟩ ↦ by
    simp [gaugeRepresentation_pow_succ_apply, hN]
  rw [IsNilpotent.exp_eq_sum hkill, D.expGauge_eq_sum hN, sum_range_succ']
  simp [gaugeRepresentation_pow_succ_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum,
    add_comm A]

/-- The gauge transformation by `exp (-x)` inverts the one by `exp x`. -/
@[simp]
theorem expGauge_neg_expGauge (x A : L) : D.expGauge (-x) (D.expGauge x A) = A := by
  by_cases hx : IsNilpotent (LieAlgebra.ad K L x)
  swap
  · rw [D.expGauge_of_not_isNilpotent (by rwa [map_neg, isNilpotent_neg_iff]),
      D.expGauge_of_not_isNilpotent hx]
  let : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  have hx' : IsNilpotent (LieAlgebra.ad K L (-x)) := by rw [map_neg]; exact hx.neg
  have h := D.exp_gaugeRepresentation_apply hx' (D.expGauge x A)
  rw [← D.exp_gaugeRepresentation_apply hx, ← mul_apply_eq_comp, map_neg,
    IsNilpotent.exp_neg_mul_exp_self (D.isNilpotent_gaugeRepresentation hx)] at h
  exact (congrArg Prod.fst h).symm

/-- The gauge transformation by `exp x` inverts the one by `exp (-x)`. -/
@[simp]
theorem expGauge_expGauge_neg (x A : L) : D.expGauge x (D.expGauge (-x) A) = A := by
  simpa using D.expGauge_neg_expGauge (-x) A

/-- **Gauge transformations by commuting exponentials compose**: if `x` and `y` are `ad`-nilpotent
and commute, then `exp (x + y)` acts on connections as `exp x` after `exp y`. -/
theorem expGauge_add_of_lie_eq_zero {x y : L} (h : ⁅x, y⁆ = 0)
    (hx : IsNilpotent (LieAlgebra.ad K L x)) (hy : IsNilpotent (LieAlgebra.ad K L y)) (A : L) :
    D.expGauge (x + y) A = D.expGauge x (D.expGauge y A) := by
  let : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  have hc : Commute (LieAlgebra.ad K L x) (LieAlgebra.ad K L y) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, h, map_zero]
  have hc' : Commute (D.gaugeRepresentation x) (D.gaugeRepresentation y) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, h, map_zero]
  have hxy : IsNilpotent (LieAlgebra.ad K L (x + y)) := by
    rw [map_add]
    exact hc.isNilpotent_add hx hy
  have h₁ := D.exp_gaugeRepresentation_apply hxy A
  rw [map_add, IsNilpotent.exp_add_of_commute hc' (D.isNilpotent_gaugeRepresentation hx)
    (D.isNilpotent_gaugeRepresentation hy), mul_apply_eq_comp,
    D.exp_gaugeRepresentation_apply hy, D.exp_gaugeRepresentation_apply hx] at h₁
  exact (Prod.ext_iff.1 h₁).1.symm

end Representation

end Definition

/-! ### Comparison with associative algebras and matrices -/

section Associative

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A : Type*} [CommRing K] [Algebra ℚ K] [Ring A] [Algebra K A] [Algebra ℚ A]

/-- **Comparison with associative algebras.** Let `D` satisfy the Leibniz rule for the product of an
associative algebra `A`, and let `x` be nilpotent. Then `D.expGauge x` is the gauge action
`M ↦ g M g⁻¹ - D(g) g⁻¹` of the unit `g = exp x`. -/
theorem expGauge_eq_exp_mul_mul_exp_neg_sub (D : LieDerivation K A A)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) {x : A} (hx : IsNilpotent x) (M : A) :
    D.expGauge x M = IsNilpotent.exp x * M * IsNilpotent.exp (-x) -
      D (IsNilpotent.exp x) * IsNilpotent.exp (-x) := by
  obtain ⟨N, hN⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hx
  -- Work in `End A`, where `D` is an element and conjugation by `exp x` is `exp (ad x)`.
  let l : A →ₗ⁅K⁆ Module.End K A := (Algebra.lmul K A).toLieHom
  have hmul (a : A) : l a = LinearMap.mulLeft K a := by ext; simp [l]
  have hl : IsNilpotent (l x) := by rwa [hmul, LinearMap.isNilpotent_mulLeft_iff]
  have hzero : D 1 = 0 := by simpa using hD 1 1
  have hbr : ⁅l x, (D : A →ₗ[K] A) + l M⁆ = l (⁅x, M⁆ - D x) := by
    ext a
    simp [l, Ring.lie_def, hD, mul_add, mul_assoc]
    abel
  have had (n : ℕ) (z : A) : (LieAlgebra.ad K (Module.End K A) (l x) ^ n) (l z) =
      l ((LieAlgebra.ad K A x ^ n) z) :=
    (l.map_ad_pow x n z).symm
  have hkill : (LieAlgebra.ad K (Module.End K A) (l x) ^ (N + 1)) ((D : A →ₗ[K] A) + l M) = 0 := by
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, hbr, had, hN, LinearMap.zero_apply,
      map_zero]
  -- Evaluate `exp X * Y * exp (-X) = exp (ad X) Y` at `1`, for `X = l x` and `Y = D + l M`.
  have key := congr($(TauCeti.expAd_apply_eq_exp_mul_exp_neg (K := K) (y := (D : A →ₗ[K] A) + l M)
    hl) 1)
  rw [TauCeti.expAd_apply_eq_sum _ hkill, sum_range_succ'] at key
  simp only [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, hbr, had] at key
  have hexp : D (IsNilpotent.exp x) * IsNilpotent.exp (-x) =
      -(IsNilpotent.exp x * D (IsNilpotent.exp (-x))) := by
    rw [eq_neg_iff_add_eq_zero, ← hD, IsNilpotent.exp_mul_exp_neg_self hx, hzero]
  rw [D.expGauge_eq_sum hN, hexp]
  rw [pow_zero, one_apply_eq_self, ← map_neg, hmul x, hmul (-x), hx.exp_mulLeft_apply,
    hx.neg.exp_mulLeft_apply] at key
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hmul,
    LinearMap.mulLeft_apply, mul_one, hzero, zero_add,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, LieDerivation.coeFn_coe] at key
  simp only [algebraMap_smul]
  linear_combination (norm := (simp only [mul_add, mul_assoc]; abel)) key

end Associative

end LieDerivation

namespace Derivation

section ExtendScalars

open LieAlgebra
open scoped TensorProduct

variable {K 𝔤 B : Type*} [CommRing K] [Algebra ℚ K] [LieRing 𝔤] [LieAlgebra K 𝔤] [CommRing B]
  [Algebra K B]

variable {B' : Type*} [CommRing B'] [Algebra K B']

/-- **Gauge transformations are natural in the differential algebra.** A homomorphism `g : B → B'`
of `K`-algebras with derivations carries the gauge transform of `A` by the exponential of an
`ad`-nilpotent `x` to the gauge transform of the image of `A` by the exponential of the image of
`x`. -/
theorem map_expGauge_of_isNilpotent {δ : Derivation K B B} {δ' : Derivation K B' B'}
    (g : B →ₐ[K] B') (hg : ∀ b, δ' (g b) = g (δ b)) {x : B ⊗[K] 𝔤}
    (hx : IsNilpotent (ad K (B ⊗[K] 𝔤) x)) (A : B ⊗[K] 𝔤) :
    ExtendScalars.map g LieHom.id ((Lie.Derivation.ofDerivation 𝔤 δ).expGauge x A) =
      (Lie.Derivation.ofDerivation 𝔤 δ').expGauge (ExtendScalars.map g LieHom.id x)
        (ExtendScalars.map g LieHom.id A) :=
  LieHom.map_expGauge _ (Lie.Derivation.ofDerivation_map g hg _ x) hx
    (by simpa using ExtendScalars.isNilpotent_ad_smul_map g hx 1) A

/-- **First-order gauge transformations.** For a horizontal element `c` of the differential algebra
with `c ^ 2 = 0`, the exponential of `c x` changes the connection `δ + A` by `c (⁅x, A⁆ - δ x)`. -/
theorem expGauge_smul_of_sq_eq_zero {δ : Derivation K B B} {c : B} (hδ : δ c = 0) (hc : c ^ 2 = 0)
    (x A : B ⊗[K] 𝔤) :
    (Lie.Derivation.ofDerivation 𝔤 δ).expGauge (c • x) A =
      A + c • (⁅x, A⁆ - Lie.Derivation.ofDerivation 𝔤 δ x) := by
  have had (y : B ⊗[K] 𝔤) : ⁅c • x, c • y⁆ = 0 := by
    rw [smul_lie, lie_smul, smul_smul, ← sq, hc, zero_smul]
  have h : ⁅c • x, A⁆ - Lie.Derivation.ofDerivation 𝔤 δ (c • x) =
      c • (⁅x, A⁆ - Lie.Derivation.ofDerivation 𝔤 δ x) := by
    rw [Lie.Derivation.ofDerivation_leibniz, hδ, zero_smul, add_zero, smul_lie, smul_sub]
  have hnil : IsNilpotent (ad K (B ⊗[K] 𝔤) (c • x)) := ⟨2, LinearMap.ext fun y ↦ by
    rw [sq, mul_apply_eq_comp, ad_apply, ad_apply, smul_lie c x y, had, LinearMap.zero_apply]⟩
  rw [LieDerivation.expGauge_eq_sum_of_pow_apply_eq_zero _ (N := 1) hnil
      (by rw [pow_one, h, ad_apply, had]),
    Finset.sum_range_one, h]
  simp

/-- **Infinitesimal gauge transformations over a square-zero element.** Let `d` be a derivation of
`B` that changes the connection `δ + A` by the infinitesimal gauge transformation `δ x + ⁅A, x⁆`,
and let `ι : B → B'` be a homomorphism that intertwines `δ` with a derivation `δ'` of `B'`. Let `φ`
be another homomorphism, of the form `φ = ι + ε (ι ∘ d)`, where `δ' ε = 0` and `ε ^ 2 = 0`. Then the
gauge transformation of `δ' + ι(A)` by `exp (-ε ι(x))` is `δ' + φ(A)`. -/
theorem map_eq_expGauge {δ d : Derivation K B B} {δ' : Derivation K B' B'} {ι φ : B →ₐ[K] B'}
    {ε : B'} (hι : ∀ b, δ' (ι b) = ι (δ b)) (hδ : δ' ε = 0) (hε : ε ^ 2 = 0)
    (hφ : ∀ b, φ b = ι b + ε * ι (d b)) {A x : B ⊗[K] 𝔤}
    (hx : Lie.Derivation.ofDerivation 𝔤 d A = Lie.Derivation.ofDerivation 𝔤 δ x + ⁅A, x⁆) :
    ExtendScalars.map φ LieHom.id A = (Lie.Derivation.ofDerivation 𝔤 δ').expGauge
      (ε • -ExtendScalars.map ι LieHom.id x) (ExtendScalars.map ι LieHom.id A) := by
  have h : ⁅-ExtendScalars.map ι LieHom.id x, ExtendScalars.map ι LieHom.id A⁆ -
      Lie.Derivation.ofDerivation 𝔤 δ' (-ExtendScalars.map ι LieHom.id x) =
        ExtendScalars.map ι LieHom.id (Lie.Derivation.ofDerivation 𝔤 d A) := by
    rw [hx, map_add, LieHom.map_lie, ← Lie.Derivation.ofDerivation_map ι hι, map_neg, neg_lie,
      lie_skew, sub_neg_eq_add, add_comm]
  rw [expGauge_smul_of_sq_eq_zero hδ hε, h, ExtendScalars.map_eq_add_smul_map hφ]

/-- **The gauge transformation by a multiple of a root vector.** Let `x` and `f` satisfy
`⁅⁅x, f⁆, x⁆ = 2 x`, as the elements `e` and `f` of an `sl₂` triple do, or a suitably scaled simple
root vector `x` and a sum `f` of negative simple root vectors. Let `w` satisfy `⁅w, x⁆ = c x`, and
let `s x` be `ad`-nilpotent. Then the exponential of `s x` carries the connection `δ + f + w` to
`δ + f + w + s ⁅x, f⁆ - (δ s + c s + s ^ 2) x`. -/
theorem expGauge_smul_one_tmul (δ : Derivation K B B) {x f : 𝔤} (hxf : ⁅⁅x, f⁆, x⁆ = 2 • x)
    {w : B ⊗[K] 𝔤} {c : B} (hw : ⁅w, (1 : B) ⊗ₜ[K] x⁆ = c • 1 ⊗ₜ x) {s : B}
    (hnil : IsNilpotent (ad K (B ⊗[K] 𝔤) (s • 1 ⊗ₜ x))) :
    (Lie.Derivation.ofDerivation 𝔤 δ).expGauge (s • 1 ⊗ₜ x) (1 ⊗ₜ f + w) =
      1 ⊗ₜ f + w + s • 1 ⊗ₜ ⁅x, f⁆ - (δ s + c * s + s ^ 2) • 1 ⊗ₜ x := by
  have hxw : ⁅(1 : B) ⊗ₜ[K] x, w⁆ = -(c • 1 ⊗ₜ x) := by rw [← hw, lie_skew]
  have hxxf : ⁅(1 : B) ⊗ₜ[K] x, (1 : B) ⊗ₜ[K] ⁅x, f⁆⁆ = -((2 : B) • 1 ⊗ₜ x) := by
    rw [ExtendScalars.bracket_tmul, one_mul, ← lie_skew, hxf, TensorProduct.tmul_neg,
      TensorProduct.tmul_smul, two_smul, two_smul]
  have hD : Lie.Derivation.ofDerivation 𝔤 δ (s • 1 ⊗ₜ x) = δ s • 1 ⊗ₜ x := by
    simp [TensorProduct.smul_tmul']
  -- The first two terms of the series; the others vanish.
  have hu : ⁅s • (1 : B) ⊗ₜ[K] x, 1 ⊗ₜ f + w⁆ -
      Lie.Derivation.ofDerivation 𝔤 δ (s • 1 ⊗ₜ x) =
        s • 1 ⊗ₜ ⁅x, f⁆ - (δ s + c * s) • 1 ⊗ₜ x := by
    simp only [hD, smul_lie, lie_add, hxw, ExtendScalars.bracket_tmul, one_mul]
    module
  have hu' : ⁅s • (1 : B) ⊗ₜ[K] x, s • 1 ⊗ₜ ⁅x, f⁆ - (δ s + c * s) • (1 : B) ⊗ₜ[K] x⁆ =
      (2 : K) • (-s ^ 2) • 1 ⊗ₜ x := by
    simp only [smul_lie, lie_sub, lie_smul, hxxf, lie_self, two_smul K]
    module
  have h2 : algebraMap ℚ K ((1 + 1).factorial : ℚ)⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
    simp
  have hpow : (ad K (B ⊗[K] 𝔤) (s • 1 ⊗ₜ x) ^ 2) (⁅s • (1 : B) ⊗ₜ[K] x, 1 ⊗ₜ f + w⁆ -
      Lie.Derivation.ofDerivation 𝔤 δ (s • 1 ⊗ₜ x)) = 0 := by
    rw [hu, pow_two, mul_apply_eq_comp, ad_apply, ad_apply, hu']
    simp
  rw [LieDerivation.expGauge_eq_sum_of_pow_apply_eq_zero _ hnil hpow, hu]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul, one_apply_eq_self, ad_apply, hu',
    smul_smul, h2]
  module

end ExtendScalars

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A n : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype n] [DecidableEq n]
  (D : Derivation R A A)

/-- **Comparison with matrices.** For a nilpotent matrix `x`, the gauge action of the invertible
matrix `exp x` on connection matrices is `LieDerivation.expGauge` for the entrywise derivation. -/
theorem matrixGauge_nilpotentExpUnit [Algebra ℚ R] [Algebra ℚ A] {x : Matrix n n A}
    (hx : IsNilpotent x) (M : Matrix n n A) :
    D.matrixGauge (TauCeti.nilpotentExpUnit hx) M = (D.matrixLieDerivation n).expGauge x M := by
  rw [LieDerivation.expGauge_eq_exp_mul_mul_exp_neg_sub _ (by simp [D.map_matrix_mul]) hx,
    matrixGauge_def, TauCeti.coe_nilpotentExpUnit, TauCeti.coe_inv_nilpotentExpUnit,
    matrixLieDerivation_apply]

end Derivation
