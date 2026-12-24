/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.RingTheory.Polynomial.Gauss.Norm
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.GroupWithZero.MapMul
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Analysis.Normed.Algebra.Logarithm.Ultrametric
import TauCeti.Analysis.Normed.Field.UnitsBall
import TauCeti.Analysis.Normed.Field.ZPowers
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.GroupTheory.Divisible.Basic
import TauCeti.NumberTheory.Padics.FermatLittle

/-!
# The Iwasawa logarithm

Let `K` be a normed field over `ℚ_[p]`. The logarithm series `log (1 + z) = ∑ (-1) ^ (n + 1) zⁿ / n`
converges only on the open unit disc, and turns products of principal units into sums there. When
`K` is complete and has the Iwasawa decomposition (below), the *Iwasawa logarithm* `log_p` extends
it to all of `Kˣ` by the normalization `log_p p = 0`.

Say that `K` has the *Iwasawa decomposition* (`TauCeti.HasIwasawaDecomposition`) when every
nonzero `x` has an *admissible pair*: a natural number `N > 0` and an integer `m` such that
`x ^ N p ^ (-m)` is a principal unit, `‖x ^ N p ^ (-m) - 1‖ < 1`. Then `log_p x` is forced to be
`N⁻¹ log (x ^ N p ^ (-m))`. This value does not depend on the pair, because two admissible pairs
`(N, m)` and `(N', m')` satisfy `m N' = m' N` (compare norms) and so give the same principal unit
`x ^ (N N') p ^ (-m N')`, and the series turns powers into multiples. The resulting function is
additive on nonzero products. Thus a complete field with the decomposition has exactly one *Iwasawa
logarithm* (`TauCeti.existsUnique_isIwasawaLog`): a function `L` with `L 0 = 0`, `L p = 0`,
`L (x y) = L x + L y` for nonzero `x` and `y`, and `L (1 + z) = log (1 + z)` for `‖z‖ < 1`
(`TauCeti.IsIwasawaLog`). It is `TauCeti.localIwasawaLog p K`.

The field `ℚ_[p]` has the decomposition: every nonzero `x` is `p ^ v u` with `u` a unit of `ℤ_[p]`,
and `u ^ (p - 1)` is a principal unit by Fermat's little theorem. The same holds for every finite
extension of `ℚ_[p]` and for `ℂ_[p]` (not proved in this file), but not for every complete normed
field over `ℚ_[p]`: in the completion of `ℚ_[p](T)` for the Gauss norm, no positive power of `T` is
a power of `p` times a principal unit. We prove this obstruction assuming the norm of every
polynomial value at `t` dominates its Gauss norm at a fixed nonzero real parameter `c`. The
completion gives equality for `t = T` and `c = 1`. We do not construct it here.

The branch comparison `TauCeti.IsIwasawaLog.natCast_mul_eq_of_map_mul` describes the other
extensions: a function `ℓ` that is additive on nonzero products and agrees with the series on the
disc satisfies `N ℓ x = N log_p x + m ℓ p` for every admissible pair `(N, m)` of `x`, so it differs
from `log_p` on `Kˣ` only through its value at `p` when the field has the decomposition.

## Main definitions

* `TauCeti.HasIwasawaDecomposition p K`: every nonzero element has an admissible pair.
* `TauCeti.IsIwasawaLog p L`: `L` is an Iwasawa logarithm.
* `TauCeti.localIwasawaLog p K`: the value read off a chosen admissible pair; the Iwasawa
  logarithm of `K` when `K` is complete over `ℚ_[p]` with the decomposition.

## Main results

* `TauCeti.IsIwasawaLog.map_pow`, `map_zpow`, `map_inv`, `map_div`, `map_prod`,
  `map_neg_eq_map` and `eq_zero_of_pow_eq_one`: an Iwasawa logarithm is a homomorphism from `Kˣ`
  to `K` that vanishes on the roots of unity and is even.
* `TauCeti.IsIwasawaLog.natCast_mul_eq_of_map_mul`: the branch comparison.
* `TauCeti.IsIwasawaLog.eq_of_hasIwasawaDecomposition`: uniqueness.
* `TauCeti.IsIwasawaLog.toContinuousMonoidHom`: the continuous logarithm on the group of units.
* `TauCeti.IsIwasawaLog.map_of_continuous`: compatibility with continuous field embeddings.
* `TauCeti.HasIwasawaDecomposition.of_denseRange`: transfer along a dense continuous embedding.
* `TauCeti.hasIwasawaDecomposition_iff`: the defining property of the decomposition.
* `TauCeti.norm_zpow_natCast_eq_norm_natCast_zpow_of_norm_pow_mul_zpow_sub_one_lt_one` and
  `TauCeti.mul_natCast_eq_mul_natCast_of_norm_pow_mul_zpow_sub_one_lt_one`:
  an admissible pair `(N, m)` of `x` has `‖x‖ ^ N = ‖p‖ ^ m`, so the ratio `m / N` depends only
  on `x`.
* `TauCeti.localIwasawaLog_one`: `log_p 1 = 0`.
* `TauCeti.localIwasawaLog_eq`: the value of `log_p` through any admissible pair;
  `TauCeti.localIwasawaLog_of_not_exists`: the junk value without one.
* `TauCeti.isIwasawaLog_localIwasawaLog` and `TauCeti.existsUnique_isIwasawaLog`: existence and
  uniqueness for a complete normed field over `ℚ_[p]` with the decomposition.
* `TauCeti.exists_addMonoidHom_apply_eq_and_eq_log_of_not_exists`: in a complete field the
  logarithm on principal units extends to a homomorphism on `Kˣ` with independently prescribed
  values at `p` and at a unit without an admissible pair.
* `TauCeti.not_hasIwasawaDecomposition_of_gaussNorm_le_norm_aeval`: the Gauss bound at `t` for
  `c ≠ 0` rules out the Iwasawa decomposition.
* `TauCeti.exists_addMonoidHom_apply_eq_and_eq_log_of_gaussNorm_le_norm_aeval`: in a complete
  field the Gauss bound at a unit `t` suffices to prescribe both values, even for `c = 0`.
* `TauCeti.hasIwasawaDecomposition_padic`: `ℚ_[p]` has the decomposition.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Proposition 5.4.
* H. Furusho, *p-adic multiple zeta values I*, Invent. Math. 155 (2004), §2.1.
* R. Coleman, *Dilogarithms, regulators and p-adic L-functions*, Invent. Math. 69 (1982), §I.
-/

public section

noncomputable section

open Filter NormedSpace
open scoped Topology

namespace TauCeti

section Defs

variable (p : ℕ) (K : Type*) [NormedField K]

/-- A normed field `K` has the *Iwasawa decomposition* at `p` when some positive power of every
nonzero `x` is a power of `p` times a principal unit: `‖x ^ N * p ^ (-m) - 1‖ < 1` for some
`N > 0` and `m : ℤ`. -/
def HasIwasawaDecomposition : Prop :=
  ∀ x : K, x ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ m : ℤ, ‖x ^ N * (p : K) ^ (-m) - 1‖ < 1

variable {p K} in
/-- The defining property of the Iwasawa decomposition: every nonzero `x` has an admissible pair
`(N, m)`, with `N > 0` and `‖x ^ N * p ^ (-m) - 1‖ < 1`. -/
theorem hasIwasawaDecomposition_iff : HasIwasawaDecomposition p K ↔
    ∀ x : K, x ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ m : ℤ, ‖x ^ N * (p : K) ^ (-m) - 1‖ < 1 :=
  Iff.rfl

variable {K} in
/-- `L` is an *Iwasawa logarithm*: it vanishes at `0` and at `p`, is additive on nonzero products,
and agrees with the logarithm series `log (1 + z)` on the open unit disc. -/
structure IsIwasawaLog (L : K → K) : Prop where
  /-- The junk value at zero. -/
  map_zero : L 0 = 0
  /-- The normalization at `p`. -/
  map_p : L p = 0
  /-- Additivity on nonzero products. -/
  map_mul {x y : K} : x ≠ 0 → y ≠ 0 → L (x * y) = L x + L y
  /-- Agreement with the logarithm series on the open unit disc. -/
  map_one_add {z : K} : ‖z‖ < 1 → L (1 + z) = log (1 + z)

/-- The candidate Iwasawa logarithm of `K`: for `x` with an admissible pair, the value
`N⁻¹ log (x ^ N p ^ (-m))` read off a chosen admissible pair `(N, m)`; the junk value `0` when `x`
has no admissible pair, in particular at `0` (`TauCeti.localIwasawaLog_of_not_exists`). For a
complete normed field over `ℚ_[p]` the value does not depend on the chosen pair
(`TauCeti.localIwasawaLog_eq`), and when the field also has the Iwasawa decomposition this is the
Iwasawa logarithm (`TauCeti.isIwasawaLog_localIwasawaLog`). -/
def localIwasawaLog (x : K) : K :=
  open scoped Classical in
  if h : ∃ N : ℕ, 0 < N ∧ ∃ m : ℤ, ‖x ^ N * (p : K) ^ (-m) - 1‖ < 1 then
    (h.choose : K)⁻¹ * log (x ^ h.choose * (p : K) ^ (-h.choose_spec.2.choose))
  else 0

variable {p K} in
/-- Without an admissible pair, `localIwasawaLog` takes the junk value `0`. -/
theorem localIwasawaLog_of_not_exists {x : K}
    (h : ¬ ∃ N : ℕ, 0 < N ∧ ∃ m : ℤ, ‖x ^ N * (p : K) ^ (-m) - 1‖ < 1) :
    localIwasawaLog p K x = 0 :=
  dite_eq_right_of_eq_false (eq_false h)

/-- The Iwasawa logarithm vanishes at `0`. -/
@[simp]
theorem localIwasawaLog_zero : localIwasawaLog p K 0 = 0 := by
  refine localIwasawaLog_of_not_exists fun ⟨N, hN, m, h⟩ ↦ ?_
  rw [zero_pow hN.ne', zero_mul, zero_sub, norm_neg, norm_one] at h
  exact lt_irrefl _ h

end Defs

/-- The Iwasawa decomposition passes along a continuous ring map with dense image
into an ultrametric normed field. -/
theorem HasIwasawaDecomposition.of_denseRange {p : ℕ} {K E : Type*}
    [NormedField K] [NormedField E] [IsUltrametricDist E]
    (hK : HasIwasawaDecomposition p K) (f : K →+* E) (hf : Continuous f)
    (hd : DenseRange f) : HasIwasawaDecomposition p E := by
  refine hasIwasawaDecomposition_iff.mpr fun x hx ↦ ?_
  have h : ContinuousAt (fun y ↦ ‖x / y - 1‖) x :=
    ((continuousAt_const.div continuousAt_id hx).sub continuousAt_const).norm
  obtain ⟨y, hy⟩ := hd.mem_nhds (s := {y | ‖x / y - 1‖ < 1})
    (h.eventually (gt_mem_nhds (by simp [hx])))
  have hu : ‖x / f y - 1‖ < 1 := hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨N, hN, m, hm⟩ := hasIwasawaDecomposition_iff.mp hK y hy0
  have hv : ‖f y ^ N * (p : E) ^ (-m) - 1‖ < 1 := by
    simpa only [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] using
      norm_map_lt_one_of_continuousAt_zero (fun z _ _ ↦ norm_pow z _) hf.continuousAt hm
  refine ⟨N, hN, m, ?_⟩
  have he : x / f y * f y = x := div_mul_cancel₀ _ ((map_ne_zero_iff f f.injective).mpr hy0)
  simpa only [← mul_assoc, ← mul_pow, he] using
    norm_mul_sub_one_lt le_rfl (norm_pow_sub_one_lt_one hu N) hv

section Multiplicative

variable {K : Type*} [NormedField K] {ℓ : K → K}

/-- For a function additive on nonzero products that agrees with the logarithm series on the
open unit disc, an admissible pair `(N, m)` of `x` gives `N ℓ x - m ℓ p = log (x ^ N p ^ (-m))`. -/
private theorem natCast_mul_sub_eq_log
    (hmul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → ℓ (x * y) = ℓ x + ℓ y)
    (hlog : ∀ {z : K}, ‖z‖ < 1 → ℓ (1 + z) = log (1 + z)) {p : ℕ} {x : K} (hx : x ≠ 0)
    {N : ℕ} {m : ℤ} (h : ‖x ^ N * (p : K) ^ (-m) - 1‖ < 1) :
    N * ℓ x - m * ℓ p = log (x ^ N * (p : K) ^ (-m)) := by
  have hone : ℓ 1 = 0 := by simpa [log_one] using hlog (z := 0) (by simp)
  have hu := hlog h
  rw [add_sub_cancel] at hu
  rcases eq_or_ne m 0 with rfl | hm
  · rw [neg_zero, zpow_zero, mul_one] at hu ⊢
    rw [← hu, map_pow_of_map_mul hmul hone hx, nsmul_eq_mul]
    simp
  -- A nonzero exponent forces `p ≠ 0`, since otherwise `x ^ N p ^ (-m) - 1 = -1`.
  have hp : (p : K) ≠ 0 := by
    rintro hp
    rw [hp, zero_zpow _ (neg_ne_zero.mpr hm), mul_zero, zero_sub, norm_neg, norm_one] at h
    exact lt_irrefl _ h
  rw [← hu, hmul (pow_ne_zero N hx) (zpow_ne_zero _ hp), map_pow_of_map_mul hmul hone hx,
    map_zpow_of_map_mul hmul hone hp, nsmul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

end Multiplicative

namespace IsIwasawaLog

variable {p : ℕ} {K : Type*} [NormedField K] {L : K → K}

/-- An Iwasawa logarithm vanishes at `1`. -/
theorem map_one (hL : IsIwasawaLog p L) : L 1 = 0 := by
  simpa [log_one] using hL.map_one_add (z := 0) (by simp)

/-- An Iwasawa logarithm is the logarithm series on the principal units. -/
theorem map_of_norm_sub_one_lt_one (hL : IsIwasawaLog p L) {x : K} (hx : ‖x - 1‖ < 1) :
    L x = log x := by
  simpa using hL.map_one_add hx

/-- Restrict an Iwasawa logarithm to the units as a continuous homomorphism to the additive
field. -/
def toContinuousMonoidHom [CompleteSpace K] (hL : IsIwasawaLog p L) :
    Kˣ →ₜ* Multiplicative K := by
  let f : Kˣ →* Multiplicative K :=
    { toFun := fun u ↦ Multiplicative.ofAdd (L (u : K))
      map_one' := congrArg Multiplicative.ofAdd hL.map_one
      map_mul' := fun u v ↦ congrArg Multiplicative.ofAdd (hL.map_mul u.ne_zero v.ne_zero) }
  refine ⟨f, continuous_of_continuousAt_one f ?_⟩
  rcases NormedField.discreteTopology_or_nontriviallyNormedField K with hK | ⟨hK, rfl⟩
  · exact continuous_of_discreteTopology.continuousAt
  let := hK
  have hlog : ContinuousAt (log : K → K) 1 := (analyticAt_log_one K K).continuousAt
  have hcoe : ContinuousAt (fun u : Kˣ ↦ (u : K)) 1 := Units.continuous_val.continuousAt
  have hcomp : ContinuousAt (fun u : Kˣ ↦ log (u : K)) 1 := hlog.comp_of_eq hcoe Units.val_one
  have hcont : ContinuousAt (fun u : Kˣ ↦ Multiplicative.ofAdd (log (u : K))) 1 :=
    ContinuousAt.comp' continuous_ofAdd.continuousAt hcomp
  refine hcont.congr ?_
  have hball : ∀ᶠ u : Kˣ in 𝓝 (1 : Kˣ), (u : K) ∈ Metric.ball (1 : K) 1 :=
    hcoe (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [hball] with u hu
  exact congrArg Multiplicative.ofAdd
    (hL.map_of_norm_sub_one_lt_one (by simpa [Metric.mem_ball, dist_eq_norm] using hu)).symm

/-- The bundled logarithm evaluates to the field logarithm on a unit. -/
@[simp]
theorem toContinuousMonoidHom_apply [CompleteSpace K] (hL : IsIwasawaLog p L) (u : Kˣ) :
    hL.toContinuousMonoidHom u = Multiplicative.ofAdd (L (u : K)) :=
  (rfl)

/-- An Iwasawa logarithm turns powers of nonzero elements into multiples. -/
theorem map_pow (hL : IsIwasawaLog p L) {x : K} (hx : x ≠ 0) (n : ℕ) : L (x ^ n) = n * L x := by
  rw [map_pow_of_map_mul hL.map_mul hL.map_one hx n, nsmul_eq_mul]

/-- An Iwasawa logarithm turns integer powers of nonzero elements into multiples. -/
theorem map_zpow (hL : IsIwasawaLog p L) {x : K} (hx : x ≠ 0) (n : ℤ) : L (x ^ n) = n * L x := by
  rw [map_zpow_of_map_mul hL.map_mul hL.map_one hx n, zsmul_eq_mul]

/-- An Iwasawa logarithm turns inverses of nonzero elements into negatives. -/
theorem map_inv (hL : IsIwasawaLog p L) {x : K} (hx : x ≠ 0) : L x⁻¹ = -L x :=
  map_inv_of_map_mul hL.map_mul hL.map_one hx

/-- An Iwasawa logarithm turns quotients of nonzero elements into differences. -/
theorem map_div (hL : IsIwasawaLog p L) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    L (x / y) = L x - L y := by
  rw [div_eq_mul_inv, hL.map_mul hx (inv_ne_zero hy), hL.map_inv hy, sub_eq_add_neg]

/-- An Iwasawa logarithm turns finite products of nonzero elements into sums. -/
theorem map_prod (hL : IsIwasawaLog p L) {ι : Type*} (s : Finset ι) {f : ι → K}
    (hf : ∀ i ∈ s, f i ≠ 0) : L (∏ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hL.map_one]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      hL.map_mul (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]

/-- An Iwasawa logarithm vanishes at the roots of unity of positive order. -/
theorem eq_zero_of_pow_eq_one [CharZero K] (hL : IsIwasawaLog p L) {x : K} {n : ℕ} (hn : 0 < n)
    (h : x ^ n = 1) : L x = 0 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at h
    exact zero_ne_one h
  have h' := hL.map_pow hx n
  rw [h, hL.map_one, eq_comm, mul_eq_zero] at h'
  exact h'.resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- An Iwasawa logarithm is even. -/
theorem map_neg_eq_map [CharZero K] (hL : IsIwasawaLog p L) (x : K) : L (-x) = L x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  rw [← neg_one_mul, hL.map_mul (neg_ne_zero.mpr one_ne_zero) hx,
    hL.eq_zero_of_pow_eq_one two_pos (by norm_num), zero_add]

/-- **The branch comparison.** If `ℓ` is additive on nonzero products and agrees with the
logarithm series on the open unit disc, then `N ℓ x = N L x + m ℓ p` for every admissible pair
`(N, m)` of a nonzero `x`. Thus `ℓ` differs from the Iwasawa logarithm only through `ℓ p`. -/
theorem natCast_mul_eq_of_map_mul (hL : IsIwasawaLog p L) {ℓ : K → K}
    (hmul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → ℓ (x * y) = ℓ x + ℓ y)
    (hlog : ∀ {z : K}, ‖z‖ < 1 → ℓ (1 + z) = log (1 + z)) {x : K} (hx : x ≠ 0) {N : ℕ} {m : ℤ}
    (h : ‖x ^ N * (p : K) ^ (-m) - 1‖ < 1) : N * ℓ x = N * L x + m * ℓ p := by
  have hℓ := natCast_mul_sub_eq_log hmul hlog hx h
  have hL' := natCast_mul_sub_eq_log hL.map_mul hL.map_one_add hx h
  rw [hL.map_p, mul_zero, sub_zero] at hL'
  linear_combination hℓ - hL'

/-- **Uniqueness of the Iwasawa logarithm.** Two Iwasawa logarithms of a field of characteristic
zero with the Iwasawa decomposition are equal. -/
theorem eq_of_hasIwasawaDecomposition [CharZero K] (hK : HasIwasawaDecomposition p K)
    (hL : IsIwasawaLog p L) {L' : K → K} (hL' : IsIwasawaLog p L') : L' = L := by
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hL.map_zero, hL'.map_zero]
  obtain ⟨N, hN, m, h⟩ := hasIwasawaDecomposition_iff.mp hK x hx
  have := hL.natCast_mul_eq_of_map_mul hL'.map_mul hL'.map_one_add hx h
  rw [hL'.map_p, mul_zero, add_zero] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne') this

/-- A continuous field homomorphism intertwines the Iwasawa logarithms if its source is complete,
has characteristic zero and admits the Iwasawa decomposition. -/
theorem map_of_continuous [CharZero K] [CompleteSpace K] {E F : Type*} [NormedField E]
    [FunLike F K E] [RingHomClass F K E] {M : E → E} (hL : IsIwasawaLog p L)
    (hM : IsIwasawaLog p M) (hK : HasIwasawaDecomposition p K) (f : F)
    (hf : Continuous f) (x : K) : f (L x) = M (f x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hL.map_zero, _root_.map_zero, hM.map_zero]
  obtain ⟨N, hN, m, hu⟩ := hasIwasawaDecomposition_iff.mp hK x hx
  let u := x ^ N * (p : K) ^ (-m)
  have hu' : ‖f u - 1‖ < 1 := by
    simpa only [map_sub, _root_.map_one] using
      norm_map_lt_one_of_continuousAt_zero (fun y _ _ ↦ norm_pow y _) hf.continuousAt hu
  have hfu : f u = f x ^ N * (p : E) ^ (-m) := by
    simp only [u, _root_.map_mul, _root_.map_pow, map_zpow₀, map_natCast]
  have : CharZero E := charZero_of_injective_ringHom (RingHom.injective (f : K →+* E))
  have hlog : f (log u) = log (f u) := by
    rcases eq_or_ne u 1 with h | h
    · simp only [h, _root_.map_one, log_one, _root_.map_zero]
    let : NontriviallyNormedField K := .ofNormNeOne ⟨u - 1, sub_ne_zero.mpr h, hu.ne⟩
    exact map_log_of_summable f hf (logSeries_summable_of_norm_lt_one K K hu)
  have hsource : (N : K) * L x = log u := by
    simpa only [hL.map_p, mul_zero, sub_zero, u] using
      natCast_mul_sub_eq_log hL.map_mul hL.map_one_add hx hu
  have htarget : (N : E) * M (f x) = log (f u) := by
    have hv : ‖f x ^ N * (p : E) ^ (-m) - 1‖ < 1 := by rwa [← hfu]
    simpa only [hM.map_p, mul_zero, sub_zero, hfu] using
      natCast_mul_sub_eq_log hM.map_mul hM.map_one_add ((map_ne_zero f).mpr hx) hv
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne' : (N : E) ≠ 0)
  calc
    (N : E) * f (L x) = f ((N : K) * L x) := by rw [_root_.map_mul, map_natCast]
    _ = (N : E) * M (f x) := by rw [hsource, hlog, htarget]

end IsIwasawaLog

section Construction

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- The norm relation `‖x‖ ^ N = ‖p‖ ^ m` of an admissible pair `(N, m)` of `x`, that is, one with
`‖x ^ N p ^ (-m) - 1‖ < 1`. -/
theorem norm_zpow_natCast_eq_norm_natCast_zpow_of_norm_pow_mul_zpow_sub_one_lt_one
    {x : K} {N : ℕ} {m : ℤ}
    (h : ‖x ^ N * (p : K) ^ (-m) - 1‖ < 1) : ‖x‖ ^ (N : ℤ) = ‖(p : K)‖ ^ m := by
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hu : ‖x ^ N * (p : K) ^ (-m)‖ = 1 :=
    norm_eq_one_of_norm_one_sub_lt_one (by rwa [norm_sub_rev])
  rw [norm_mul, norm_pow, norm_zpow, zpow_neg,
    mul_inv_eq_one₀ (zpow_ne_zero _ (norm_ne_zero_iff.mpr natCast_p_ne_zero))] at hu
  rw [zpow_natCast, hu]

/-- Two admissible pairs `(N, m)` and `(N', m')` of the same element satisfy `m N' = m' N`, so the
ratio `m / N` depends only on the element. -/
theorem mul_natCast_eq_mul_natCast_of_norm_pow_mul_zpow_sub_one_lt_one {x : K} {N N' : ℕ} {m m' : ℤ}
    (h : ‖x ^ N * (p : K) ^ (-m) - 1‖ < 1) (h' : ‖x ^ N' * (p : K) ^ (-m') - 1‖ < 1) :
    m * N' = m' * N := by
  have hp1 : ‖(p : K)‖ ≠ 1 := by
    rw [norm_natCast_p (p := p)]
    exact (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)).ne
  refine zpow_right_injective₀ (norm_pos_iff.mpr natCast_p_ne_zero) hp1
    (?_ : ‖(p : K)‖ ^ (m * N') = ‖(p : K)‖ ^ (m' * N))
  rw [zpow_mul, zpow_mul,
    ← norm_zpow_natCast_eq_norm_natCast_zpow_of_norm_pow_mul_zpow_sub_one_lt_one h,
    ← norm_zpow_natCast_eq_norm_natCast_zpow_of_norm_pow_mul_zpow_sub_one_lt_one h',
    ← zpow_mul, ← zpow_mul, mul_comm]

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] K] in
/-- Raising a scaled element `x p ^ (-m)` to the `k`-th power. -/
private theorem mul_zpow_neg_pow (x : K) (m : ℤ) (k : ℕ) :
    (x * (p : K) ^ (-m)) ^ k = x ^ k * (p : K) ^ (-(m * k)) := by
  rw [mul_pow, ← zpow_natCast ((p : K) ^ (-m)), ← zpow_mul, neg_mul]

/-- The Iwasawa logarithm vanishes at `1`: an admissible pair `(N, m)` of `1` has `m = 0`. -/
@[simp]
theorem localIwasawaLog_one : localIwasawaLog p K 1 = 0 := by
  unfold localIwasawaLog
  split_ifs with h
  · have hm :=
      mul_natCast_eq_mul_natCast_of_norm_pow_mul_zpow_sub_one_lt_one h.choose_spec.2.choose_spec
      (by simp : ‖(1 : K) ^ 1 * (p : K) ^ (-(0 : ℤ)) - 1‖ < 1)
    rw [Nat.cast_one, mul_one, zero_mul] at hm
    rw [hm, one_pow, neg_zero, zpow_zero, mul_one, log_one, mul_zero]
  · rfl

variable [CompleteSpace K]

/-- **Independence of the admissible pair.** Two admissible pairs `(N, m)` and `(N', m')` of `x`
give the same value `N⁻¹ log (x ^ N p ^ (-m)) = N'⁻¹ log (x ^ N' p ^ (-m'))`. -/
private theorem inv_natCast_mul_log_eq {x : K} {N N' : ℕ} {m m' : ℤ} (hN : 0 < N) (hN' : 0 < N')
    (h : ‖x ^ N * (p : K) ^ (-m) - 1‖ < 1) (h' : ‖x ^ N' * (p : K) ^ (-m') - 1‖ < 1) :
    (N : K)⁻¹ * log (x ^ N * (p : K) ^ (-m)) = (N' : K)⁻¹ * log (x ^ N' * (p : K) ^ (-m')) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  -- Both principal units have the same power `x ^ (N N') p ^ (-m N')`.
  have hpow : (x ^ N * (p : K) ^ (-m)) ^ N' = (x ^ N' * (p : K) ^ (-m')) ^ N := by
    rw [mul_zpow_neg_pow, mul_zpow_neg_pow, ← pow_mul, ← pow_mul, mul_comm N N',
      mul_natCast_eq_mul_natCast_of_norm_pow_mul_zpow_sub_one_lt_one h h']
  have hlog := congrArg log hpow
  rw [log_pow_of_norm_sub_one_lt_one h, log_pow_of_norm_sub_one_lt_one h'] at hlog
  have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN0' : (N' : K) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
  field_simp
  linear_combination hlog

/-- **The Iwasawa logarithm through an admissible pair.** If `‖x ^ N p ^ (-m) - 1‖ < 1` with
`N > 0`, then `localIwasawaLog p K x = N⁻¹ log (x ^ N p ^ (-m))`. -/
theorem localIwasawaLog_eq {x : K} {N : ℕ} {m : ℤ} (hN : 0 < N)
    (h : ‖x ^ N * (p : K) ^ (-m) - 1‖ < 1) :
    localIwasawaLog p K x = (N : K)⁻¹ * log (x ^ N * (p : K) ^ (-m)) := by
  have hex : ∃ N : ℕ, 0 < N ∧ ∃ m : ℤ, ‖x ^ N * (p : K) ^ (-m) - 1‖ < 1 := ⟨N, hN, m, h⟩
  -- `split_ifs` discharges the negative branch with `hex`.
  unfold localIwasawaLog
  split_ifs
  exact inv_natCast_mul_log_eq hex.choose_spec.1 hN hex.choose_spec.2.choose_spec h

/-- On the principal units the Iwasawa logarithm is the logarithm series. -/
theorem localIwasawaLog_of_norm_sub_one_lt_one {x : K} (hx : ‖x - 1‖ < 1) :
    localIwasawaLog p K x = log x := by
  rw [localIwasawaLog_eq (N := 1) (m := 0) one_pos (by simpa using hx)]
  simp

/-- The Iwasawa logarithm vanishes at `p`. -/
@[simp]
theorem localIwasawaLog_natCast_p : localIwasawaLog p K p = 0 := by
  rw [localIwasawaLog_eq (N := 1) (m := 1) one_pos (by simp [natCast_p_ne_zero])]
  simp [natCast_p_ne_zero, log_one]

/-- **Existence of the Iwasawa logarithm.** On a complete normed field over `ℚ_[p]` with the
Iwasawa decomposition, `localIwasawaLog p K` is an Iwasawa logarithm. -/
theorem isIwasawaLog_localIwasawaLog (hK : HasIwasawaDecomposition p K) :
    IsIwasawaLog p (localIwasawaLog p K) where
  map_zero := localIwasawaLog_zero p K
  map_p := localIwasawaLog_natCast_p
  map_one_add {z} hz := localIwasawaLog_of_norm_sub_one_lt_one (by rwa [add_sub_cancel_left])
  map_mul {x y} hx hy := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
    obtain ⟨N, hN, m, h⟩ := hasIwasawaDecomposition_iff.mp hK x hx
    obtain ⟨N', hN', m', h'⟩ := hasIwasawaDecomposition_iff.mp hK y hy
    -- The pair `(N N', m N' + m' N)` is admissible for `x y`, with principal unit `u ^ N' v ^ N`.
    have hxy : (x * y) ^ (N * N') * (p : K) ^ (-(m * N' + m' * N)) =
        (x ^ N * (p : K) ^ (-m)) ^ N' * (y ^ N' * (p : K) ^ (-m')) ^ N := by
      rw [mul_zpow_neg_pow, mul_zpow_neg_pow, neg_add, zpow_add₀ natCast_p_ne_zero, mul_pow,
        ← pow_mul, ← pow_mul, mul_comm N' N]
      ring
    have hu := norm_pow_sub_one_lt_one h N'
    have hv := norm_pow_sub_one_lt_one h' N
    rw [localIwasawaLog_eq hN h, localIwasawaLog_eq hN' h',
      localIwasawaLog_eq (Nat.mul_pos hN hN')
        (by rw [hxy]; exact norm_mul_sub_one_lt le_rfl hu hv),
      hxy, log_mul_of_norm_sub_one_lt_one hu hv, log_pow_of_norm_sub_one_lt_one h,
      log_pow_of_norm_sub_one_lt_one h']
    have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hN0' : (N' : K) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
    push_cast
    field_simp

/-- **The Iwasawa logarithm exists and is unique** on a complete normed field over `ℚ_[p]` with
the Iwasawa decomposition. -/
theorem existsUnique_isIwasawaLog (hK : HasIwasawaDecomposition p K) :
    ∃! L : K → K, IsIwasawaLog p L :=
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  ⟨localIwasawaLog p K, isIwasawaLog_localIwasawaLog hK,
    fun _ hL ↦ (isIwasawaLog_localIwasawaLog hK).eq_of_hasIwasawaDecomposition hK hL⟩

open Additive in
/-- In a complete normed field `K` over `ℚ_[p]`, if `t` has no admissible pair, the logarithm
on principal units extends to a homomorphism on `Kˣ` with any prescribed values `a` at `t`
and `b` at `p`. Taking `b = 0` gives the Iwasawa normalization. -/
theorem exists_addMonoidHom_apply_eq_and_eq_log_of_not_exists {t : Kˣ}
    (ht : ¬ ∃ N : ℕ, 0 < N ∧ ∃ m : ℤ, ‖(t : K) ^ N * (p : K) ^ (-m) - 1‖ < 1)
    (a b : K) :
    ∃ L : Additive Kˣ →+ K, L (ofMul t) = a ∧
      L (ofMul (Units.mk0 (p : K) natCast_p_ne_zero)) = b ∧
      ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → L (ofMul u) = log (u : K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  -- Extend the series from the principal units by Baer’s criterion.
  let S := (unitsBallSubgroup K one_pos le_rfl).toAddSubgroup
  have mem (u : Additive Kˣ) : u ∈ S ↔ ‖(u.toMul : K) - 1‖ < 1 := by simp [S]
  let g : S →+ K := AddMonoidHom.mk' (fun u ↦ log (u.val.toMul : K)) fun u v ↦ by
    rw [AddSubgroup.coe_add, toMul_add, Units.val_mul]
    exact log_mul_of_norm_sub_one_lt_one ((mem _).mp u.property) ((mem _).mp v.property)
  obtain ⟨L, hL⟩ := (Module.Baer.of_isDivisibleBy K).extension_property_addMonoidHom
    S.subtype S.subtype_injective g
  -- No nonzero power of p has norm one, so we can correct L at p while fixing S.
  let P := ofMul (Units.mk0 (p : K) natCast_p_ne_zero)
  have hP (n : ℤ) : ((n • P).toMul : K) = (p : K) ^ n := by simp [P]
  have hp := (norm_natCast_eq_norm_padic (K := K) p).trans_lt (Padic.norm_p_lt_one (p := p))
  have hp' (n : ℤ) (hn : n ≠ 0) : n • P ∉ S := by
    rw [mem, hP, norm_sub_rev, not_lt]
    exact one_le_norm_one_sub_of_norm_ne_one (norm_zpow_ne_one hp.ne hn)
  obtain ⟨v, hv, hvp⟩ := S.exists_addMonoidHom_eq_zero_and_apply_eq hp' (b - L P)
  -- No nonzero power of t belongs to the subgroup generated by S and p.
  let T := S ⊔ AddSubgroup.zmultiples P
  have hd (n : ℤ) (hn : n ≠ 0) : n • ofMul t ∉ T := by
    intro h
    -- Invert a negative power to obtain a positive exponent for the admissible pair.
    have h' : n.natAbs • ofMul t ∈ T := by
      obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;> simpa using h
    obtain ⟨u, hu, y, hy, he⟩ := AddSubgroup.mem_sup.mp h'
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    rw [eq_sub_iff_add_eq.mpr he, sub_eq_add_neg, ← neg_smul, mem] at hu
    refine ht ⟨n.natAbs, Int.natAbs_pos.mpr hn, m, ?_⟩
    simpa only [toMul_add, Units.val_mul, hP, toMul_nsmul, toMul_ofMul,
      Units.val_pow_eq_pow_val] using hu
  obtain ⟨w, hw, hwt⟩ := T.exists_addMonoidHom_eq_zero_and_apply_eq hd (a - (v + L) (ofMul t))
  refine ⟨w + (v + L), by rw [add_apply, hwt, sub_add_cancel], ?_, fun u hu ↦ ?_⟩
  · have hwP := hw P (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples P))
    rw [add_apply, hwP, zero_add, add_apply, hvp, sub_add_cancel]
  · have hu' := (mem (ofMul u)).mpr hu
    rw [add_apply, hw _ (AddSubgroup.mem_sup_left hu'), zero_add, add_apply, hv _ hu', zero_add]
    simpa only [g, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, AddMonoidHom.mk'_apply,
      toMul_ofMul] using DFunLike.congr_fun hL ⟨ofMul u, hu'⟩

end Construction

section Gauss
open Polynomial Additive

variable {p : ℕ} [Fact p.Prime] {c : ℝ}

/-- Under the Gauss bound at `t`, subtracting `1` from a positive power of `t` scaled by a
power of `p` gives an element of norm at least one. -/
private theorem one_le_norm_pow_mul_p_zpow_sub_one {K : Type*} [DivisionRing K] [Norm K]
    [Algebra ℚ_[p] K] {t : K}
    (ht : ∀ f : ℚ_[p][X], f.gaussNorm (NormedField.toAbsoluteValue ℚ_[p]) c ≤ ‖aeval t f‖)
    {n : ℕ} (hn : 0 < n) (m : ℤ) :
    1 ≤ ‖t ^ n * (p : K) ^ (-m) - 1‖ := by
  simpa only [map_zpow₀, map_natCast] using
    one_le_norm_pow_mul_algebraMap_sub_one_of_gaussNorm_le_norm_aeval ht hn ((p : ℚ_[p]) ^ (-m))

variable {K : Type*} [NormedField K] [Algebra ℚ_[p] K]

/-- If the norm of each polynomial over `ℚ_[p]` evaluated at `t` dominates its Gauss norm
at a nonzero parameter `c`, then the normed field `K` fails the Iwasawa decomposition at `p`. -/
theorem not_hasIwasawaDecomposition_of_gaussNorm_le_norm_aeval {t : K} (hc : c ≠ 0)
    (ht : ∀ f : ℚ_[p][X], f.gaussNorm (NormedField.toAbsoluteValue ℚ_[p]) c ≤ ‖aeval t f‖) :
    ¬HasIwasawaDecomposition p K := by
  intro h
  have ht₀ : t ≠ 0 := by
    rintro rfl
    have h₂ : c ^ 2 ≤ 0 := by simpa [aeval_monomial] using ht (monomial 2 1)
    exact (sq_pos_of_ne_zero hc).not_ge h₂
  obtain ⟨n, hn, m, hm⟩ := hasIwasawaDecomposition_iff.mp h t ht₀
  exact (one_le_norm_pow_mul_p_zpow_sub_one ht hn m).not_gt hm

/-- Suppose the norm of each polynomial over `ℚ_[p]` evaluated at `t` in a complete normed
field `K` dominates its Gauss norm at `c`. A homomorphism from `Kˣ` to the additive group
of `K` can take independently prescribed values at `t` and `p` while agreeing with the logarithm
on principal units. -/
theorem exists_addMonoidHom_apply_eq_and_eq_log_of_gaussNorm_le_norm_aeval
    [CompleteSpace K] {t : Kˣ}
    (ht : ∀ f : ℚ_[p][X], f.gaussNorm (NormedField.toAbsoluteValue ℚ_[p]) c ≤ ‖aeval (t : K) f‖)
    (a b : K) :
    ∃ L : Additive Kˣ →+ K, L (ofMul t) = a ∧
      L (ofMul (Units.mk0 (p : K) natCast_p_ne_zero)) = b ∧
      ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → L (ofMul u) = log (u : K) := by
  -- The lower bound on inverse constants gives the upper bound on scalars.
  let _ : NormedAlgebra ℚ_[p] K := .mk fun r x ↦ by
    rw [Algebra.smul_def, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
    obtain rfl | hr := eq_or_ne r 0
    · simp
    have h : ‖r⁻¹‖ ≤ ‖algebraMap ℚ_[p] K r⁻¹‖ := by
      simpa only [aeval_C, gaussNorm_C, NormedField.toAbsoluteValue_apply] using ht (C r⁻¹)
    simpa only [map_inv₀, norm_inv, inv_inv] using inv_anti₀ (norm_pos_iff.mpr (inv_ne_zero hr)) h
  refine exists_addMonoidHom_apply_eq_and_eq_log_of_not_exists (p := p) ?_ a b
  rintro ⟨n, hn, m, hm⟩
  exact (one_le_norm_pow_mul_p_zpow_sub_one ht hn m).not_gt hm

end Gauss

variable (p : ℕ) [Fact p.Prime]

/-- **`ℚ_[p]` has the Iwasawa decomposition**: for nonzero `x` with `p`-adic valuation `v`, the
element `x ^ (p - 1) p ^ (-v (p - 1))` is the principal unit `u ^ (p - 1)`, where `x = p ^ v u`. -/
theorem hasIwasawaDecomposition_padic : HasIwasawaDecomposition p ℚ_[p] := by
  refine hasIwasawaDecomposition_iff.mpr fun x hx ↦ ?_
  -- The unit part `u = x p ^ (-v)` has norm one.
  set u : ℚ_[p] := x * (p : ℚ_[p]) ^ (-x.valuation) with hu_def
  have hu : ‖u‖ = 1 := by
    rw [norm_mul, norm_zpow, Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_p, ← zpow_neg_one,
      ← zpow_mul, ← zpow_add₀ (by simpa using (Fact.out : p.Prime).ne_zero)]
    simp
  refine ⟨p - 1, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt, x.valuation * (p - 1 : ℕ), ?_⟩
  rw [← mul_zpow_neg_pow, ← hu_def]
  -- By Fermat's little theorem `‖u ^ p - u‖ < 1`, and `u ^ (p - 1) - 1 = (u ^ p - u) u⁻¹`.
  have hu0 : u ≠ 0 := by
    rintro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have hferm : ‖u ^ p - u‖ < 1 := (Padic.norm_pow_sub_self_le hu.le).trans_lt
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt))
  have hpow : u ^ (p - 1) - 1 = (u ^ p - u) * u⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hu0, ← pow_sub_one_mul (Fact.out : p.Prime).ne_zero,
      mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  rwa [hpow, norm_mul, norm_inv, hu, inv_one, mul_one]

end TauCeti
