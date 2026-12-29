/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.TruncatedPowers.Periodicity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.ComplexShape.Basic

/-!
# The reduced homology of the weight parts of the cyclic bar construction of truncated powers

Let `Π_e = {0, 1, x, …, x ^ (e - 1)}` be the pointed monoid of truncated powers, with `e ≥ 1`, and
let `B^cy(Π_e; s)` be the part of its reduced cyclic bar construction formed by the tuples whose
exponents have sum `s`. This file computes the reduced homology of `B^cy(Π_e; s)` over a commutative
ring `k` for `s ≥ 1`. Let `d = ⌊(s - 1) / e⌋`.

* If `e` does not divide `s`, so that `s = d e + i` with `0 < i < e`, the homology is `k` in the
  degrees `2 d` and `2 d + 1`, and zero in the other degrees.
* If `e` divides `s`, so that `s = (d + 1) e`, the homology is `k / e` in degree `2 d + 1` and the
  `e`-torsion of `k` in degree `2 d + 2`, and zero in the other degrees.

This is the homology of the cofibre of the projection
`S^λ ∧ (𝕋 / C_{s/e})₊ → S^λ ∧ (𝕋 / C_s)₊` for a complex representation `λ` of the circle of
dimension `d`, where the source is a point if `e` does not divide `s`. Hesselholt and Madsen prove
that `B^cy(Π_e; s)` has this equivariant homotopy type, which is not shown here. The part of weight
zero is `S⁰`. As `B^cy(Π_e)` is the wedge of its weight parts, the groups above are the summands of
the Hochschild homology of `k[x] / (x ^ e)`
(`TauCeti.reducedCyclicBar.isColimitHomologyWeightPart`).

The proof reduces the degree by two and the weight by `e` with the periodicity map `S` and its
section `J`, until the degree is zero or one.

## Main definitions

* `TauCeti.TruncatedPowerMonoid.degreePart e s`: the weight part `B^cy(Π_e; s)`.
* `TauCeti.TruncatedPowerMonoid.constIsoDegreePartZero`: the isomorphism `S⁰ ≅ B^cy(Π_e; 0)`.
* `TauCeti.TruncatedPowerMonoid.evenChain`, `TauCeti.TruncatedPowerMonoid.oddChain`: the chains
  `J ^ m (x ^ i)` and `J ^ m (x ^ (i - 1), x)`. Every homology class is represented by a multiple of
  one of them. They are cycles, except possibly for the chain `J ^ (d + 1) (1)` of weight
  `(d + 1) e`: its boundary is `e J ^ d (x ^ (e - 1), x)`, so for `e > 1` a multiple
  `a J ^ (d + 1) (1)` is a cycle exactly when `e a = 0`.
* `TauCeti.TruncatedPowerMonoid.evenCoeff`, `TauCeti.TruncatedPowerMonoid.oddCoeff`: the linear
  functionals which detect them.
* `TauCeti.TruncatedPowerMonoid.degreePartHomologyEvenEquiv`,
  `TauCeti.TruncatedPowerMonoid.degreePartHomologyOddEquiv`: the homology of `B^cy(Π_e; d e + i)`
  in the degrees `2 d` and `2 d + 1`, for `0 < i < e`.
* `TauCeti.TruncatedPowerMonoid.degreePartSuccMulHomologyOddEquiv`,
  `TauCeti.TruncatedPowerMonoid.degreePartSuccMulHomologyEvenEquiv`: the homology of
  `B^cy(Π_e; (d + 1) e)` in the degrees `2 d + 1` and `2 d + 2`.

## Main results

* `TauCeti.TruncatedPowerMonoid.isZero_reducedHomology_degreePart`,
  `TauCeti.TruncatedPowerMonoid.isZero_reducedHomology_degreePart_succ_mul`: the vanishing in the
  other degrees.

## References

* L. Hesselholt, I. Madsen, *Cyclic polytopes and the K-theory of truncated polynomial algebras*,
  Invent. Math. 130 (1997), 73–97.
* M. Speirs, *On the K-theory of truncated polynomial algebras, revisited*,
  [arXiv:1901.10602](https://arxiv.org/abs/1901.10602).
* The Buenos Aires Cyclic Homology Group, *Cyclic homology of algebras with one generator*,
  K-Theory 5 (1991), 51–69.
-/

public section

noncomputable section

open CategoryTheory Finset Opposite

universe u

namespace TauCeti.TruncatedPowerMonoid

open reducedCyclicBar
open SimplicialObject (reducedChains)

variable {k : Type u} [CommRing k] {e n : ℕ}

/-! ### Weights -/

/-- The generator of `(y, R)` has weight `s` if the degrees of its entries have sum `s`. -/
private lemma chainCons_mem {s : ℕ} {y : TruncatedPowerMonoid.{u} e}
    {R : Fin n → TruncatedPowerMonoid.{u} e}
    (h : y ≠ 0 → (∀ i, R i ≠ 0) → degree y + ∑ i, degree (R i) = s) :
    chainCons k y R ∈ weightChains k n degree s :=
  chainMk_mem_weightChains fun hx ↦ by
    rw [Fin.sum_univ_succ]
    simpa using h (hx 0) fun i ↦ by simpa using hx i.succ

/-- If `(y, R)` has weight `s`, then the divided difference
`∑_{j < a} (y x ^ (a - 1 - j), x, x ^ j, R)` has weight `s + a`. -/
lemma dividedDifference_mem_weightChains {s a : ℕ} {y : TruncatedPowerMonoid.{u} e}
    {R : Fin n → TruncatedPowerMonoid.{u} e}
    (h : y ≠ 0 → (∀ i, R i ≠ 0) → degree y + ∑ i, degree (R i) = s) :
    dividedDifference k a y R ∈ weightChains k (n + 2) degree (s + a) := by
  rw [dividedDifference_def]
  refine sum_mem fun j hj ↦ chainCons_mem fun hy hR ↦ ?_
  have hj := mem_range.1 hj
  have h₀ : (X : TruncatedPowerMonoid.{u} e) ≠ 0 := by simpa using hR 0
  have h₁ : (X : TruncatedPowerMonoid.{u} e) ^ j ≠ 0 := by simpa using hR (Fin.succ 0)
  have h₂ := h (left_ne_zero_of_mul hy) fun i ↦ by simpa using hR i.succ.succ
  simp only [degree_mul_X_pow hy, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    degree_X (not_le.1 (X_eq_zero_iff.not.1 h₀)),
    degree_X_pow (not_le.1 (X_pow_eq_zero_iff.not.1 h₁))]
  omega

/-- The section `J` raises the weight by `e`. -/
lemma periodicitySection_mem_weightChains {s : ℕ}
    {z : (barChains k e).X n} (hz : z ∈ weightChains k n degree s) :
    periodicitySection k e n z ∈ weightChains k (n + 2) degree (s + e) := by
  refine (weightChains_le_iff (Z := (weightChains k (n + 2) degree (s + e)).comap
    (periodicitySection k e n))).2 (fun x _ hx ↦ ?_) hz
  have h := periodicitySection_chainCons k (x 0) (Fin.tail x)
  rw [chainCons, Fin.cons_self_tail] at h
  rw [Submodule.mem_comap, h]
  exact dividedDifference_mem_weightChains fun _ _ ↦ (Fin.sum_univ_succ _).symm.trans hx

/-- The periodicity map sends the generator of a tuple of weight `s` to a chain of weight `s - e`,
which is zero if `s < e`. -/
private lemma periodicityMap_chainMk_mem {s : ℕ} {x : Fin (n + 3) → TruncatedPowerMonoid.{u} e}
    (hx : ∑ i, degree (x i) = s) :
    periodicityMap k e n (chainMk k x) ∈ weightChains k n degree (s - e) ∧
      (s < e → periodicityMap k e n (chainMk k x) = 0) := by
  cases x using Fin.consCases with | _ y R
  cases R using Fin.consCases with | _ u R
  cases R using Fin.consCases with | _ v R
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hx
  simp only [Fin.cons_zero, Fin.cons_succ] at hx
  induction u with
  | zero => simp
  | X_pow a ha =>
  induction v with
  | zero => simp
  | X_pow b hb =>
  rw [degree_X_pow ha, degree_X_pow hb] at hx
  rw [periodicityMap_chainCons k ha hb]
  split_ifs with h
  · refine ⟨chainCons_mem fun hy _ ↦ ?_, fun _ ↦ by omega⟩
    rw [degree_mul_X_pow hy]
    omega
  · simp

/-- The periodicity map lowers the weight by `e`. -/
lemma periodicityMap_mem_weightChains {s : ℕ}
    {z : (barChains k e).X (n + 2)}
    (hz : z ∈ weightChains k (n + 2) degree s) :
    periodicityMap k e n z ∈ weightChains k n degree (s - e) :=
  (weightChains_le_iff (Z := (weightChains k n degree (s - e)).comap
    (periodicityMap k e n))).2 (fun _ _ hx ↦ (periodicityMap_chainMk_mem hx).1) hz

/-- The periodicity map vanishes on the chains of weight less than `e`. -/
lemma periodicityMap_eq_zero_of_lt {s : ℕ} (hs : s < e)
    {z : (barChains k e).X (n + 2)}
    (hz : z ∈ weightChains k (n + 2) degree s) : periodicityMap k e n z = 0 :=
  (weightChains_le_iff (Z := LinearMap.ker (periodicityMap k e n))).2
    (fun _ _ hx ↦ (periodicityMap_chainMk_mem hx).2 hs) hz

/-! ### Generators and coefficients -/

variable (k e)

/-- The chain `J ^ m (x ^ i)` of degree `2 m` and weight `m e + i`. It is zero for `i ≥ e`. -/
def evenChain : ∀ m _i : ℕ, (barChains k e).X (2 * m)
  | 0, i => chainCons k (X ^ i) Fin.elim0
  | m + 1, i => periodicitySection k e (2 * m) (evenChain m i)

/-- The chain `J ^ m (x ^ (i - 1), x)` of degree `2 m + 1`. For `i > 0` its weight is `m e + i`, and
it is zero for `i > e`. -/
def oddChain : ∀ m _i : ℕ, (barChains k e).X (2 * m + 1)
  | 0, i => chainCons k (X ^ (i - 1)) (Fin.cons X Fin.elim0)
  | m + 1, i => periodicitySection k e (2 * m + 1) (oddChain m i)

/-- The linear functional on the chains of degree `2 m` which sends `z` to the coefficient of
`x ^ i` in `S ^ m z`. -/
def evenCoeff : ∀ m _i : ℕ, (barChains k e).X (2 * m) →ₗ[k] k
  | 0, i => chainDesc (fun x ↦ if x 0 ≠ 0 ∧ degree (x 0) = i then 1 else 0) fun x j hj ↦ by
      rw [Subsingleton.elim (α := Fin 1) j 0] at hj
      simp [hj]
  | m + 1, i => evenCoeff m i ∘ₗ periodicityMap k e (2 * m)

/-- The linear functional on the chains of degree `2 m + 1` which sends `z` to the sum of the
coefficients of the pairs `(x ^ p, x ^ q)` with `p + q = i` in `S ^ m z`, multiplied by `q`. -/
def oddCoeff : ∀ m _i : ℕ, (barChains k e).X (2 * m + 1) →ₗ[k] k
  | 0, i => chainDesc (fun x ↦ if x 0 ≠ 0 ∧ degree (x 0) + degree (x 1) = i then
      (degree (x 1) : k) else 0) fun x j hj ↦ by
      induction j using Fin.cases with
      | zero => simp [hj]
      | succ j =>
        rw [Subsingleton.elim (α := Fin 1) j 0, Fin.succ_zero_eq_one] at hj
        simp [hj]
  | m + 1, i => oddCoeff m i ∘ₗ periodicityMap k e (2 * m + 1)

variable {k e}

/-- The chain `J ^ 0 (x ^ i)` is the generator of `x ^ i`. -/
lemma evenChain_zero (i : ℕ) : evenChain k e 0 i = chainCons k (X ^ i) Fin.elim0 := (rfl)

/-- The chain `J ^ (m + 1) (x ^ i)` is the value of `J` at `J ^ m (x ^ i)`. -/
lemma evenChain_succ (m i : ℕ) :
    evenChain k e (m + 1) i = periodicitySection k e (2 * m) (evenChain k e m i) := (rfl)

/-- The chain `J ^ 0 (x ^ (i - 1), x)` is the generator of `(x ^ (i - 1), x)`. -/
lemma oddChain_zero (i : ℕ) :
    oddChain k e 0 i = chainCons k (X ^ (i - 1)) (Fin.cons X Fin.elim0) := (rfl)

/-- The chain `J ^ (m + 1) (x ^ (i - 1), x)` is the value of `J` at `J ^ m (x ^ (i - 1), x)`. -/
lemma oddChain_succ (m i : ℕ) :
    oddChain k e (m + 1) i = periodicitySection k e (2 * m + 1) (oddChain k e m i) := (rfl)

/-- The functional `evenCoeff` in degree `2 m + 2` is that in degree `2 m` after the periodicity
map. -/
lemma evenCoeff_succ (m i : ℕ) :
    evenCoeff k e (m + 1) i = evenCoeff k e m i ∘ₗ periodicityMap k e (2 * m) := (rfl)

/-- The functional `oddCoeff` in degree `2 m + 3` is that in degree `2 m + 1` after the periodicity
map. -/
lemma oddCoeff_succ (m i : ℕ) :
    oddCoeff k e (m + 1) i = oddCoeff k e m i ∘ₗ periodicityMap k e (2 * m + 1) := (rfl)

/-- The functional `evenCoeff` in degree zero, on the generator of `x ^ p`. -/
lemma evenCoeff_zero_chainCons (p i : ℕ) (R : Fin 0 → TruncatedPowerMonoid.{u} e) :
    evenCoeff k e 0 i (chainCons k (X ^ p) R) = if p < e ∧ p = i then 1 else 0 := by
  refine (chainDesc_mk _ _ _).trans ?_
  by_cases hp : p < e
  · simp [hp, degree_X_pow hp]
  · simp [hp, X_pow_eq_zero_iff.2 (not_lt.1 hp)]

/-- The functional `oddCoeff` in degree one, on the generator of `(x ^ p, x ^ q)`. -/
lemma oddCoeff_zero_chainCons (p q i : ℕ) (R : Fin 0 → TruncatedPowerMonoid.{u} e) :
    oddCoeff k e 0 i (chainCons k (X ^ p) (Fin.cons (X ^ q) R)) =
      if p < e ∧ q < e ∧ p + q = i then (q : k) else 0 := by
  refine (chainDesc_mk _ _ _).trans ?_
  have h₁ : (Fin.cons (X ^ p) (Fin.cons (X ^ q) R : Fin 1 → TruncatedPowerMonoid.{u} e) :
    Fin 2 → TruncatedPowerMonoid.{u} e) 1 = X ^ q := by rw [Fin.cons_one, Fin.cons_zero]
  rw [h₁, Fin.cons_zero]
  by_cases hp : p < e
  · by_cases hq : q < e
    · simp [hp, hq, degree_X_pow hp, degree_X_pow hq]
    · simp [hq, X_pow_eq_zero_iff.2 (not_lt.1 hq)]
  · simp [hp, X_pow_eq_zero_iff.2 (not_lt.1 hp)]

/-- The chain `J ^ m (x ^ i)` has weight `m e + i`. -/
lemma evenChain_mem_weightChains (m i : ℕ) :
    evenChain k e m i ∈ weightChains k (2 * m) degree (m * e + i) := by
  induction m with
  | zero =>
    rw [evenChain_zero]
    refine chainCons_mem fun h _ ↦ ?_
    rw [degree_X_pow (not_le.1 (X_pow_eq_zero_iff.not.1 h))]
    simp
  | succ m ih =>
    rw [evenChain_succ, add_mul, one_mul, add_right_comm]
    exact periodicitySection_mem_weightChains ih

/-- The chain `J ^ m (x ^ (i - 1), x)` has weight `m e + i`. -/
lemma oddChain_mem_weightChains (m : ℕ) {i : ℕ} (hi : i ≠ 0) :
    oddChain k e m i ∈ weightChains k (2 * m + 1) degree (m * e + i) := by
  induction m with
  | zero =>
    rw [oddChain_zero]
    refine chainCons_mem fun h h' ↦ ?_
    have h' : (X : TruncatedPowerMonoid.{u} e) ≠ 0 := by simpa using h' 0
    rw [degree_X_pow (not_le.1 (X_pow_eq_zero_iff.not.1 h)), Fin.sum_univ_one, Fin.cons_zero,
      degree_X (not_le.1 (X_eq_zero_iff.not.1 h'))]
    omega
  | succ m ih =>
    rw [oddChain_succ, add_mul, one_mul, add_right_comm]
    exact periodicitySection_mem_weightChains ih

/-- The coefficient of `J ^ m (x ^ i)` is `1`. -/
lemma evenCoeff_evenChain (he : 1 < e) (m : ℕ) {i : ℕ} (hi : i < e) :
    evenCoeff k e m i (evenChain k e m i) = 1 := by
  induction m with
  | zero => rw [evenChain_zero, evenCoeff_zero_chainCons, ite_eq_left ⟨hi, rfl⟩]
  | succ m ih =>
    rw [evenChain_succ, evenCoeff_succ, LinearMap.comp_apply,
      periodicityMap_periodicitySection k he, ih]

/-- The coefficient of `J ^ m (x ^ (i - 1), x)` is `1`. -/
lemma oddCoeff_oddChain (he : 1 < e) (m : ℕ) {i : ℕ} (hi₀ : i ≠ 0) (hi : i ≤ e) :
    oddCoeff k e m i (oddChain k e m i) = 1 := by
  induction m with
  | zero =>
    have h := oddCoeff_zero_chainCons (k := k) (e := e) (i - 1) 1 i Fin.elim0
    rw [pow_one] at h
    rw [oddChain_zero, h, ite_eq_left (by omega), Nat.cast_one]
  | succ m ih =>
    rw [oddChain_succ, oddCoeff_succ, LinearMap.comp_apply,
      periodicityMap_periodicitySection k he, ih]

/-- The chain `J ^ m (x ^ i)` is zero for `i ≥ e`. -/
lemma evenChain_eq_zero (m : ℕ) {i : ℕ} (hi : e ≤ i) : evenChain k e m i = 0 := by
  induction m with
  | zero => rw [evenChain_zero, X_pow_eq_zero_iff.2 hi, chainCons_zero]
  | succ m ih => rw [evenChain_succ, ih, map_zero]

/-- The chain `J ^ m (x ^ (i - 1), x)` is zero for `i > e`. -/
lemma oddChain_eq_zero (m : ℕ) {i : ℕ} (hi : e < i) : oddChain k e m i = 0 := by
  induction m with
  | zero => rw [oddChain_zero, X_pow_eq_zero_iff.2 (Nat.le_sub_one_of_lt hi), chainCons_zero]
  | succ m ih => rw [oddChain_succ, ih, map_zero]

/-! ### Cycles -/

/-- Every chain of degree zero is a cycle. The degree is written as `2 * 0`, as it occurs in the
inductions on `m` for chains of degree `2 * m`. -/
private lemma d_two_mul_zero (z : (barChains k e).X (2 * 0)) :
    (barChains k e).d (2 * 0) (2 * 0 - 1) z = 0 := by
  rw [HomologicalComplex.shape _ _ _ (by simp)]
  exact LinearMap.zero_apply _

/-- The periodicity map sends cycles to cycles. -/
private lemma d_periodicityMap_eq_zero {z : (barChains k e).X (n + 3)}
    (hd : (barChains k e).d (n + 3) (n + 2) z = 0) :
    (barChains k e).d (n + 1) n (periodicityMap k e (n + 1) z) = 0 := by
  rw [d_periodicityMap, hd, map_zero]

/-- If `z` is a cycle and `S z` is homologous to `g`, then `z` is homologous to `J g`. -/
private lemma exists_eq_periodicitySection_add_d {z : (barChains k e).X (n + 2)}
    {g : (barChains k e).X n} (hd : (barChains k e).d (n + 2) (n + 1) z = 0)
    (h : ∃ w, periodicityMap k e n z = g + (barChains k e).d (n + 1) n w) :
    ∃ w, z = periodicitySection k e n g + (barChains k e).d (n + 3) (n + 2) w := by
  obtain ⟨w, hw⟩ := exists_eq_periodicitySection_periodicityMap_add_d k hd
  obtain ⟨w', hw'⟩ := h
  refine ⟨periodicitySection k e (n + 1) w' + w, hw.trans ?_⟩
  rw [hw', map_add, map_add, d_periodicitySection, add_assoc]

/-- Every cycle of degree `2 m` and weight `m e + i` is homologous to a multiple of
`J ^ m (x ^ i)`. -/
private theorem exists_eq_even_add_d (m i : ℕ) {z : (barChains k e).X (2 * m)}
    (hz : z ∈ weightChains k (2 * m) degree (m * e + i))
    (hd : (barChains k e).d (2 * m) (2 * m - 1) z = 0) :
    ∃ w, z = evenCoeff k e m i z • evenChain k e m i + (barChains k e).d (2 * m + 1) (2 * m) w := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero, add_zero]
    refine (weightChains_le_iff (Z := LinearMap.eqLocus LinearMap.id
      ((evenCoeff k e 0 i).smulRight (evenChain k e 0 i)))).2 (fun x hx₀ hx ↦ ?_) hz
    cases x using Fin.consCases with | _ y R
    have hy := hx₀ 0
    induction y with
    | zero => exact absurd rfl hy
    | X_pow p hp =>
    have hp' : p = i := by simpa [degree_X_pow hp] using hx
    subst hp'
    refine LinearMap.mem_eqLocus.2 ?_
    rw [LinearMap.smulRight_apply, evenCoeff_zero_chainCons, ite_eq_left ⟨hp, rfl⟩, one_smul]
    exact congrArg (chainCons k _) (Subsingleton.elim (α := Fin 0 → _) _ _)
  | succ m ih =>
    have hS := periodicityMap_mem_weightChains hz
    rw [add_mul, one_mul, add_right_comm, Nat.add_sub_cancel] at hS
    have hdS : (barChains k e).d (2 * m) (2 * m - 1) (periodicityMap k e (2 * m) z) = 0 := by
      cases m with
      | zero => exact d_two_mul_zero _
      | succ m => exact d_periodicityMap_eq_zero hd
    obtain ⟨w, hw⟩ := exists_eq_periodicitySection_add_d hd (ih hS hdS)
    refine ⟨w, hw.trans ?_⟩
    rw [evenChain_succ, evenCoeff_succ, LinearMap.comp_apply]
    -- The degrees `2 * (m + 1)` and `2 * m + 2` agree by definition, but not syntactically.
    exact congrArg (· + _) (map_smul _ _ _)

/-- Every cycle of degree `2 m + 1` and weight `m e + i` is homologous to a multiple of
`J ^ m (x ^ (i - 1), x)`. -/
private theorem exists_eq_odd_add_d (m i : ℕ) {z : (barChains k e).X (2 * m + 1)}
    (hz : z ∈ weightChains k (2 * m + 1) degree (m * e + i))
    (hd : (barChains k e).d (2 * m + 1) (2 * m) z = 0) :
    ∃ w, z = oddCoeff k e m i z • oddChain k e m i +
      (barChains k e).d (2 * m + 2) (2 * m + 1) w := by
  induction m with
  | zero =>
    have h := (weightChains_le_iff (Z := (LinearMap.range ((barChains k e).d 2 1).hom).comap
      (LinearMap.id - (oddCoeff k e 0 i).smulRight (oddChain k e 0 i)))).2 (fun x hx₀ hx ↦ ?_) hz
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, by rw [hw]; simp⟩
    cases x using Fin.consCases with | _ y R
    cases R using Fin.consCases with | _ u R
    have hy := hx₀ 0
    have hu := hx₀ 1
    induction y with
    | zero => exact absurd rfl hy
    | X_pow p hp =>
    induction u with
    | zero => exact absurd rfl hu
    | X_pow q hq =>
    have hpq : p + q = i := by simpa [degree_X_pow hp, degree_X_pow hq] using hx
    subst hpq
    obtain ⟨w, hw⟩ := exists_chainCons_eq_nsmul_add_d k q (X ^ p) R
    refine ⟨w, ?_⟩
    rw [LinearMap.sub_apply, LinearMap.smulRight_apply, oddCoeff_zero_chainCons,
      ite_eq_left ⟨hp, hq, rfl⟩, LinearMap.id_apply]
    refine eq_sub_of_add_eq' (.trans (congrArg (· + _) ?_) hw.symm)
    rw [Nat.cast_smul_eq_nsmul]
    cases q with
    | zero => simp
    | succ q =>
      rw [← pow_add]
      exact congrArg _ (congrArg₂ (chainCons k) rfl (congrArg _ (Subsingleton.elim _ _)))
  | succ m ih =>
    have hS := periodicityMap_mem_weightChains hz
    rw [add_mul, one_mul, add_right_comm, Nat.add_sub_cancel] at hS
    obtain ⟨w, hw⟩ := exists_eq_periodicitySection_add_d hd
      (ih hS (d_periodicityMap_eq_zero hd))
    refine ⟨w, hw.trans ?_⟩
    rw [oddChain_succ, oddCoeff_succ, LinearMap.comp_apply]
    -- The degrees `2 * (m + 1) + 1` and `2 * m + 3` agree by definition, but not syntactically.
    exact congrArg (· + _) (map_smul _ _ _)

/-- Every cycle of degree `n` and weight less than `⌊n / 2⌋ e` is a boundary. -/
private theorem exists_d_eq_of_lt (n : ℕ) {s : ℕ} (hs : s < n / 2 * e)
    {z : (barChains k e).X n} (hz : z ∈ weightChains k n degree s)
    (hd : (barChains k e).d n (n - 1) z = 0) :
    ∃ w, (barChains k e).d (n + 1) n w = z := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => simp at hs
  | one => simp at hs
  | more n ih _ =>
    have hS : ∃ w, periodicityMap k e n z = 0 + (barChains k e).d (n + 1) n w := by
      rcases lt_or_ge s e with h | h
      · exact ⟨0, by rw [periodicityMap_eq_zero_of_lt h hz, map_zero, add_zero]⟩
      · have hs' : s - e < n / 2 * e := by
          rw [Nat.add_div_right n two_pos, Nat.succ_mul] at hs
          omega
        have hn : n ≠ 0 := by
          rintro rfl
          simp at hs'
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        obtain ⟨w, hw⟩ := ih hs' (periodicityMap_mem_weightChains hz)
          (d_periodicityMap_eq_zero hd)
        exact ⟨w, by rw [hw, zero_add]⟩
    obtain ⟨w, hw⟩ := exists_eq_periodicitySection_add_d hd hS
    exact ⟨w, by rw [hw, map_zero, zero_add]⟩

/-! ### Boundaries -/

/-- The functional `evenCoeff` vanishes on boundaries. -/
lemma evenCoeff_d (m i : ℕ) (w : (barChains k e).X (2 * m + 1)) :
    evenCoeff k e m i ((barChains k e).d (2 * m + 1) (2 * m) w) = 0 := by
  induction m with
  | zero => exact (congrArg (evenCoeff k e 0 i) (d_one_zero_apply w)).trans (map_zero _)
  | succ m ih =>
    rw [evenCoeff_succ, LinearMap.comp_apply]
    -- The degrees `2 * (m + 1)` and `2 * m + 2` agree by definition, but not syntactically.
    exact (congrArg (evenCoeff k e m i) (d_periodicityMap k w)).symm.trans (ih _)

/-- The boundary of `(x ^ g, x ^ a, x ^ b)`. -/
private lemma d_two_one_chainCons (g a b : ℕ) (R : Fin 0 → TruncatedPowerMonoid.{u} e) :
    (barChains k e).d 2 1 (chainCons k (X ^ g)
      (Fin.cons (X ^ a) (Fin.cons (X ^ b) R : Fin 1 → TruncatedPowerMonoid.{u} e))) =
        chainCons k (X ^ (g + a)) (Fin.cons (X ^ b) R) -
          (chainCons k (X ^ g) (Fin.cons (X ^ (a + b)) R) -
            chainCons k (X ^ (g + b)) (Fin.cons (X ^ a) R)) := by
  rw [d_chainCons, positiveFaceSum_cons_cons, positiveFaceSum_cons, ← pow_add, ← pow_add, ← pow_add]

/-- The coefficient `∑ q` of the boundary of `(x ^ g, x ^ a, x ^ b)`: the contributions of the three
faces cancel if `a + b < e`, and add up to `a + b` otherwise. -/
private lemma oddCoeff_d_two_one_chainCons {g a b i : ℕ} (hg : g < e) (ha : a < e) (hb : b < e)
    (hi : i ≤ e) (R : Fin 0 → TruncatedPowerMonoid.{u} e) :
    oddCoeff k e 0 i ((barChains k e).d 2 1 (chainCons k (X ^ g)
      (Fin.cons (X ^ a) (Fin.cons (X ^ b) R : Fin 1 → TruncatedPowerMonoid.{u} e)))) =
        if e ≤ a + b ∧ g + a + b = i then (e : k) else 0 := by
  rw [d_two_one_chainCons, map_sub, map_sub, oddCoeff_zero_chainCons, oddCoeff_zero_chainCons,
    oddCoeff_zero_chainCons]
  by_cases h : g + a + b = i
  · rcases lt_or_ge (a + b) e with hab | hab
    · have h₁ : (if g + a < e ∧ b < e ∧ g + a + b = i then (b : k) else 0) = b := by
        rcases Nat.eq_zero_or_pos b with rfl | hb₀
        · simp
        · exact ite_eq_left (by omega)
      have h₂ : (if g + b < e ∧ a < e ∧ g + b + a = i then (a : k) else 0) = a := by
        rcases Nat.eq_zero_or_pos a with rfl | ha₀
        · simp
        · exact ite_eq_left (by omega)
      rw [h₁, h₂, ite_eq_left (by omega), ite_eq_right (by omega)]
      push_cast
      ring
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_left ⟨hab, h⟩, show e = a + b by omega]
      push_cast
      ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp

/-- The functional `oddCoeff` vanishes on boundaries if `i < e`, and sends them to multiples of `e`
if `i = e`. -/
private lemma oddCoeff_d_mem (m : ℕ) {i : ℕ} (Z : Submodule k k)
    (hi : i < e ∨ i = e ∧ (e : k) ∈ Z)
    (w : (barChains k e).X (2 * m + 2)) :
    oddCoeff k e m i
      ((barChains k e).d (2 * m + 2) (2 * m + 1) w) ∈ Z := by
  induction m with
  | zero =>
    have h : LinearMap.range (((Z.mkQ ∘ₗ oddCoeff k e 0 i)) ∘ₗ
        ((barChains k e).d 2 1).hom) = ⊥ := by
      refine LinearMap.range_eq_bot.2 (chain_hom_ext fun x ↦ ?_)
      cases x using Fin.consCases with | _ y R
      cases R using Fin.consCases with | _ u R
      cases R using Fin.consCases with | _ v R
      induction y with
      | zero => simp
      | X_pow g hg =>
      induction u with
      | zero => simp
      | X_pow a ha =>
      induction v with
      | zero => simp
      | X_pow b hb =>
      refine (Submodule.Quotient.mk_eq_zero Z).2 ?_
      refine Set.mem_of_eq_of_mem (oddCoeff_d_two_one_chainCons hg ha hb (by omega) R) ?_
      split_ifs with h
      · exact (hi.resolve_left (by omega)).2
      · exact zero_mem _
    have h' := (Submodule.mem_bot _).1 (h.le ⟨w, rfl⟩)
    exact (Submodule.Quotient.mk_eq_zero _).1 h'
  | succ m ih =>
    rw [oddCoeff_succ, LinearMap.comp_apply]
    -- The degrees `2 * (m + 1) + 1` and `2 * m + 3` agree by definition, but not syntactically.
    exact Set.mem_of_eq_of_mem (congrArg (oddCoeff k e m i) (d_periodicityMap k w)).symm (ih _)

/-- The boundary of `J ^ (m + 1) (x ^ i)` is `e J ^ m (x ^ (i + e - 1), x)`. It is zero for `i > 0`.
-/
lemma d_evenChain_succ (m i : ℕ) :
    (barChains k e).d (2 * m + 2) (2 * m + 1) (evenChain k e (m + 1) i) =
      e • oddChain k e m (i + e) := by
  induction m with
  | zero =>
    rw [evenChain_succ, evenChain_zero, oddChain_zero]
    refine (d_periodicitySection_zero k _ _).trans ?_
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [zero_smul, zero_smul]
    · rw [← pow_add, ← Nat.add_sub_assoc he]
  | succ m ih =>
    rw [evenChain_succ, oddChain_succ, ← map_nsmul, ← ih]
    -- The degrees `2 * (m + 1)` and `2 * m + 2` agree by definition, but not syntactically.
    exact d_periodicitySection k _

/-- For `i > 0` the chain `J ^ m (x ^ i)` is a cycle. -/
lemma d_evenChain (m : ℕ) {i : ℕ} (hi : i ≠ 0) :
    (barChains k e).d (2 * m) (2 * m - 1) (evenChain k e m i) = 0 := by
  cases m with
  | zero => exact d_two_mul_zero _
  | succ m =>
    -- The degrees `2 * (m + 1)` and `2 * m + 2` agree by definition, but not syntactically.
    refine (d_evenChain_succ m i).trans ?_
    rw [oddChain_eq_zero m (by omega), smul_zero]

/-- The chain `J ^ m (x ^ (i - 1), x)` is a cycle. -/
lemma d_oddChain (m i : ℕ) :
    (barChains k e).d (2 * m + 1) (2 * m) (oddChain k e m i) = 0 := by
  induction m with
  | zero => exact d_one_zero_apply _
  | succ m ih =>
    rw [oddChain_succ]
    -- The degrees `2 * (m + 1)` and `2 * m + 2` agree by definition, but not syntactically.
    exact (d_periodicitySection k _).trans ((congrArg _ ih).trans (map_zero _))

/-! ### The homology of the weight parts -/

variable (e) in
/-- The part `B^cy(Π_e; s)` of the reduced cyclic bar construction of `Π_e` formed by the tuples
whose exponents have sum `s`. -/
abbrev degreePart (s : ℕ) : ConnesCyclicObject Pointed.{u} :=
  weightPart (degree : PointedMonoidWeight (TruncatedPowerMonoid.{u} e) ℕ) s

/-- The only tuple of nonzero elements of weight zero is `(1, …, 1)`. -/
private lemma eq_one_of_sum_degree_eq_zero {x : Fin (n + 1) → TruncatedPowerMonoid.{u} e}
    (hx : ∀ i, x i ≠ 0) (h : id (List.ofFn fun i ↦ degree (x i)).sum = 0) : x = 1 :=
  funext fun i ↦ by
    rw [id_eq, List.sum_ofFn, Finset.sum_eq_zero_iff] at h
    rw [← X_pow_degree (hx i), h i (Finset.mem_univ i), pow_zero, Pi.one_apply]

variable (e) in
/-- **The part of weight zero.** The only tuple of weight zero in each degree is `(1, …, 1)`, so
`B^cy(Π_e; 0)` is the constant cyclic pointed set `S⁰`. -/
def constIsoDegreePartZero [NeZero e] :
    (Functor.const _).obj (typeToPointed.obj PUnit.{u + 1}) ≅ degreePart.{u} e 0 :=
  constIsoTraceWeightPart degree id add_comm rfl eq_one_of_sum_degree_eq_zero

/-- The isomorphism `S⁰ ≅ B^cy(Π_e; 0)` sends the element other than the basepoint to `(1, …, 1)`.
-/
@[simp]
lemma val_constIsoDegreePartZero_hom_app_some [NeZero e] (a : CyclicCategory) :
    (((constIsoDegreePartZero.{u} e).hom.app (op a)).toFun (some PUnit.unit)).val =
      reducedCyclicBar.mk 1 := by
  rw [constIsoDegreePartZero,
    val_constIsoTraceWeightPart_hom_app_some _ _ _ _ eq_one_of_sum_degree_eq_zero]

/-- The isomorphism `B^cy(Π_e; 0) ≅ S⁰` sends every simplex other than the basepoint to the element
of `S⁰` other than the basepoint. -/
lemma constIsoDegreePartZero_inv_app_of_ne_point [NeZero e] {a : CyclicCategory}
    {z : (degreePart.{u} e 0).obj (op a)} (hz : z ≠ ((degreePart.{u} e 0).obj (op a)).point) :
    ((constIsoDegreePartZero.{u} e).inv.app (op a)).toFun z = some PUnit.unit := by
  rw [constIsoDegreePartZero,
    constIsoTraceWeightPart_inv_app_of_ne_point _ _ _ _ eq_one_of_sum_degree_eq_zero hz]

/-- The functional `oddCoeff` is zero for `i = 0`. -/
lemma oddCoeff_zero_right (m : ℕ) : oddCoeff k e m 0 = 0 := by
  induction m with
  | zero =>
    refine chain_hom_ext fun x ↦ (chainDesc_mk _ _ _).trans ?_
    rw [LinearMap.zero_apply, ite_eq_right_iff]
    rintro ⟨-, h⟩
    rw [Nat.eq_zero_of_add_eq_zero_left h, Nat.cast_zero]
  | succ m ih => rw [oddCoeff_succ, ih, LinearMap.zero_comp]

section Homology

variable (k) {d i j : ℕ}

/-- Every cycle of degree `2 m` is a boundary if its weight is not of the form `m e + i` with
`i < e`. -/
private lemma exists_d_eq_even (m : ℕ) {s : ℕ} (hs : s < m * e ∨ m * e + e ≤ s)
    {z : (barChains k e).X (2 * m)}
    (hz : z ∈ weightChains k (2 * m) degree s)
    (hd : (barChains k e).d (2 * m) (2 * m - 1) z = 0) :
    ∃ w, (barChains k e).d (2 * m + 1) (2 * m) w = z := by
  rcases hs with hs | hs
  · exact exists_d_eq_of_lt (2 * m) (by rwa [Nat.mul_div_cancel_left _ two_pos]) hz hd
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left hs)
    obtain ⟨w, hw⟩ := exists_eq_even_add_d m i hz hd
    rw [evenChain_eq_zero m (Nat.le_of_add_le_add_left hs), smul_zero, zero_add] at hw
    exact ⟨w, hw.symm⟩

/-- Every cycle of degree `2 m + 1` is a boundary if its weight is not of the form `m e + i` with
`0 < i ≤ e`. -/
private lemma exists_d_eq_odd (m : ℕ) {s : ℕ} (hs : s ≤ m * e ∨ m * e + e < s)
    {z : (barChains k e).X (2 * m + 1)}
    (hz : z ∈ weightChains k (2 * m + 1) degree s)
    (hd : (barChains k e).d (2 * m + 1) (2 * m) z = 0) :
    ∃ w, (barChains k e).d (2 * m + 2) (2 * m + 1) w = z := by
  rcases lt_or_ge s (m * e) with hs' | hs'
  · exact exists_d_eq_of_lt (2 * m + 1) (by rwa [show (2 * m + 1) / 2 = m by omega]) hz hd
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hs'
    obtain ⟨w, hw⟩ := exists_eq_odd_add_d m i hz hd
    have h : oddCoeff k e m i z • oddChain k e m i = 0 := by
      rcases hs with hs | hs
      · obtain rfl : i = 0 := by omega
        rw [oddCoeff_zero_right, LinearMap.zero_apply, zero_smul]
      · rw [oddChain_eq_zero m (Nat.lt_of_add_lt_add_left hs), smul_zero]
    rw [h, zero_add] at hw
    exact ⟨w, hw.symm⟩

/-- The reduced homology of `B^cy(Π_e; s)` vanishes in the degree `2 m` unless `m e ≤ s < m e + e`,
and in the degree `2 m + 1` unless `m e < s ≤ m e + e`. -/
private theorem isZero_reducedHomology_aux {s : ℕ}
    (h : ∀ m, (j = 2 * m → s < m * e ∨ m * e + e ≤ s) ∧
      (j = 2 * m + 1 → s ≤ m * e ∨ m * e + e < s)) :
    Limits.IsZero ((SimplicialObject.reducedHomology k j).obj
      ((ConnesCyclicObject.toSimplicial _).obj (degreePart.{u} e s))) := by
  refine isZero_reducedHomology_weightPart fun z hz hd ↦ ?_
  rw [ChainComplex.next_nat] at hd
  obtain ⟨m, rfl | rfl⟩ := j.even_or_odd'
  · exact exists_d_eq_even k m ((h m).1 rfl) hz hd
  · exact exists_d_eq_odd k m ((h m).2 rfl) hz hd

/-! #### Weights which are not divisible by `e` -/

section NotDvd

variable (hi₀ : i ≠ 0) (hi : i < e)

include hi₀ hi in
/-- For `0 < i < e`, the reduced homology of `B^cy(Π_e; d e + i)` vanishes in the degrees other than
`2 d` and `2 d + 1`. -/
theorem isZero_reducedHomology_degreePart (h₀ : j ≠ 2 * d) (h₁ : j ≠ 2 * d + 1) :
    Limits.IsZero ((SimplicialObject.reducedHomology k j).obj
      ((ConnesCyclicObject.toSimplicial _).obj (degreePart.{u} e (d * e + i)))) := by
  have h (m : ℕ) (hm : m ≠ d) : d * e + i < m * e ∨ m * e + e < d * e + i := by
    rcases hm.lt_or_gt with hm | hm
    · have := Nat.mul_le_mul_right e (Nat.succ_le_of_lt hm)
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right e (Nat.succ_le_of_lt hm)
      rw [Nat.succ_mul] at this
      omega
  exact isZero_reducedHomology_aux k fun m ↦
    ⟨fun hj ↦ (h m (by omega)).imp_right le_of_lt, fun hj ↦ (h m (by omega)).imp_left le_of_lt⟩

/-- **The homology in degree `2 d`, for weights not divisible by `e`.** For `0 < i < e`, the reduced
homology of `B^cy(Π_e; d e + i)` in degree `2 d` is `k`. -/
def degreePartHomologyEvenEquiv :
    (SimplicialObject.reducedHomology k (2 * d)).obj
      ((ConnesCyclicObject.toSimplicial _).obj (degreePart.{u} e (d * e + i))) ≃ₗ[k] k :=
  weightPartHomologyEquiv (evenCoeff k e d i) ⊤ (fun y _ ↦ evenCoeff_d d i y)
    (fun a ↦ iff_of_true trivial ⟨a • evenChain k e d i,
      Submodule.smul_mem _ _ (evenChain_mem_weightChains d i), by
        rw [ChainComplex.next_nat, map_smul, d_evenChain d hi₀, smul_zero], by
        rw [map_smul, evenCoeff_evenChain (by omega) d hi, smul_eq_mul, mul_one]⟩)
    (fun z hz hd h ↦ by
      rw [ChainComplex.next_nat] at hd
      obtain ⟨w, hw⟩ := exists_eq_even_add_d d i hz hd
      rw [h, zero_smul, zero_add] at hw
      exact ⟨w, hw.symm⟩) ≪≫ₗ Submodule.topEquiv

/-- The equivalence `degreePartHomologyEvenEquiv` sends the class of a cycle to its value under
`evenCoeff`. So it sends the class of `J ^ d (x ^ i)` to `1`. -/
lemma degreePartHomologyEvenEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker (((reducedChains k).obj ((ConnesCyclicObject.toSimplicial _).obj
      (degreePart.{u} e (d * e + i)))).d (2 * d) ((ComplexShape.down ℕ).next (2 * d))).hom) :
    degreePartHomologyEvenEquiv k hi₀ hi (HomologicalComplex.moduleCatKerHomologyClass _ rfl z) =
      evenCoeff k e d i ((weightPartChainι k degree (d * e + i)).f (2 * d) z) :=
  coe_weightPartHomologyEquiv_moduleCatKerHomologyClass ..

/-- **The homology in degree `2 d + 1`, for weights not divisible by `e`.** For `0 < i < e`, the
reduced homology of `B^cy(Π_e; d e + i)` in degree `2 d + 1` is `k`. -/
def degreePartHomologyOddEquiv :
    (SimplicialObject.reducedHomology k (2 * d + 1)).obj
      ((ConnesCyclicObject.toSimplicial _).obj (degreePart.{u} e (d * e + i))) ≃ₗ[k] k :=
  weightPartHomologyEquiv (oddCoeff k e d i) ⊤
    (fun y _ ↦ (Submodule.mem_bot k).1 (oddCoeff_d_mem d ⊥ (.inl hi) y))
    (fun a ↦ iff_of_true trivial ⟨a • oddChain k e d i,
      Submodule.smul_mem _ _ (oddChain_mem_weightChains d hi₀), by
        rw [ChainComplex.next_nat, map_smul]
        exact (congrArg (a • ·) (d_oddChain d i)).trans (smul_zero a), by
        rw [map_smul, oddCoeff_oddChain (by omega) d hi₀ hi.le, smul_eq_mul, mul_one]⟩)
    (fun z hz hd h ↦ by
      rw [ChainComplex.next_nat] at hd
      obtain ⟨w, hw⟩ := exists_eq_odd_add_d d i hz hd
      rw [h, zero_smul, zero_add] at hw
      exact ⟨w, hw.symm⟩) ≪≫ₗ Submodule.topEquiv

/-- The equivalence `degreePartHomologyOddEquiv` sends the class of a cycle to its value under
`oddCoeff`. So it sends the class of `J ^ d (x ^ (i - 1), x)` to `1`. -/
lemma degreePartHomologyOddEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker (((reducedChains k).obj ((ConnesCyclicObject.toSimplicial _).obj
      (degreePart.{u} e (d * e + i)))).d (2 * d + 1)
        ((ComplexShape.down ℕ).next (2 * d + 1))).hom) :
    degreePartHomologyOddEquiv k hi₀ hi (HomologicalComplex.moduleCatKerHomologyClass _ rfl z) =
      oddCoeff k e d i ((weightPartChainι k degree (d * e + i)).f (2 * d + 1) z) :=
  coe_weightPartHomologyEquiv_moduleCatKerHomologyClass ..

end NotDvd

/-! #### Weights which are divisible by `e` -/

/-- The boundary of the multiple `a J ^ (m + 1) (1)`. -/
private lemma d_smul_evenChain_succ (m : ℕ) (a : k) :
    (barChains k e).d (2 * m + 2) (2 * m + 1) (a • evenChain k e (m + 1) 0) =
      (a * e) • oddChain k e m e := by
  refine (map_smul _ _ _).trans ((congrArg (a • ·) (d_evenChain_succ m 0)).trans ?_)
  rw [zero_add, ← Nat.cast_smul_eq_nsmul k, smul_smul]

/-- The coefficient of a cycle of degree `2 m + 2` and weight `(m + 1) e` is killed by `e`. -/
private lemma mul_evenCoeff_eq_zero [NeZero e] (m : ℕ) {z : (barChains k e).X (2 * m + 2)}
    (hz : z ∈ weightChains k (2 * m + 2) degree ((m + 1) * e))
    (hd : (barChains k e).d (2 * m + 2) (2 * m + 1) z = 0) :
    (e : k) * evenCoeff k e (m + 1) 0 z = 0 := by
  rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne e)).eq_or_lt with he | he
  · -- For `e = 1` there are no chains of positive weight.
    have hz₀ : z = 0 := (Submodule.mem_bot k).1 <| (weightChains_le_iff (Z := ⊥)).2
      (fun x _ hx ↦ absurd hx (by
        rw [Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.1 (he ▸ degree_lt (x i))]
        exact (Nat.mul_ne_zero m.succ_ne_zero (NeZero.ne e)).symm)) hz
    rw [hz₀, map_zero, mul_zero]
  obtain ⟨w, hw⟩ := exists_eq_even_add_d (m + 1) 0 hz hd
  have h : (evenCoeff k e (m + 1) 0 z * e) • oddChain k e m e = 0 := by
    refine (d_smul_evenChain_succ k m _).symm.trans (.trans ?_ hd)
    refine .trans (.trans ?_ (map_add _ _ _).symm) (congrArg _ hw).symm
    exact (add_eq_left.2 (HomologicalComplex.d_comp_d_apply _ _ _ _ w)).symm
  have h' := congrArg (oddCoeff k e m e) h
  rwa [map_smul, oddCoeff_oddChain he m (NeZero.ne e) le_rfl, map_zero, smul_eq_mul, mul_one,
    mul_comm] at h'

/-- The reduced homology of `B^cy(Π_e; (d + 1) e)` vanishes in the degrees other than `2 d + 1` and
`2 d + 2`. -/
theorem isZero_reducedHomology_degreePart_succ_mul (h₀ : j ≠ 2 * d + 1) (h₁ : j ≠ 2 * d + 2) :
    Limits.IsZero ((SimplicialObject.reducedHomology k j).obj
      ((ConnesCyclicObject.toSimplicial _).obj (degreePart.{u} e ((d + 1) * e)))) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact isZero_reducedHomology_aux k fun m ↦ ⟨fun _ ↦ .inr le_rfl, fun _ ↦ .inl le_rfl⟩
  refine isZero_reducedHomology_aux k fun m ↦ ?_
  rw [← Nat.succ_mul, Nat.mul_lt_mul_right he, Nat.mul_lt_mul_right he, Nat.mul_le_mul_right_iff he,
    Nat.mul_le_mul_right_iff he]
  omega

variable [NeZero e]

/-- **The homology in degree `2 d + 1`, for weights divisible by `e`.** The reduced homology of
`B^cy(Π_e; (d + 1) e)` in degree `2 d + 1` is `k / e`. -/
def degreePartSuccMulHomologyOddEquiv :
    (SimplicialObject.reducedHomology k (2 * d + 1)).obj
      ((ConnesCyclicObject.toSimplicial _).obj (degreePart.{u} e ((d + 1) * e))) ≃ₗ[k]
        k ⧸ Ideal.span {(e : k)} :=
  weightPartHomologyEquiv ((Ideal.span {(e : k)}).mkQ ∘ₗ oddCoeff k e d e) ⊤
    (fun y _ ↦ (Submodule.Quotient.mk_eq_zero _).2
      (oddCoeff_d_mem d (Ideal.span {(e : k)}) (.inr ⟨rfl, Ideal.mem_span_singleton_self _⟩) y))
    (fun a ↦ iff_of_true trivial (by
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
      refine ⟨a • oddChain k e d e, Submodule.smul_mem _ _ ?_, ?_, ?_⟩
      · rw [Nat.succ_mul d e]
        exact oddChain_mem_weightChains d (NeZero.ne e)
      · rw [ChainComplex.next_nat, map_smul]
        exact (congrArg (a • ·) (d_oddChain d e)).trans (smul_zero a)
      · rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne e)).eq_or_lt with he | he
        · -- For `e = 1` the quotient `k / e` is zero.
          exact Subsingleton.elim (h := Submodule.Quotient.subsingleton_iff.2 (by
            rw [← he, Nat.cast_one]; exact Ideal.span_singleton_one)) _ _
        · rw [LinearMap.comp_apply, map_smul, oddCoeff_oddChain he d (NeZero.ne e) le_rfl,
            smul_eq_mul, mul_one]))
    (fun z hz hd h ↦ by
      rw [ChainComplex.next_nat] at hd
      obtain ⟨w, hw⟩ := exists_eq_odd_add_d d e (by rwa [Nat.succ_mul d e] at hz) hd
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
      exact ⟨a • evenChain k e (d + 1) 0 + w, (map_add _ _ _).trans <|
        (congrArg (· + _) ((d_smul_evenChain_succ k d a).trans (congrArg (· • _) ha))).trans
          hw.symm⟩) ≪≫ₗ Submodule.topEquiv

/-- The equivalence `degreePartSuccMulHomologyOddEquiv` sends the class of a cycle to the class
modulo `e` of its value under `oddCoeff`. -/
lemma degreePartSuccMulHomologyOddEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker (((reducedChains k).obj ((ConnesCyclicObject.toSimplicial _).obj
      (degreePart.{u} e ((d + 1) * e)))).d (2 * d + 1)
        ((ComplexShape.down ℕ).next (2 * d + 1))).hom) :
    degreePartSuccMulHomologyOddEquiv k (HomologicalComplex.moduleCatKerHomologyClass _ rfl z) =
      Ideal.Quotient.mk (Ideal.span {(e : k)})
        (oddCoeff k e d e ((weightPartChainι k degree ((d + 1) * e)).f (2 * d + 1) z)) :=
  coe_weightPartHomologyEquiv_moduleCatKerHomologyClass ..

/-- **The homology in degree `2 d + 2`, for weights divisible by `e`.** The reduced homology of
`B^cy(Π_e; (d + 1) e)` in degree `2 d + 2` is the `e`-torsion of `k`. -/
def degreePartSuccMulHomologyEvenEquiv :
    (SimplicialObject.reducedHomology k (2 * d + 2)).obj
      ((ConnesCyclicObject.toSimplicial _).obj (degreePart.{u} e ((d + 1) * e))) ≃ₗ[k]
        Submodule.torsionBy k k (e : k) :=
  weightPartHomologyEquiv (evenCoeff k e (d + 1) 0) _ (fun y _ ↦ evenCoeff_d (d + 1) 0 y)
    (fun a ↦ by
      rw [Submodule.mem_torsionBy_iff, smul_eq_mul]
      refine ⟨fun ha ↦ ?_, ?_⟩
      · rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne e)).eq_or_lt with he | he
        · rw [← he, Nat.cast_one, one_mul] at ha
          exact ⟨0, zero_mem _, map_zero _, (map_zero _).trans ha.symm⟩
        · refine ⟨a • evenChain k e (d + 1) 0,
            Submodule.smul_mem _ _ (evenChain_mem_weightChains (d + 1) 0), ?_, ?_⟩
          · rw [ChainComplex.next_nat]
            exact (d_smul_evenChain_succ k d a).trans (by rw [mul_comm a, ha, zero_smul])
          · exact (map_smul _ _ _).trans (by
              rw [evenCoeff_evenChain he (d + 1) (Nat.pos_of_neZero e), smul_eq_mul, mul_one])
      · rintro ⟨z, hz, hd, rfl⟩
        rw [ChainComplex.next_nat] at hd
        exact mul_evenCoeff_eq_zero k d hz hd)
    (fun z hz hd h ↦ by
      rw [ChainComplex.next_nat] at hd
      obtain ⟨w, hw⟩ := exists_eq_even_add_d (d + 1) 0 hz hd
      rw [h, zero_smul, zero_add] at hw
      exact ⟨w, hw.symm⟩)

/-- The equivalence `degreePartSuccMulHomologyEvenEquiv` sends the class of a cycle to its value
under `evenCoeff`. -/
lemma coe_degreePartSuccMulHomologyEvenEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker (((reducedChains k).obj ((ConnesCyclicObject.toSimplicial _).obj
      (degreePart.{u} e ((d + 1) * e)))).d (2 * d + 2)
        ((ComplexShape.down ℕ).next (2 * d + 2))).hom) :
    (degreePartSuccMulHomologyEvenEquiv k (HomologicalComplex.moduleCatKerHomologyClass _ rfl z) :
      k) =
        evenCoeff k e (d + 1) 0 ((weightPartChainι k degree ((d + 1) * e)).f (2 * d + 2) z) :=
  coe_weightPartHomologyEquiv_moduleCatKerHomologyClass ..

end Homology

end TauCeti.TruncatedPowerMonoid
