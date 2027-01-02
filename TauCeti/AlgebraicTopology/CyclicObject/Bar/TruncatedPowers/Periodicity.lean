/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.TruncatedPowers
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.ReducedChains
import Mathlib.Tactic.Abel

/-!
# Periodicity of the reduced chains of the cyclic bar construction of truncated powers

Let `Π_e = {0, 1, x, …, x ^ (e - 1)}` be the pointed monoid of truncated powers
(`TauCeti.TruncatedPowerMonoid`), whose pointed monoid algebra over a ring `k` is `k[x] / (x ^ e)`.
If `k` is commutative, the Hochschild homology of the `k`-algebra `k[x] / (x ^ e)` is periodic of
period two in positive degrees. This file proves the periodicity on the reduced chains of the cyclic
bar construction `B^cy(Π_e)`, by explicit formulas which hold over every ring `k`. The formulas are
for tuples of nonzero elements; the generator of a tuple with a zero entry is zero.

The periodicity map lowers the degree by two and removes the two entries after the first one: for
`a, b < e` let `S (y, x ^ a, x ^ b, R) = (y x ^ (a + b - e), R)` if `a + b ≥ e`, and `0` otherwise.
If `k` is commutative, it is the cap product with the generator in degree two of the Hochschild
cohomology of the `k`-algebra `k[x] / (x ^ e)`. In the other direction let
`J (y, R) = ∑_{j < e} (y x ^ (e - 1 - j), x, x ^ j, R)`. Then `S J = 1` for `e > 1`, and there is a
homotopy `h` with `d h + h d = -1 + s₀ d₀ + J S` in degrees at least two, given by
`h (y, x ^ a, R) = ∑_{j < a} (y x ^ (a - 1 - j), x, x ^ j, R)` for `a < e`. Since the image of `s₀`
is degenerate, every cycle `z` of degree at least two is homologous to `J (S z)`.

The maps `J` and `h` are both constructed from the chains
`∑_{j < a} (y x ^ (a - 1 - j), x, x ^ j, R)`, the divided differences of `x ^ a`. These satisfy a
Leibniz rule for the product `x ^ (a + b) = x ^ a x ^ b`, from which the identities follow.

The map `S` lowers the weight, which is the sum of the exponents of a tuple, by `e`, and `J` raises
it by `e`.

## Main definitions

* `TauCeti.TruncatedPowerMonoid.dividedDifference k a y R`: the chain
  `∑_{j < a} (y x ^ (a - 1 - j), x, x ^ j, R)`.
* `TauCeti.TruncatedPowerMonoid.periodicityMap k e n`: the map `S`.
* `TauCeti.TruncatedPowerMonoid.periodicitySection k e n`: the map `J`, a section of `S` for
  `e > 1`.
* `TauCeti.TruncatedPowerMonoid.periodicityHomotopy k e n`: the homotopy `h`.

## Main results

* `TauCeti.TruncatedPowerMonoid.dividedDifference_add`: the Leibniz rule.
* `TauCeti.TruncatedPowerMonoid.d_periodicityMap`,
  `TauCeti.TruncatedPowerMonoid.d_periodicitySection`: the maps commute with the differentials, the
  second one in positive degrees.
* `TauCeti.TruncatedPowerMonoid.d_periodicitySection_zero`: in degree zero, the differential of
  `J (y)` is `e (y x ^ (e - 1), x)`.
* `TauCeti.TruncatedPowerMonoid.periodicityMap_periodicitySection`: `S J = 1` for `e > 1`.
* `TauCeti.TruncatedPowerMonoid.d_periodicityHomotopy_add`: the homotopy formula
  `d h + h d = -1 + s₀ d₀ + J S` in degrees at least two.
* `TauCeti.TruncatedPowerMonoid.exists_eq_periodicitySection_periodicityMap_add_d`: a cycle `z` of
  degree at least two is homologous to `J (S z)`.
* `TauCeti.TruncatedPowerMonoid.periodicityMap_mem_weightChains`,
  `TauCeti.TruncatedPowerMonoid.periodicitySection_mem_weightChains`: the effect on weights.

## References

* The Buenos Aires Cyclic Homology Group, *Cyclic homology of algebras with one generator*,
  K-Theory 5 (1991), 51–69.
* L. Hesselholt, I. Madsen, *Cyclic polytopes and the K-theory of truncated polynomial algebras*,
  Invent. Math. 130 (1997), 73–97.
-/

public section

noncomputable section

open CategoryTheory Finset

universe u

namespace TauCeti.TruncatedPowerMonoid

open reducedCyclicBar

variable (k : Type u) [Ring k] {e n : ℕ}

variable (e) in
/-- The complex of reduced chains of the reduced cyclic bar construction `B^cy(Π_e)`. -/
abbrev barChains : ChainComplex (ModuleCat.{u} k) ℕ :=
  chainComplex k (TruncatedPowerMonoid.{u} e)

/-! ### Divided differences -/

/-- The chain `∑_{j < a} (y x ^ (a - 1 - j), x, x ^ j, R)`. -/
def dividedDifference (a : ℕ) (y : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    (barChains k e).X (n + 2) :=
  ∑ j ∈ range a, chainCons k (y * X ^ (a - 1 - j))
    (Fin.cons X (Fin.cons (X ^ j) R : Fin (n + 1) → TruncatedPowerMonoid.{u} e))

/-- The defining formula of `dividedDifference`. -/
lemma dividedDifference_def (a : ℕ) (y : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    dividedDifference k a y R = ∑ j ∈ range a, chainCons k (y * X ^ (a - 1 - j))
      (Fin.cons X (Fin.cons (X ^ j) R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)) :=
  (rfl)

@[simp]
lemma dividedDifference_zero_left (y : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) : dividedDifference k 0 y R = 0 := by
  simp [dividedDifference]

@[simp]
lemma dividedDifference_zero (a : ℕ) (R : Fin n → TruncatedPowerMonoid.{u} e) :
    dividedDifference k a 0 R = 0 := by
  simp [dividedDifference]

private lemma dividedDifference_eq_zero (a : ℕ) (y : TruncatedPowerMonoid.{u} e)
    {R : Fin n → TruncatedPowerMonoid.{u} e} (i : Fin n) (h : R i = 0) :
    dividedDifference k a y R = 0 :=
  sum_eq_zero fun _ _ ↦ chainMk_eq_zero i.succ.succ.succ (by simpa using h)

/-- The Leibniz rule for the divided differences of `x ^ (a + b) = x ^ a x ^ b`. -/
lemma dividedDifference_add (a b : ℕ) (y : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    dividedDifference k (a + b) y R = dividedDifference k b (y * X ^ a) R +
      ∑ j ∈ range a, chainCons k (y * X ^ (a - 1 - j))
        (Fin.cons X (Fin.cons (X ^ j * X ^ b) R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)) := by
  rw [dividedDifference, dividedDifference, add_comm a b, sum_range_add]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    have := mem_range.1 hj
    rw [mul_assoc, ← pow_add, show b + a - 1 - j = a + (b - 1 - j) by omega]
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [← pow_add, add_comm b j, show b + a - 1 - (j + b) = a - 1 - j by omega]

/-- Since `x ^ e = 0`, only the terms with `j < e` contribute to a divided difference. -/
lemma dividedDifference_of_le {a : ℕ} (h : e ≤ a) (y : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    dividedDifference k a y R = dividedDifference k e (y * X ^ (a - e)) R := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [dividedDifference_add, Nat.add_sub_cancel, add_eq_left]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [X_pow_self, mul_zero, chainCons_cons_cons_zero]

private lemma sum_chainCons_sub_chainCons (a : ℕ) (y : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    ∑ j ∈ range a, (chainCons k (y * X ^ (a - 1 - j) * X) (Fin.cons (X ^ j) R) -
      chainCons k (y * X ^ (a - 1 - j)) (Fin.cons (X * X ^ j) R)) =
        chainCons k (y * X ^ a) (Fin.cons 1 R) - chainCons k y (Fin.cons (X ^ a) R) := by
  have h := sum_range_sub' (fun j ↦ chainCons k (y * X ^ (a - j)) (Fin.cons (X ^ j) R)) a
  simp only [Nat.sub_zero, pow_zero, Nat.sub_self, mul_one] at h
  rw [← h]
  refine sum_congr rfl fun j hj ↦ ?_
  have := mem_range.1 hj
  rw [mul_assoc, ← pow_succ, ← pow_succ', show a - 1 - j + 1 = a - j by omega,
    show a - 1 - j = a - (j + 1) by omega]

/-- The differential of a divided difference, for a tuple with at least one more entry. -/
lemma d_dividedDifference_cons (a : ℕ) (y v : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    (barChains k e).d (n + 3) (n + 2)
        (dividedDifference k a y (Fin.cons v R)) =
      chainCons k (y * X ^ a)
          (Fin.cons 1 (Fin.cons v R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)) -
        chainCons k y
          (Fin.cons (X ^ a) (Fin.cons v R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)) +
        ∑ j ∈ range a, chainCons k (y * X ^ (a - 1 - j))
          (Fin.cons X (Fin.cons (X ^ j * v) R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)) -
        positiveFaceSum (dividedDifference k a) y (Fin.cons v R) := by
  have h : dividedDifference k a = fun y (R : Fin n → TruncatedPowerMonoid.{u} e) ↦
      ∑ j ∈ range a, chainCons k (y * X ^ (a - 1 - j))
        (Fin.cons X (Fin.cons (X ^ j) R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)) :=
    funext fun y ↦ funext fun R ↦ dividedDifference_def k a y R
  rw [← sum_chainCons_sub_chainCons, h, positiveFaceSum_sum, ← sum_add_distrib, ← sum_sub_distrib,
    dividedDifference, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [d_chainCons, positiveFaceSum_cons_cons, positiveFaceSum_cons_cons,
    ← positiveFaceSum_mul (fun y' R' ↦ chainCons k y'
      (Fin.cons X (Fin.cons (X ^ j) R' : Fin (n + 1) → TruncatedPowerMonoid.{u} e)))]
  abel

/-- The differential of a divided difference of degree two. -/
lemma d_dividedDifference_two_one (a : ℕ) (y : TruncatedPowerMonoid.{u} e)
    (R : Fin 0 → TruncatedPowerMonoid.{u} e) :
    (barChains k e).d 2 1 (dividedDifference k a y R) =
      chainCons k (y * X ^ a) (Fin.cons 1 R) - chainCons k y (Fin.cons (X ^ a) R) +
        a • chainCons k (y * X ^ (a - 1)) (Fin.cons X R) := by
  have h : a • chainCons k (y * X ^ (a - 1)) (Fin.cons X R) =
      ∑ j ∈ range a, chainCons k (y * X ^ (a - 1 - j) * X ^ j) (Fin.cons X R) := by
    rw [← card_range a, ← sum_const, card_range]
    refine sum_congr rfl fun j hj ↦ ?_
    have := mem_range.1 hj
    rw [mul_assoc, ← pow_add, show a - 1 - j + j = a - 1 by omega]
  rw [← sum_chainCons_sub_chainCons, dividedDifference, map_sum, h, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [d_chainCons_cons, positiveFaceSum_cons, mul_comm (X ^ j)]
  abel

/-! ### The operators -/

/-- If some element of `Π_e` has degree at least `e`, then `e = 0`, so every element is zero. -/
private lemma eq_zero_of_le_degree {a : TruncatedPowerMonoid.{u} e} (h : e ≤ degree a)
    (b : TruncatedPowerMonoid.{u} e) : b = 0 := by
  have h₀ : e = 0 := by
    by_contra h₀
    have : NeZero e := ⟨h₀⟩
    exact (degree_lt a).not_ge h
  obtain ⟨n, rfl⟩ := b.exists_eq_X_pow
  exact X_pow_eq_zero_iff.2 (h₀.trans_le n.zero_le)

variable (e n)

/-- The homotopy `h`: for `a < e` it sends `(y, x ^ a, R)` to
`∑_{j < a} (y x ^ (a - 1 - j), x, x ^ j, R)`. Tuples with a zero entry are sent to zero. -/
def periodicityHomotopy : (barChains k e).X (n + 1) →ₗ[k]
    (barChains k e).X (n + 2) :=
  chainDesc (fun x ↦ dividedDifference k (degree (x 1)) (x 0) (Fin.tail (Fin.tail x)))
    fun x i hi ↦ by
      induction i using Fin.cases with
      | zero => rw [hi, dividedDifference_zero]
      | succ i =>
        induction i using Fin.cases with
        | zero => rw [Fin.succ_zero_eq_one] at hi; rw [hi, degree.map_zero,
            dividedDifference_zero_left]
        | succ i => exact dividedDifference_eq_zero k _ _ i hi

/-- The map `J (y, R) = ∑_{j < e} (y x ^ (e - 1 - j), x, x ^ j, R)`. For `e > 1` it is a section of
the periodicity map (`periodicityMap_periodicitySection`). -/
def periodicitySection : (barChains k e).X n →ₗ[k]
    (barChains k e).X (n + 2) :=
  chainDesc (fun x ↦ dividedDifference k e (x 0) (Fin.tail x)) fun x i hi ↦ by
    induction i using Fin.cases with
    | zero => rw [hi, dividedDifference_zero]
    | succ i => exact dividedDifference_eq_zero k _ _ i hi

/-- The periodicity map `S`: for `a, b < e` it sends `(y, x ^ a, x ^ b, R)` to
`(y x ^ (a + b - e), R)` if `a + b ≥ e`, and to `0` otherwise. Tuples with a zero entry are sent to
zero. -/
def periodicityMap : (barChains k e).X (n + 2) →ₗ[k]
    (barChains k e).X n :=
  chainDesc (fun x ↦ if e ≤ degree (x 1) + degree (x 2) then
    chainCons k (x 0 * X ^ (degree (x 1) + degree (x 2) - e)) (Fin.tail (Fin.tail (Fin.tail x)))
      else 0) fun x i hi ↦ by
    split_ifs with he
    · induction i using Fin.cases with
      | zero => rw [hi, zero_mul, chainCons_zero]
      | succ i =>
        induction i using Fin.cases with
        | zero =>
          rw [Fin.succ_zero_eq_one] at hi
          rw [hi, degree.map_zero, zero_add] at he
          rw [eq_zero_of_le_degree he (x 0), zero_mul, chainCons_zero]
        | succ i =>
          induction i using Fin.cases with
          | zero =>
            -- The entry of index two is that of index `Fin.succ (Fin.succ 0)` by definition.
            have hi : x 2 = 0 := hi
            rw [hi, degree.map_zero, add_zero] at he
            rw [eq_zero_of_le_degree he (x 0), zero_mul, chainCons_zero]
          | succ i => exact chainMk_eq_zero i.succ hi
    · rfl

variable {e n}

/-- The value of the homotopy on `(y, x ^ a, R)`, for `a < e`. -/
lemma periodicityHomotopy_chainCons {a : ℕ} (ha : a < e) (y : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    periodicityHomotopy k e n (chainCons k y (Fin.cons (X ^ a) R)) = dividedDifference k a y R := by
  refine (chainDesc_mk _ _ _).trans ?_
  simp [degree_X_pow ha, ← Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']

/-- The value of `J` on `(y, R)`. -/
lemma periodicitySection_chainCons (y : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    periodicitySection k e n (chainCons k y R) = dividedDifference k e y R := by
  refine (chainDesc_mk _ _ _).trans ?_
  simp

/-- The value of `S` on `(y, x ^ a, x ^ b, R)`, for `a, b < e`. -/
lemma periodicityMap_chainCons {a b : ℕ} (ha : a < e) (hb : b < e) (y : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    periodicityMap k e n (chainCons k y
      (Fin.cons (X ^ a) (Fin.cons (X ^ b) R : Fin (n + 1) → TruncatedPowerMonoid.{u} e))) =
        if e ≤ a + b then chainCons k (y * X ^ (a + b - e)) R else 0 := by
  refine (chainDesc_mk _ _ _).trans ?_
  have h₂ : (2 : Fin (n + 2 + 1)) = Fin.succ (Fin.succ 0) := by
    rw [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp [degree_X_pow ha, degree_X_pow hb, h₂, ← Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']

/-! ### The identities -/

/-- The homotopy formula `d h + h d = -1 + s₀ d₀ + J S` on the generator of `(y, u, v, R)`, where
`s₀ d₀ (y, u, v, R) = (y u, 1, v, R)`. -/
private lemma d_periodicityHomotopy_add_chainCons (y u v : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    (barChains k e).d (n + 3) (n + 2)
        (periodicityHomotopy k e (n + 1) (chainCons k y
          (Fin.cons u (Fin.cons v R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)))) +
      periodicityHomotopy k e n ((barChains k e).d (n + 2) (n + 1)
        (chainCons k y
          (Fin.cons u (Fin.cons v R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)))) =
      -chainCons k y (Fin.cons u (Fin.cons v R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)) +
        chainCons k (y * u)
          (Fin.cons 1 (Fin.cons v R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)) +
        periodicitySection k e n (periodicityMap k e n (chainCons k y
          (Fin.cons u (Fin.cons v R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)))) := by
  induction u with
  | zero => simp
  | X_pow a ha =>
  induction v with
  | zero =>
    have h : chainCons k (y * X ^ a)
        (Fin.cons 1 (Fin.cons 0 R : Fin (n + 1) → TruncatedPowerMonoid.{u} e)) = 0 :=
      chainCons_cons_cons_zero ..
    simp [h]
  | X_pow b hb =>
  -- The value of `h` on the boundary, by faces.
  have h_faces := map_positiveFaceSum (periodicityHomotopy k e n)
    (fun y' (R' : Fin n → TruncatedPowerMonoid.{u} e) ↦ chainCons k y' (Fin.cons (X ^ a) R')) y
    (Fin.cons (X ^ b) R)
  have h_d := congrArg (periodicityHomotopy k e n) (d_chainCons_cons (k := k) y (X ^ a) (X ^ b) R)
  simp only [periodicityHomotopy_chainCons k ha] at h_faces
  simp only [map_sub, h_faces, periodicityHomotopy_chainCons k hb, ← pow_add] at h_d
  -- The two contributions of the product `x ^ a x ^ b` add up to a divided difference.
  have h_prod : periodicityHomotopy k e n (chainCons k y (Fin.cons (X ^ (a + b)) R)) +
      periodicitySection k e n (if e ≤ a + b then chainCons k (y * X ^ (a + b - e)) R else 0) =
        dividedDifference k (a + b) y R := by
    split_ifs with hab
    · rw [X_pow_eq_zero_iff.2 hab, chainCons_cons_zero, map_zero, zero_add,
        periodicitySection_chainCons, dividedDifference_of_le k hab]
    · rw [periodicityHomotopy_chainCons k (not_le.1 hab), map_zero, add_zero]
  rw [dividedDifference_add, ← eq_sub_iff_add_eq'] at h_prod
  rw [h_d, periodicityHomotopy_chainCons k ha, d_dividedDifference_cons,
    periodicityMap_chainCons k ha hb, h_prod]
  abel

/-- In positive degrees, the map `J` commutes with the differentials. -/
theorem d_periodicitySection (z : (barChains k e).X (n + 1)) :
    (barChains k e).d (n + 3) (n + 2)
        (periodicitySection k e (n + 1) z) =
      periodicitySection k e n
        ((barChains k e).d (n + 1) n z) := by
  refine LinearMap.congr_fun (f := ((barChains k e).d (n + 3) (n + 2)).hom ∘ₗ
    periodicitySection k e (n + 1)) (g := periodicitySection k e n ∘ₗ
      ((barChains k e).d (n + 1) n).hom) (chain_hom_ext fun x ↦ ?_) z
  cases x using Fin.consCases with | _ y R
  cases R using Fin.consCases with | _ v R
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  obtain ⟨b, rfl⟩ := v.exists_eq_X_pow
  -- The value of `J` on the boundary, by faces.
  have h_faces := map_positiveFaceSum (periodicitySection k e n) (chainCons k) y
    (Fin.cons (X ^ b) R)
  have h_d := congrArg (periodicitySection k e n) (d_chainCons (k := k) y (X ^ b) R)
  simp only [periodicitySection_chainCons] at h_faces
  simp only [map_sub, h_faces, periodicitySection_chainCons] at h_d
  -- Both ways to multiply with `x ^ b` give the same divided difference, as `x ^ e = 0`.
  have h_sum := dividedDifference_add k e b y R
  rw [dividedDifference_of_le k (Nat.le_add_right e b), Nat.add_sub_cancel_left] at h_sum
  rw [h_d, h_sum, periodicitySection_chainCons, d_dividedDifference_cons]
  simp only [X_pow_self, mul_zero, chainCons_zero, chainCons_cons_zero, dividedDifference_zero,
    sub_zero, zero_add]

/-- In degree zero, the differential of `J (y)` is `e (y x ^ (e - 1), x)`. -/
theorem d_periodicitySection_zero (y : TruncatedPowerMonoid.{u} e)
    (R : Fin 0 → TruncatedPowerMonoid.{u} e) :
    (barChains k e).d 2 1
        (periodicitySection k e 0 (chainCons k y R)) =
      e • chainCons k (y * X ^ (e - 1)) (Fin.cons X R) := by
  rw [periodicitySection_chainCons, d_dividedDifference_two_one, X_pow_self, mul_zero,
    chainCons_zero, chainCons_cons_zero, sub_zero, zero_add]

/-- The value of `S` on `(y, x ^ a, x ^ b, R)` for arbitrary exponents. -/
private lemma periodicityMap_chainCons_X_pow (a b : ℕ) (y : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    periodicityMap k e n (chainCons k y
      (Fin.cons (X ^ a) (Fin.cons (X ^ b) R : Fin (n + 1) → TruncatedPowerMonoid.{u} e))) =
        if a < e ∧ b < e ∧ e ≤ a + b then chainCons k (y * X ^ (a + b - e)) R else 0 := by
  by_cases ha : a < e
  · by_cases hb : b < e
    · simp [periodicityMap_chainCons k ha hb, ha, hb]
    · simp [X_pow_eq_zero_iff.2 (not_lt.1 hb), hb]
  · simp [X_pow_eq_zero_iff.2 (not_lt.1 ha), ha]

/-- The differential of the value of `S` on `(y, x ^ a, x ^ b, x ^ c, R)`. -/
private lemma d_ite_chainCons (a b c : ℕ) (y : TruncatedPowerMonoid.{u} e)
    (R : Fin n → TruncatedPowerMonoid.{u} e) :
    (barChains k e).d (n + 1) n
        (if e ≤ a + b then chainCons k (y * X ^ (a + b - e)) (Fin.cons (X ^ c) R) else 0) =
      (if e ≤ a + b then chainCons k (y * X ^ (a + b + c - e)) R else 0) -
        positiveFaceSum (fun y' (R' : Fin n → TruncatedPowerMonoid.{u} e) ↦
          if e ≤ a + b then chainCons k (y' * X ^ (a + b - e)) R' else 0) y
            (Fin.cons (X ^ c) R) := by
  split_ifs with h
  · rw [d_chainCons, positiveFaceSum_mul, mul_assoc, ← pow_add,
      show a + b - e + c = a + b + c - e by omega]
  · rw [positiveFaceSum_zero, map_zero, sub_zero]

/-- The periodicity map commutes with the differentials. -/
theorem d_periodicityMap (z : (barChains k e).X (n + 3)) :
    (barChains k e).d (n + 1) n (periodicityMap k e (n + 1) z) =
      periodicityMap k e n ((barChains k e).d (n + 3) (n + 2) z) := by
  refine LinearMap.congr_fun (f := ((barChains k e).d (n + 1) n).hom ∘ₗ
    periodicityMap k e (n + 1)) (g := periodicityMap k e n ∘ₗ
      ((barChains k e).d (n + 3) (n + 2)).hom) (chain_hom_ext fun x ↦ ?_) z
  cases x using Fin.consCases with | _ y R
  cases R using Fin.consCases with | _ u R
  cases R using Fin.consCases with | _ v R
  cases R using Fin.consCases with | _ w R
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  induction u with
  | zero => simp
  | X_pow a ha =>
  induction v with
  | zero => simp
  | X_pow b hb =>
  induction w with
  | zero =>
    have h : chainMk k (Fin.cons y (Fin.cons (X ^ a) (Fin.cons (X ^ b) (Fin.cons 0 R :
        Fin (n + 1) → TruncatedPowerMonoid.{u} e) : Fin (n + 2) → TruncatedPowerMonoid.{u} e) :
          Fin (n + 3) → TruncatedPowerMonoid.{u} e)) = 0 := chainMk_eq_zero 3 rfl
    simp [h]
  | X_pow c hc =>
  -- The value of `S` on the boundary, by faces.
  have h_faces := map_positiveFaceSum (periodicityMap k e n)
    (fun y' (R' : Fin n → TruncatedPowerMonoid.{u} e) ↦ chainCons k y'
      (Fin.cons (X ^ a) (Fin.cons (X ^ b) R' : Fin (n + 1) → TruncatedPowerMonoid.{u} e))) y
    (Fin.cons (X ^ c) R)
  have h_d := congrArg (periodicityMap k e n)
    (d_chainCons_cons (k := k) y (X ^ a) (X ^ b) (Fin.cons (X ^ c) R))
  simp only [periodicityMap_chainCons k ha hb] at h_faces
  simp only [positiveFaceSum_cons_cons, map_sub, h_faces, ← pow_add,
    periodicityMap_chainCons_X_pow] at h_d
  -- The exponents of the coefficient in the values of `S` on the first two faces agree.
  have h_coeff :
      (if b < e ∧ c < e ∧ e ≤ b + c then chainCons k (y * X ^ a * X ^ (b + c - e)) R else 0) =
        if b < e ∧ c < e ∧ e ≤ b + c then chainCons k (y * X ^ (a + b + c - e)) R else 0 :=
    ite_congr rfl (fun h ↦ by
      rw [mul_assoc, ← pow_add, show a + (b + c - e) = a + b + c - e by omega]) fun _ ↦ rfl
  rw [h_d, h_coeff, periodicityMap_chainCons k ha hb, d_ite_chainCons, ← add_assoc a b c]
  split_ifs <;> first | omega | simp

variable {k} in
/-- The periodicity map sends cycles to cycles. -/
lemma d_periodicityMap_eq_zero {z : (barChains k e).X (n + 3)}
    (hd : (barChains k e).d (n + 3) (n + 2) z = 0) :
    (barChains k e).d (n + 1) n (periodicityMap k e (n + 1) z) = 0 := by
  rw [d_periodicityMap, hd, map_zero]

/-- For `e > 1`, the map `J` is a section of the periodicity map. -/
theorem periodicityMap_periodicitySection (he : 1 < e)
    (z : (barChains k e).X n) :
    periodicityMap k e n (periodicitySection k e n z) = z := by
  refine LinearMap.congr_fun (f := periodicityMap k e n ∘ₗ periodicitySection k e n)
    (g := LinearMap.id) (chain_hom_ext fun x ↦ ?_) z
  cases x using Fin.consCases with | _ y R
  have h {j : ℕ} (hj : j < e) := periodicityMap_chainCons k he hj (y * X ^ (e - 1 - j)) R
  simp only [pow_one] at h
  rw [LinearMap.comp_apply, periodicitySection_chainCons, dividedDifference, map_sum,
    sum_eq_single_of_mem (e - 1) (mem_range.2 (by omega)) fun j hj hj' ↦ ?_]
  · rw [h (by omega), ite_eq_left (by omega), show 1 + (e - 1) - e = 0 by omega, Nat.sub_self]
    simp
  · have hj := mem_range.1 hj
    rw [h hj, ite_eq_right (by omega)]

/-! ### Homologous cycles -/

/-- **The homotopy formula.** In degrees at least two, `d h + h d = -1 + s₀ d₀ + J S`. -/
theorem d_periodicityHomotopy_add (z : (barChains k e).X (n + 2)) :
    (barChains k e).d (n + 3) (n + 2) (periodicityHomotopy k e (n + 1) z) +
      periodicityHomotopy k e n ((barChains k e).d (n + 2) (n + 1) z) =
        -z + firstFaceDegeneracy k _ (n + 1) z +
          periodicitySection k e n (periodicityMap k e n z) := by
  have h := LinearMap.congr_fun (f := ((barChains k e).d (n + 3) (n + 2)).hom ∘ₗ
      periodicityHomotopy k e (n + 1) + periodicityHomotopy k e n ∘ₗ
        ((barChains k e).d (n + 2) (n + 1)).hom)
    (g := -LinearMap.id + firstFaceDegeneracy k _ (n + 1) +
      periodicitySection k e n ∘ₗ periodicityMap k e n) (chain_hom_ext fun x ↦ by
        cases x using Fin.consCases with | _ y R
        cases R using Fin.consCases with | _ u R
        cases R using Fin.consCases with | _ v R
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
          LinearMap.id_apply, firstFaceDegeneracy_chainCons]
        exact d_periodicityHomotopy_add_chainCons k y u v R) z
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    LinearMap.id_apply] using h

/-- **Periodicity.** Every cycle `z` of degree at least two is homologous to `J (S z)`. -/
theorem exists_eq_periodicitySection_periodicityMap_add_d
    {z : (barChains k e).X (n + 2)}
    (hz : (barChains k e).d (n + 2) (n + 1) z = 0) :
    ∃ w, z = periodicitySection k e n (periodicityMap k e n z) +
      (barChains k e).d (n + 3) (n + 2) w := by
  have h := d_periodicityHomotopy_add k z
  -- The chain `s₀ d₀ z` is a degenerate cycle, hence a boundary.
  obtain ⟨w, hw⟩ := exists_d_eq_firstFaceDegeneracy z
    ((d_firstFaceDegeneracy z).trans ((congrArg _ hz).trans (map_zero _)))
  refine ⟨w - periodicityHomotopy k e (n + 1) z, ?_⟩
  rw [hz, map_zero, add_zero] at h
  rw [map_sub, hw, h]
  abel

variable {k} in
/-- If `z` is a cycle and `S z` is homologous to `g`, then `z` is homologous to `J g`. -/
lemma exists_eq_periodicitySection_add_d {z : (barChains k e).X (n + 2)}
    {g : (barChains k e).X n} (hd : (barChains k e).d (n + 2) (n + 1) z = 0)
    (h : ∃ w, periodicityMap k e n z = g + (barChains k e).d (n + 1) n w) :
    ∃ w, z = periodicitySection k e n g + (barChains k e).d (n + 3) (n + 2) w := by
  obtain ⟨w, hw⟩ := exists_eq_periodicitySection_periodicityMap_add_d k hd
  obtain ⟨w', hw'⟩ := h
  refine ⟨periodicitySection k e (n + 1) w' + w, hw.trans ?_⟩
  rw [hw', map_add, map_add, d_periodicitySection, add_assoc]

/-- Every generator `(y, x ^ a)` of degree one is homologous to `a (y x ^ (a - 1), x)`. -/
theorem exists_chainCons_eq_nsmul_add_d (a : ℕ) (y : TruncatedPowerMonoid.{u} e)
    (R : Fin 0 → TruncatedPowerMonoid.{u} e) :
    ∃ w, chainCons k y (Fin.cons (X ^ a) R) = a • chainCons k (y * X ^ (a - 1)) (Fin.cons X R) +
      (barChains k e).d 2 1 w := by
  obtain ⟨w, hw⟩ := exists_d_eq_firstFaceDegeneracy (chainCons k y (Fin.cons (X ^ a) R))
    (d_one_zero_apply _)
  refine ⟨w - dividedDifference k a y R, ?_⟩
  rw [map_sub, hw, firstFaceDegeneracy_chainCons, d_dividedDifference_two_one]
  abel

/-! ### Weights -/

variable {k}

/-- If `(y, R)` has weight `s`, then the divided difference
`∑_{j < a} (y x ^ (a - 1 - j), x, x ^ j, R)` has weight `s + a`. -/
lemma dividedDifference_mem_weightChains {s a : ℕ} {y : TruncatedPowerMonoid.{u} e}
    {R : Fin n → TruncatedPowerMonoid.{u} e}
    (h : y ≠ 0 → (∀ i, R i ≠ 0) → degree y + ∑ i, degree (R i) = s) :
    dividedDifference k a y R ∈ weightChains k (n + 2) degree (s + a) := by
  rw [dividedDifference_def]
  refine sum_mem fun j hj ↦ chainCons_mem_weightChains fun hy hR ↦ ?_
  have hj := mem_range.1 hj
  have h₀ : (X : TruncatedPowerMonoid.{u} e) ≠ 0 := by simpa using hR 0
  have h₁ : (X : TruncatedPowerMonoid.{u} e) ^ j ≠ 0 := by simpa using hR (Fin.succ 0)
  have h₂ := h (left_ne_zero_of_mul hy) fun i ↦ by simpa using hR i.succ.succ
  simp only [degree_mul_X_pow hy, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    degree_X (not_le.1 (X_eq_zero_iff.not.1 h₀)),
    degree_X_pow (not_le.1 (X_pow_eq_zero_iff.not.1 h₁))]
  omega

/-- The map `J` raises the weight by `e`. -/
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
  · refine ⟨chainCons_mem_weightChains fun hy _ ↦ ?_, fun _ ↦ by omega⟩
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

end TauCeti.TruncatedPowerMonoid
