/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Nat.Factorization.Induction
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.GroupTheory.Coset.Fiber

/-!
# Zeros of integer polynomials modulo `n` and their lifts

For an integer polynomial `Q` in finitely many variables `σ`, the number `ρ_Q(n)` of its zeros in
`(ℤ / n ℤ)^σ` is the local density that sieves on polynomial values consume: the proportion of
the points of a box with sides divisible by `n` at which `n` divides `Q` is `ρ_Q(n) / n^|σ|`.
By the Chinese remainder
theorem `ρ_Q` is multiplicative, so it is determined by the counts modulo prime powers.

Modulo `p ^ k` with `k ≥ 1`, a zero `x` is *smooth* if some partial derivative of `Q` is nonzero
at `x` modulo `p`, and *singular* otherwise. The first-order Taylor expansion
`Q(y + v) = Q(y) + ∑ⱼ ∂ⱼQ(y) vⱼ`, exact for `v` divisible by `p ^ k` because the reduction
`ℤ / p^(k+1) → ℤ / p^k` has square-zero kernel, turns the zeros modulo `p ^ (k + 1)` above `x`
into the solutions of one linear equation over `𝔽_p` in `|σ|` unknowns. Hence a smooth zero has
exactly `p ^ (|σ| - 1)` zero lifts, and a singular zero has either `p ^ |σ|` or none.

The *corrected* count `ρ'_Q(p ^ k)` keeps the zeros modulo `p ^ k` which are smooth or have no zero
lift modulo `p ^ (k + 1)`, discarding the singular zeros that do lift; it is extended
multiplicatively to all `n` (`ρ'_Q(0) = 0`). Since every singular zero modulo `p ^ (k + 1)` lies
above a singular zero modulo `p ^ k`, counting the lifts gives the identity

`p ^ |σ| ρ'_Q(p ^ k) + ρsing_Q(p ^ (k + 1)) = p ^ |σ| ρ_Q(p ^ k)`,

where `ρsing_Q(p ^ k)` counts the singular zeros modulo `p ^ k`. For binary polynomials
(`σ = Fin 2`) these are the densities of Khayutin's binary sieve; the corrected density is the one
that controls the points at which `Q` is divisible by `n` with a cofactor coprime to `n`.

## Main definitions

* `MvPolynomial.zmodZeroCount Q`: the arithmetic function `ρ_Q`, with `ρ_Q(0) = 0`.
* `MvPolynomial.IsSingularMod Q p x`: every partial derivative of `Q` vanishes at the reduction of
  `x` modulo `p`.
* `MvPolynomial.singularZeroCount Q p k`: the number `ρsing_Q(p ^ k)` of singular zeros modulo
  `p ^ k`.
* `MvPolynomial.zeroLifts Q p k x`: the zeros modulo `p ^ (k + 1)` reducing to `x` modulo `p ^ k`.
* `MvPolynomial.correctedZeroCount Q`: the multiplicative arithmetic function `ρ'_Q`.

## Main results

* `MvPolynomial.isMultiplicative_zmodZeroCount`: `ρ_Q` is multiplicative.
* `MvPolynomial.isMultiplicative_correctedZeroCount`: `ρ'_Q` is multiplicative, and
  `MvPolynomial.correctedZeroCount_apply_prime_pow` evaluates it at a prime power.
* `MvPolynomial.correctedZeroCount_le_zmodZeroCount`: `ρ'_Q(n) ≤ ρ_Q(n)`.
* `MvPolynomial.mul_zmodZeroCount_le`: the Schwartz–Zippel bound `p ρ_Q(p) ≤ p ^ |σ| deg Q` when
  `Q` is nonzero modulo `p`.
* `MvPolynomial.natCard_zeroLifts_of_not_isSingularMod`: a smooth zero modulo `p ^ k` has
  `p ^ (|σ| - 1)` zero lifts modulo `p ^ (k + 1)`.
* `MvPolynomial.natCard_zeroLifts_of_isSingularMod`: a singular zero with a zero lift has
  `p ^ |σ|` of them.
* `MvPolynomial.singularZeroCount_succ_eq`: the singular zeros modulo `p ^ (k + 1)` sorted by
  their reductions modulo `p ^ k`.
* `MvPolynomial.pow_card_mul_correctedZeroCount_add_singularZeroCount`: the singular correction
  `p ^ |σ| ρ'_Q(p ^ k) + ρsing_Q(p ^ (k + 1)) = p ^ |σ| ρ_Q(p ^ k)`.
* `MvPolynomial.ncard_zmod_pow_succ_points_le`: for `k ≥ 1`, the zeros modulo `p ^ (k + 1)` number
  at most `p ^ |σ|` times the zeros of `Q` modulo `p ^ k` at which `∂ᵢQ` vanishes modulo `p` plus
  `p ^ (|σ| - 1)` times the zeros modulo `p ^ k`.
* `MvPolynomial.ncard_zmod_sq_points_le`: the case `k = 1`: the zeros modulo `p ^ 2` number at most
  `p ^ |σ|` times the common zeros of `Q` and `∂ᵢQ` modulo `p` plus `p ^ (|σ| - 1)` times the zeros
  modulo `p`.

## References

* I. Khayutin, *Joint equidistribution of CM points*, Ann. of Math. 189 (2019), Definition 9.1 and
  Lemma 9.3.
-/

public section

open scoped Finset

namespace MvPolynomial

variable {σ : Type*} (Q : MvPolynomial σ ℤ)

/-- The number `ρ_Q(n)` of zeros of the integer polynomial `Q` in `(ℤ / n ℤ)^σ`, as an arithmetic
function: its value at `0` is `0`. -/
noncomputable def zmodZeroCount : ArithmeticFunction ℕ where
  toFun n := if n = 0 then 0 else Nat.card {x : σ → ZMod n // aeval x Q = 0}
  map_zero' := by simp

/-- A point `x` modulo `n` is *singular modulo `p`* for `Q` if every partial derivative of `Q`
vanishes at the reduction of `x` modulo `p`. For a zero of `Q` modulo a power of `p` this is the
failure of smoothness. -/
def IsSingularMod (p : ℕ) {n : ℕ} (x : σ → ZMod n) : Prop :=
  ∀ i, aeval (fun j ↦ ((x j).cast : ZMod p)) (pderiv i Q) = 0

/-- Singularity modulo `p` means that every partial derivative vanishes modulo `p`. -/
theorem isSingularMod_iff {p n : ℕ} {x : σ → ZMod n} :
    Q.IsSingularMod p x ↔
      ∀ i, aeval (fun j ↦ ((x j).cast : ZMod p)) (pderiv i Q) = 0 :=
  Iff.rfl

/-- The number `ρsing_Q(p ^ k)` of zeros of `Q` modulo `p ^ k` that are singular modulo `p`. -/
noncomputable def singularZeroCount (p k : ℕ) : ℕ :=
  Nat.card {x : σ → ZMod (p ^ k) // aeval x Q = 0 ∧ Q.IsSingularMod p x}

/-- The singular zero count is the cardinality of the singular zeros modulo `p ^ k`. -/
theorem singularZeroCount_eq (p k : ℕ) :
    Q.singularZeroCount p k =
      Nat.card {x : σ → ZMod (p ^ k) // aeval x Q = 0 ∧ Q.IsSingularMod p x} :=
  (rfl)

/-- The zeros of `Q` modulo `p ^ (k + 1)` that reduce to `x` modulo `p ^ k`. -/
def zeroLifts (p k : ℕ) (x : σ → ZMod (p ^ k)) : Set (σ → ZMod (p ^ (k + 1))) :=
  {y | ZMod.castHom (Dvd.intro_left p (pow_succ' p k).symm) (ZMod (p ^ k)) ∘ y = x ∧ aeval y Q = 0}

/-- The corrected local density `ρ'_Q`: at a prime power `p ^ k` with `k ≥ 1` it counts the zeros
of `Q` modulo `p ^ k` that are smooth, or have no zero of `Q` modulo `p ^ (k + 1)` above them; it
is extended multiplicatively over the factorization, with `ρ'_Q(0) = 0`. -/
noncomputable def correctedZeroCount : ArithmeticFunction ℕ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦
    Nat.card {x : σ → ZMod (p ^ k) //
      aeval x Q = 0 ∧ (¬Q.IsSingularMod p x ∨ Q.zeroLifts p k x = ∅)}
  map_zero' := by simp

@[simp]
theorem mem_zeroLifts {p k : ℕ} {x : σ → ZMod (p ^ k)} {y : σ → ZMod (p ^ (k + 1))} :
    y ∈ Q.zeroLifts p k x ↔
      ZMod.castHom (Dvd.intro_left p (pow_succ' p k).symm) (ZMod (p ^ k)) ∘ y = x ∧
        aeval y Q = 0 :=
  Iff.rfl

/-- A point with a zero lift is a zero. -/
theorem aeval_eq_zero_of_mem_zeroLifts {p k : ℕ} {x : σ → ZMod (p ^ k)}
    {y : σ → ZMod (p ^ (k + 1))} (hy : y ∈ Q.zeroLifts p k x) : aeval x Q = 0 := by
  obtain ⟨rfl, hy⟩ := hy
  rw [← comp_aeval_apply_int, hy, map_zero]

/-- For `n ≠ 0`, `ρ_Q(n)` is the number of zeros of `Q` in `(ℤ / n ℤ)^σ`. -/
theorem zmodZeroCount_apply {n : ℕ} (hn : n ≠ 0) :
    Q.zmodZeroCount n = Nat.card {x : σ → ZMod n // aeval x Q = 0} :=
  ite_eq_right hn

/-- For `n ≠ 0`, `ρ'_Q(n)` is the product of the corrected counts at the prime powers dividing `n`
exactly. -/
theorem correctedZeroCount_apply {n : ℕ} (hn : n ≠ 0) :
    Q.correctedZeroCount n = n.factorization.prod fun p k ↦
      Nat.card {x : σ → ZMod (p ^ k) //
        aeval x Q = 0 ∧ (¬Q.IsSingularMod p x ∨ Q.zeroLifts p k x = ∅)} :=
  ite_eq_right hn

/-- **The corrected density at a prime power** counts the zeros modulo `p ^ k` that are smooth or
have no zero lift modulo `p ^ (k + 1)`. -/
theorem correctedZeroCount_apply_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    Q.correctedZeroCount (p ^ k) = Nat.card {x : σ → ZMod (p ^ k) //
      aeval x Q = 0 ∧ (¬Q.IsSingularMod p x ∨ Q.zeroLifts p k x = ∅)} := by
  rw [correctedZeroCount_apply Q (pow_ne_zero k hp.ne_zero), hp.factorization_pow,
    Finsupp.prod, Finsupp.support_single p hk, Finset.prod_singleton,
    Finsupp.single_eq_same]

/-- `ρ'_Q(1) = 1`: the corrected count is an empty product at `1`. -/
@[simp]
theorem correctedZeroCount_one : Q.correctedZeroCount 1 = 1 := by
  rw [correctedZeroCount_apply Q one_ne_zero, Nat.factorization_one, Finsupp.prod_zero_index]

/-- `ρ'_Q` is multiplicative, being defined from its prime-power values. -/
theorem isMultiplicative_correctedZeroCount : Q.correctedZeroCount.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨Q.correctedZeroCount_one, fun {m n} hm hn hmn ↦ ?_⟩
  rw [correctedZeroCount_apply Q (mul_ne_zero hm hn), correctedZeroCount_apply Q hm,
    correctedZeroCount_apply Q hn, Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint (by simpa only [Nat.support_factorization] using
      hmn.disjoint_primeFactors)]

/-- `ρ_Q(1) = 1`: there is a single point modulo `1`, and it is a zero. -/
@[simp]
theorem zmodZeroCount_one : Q.zmodZeroCount 1 = 1 := by
  rw [zmodZeroCount_apply Q one_ne_zero, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩,
    ⟨⟨fun _ ↦ 0, Subsingleton.elim _ _⟩⟩⟩

/-- **The Chinese remainder theorem for zeros.** For coprime `m` and `n`, the zeros of `Q` modulo
`m * n` correspond to the pairs of zeros modulo `m` and modulo `n`. -/
theorem zmodZeroCount_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    Q.zmodZeroCount (m * n) = Q.zmodZeroCount m * Q.zmodZeroCount n := by
  let e := ZMod.chineseRemainder hmn
  have he (x : σ → ZMod (m * n)) :
      aeval x Q = 0 ↔ aeval (fun i ↦ (e (x i)).1) Q = 0 ∧ aeval (fun i ↦ (e (x i)).2) Q = 0 := by
    have h1 : (e (aeval x Q)).1 = aeval (fun i ↦ (e (x i)).1) Q :=
      comp_aeval_apply_int ((RingHom.fst _ _).comp e.toRingHom) x Q
    have h2 : (e (aeval x Q)).2 = aeval (fun i ↦ (e (x i)).2) Q :=
      comp_aeval_apply_int ((RingHom.snd _ _).comp e.toRingHom) x Q
    rw [← h1, ← h2, ← Prod.mk_eq_zero, Prod.mk.eta, map_eq_zero_iff _ e.injective]
  let E : {x : σ → ZMod (m * n) // aeval x Q = 0} ≃
      {y : σ → ZMod m // aeval y Q = 0} × {z : σ → ZMod n // aeval z Q = 0} :=
    (((Equiv.arrowCongr (Equiv.refl σ) e.toEquiv).trans
      (Equiv.arrowProdEquivProdArrow σ _ _)).subtypeEquiv fun x ↦ he x).trans
      Equiv.subtypeProdEquivProd
  rw [zmodZeroCount_apply Q (mul_ne_zero hm hn), zmodZeroCount_apply Q hm,
    zmodZeroCount_apply Q hn, Nat.card_congr E, Nat.card_prod]

/-- **`ρ_Q` is multiplicative**, by the Chinese remainder theorem. -/
theorem isMultiplicative_zmodZeroCount : Q.zmodZeroCount.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨Q.zmodZeroCount_one, fun hm hn hmn ↦ Q.zmodZeroCount_mul_of_coprime hmn hm hn⟩

/-- **The corrected density is at most the density**: `ρ'_Q(n) ≤ ρ_Q(n)` for every `n`. -/
theorem correctedZeroCount_le_zmodZeroCount [Finite σ] (n : ℕ) :
    Q.correctedZeroCount n ≤ Q.zmodZeroCount n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [correctedZeroCount_apply Q hn,
    Q.isMultiplicative_zmodZeroCount.multiplicative_factorization _ hn]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  dsimp only
  have hp0 : p ^ n.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)).ne_zero
  have : NeZero (p ^ n.factorization p) := ⟨hp0⟩
  rw [zmodZeroCount_apply Q hp0]
  exact Nat.card_le_card_of_injective (fun x ↦ ⟨x.val, x.property.1⟩) fun x y h ↦
    Subtype.ext (by simpa using h)

/-- **The Schwartz–Zippel bound for `ρ_Q(p)`.** If the reduction of `Q` modulo the prime `p` is
nonzero, then `p ρ_Q(p) ≤ p ^ |σ| deg Q`: `Q` vanishes on at most a proportion `deg Q / p` of the
points of `𝔽_p^σ`. For a binary polynomial this is `ρ_Q(p) ≤ p deg Q`. -/
theorem mul_zmodZeroCount_le [Fintype σ] {p : ℕ} [Fact p.Prime]
    (hQ : Q.map (Int.castRingHom (ZMod p)) ≠ 0) :
    p * Q.zmodZeroCount p ≤ p ^ Fintype.card σ * Q.totalDegree := by
  have hp : p.Prime := Fact.out
  set e := Fintype.equivFin σ
  set Q' := rename e (Q.map (Int.castRingHom (ZMod p)))
  have hQ' : Q' ≠ 0 := by
    simpa [Q'] using (rename_injective _ e.injective).ne hQ
  have hcount : #{f : Fin (Fintype.card σ) → ZMod p | eval f Q' = 0} = Q.zmodZeroCount p := by
    rw [zmodZeroCount_apply Q hp.ne_zero, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Equiv.arrowCongr e (Equiv.refl _)).symm.subtypeEquiv fun f ↦ ?_)
    simp only [Q', eval_rename, eval_map, aeval_def, algebraMap_int_eq]
    -- The point `(e.arrowCongr (Equiv.refl _)).symm f` is `f ∘ e` by definition; Mathlib's
    -- simp lemma `Equiv.arrowCongr_apply` only rewrites fully applied functions, so it cannot
    -- turn the unapplied point into `f ∘ e` here.
    exact Iff.rfl
  have hdeg : Q'.totalDegree ≤ Q.totalDegree :=
    (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))
  have hSZ := schwartz_zippel_totalDegree hQ' (Finset.univ : Finset (ZMod p))
  rw [Fintype.piFinset_univ, Finset.card_univ, ZMod.card, hcount] at hSZ
  -- Clear the denominators of the Schwartz–Zippel bound.
  have hSZ' : (Q.zmodZeroCount p : ℚ) / p ^ Fintype.card σ ≤ Q'.totalDegree / p := by
    exact_mod_cast hSZ
  have hp' : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  rw [div_le_div_iff₀ (pow_pos hp' _) hp'] at hSZ'
  have h : Q.zmodZeroCount p * p ≤ Q'.totalDegree * p ^ Fintype.card σ := by
    exact_mod_cast hSZ'
  calc p * Q.zmodZeroCount p = Q.zmodZeroCount p * p := mul_comm _ _
    _ ≤ Q'.totalDegree * p ^ Fintype.card σ := h
    _ ≤ p ^ Fintype.card σ * Q.totalDegree := by rw [mul_comm]; gcongr

section Lifts

variable {p k : ℕ}

/-- The reduction `ℤ / p^(k+1) → ℤ / p^k`. -/
private abbrev reduceHom (p k : ℕ) : ZMod (p ^ (k + 1)) →+* ZMod (p ^ k) :=
  ZMod.castHom (Dvd.intro_left p (pow_succ' p k).symm) (ZMod (p ^ k))

/-- The kernel of the coordinatewise reduction `(ℤ / p^(k+1))^σ → (ℤ / p^k)^σ`. -/
private def reduceKer (σ : Type*) (p k : ℕ) : AddSubgroup (σ → ZMod (p ^ (k + 1))) :=
  ((reduceHom p k).toAddMonoidHom.compLeft σ).ker

private theorem mem_reduceKer {v : σ → ZMod (p ^ (k + 1))} : v ∈ reduceKer σ p k ↔
    ∀ i, reduceHom p k (v i) = 0 := by
  simp only [reduceKer, AddMonoidHom.mem_ker, funext_iff, AddMonoidHom.compLeft_apply,
    Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Pi.zero_apply]

private theorem natCard_reduceKer [Fintype σ] [Fact p.Prime] :
    Nat.card (reduceKer σ p k) = p ^ Fintype.card σ :=
  ZMod.natCard_ker_compLeft_castHom (p ^ k) (pow_succ' p k).symm σ
    (pow_ne_zero k (Fact.out : p.Prime).ne_zero)

/-- The linear form `v ↦ ∑ⱼ ∂ⱼQ(y) vⱼ` given by the gradient of `Q` at `y`. -/
private noncomputable def gradientPairing [Fintype σ] {n : ℕ} (y : σ → ZMod n) :
    (σ → ZMod n) →+ ZMod n :=
  AddMonoidHom.mk' (fun v ↦ ∑ j, aeval y (pderiv j Q) * v j) fun v w ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem gradientPairing_apply [Fintype σ] {n : ℕ} (y v : σ → ZMod n) :
    Q.gradientPairing y v = ∑ j, aeval y (pderiv j Q) * v j :=
  rfl

/-- **Taylor's formula at the last digit.** Along the kernel of the reduction modulo `p ^ k`, with
`k ≥ 1`, the value of `Q` changes by the gradient pairing exactly, since that kernel squares to
zero. -/
private theorem aeval_add_of_mem_reduceKer [Fintype σ] (hk : k ≠ 0) (y : σ → ZMod (p ^ (k + 1)))
    {v : σ → ZMod (p ^ (k + 1))} (hv : v ∈ reduceKer σ p k) :
    aeval (y + v) Q = aeval y Q + Q.gradientPairing y v := by
  set I := RingHom.ker (reduceHom p k)
  have hI : I * I = ⊥ := by
    rw [← pow_two]
    exact ZMod.ker_castHom_sq_eq_bot (p ^ k) (pow_succ' p k).symm (dvd_pow_self p hk)
  have hvI (i : σ) : v i ∈ I := RingHom.mem_ker.mpr (mem_reduceKer.mp hv i)
  have h := eval_sub_eval_sub_sum_pderiv_mem_mul (Q.map (Int.castRingHom _)) (I := I) (J := I)
    (t := y) (x := y) (x' := y + v) (fun i ↦ by simp) (fun i ↦ by simpa using hvI i)
    (fun i ↦ by simpa using hvI i)
  rw [hI, Ideal.mem_bot] at h
  simp only [pderiv_map, eval_map, ← algebraMap_int_eq, ← aeval_def, Pi.add_apply,
    add_sub_cancel_left] at h
  rw [sub_sub, sub_eq_zero] at h
  rw [gradientPairing_apply, h]

/-- Singularity modulo `p` only depends on the reduction modulo `p ^ k`, for `k ≥ 1`. -/
theorem isSingularMod_castHom_comp_iff (hk : k ≠ 0) (y : σ → ZMod (p ^ (k + 1))) :
    Q.IsSingularMod p (ZMod.castHom (Dvd.intro_left p (pow_succ' p k).symm) (ZMod (p ^ k)) ∘ y) ↔
      Q.IsSingularMod p y := by
  have hc (a : ZMod (p ^ (k + 1))) : ((reduceHom p k a).cast : ZMod p) = a.cast := by
    have := congr($(ZMod.castHom_comp (dvd_pow_self p hk)
      (Dvd.intro_left p (pow_succ' p k).symm)) a)
    simpa only [RingHom.comp_apply, ZMod.castHom_apply] using this
  simp only [isSingularMod_iff, Function.comp_apply, hc]

/-- Singularity modulo `p` of a point modulo a multiple `n` of `p`, read off the reductions modulo
`p` of the partial derivatives at that point. -/
theorem isSingularMod_iff_castHom {n : ℕ} (h : p ∣ n) (y : σ → ZMod n) :
    Q.IsSingularMod p y ↔ ∀ j, ZMod.castHom h (ZMod p) (aeval y (pderiv j Q)) = 0 := by
  simp only [isSingularMod_iff, comp_aeval_apply_int, Function.comp_def, ZMod.castHom_apply]

/-- The zero lifts of `x` above a lift `y₀` correspond to the kernel vectors `v` at which the
gradient pairing at `y₀` takes the value `-Q(y₀)`. -/
private theorem natCard_zeroLifts_eq [Fintype σ] (hk : k ≠ 0) (y₀ : σ → ZMod (p ^ (k + 1))) :
    Nat.card (Q.zeroLifts p k (reduceHom p k ∘ y₀)) =
      Nat.card {v : reduceKer σ p k //
        (Q.gradientPairing y₀).comp (reduceKer σ p k).subtype v = -aeval y₀ Q} := by
  have hfib (y : σ → ZMod (p ^ (k + 1))) :
      reduceHom p k ∘ y = reduceHom p k ∘ y₀ ↔ y - y₀ ∈ reduceKer σ p k := by
    rw [mem_reduceKer, funext_iff]
    simp only [Function.comp_apply, Pi.sub_apply, map_sub, sub_eq_zero]
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨⟨y.val - y₀, (hfib _).mp (Q.mem_zeroLifts.mp y.property).1⟩, ?_⟩
      invFun := fun v ↦ ⟨y₀ + v.val.val, Q.mem_zeroLifts.mpr ⟨(hfib _).mpr (by simp), ?_⟩⟩
      left_inv := fun y ↦ Subtype.ext (add_sub_cancel y₀ y.val)
      right_inv := fun v ↦ Subtype.ext (Subtype.ext (add_sub_cancel_left y₀ v.val.val)) }
  · obtain ⟨hy₁, hy₂⟩ := Q.mem_zeroLifts.mp y.property
    have h := Q.aeval_add_of_mem_reduceKer hk y₀ ((hfib _).mp hy₁)
    rw [add_sub_cancel, hy₂] at h
    simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply]
    exact eq_neg_of_add_eq_zero_right h.symm
  · have hv := v.property
    simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply] at hv
    rw [Q.aeval_add_of_mem_reduceKer hk y₀ v.val.property, hv, add_neg_cancel]

/-- If some partial derivative of `Q` is a unit at `y`, the gradient pairing at `y` maps the kernel
of the reduction modulo `p ^ k` onto the residues that vanish modulo `p ^ k`. -/
private theorem mem_range_gradientPairing_iff [Fintype σ] {y : σ → ZMod (p ^ (k + 1))} {j : σ}
    (hj : IsUnit (aeval y (pderiv j Q))) (w : ZMod (p ^ (k + 1))) :
    w ∈ ((Q.gradientPairing y).comp (reduceKer σ p k).subtype).range ↔
      reduceHom p k w = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply,
      gradientPairing_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_mul, mem_reduceKer.mp v.property i, mul_zero]
  · intro hw
    classical
    refine ⟨⟨Pi.single j (hj.unit⁻¹ * w), mem_reduceKer.mpr fun i ↦ ?_⟩, ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · rw [Pi.single_eq_same, map_mul, hw, mul_zero]
      · rw [Pi.single_eq_of_ne hij, _root_.map_zero]
    · simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply,
        gradientPairing_apply]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij, mul_zero])
        (by simp), Pi.single_eq_same, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

/-- **A smooth zero has `p ^ (|σ| - 1)` zero lifts.** If `x` is a zero of `Q` modulo `p ^ k`,
`k ≥ 1`, at which some partial derivative of `Q` is nonzero modulo `p`, then exactly
`p ^ (|σ| - 1)` zeros of `Q` modulo `p ^ (k + 1)` reduce to `x`. -/
theorem natCard_zeroLifts_of_not_isSingularMod [Fintype σ] [Fact p.Prime] (hk : k ≠ 0)
    {x : σ → ZMod (p ^ k)} (hx : aeval x Q = 0) (hsing : ¬Q.IsSingularMod p x) :
    Nat.card (Q.zeroLifts p k x) = p ^ (Fintype.card σ - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨y₀, rfl⟩ : ∃ y₀, reduceHom p k ∘ y₀ = x :=
    ⟨fun i ↦ (ZMod.castHom_surjective _ (x i)).choose,
      funext fun i ↦ (ZMod.castHom_surjective _ (x i)).choose_spec⟩
  rw [Q.natCard_zeroLifts_eq hk y₀]
  set Φ := (Q.gradientPairing y₀).comp (reduceKer σ p k).subtype
  -- Some partial derivative is a unit modulo `p ^ (k + 1)` at `y₀`.
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (aeval y₀ (pderiv j Q)) := by
    rw [Q.isSingularMod_castHom_comp_iff hk,
      Q.isSingularMod_iff_castHom (dvd_pow_self p (Nat.add_one_ne_zero k)), not_forall] at hsing
    obtain ⟨j, hj⟩ := hsing
    exact ⟨j, (ZMod.isUnit_prime_pow_iff_castHom_ne_zero p (k + 1) (Nat.add_one_ne_zero k)
      _).mpr hj⟩
  -- The values of `Φ` are exactly the residues killed by the reduction.
  have hrange := Q.mem_range_gradientPairing_iff hj
  have hcard_range : Nat.card Φ.range = p :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun w ↦
      (hrange w).trans RingHom.mem_ker.symm)).trans
      (ZMod.natCard_ker_castHom (p ^ k) (pow_succ' p k).symm (pow_ne_zero k hp.ne_zero))
  -- The fibre of `Φ` over `-Q(y₀)` is nonempty, so it has as many points as the kernel of `Φ`.
  have hmem : -aeval y₀ Q ∈ Φ.range := by
    rw [hrange, map_neg, comp_aeval_apply_int, hx, neg_zero]
  obtain ⟨v₀, hv₀⟩ := hmem
  rw [Φ.card_fiber_eq_card_ker hv₀]
  have hlag := AddSubgroup.card_ker_mul_card_range Φ
  rw [hcard_range, natCard_reduceKer] at hlag
  have : Nonempty σ := ⟨j⟩
  have hσ : Fintype.card σ ≠ 0 := Fintype.card_ne_zero
  rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hσ),
    pow_succ p (Fintype.card σ - 1)] at hlag
  exact Nat.eq_of_mul_eq_mul_right hp.pos hlag

/-- **A singular zero with a zero lift has `p ^ |σ|` of them.** If `x` is a point modulo `p ^ k`,
`k ≥ 1`, at which every partial derivative of `Q` vanishes modulo `p`, then either no zero of `Q`
modulo `p ^ (k + 1)` reduces to `x`, or every one of the `p ^ |σ|` lifts of `x` is a zero. -/
theorem natCard_zeroLifts_of_isSingularMod [Fintype σ] [Fact p.Prime] (hk : k ≠ 0)
    {x : σ → ZMod (p ^ k)} (hsing : Q.IsSingularMod p x) (hlift : (Q.zeroLifts p k x).Nonempty) :
    Nat.card (Q.zeroLifts p k x) = p ^ Fintype.card σ := by
  obtain ⟨y₀, rfl, hQy₀⟩ := hlift
  have hp : p.Prime := Fact.out
  rw [Q.isSingularMod_castHom_comp_iff hk,
    Q.isSingularMod_iff_castHom (dvd_pow_self p (Nat.add_one_ne_zero k))] at hsing
  rw [Q.natCard_zeroLifts_eq hk y₀, hQy₀, neg_zero, ← natCard_reduceKer (k := k)]
  -- Each term `∂ⱼQ(y₀) vⱼ` is a multiple of `p` times a multiple of `p ^ k`, hence zero.
  have hzero (v : reduceKer σ p k) :
      (Q.gradientPairing y₀).comp (reduceKer σ p k).subtype v = 0 := by
    simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply,
      gradientPairing_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨c, hc⟩ := (ZMod.castHom_eq_zero_iff_natCast_dvd p (pow_succ p k).symm _).mp (hsing j)
    have hv := (ZMod.natCast_mul_eq_zero_iff (p ^ k) (pow_succ' p k).symm hp.ne_zero _).mpr
      (mem_reduceKer.mp v.property j)
    rw [hc, mul_right_comm, hv, zero_mul]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv hzero)

/-- **The singular zeros sorted by their reductions.** For `k ≥ 1`, the singular zeros of `Q` modulo
`p ^ (k + 1)` are the `p ^ |σ|` zero lifts of each singular point modulo `p ^ k` that has one. -/
theorem singularZeroCount_succ_eq [Fintype σ] [Fact p.Prime] (hk : k ≠ 0) :
    Q.singularZeroCount p (k + 1) = p ^ Fintype.card σ *
      Nat.card {x : σ → ZMod (p ^ k) // Q.IsSingularMod p x ∧ (Q.zeroLifts p k x).Nonempty} := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  rw [singularZeroCount_eq, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := (reduceHom p k ∘ ·)) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_ite, mul_one, mul_zero]
  split_ifs with hx
  · rw [← Q.natCard_zeroLifts_of_isSingularMod hk hx.1 hx.2, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_zeroLifts]
    constructor
    · rintro ⟨⟨hy, -⟩, rfl⟩
      exact ⟨rfl, hy⟩
    · rintro ⟨rfl, hy⟩
      exact ⟨⟨hy, (Q.isSingularMod_castHom_comp_iff hk y).mp hx.1⟩, rfl⟩
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y hy hyx ↦ hx ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    subst hyx
    exact ⟨(Q.isSingularMod_castHom_comp_iff hk y).mpr hy.2, y, rfl, hy.1⟩

/-- **The singular correction.** For a prime `p` and `k ≥ 1`,
`p ^ |σ| ρ'_Q(p ^ k) + ρsing_Q(p ^ (k + 1)) = p ^ |σ| ρ_Q(p ^ k)`: the singular zeros modulo
`p ^ (k + 1)` are the `p ^ |σ|` zero lifts of each singular zero modulo `p ^ k` that has one, and
these are exactly the zeros that `ρ'_Q(p ^ k)` discards. -/
theorem pow_card_mul_correctedZeroCount_add_singularZeroCount [Fintype σ] [Fact p.Prime]
    (hk : k ≠ 0) :
    p ^ Fintype.card σ * Q.correctedZeroCount (p ^ k) + Q.singularZeroCount p (k + 1) =
      p ^ Fintype.card σ * Q.zmodZeroCount (p ^ k) := by
  classical
  have hp : p.Prime := Fact.out
  rw [Q.singularZeroCount_succ_eq hk, Q.correctedZeroCount_apply_prime_pow hp hk,
    zmodZeroCount_apply Q (pow_ne_zero k hp.ne_zero), ← mul_add]
  congr 1
  -- Split the zeros modulo `p ^ k` according to whether `ρ'_Q(p ^ k)` keeps them.
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_filter_add_card_filter_not
      (s := {x : σ → ZMod (p ^ k) | aeval x Q = 0})
      (fun x ↦ ¬Q.IsSingularMod p x ∨ Q.zeroLifts p k x = ∅),
    Finset.filter_filter, Finset.filter_filter]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Set.not_nonempty_iff_eq_empty,
    not_or, not_not]
  exact ⟨fun h ↦ ⟨Q.aeval_eq_zero_of_mem_zeroLifts h.2.some_mem, h⟩, fun h ↦ h.2⟩

/-- The zeros of `Q` modulo `p ^ (k + 1)` in the fibre of the reduction modulo `p ^ k` above `x` are
the zero lifts of `x`. -/
theorem setOf_aeval_eq_zero_inter_preimage_singleton (x : σ → ZMod (p ^ k)) :
    {y : σ → ZMod (p ^ (k + 1)) | aeval y Q = 0} ∩
      (ZMod.castHom (Dvd.intro_left p (pow_succ' p k).symm) (ZMod (p ^ k)) ∘ ·) ⁻¹' {x} =
        Q.zeroLifts p k x := by
  ext y
  simp [mem_zeroLifts, and_comm]

/-- **Zeros modulo `p ^ (k + 1)` from zeros modulo `p ^ k`.** For every prime `p`, every `k ≥ 1` and
every variable `i`, the zeros of `Q` modulo `p ^ (k + 1)` number at most `p ^ |σ|` times the zeros
of `Q` modulo `p ^ k` at which `∂ᵢQ` vanishes modulo `p`, plus `p ^ (|σ| - 1)` times the zeros of
`Q` modulo `p ^ k`: sorted by their reductions modulo `p ^ k`, they are the zero lifts of the zeros
modulo `p ^ k`, of which a smooth zero has `p ^ (|σ| - 1)`
(`MvPolynomial.natCard_zeroLifts_of_not_isSingularMod`) and a singular zero, at which `∂ᵢQ` vanishes
modulo `p`, at most `p ^ |σ|` (`MvPolynomial.natCard_zeroLifts_of_isSingularMod`). -/
theorem ncard_zmod_pow_succ_points_le [Finite σ] [Fact p.Prime] (hk : k ≠ 0) (i : σ) :
    {y : σ → ZMod (p ^ (k + 1)) | aeval y Q = 0}.ncard ≤
      {x : σ → ZMod (p ^ k) | aeval x Q = 0 ∧
        aeval (fun j ↦ ((x j).cast : ZMod p)) (pderiv i Q) = 0}.ncard * p ^ Nat.card σ +
        {x : σ → ZMod (p ^ k) | aeval x Q = 0}.ncard * p ^ (Nat.card σ - 1) := by
  classical
  let := Fintype.ofFinite σ
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set Y := {y : σ → ZMod (p ^ (k + 1)) | aeval y Q = 0}
  set S := {x : σ → ZMod (p ^ k) | aeval x Q = 0 ∧
    aeval (fun j ↦ ((x j).cast : ZMod p)) (pderiv i Q) = 0}
  set Z := {x : σ → ZMod (p ^ k) | aeval x Q = 0}
  have hfib (x : σ → ZMod (p ^ k)) :
      #{y ∈ Y.toFinset | reduceHom p k ∘ y = x} = Nat.card (Q.zeroLifts p k x) := by
    rw [← Q.setOf_aeval_eq_zero_inter_preimage_singleton, Nat.card_coe_set_eq,
      ← Set.ncard_coe_finset]
    congr 1
    ext y
    simp [Y]
  have hlift (x : σ → ZMod (p ^ k)) : Nat.card (Q.zeroLifts p k x) ≤
      (if x ∈ S then p ^ Nat.card σ else 0) + if x ∈ Z then p ^ (Nat.card σ - 1) else 0 := by
    rcases (Q.zeroLifts p k x).eq_empty_or_nonempty with h | h
    · simp [h]
    have hx : x ∈ Z := Q.aeval_eq_zero_of_mem_zeroLifts h.some_mem
    rw [Nat.card_eq_fintype_card (α := σ)]
    by_cases hs : Q.IsSingularMod p x
    · have hxS : x ∈ S := ⟨hx, Q.isSingularMod_iff.mp hs i⟩
      rw [Q.natCard_zeroLifts_of_isSingularMod hk hs h, ite_eq_left hxS]
      exact Nat.le_add_right _ _
    · rw [Q.natCard_zeroLifts_of_not_isSingularMod hk hx hs, ite_eq_left hx]
      exact Nat.le_add_left _ _
  calc Y.ncard = ∑ x, #{y ∈ Y.toFinset | reduceHom p k ∘ y = x} := by
        rw [Set.ncard_eq_toFinset_card']
        exact Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    _ ≤ ∑ x, ((if x ∈ S then p ^ Nat.card σ else 0) +
          if x ∈ Z then p ^ (Nat.card σ - 1) else 0) :=
        Finset.sum_le_sum fun x _ ↦ (hfib x).trans_le (hlift x)
    _ = S.ncard * p ^ Nat.card σ + Z.ncard * p ^ (Nat.card σ - 1) := by
        simp [Finset.sum_add_distrib, Finset.sum_ite, Set.ncard_eq_toFinset_card']

/-- **Zeros modulo `p ^ 2` from zeros modulo `p`.** For every prime `p` and every variable `i`, the
zeros of `Q` modulo `p ^ 2` number at most `p ^ |σ|` times the common zeros of `Q` and `∂ᵢQ`
modulo `p`, plus `p ^ (|σ| - 1)` times the zeros of `Q` modulo `p`. This is
`MvPolynomial.ncard_zmod_pow_succ_points_le` for `k = 1`, with the counts over `ZMod p`. -/
theorem ncard_zmod_sq_points_le [Finite σ] [Fact p.Prime] (i : σ) :
    {v : σ → ZMod (p ^ 2) | aeval v Q = 0}.ncard ≤
      {a : σ → ZMod p | aeval a Q = 0 ∧ aeval a (pderiv i Q) = 0}.ncard * p ^ Nat.card σ +
        {a : σ → ZMod p | aeval a Q = 0}.ncard * p ^ (Nat.card σ - 1) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- The reduction `φ : ℤ / p ^ 1 → ℤ / p` is injective, so it embeds the zeros modulo `p ^ 1`
  -- into the zeros modulo `p`.
  let φ := ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)
  have hφ : Function.Injective (φ ∘ · : (σ → ZMod (p ^ 1)) → σ → ZMod p) :=
    ((ZMod.castHom_surjective _).bijective_of_nat_card_le (by simp)).injective.comp_left
  have hQ {x : σ → ZMod (p ^ 1)} (hx : aeval x Q = 0) : aeval (φ ∘ x) Q = 0 := by
    rw [← comp_aeval_apply_int, hx, map_zero]
  refine (Q.ncard_zmod_pow_succ_points_le one_ne_zero i).trans ?_
  gcongr ?_ * _ + ?_ * _
  · exact Set.ncard_le_ncard_of_injOn _ (fun x hx ↦ ⟨hQ hx.1, hx.2⟩) hφ.injOn
  · exact Set.ncard_le_ncard_of_injOn _ (fun x hx ↦ hQ hx) hφ.injOn

end Lifts

end MvPolynomial
