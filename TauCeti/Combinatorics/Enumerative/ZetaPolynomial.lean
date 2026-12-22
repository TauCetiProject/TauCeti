/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Eulerian
public import TauCeti.Order.Chain.Count
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Zeta
import TauCeti.RingTheory.Nilpotent.BinomialPow

/-!
# The zeta polynomial of a finite poset

For elements `a, b` of a finite poset `P`, a chain of length `k` from `a` to `b` is
`a = t₀ < t₁ < ... < t_k = b`, counted as its set of elements, and an `m`-step multichain from `a`
to `b` is `a = t₀ ≤ t₁ ≤ ... ≤ t_m = b`. The zeta polynomial of the pair is
`Z(a, b; x) = ∑_{k < #[a, b]} c_k(a, b) (x choose k)`, where `c_k(a, b)` is the number of chains of
length `k` from `a` to `b`. For `a = ⊥` and `b = ⊤` it is the zeta polynomial `Z(P, x)` of `P`.

## Main definitions

* `TauCeti.zetaPoly P a b`: the zeta polynomial `Z(a, b; x)` in `ℚ[X]`.

## Main statements

* `TauCeti.eval_zetaPoly`: for every natural number `m`, `Z(a, b; m)` is the number of
  `m`-step multichains from `a` to `b` and equals `ζ ^ m (a, b)`, and
  `Z(a, b; -m) = μ ^ m (a, b)`. The case `m = 1` of the last identity is P. Hall's theorem
  `μ(a, b) = c_0 - c_1 + c_2 - ...`.
* `TauCeti.zetaPoly_comp_neg_X_of_le`: if `P` is Eulerian and `a ≤ b`, then
  `Z(a, b; -x) = (-1) ^ (ρ(b) - ρ(a)) Z(a, b; x)`, where `ρ` is the grade.
* `TauCeti.zetaPoly_comp_neg_X`: if `P` is a bounded Eulerian poset of rank `n`, then
  `Z(P, -x) = (-1) ^ n Z(P, x)`.

## Implementation notes

The chain counts `TauCeti.numChains` and `TauCeti.numMultichains` are in
`TauCeti.Order.Chain.Count`, and the values of the powers of `ζ` and `ζ - 1` are in
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Zeta`.

For `a ≤ b`, the proofs work in the incidence algebra of the finite interval `[a, b]`. The
restriction from `P` to `[a, b]` keeps `1`, `ζ`, `μ`, differences and products, so it keeps the
powers of `ζ`, `ζ - 1` and `μ` at `(a, b)`. Put `η = ζ - 1` and `N = #[a, b]`. Then
`η ^ k (a, b) = c_k(a, b)`, and `η ^ N = 0` in the interval, so `ζ` is unipotent there. Its
binomial power `ζ ^ r = ∑_{k < N} (r choose k) η ^ k` (`TauCeti.binomialPow`) has the value
`Z(a, b; r)` at `(a, b)`. It is `ζ ^ m` at a natural number `m`, and `ζ ^ (-m) ζ ^ m = 1`, so
`ζ ^ (-m) = μ ^ m`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University
  Press, 2012: Prop. 3.8.5, Prop. 3.12.1 and Prop. 3.16.1.
-/

public section

open Finset Polynomial IncidenceAlgebra

namespace TauCeti

variable (P : Type*) [PartialOrder P]

/-- The zeta polynomial `Z(a, b; x)` of the pair `a, b`: the sum over `k < #[a, b]` of
`c_k(a, b)` times the binomial polynomial `(x choose k) = x (x - 1) ... (x - k + 1) / k!`, where
`c_k(a, b)` counts the chains of length `k` from `a` to `b`. For `a = ⊥` and `b = ⊤` it is the
zeta polynomial of `P`. -/
noncomputable def zetaPoly [LocallyFiniteOrder P] (a b : P) : ℚ[X] :=
  ∑ k ∈ range #(Icc a b), (numChains P k a b : ℚ[X]) * Ring.choose (X : ℚ[X]) k

variable {P}

theorem zetaPoly_def [LocallyFiniteOrder P] (a b : P) :
    zetaPoly P a b =
      ∑ k ∈ range #(Icc a b), (numChains P k a b : ℚ[X]) * Ring.choose (X : ℚ[X]) k :=
  (rfl)

section Restrict

variable [LocallyFiniteOrder P]

/-- The restriction of an element of the incidence algebra of `P` to the interval `[a, b]`. -/
private def restrictIcc (a b : P) (f : IncidenceAlgebra ℚ P) :
    IncidenceAlgebra ℚ {x // x ∈ Icc a b} :=
  ⟨fun x y ↦ f x y, fun _ _ h ↦ apply_eq_zero_of_not_le (Subtype.coe_le_coe.not.2 h) f⟩

private lemma restrictIcc_apply (a b : P) (f : IncidenceAlgebra ℚ P) (x y : {x // x ∈ Icc a b}) :
    restrictIcc a b f x y = f x y :=
  (rfl)

private lemma restrictIcc_one [DecidableEq P] (a b : P) : restrictIcc a b 1 = 1 := by
  refine ext fun x y _ ↦ ?_
  simp only [restrictIcc_apply, IncidenceAlgebra.one_apply, Subtype.ext_iff]

private lemma restrictIcc_zeta [DecidableLE P] (a b : P) : restrictIcc a b (zeta ℚ) = zeta ℚ := by
  refine ext fun x y _ ↦ ?_
  simp only [restrictIcc_apply, zeta_apply, Subtype.coe_le_coe]

private lemma restrictIcc_sub (a b : P) (f g : IncidenceAlgebra ℚ P) :
    restrictIcc a b (f - g) = restrictIcc a b f - restrictIcc a b g := by
  refine ext fun x y _ ↦ ?_
  simp only [restrictIcc_apply, IncidenceAlgebra.sub_apply]

/-- The interval `[a, b]` is order-connected, so the restriction to it is multiplicative. -/
private lemma restrictIcc_mul [DecidableEq P] (a b : P) (f g : IncidenceAlgebra ℚ P) :
    restrictIcc a b (f * g) = restrictIcc a b f * restrictIcc a b g := by
  refine ext fun x y _ ↦ ?_
  have hc : ∀ ⦃u v z : P⦄, u ≤ z → z ≤ v → u ∈ Icc a b → v ∈ Icc a b → z ∈ Icc a b :=
    fun _ _ _ huz hzv hu hv ↦ mem_Icc.2 ⟨(mem_Icc.1 hu).1.trans huz, hzv.trans (mem_Icc.1 hv).2⟩
  rw [restrictIcc_apply, IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply,
    ← map_subtype_embedding_Icc _ x y hc, sum_map]
  simp only [Function.Embedding.coe_subtype, restrictIcc_apply]

private lemma restrictIcc_pow [DecidableEq P] (a b : P) (f : IncidenceAlgebra ℚ P) (m : ℕ) :
    restrictIcc a b (f ^ m) = restrictIcc a b f ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, restrictIcc_one]
  | succ m ih => rw [pow_succ, pow_succ, restrictIcc_mul, ih]

private lemma restrictIcc_mu [DecidableEq P] (a b : P) : restrictIcc a b (mu ℚ) = mu ℚ := by
  classical
  refine left_inv_eq_right_inv ?_ zeta_mul_mu
  rw [← restrictIcc_zeta a b, ← restrictIcc_mul, mu_mul_zeta, restrictIcc_one]

end Restrict

section ZetaPoly

variable [DecidableEq P] [LocallyFiniteOrder P] [DecidableLE P]

/-- For `a ≤ b`, the value at the endpoints of the binomial power `ζ ^ r` of the interval `[a, b]`
is `Z(a, b; r)`. -/
private lemma binomialPow_zeta_apply {a b : P} (hab : a ≤ b) (r : ℚ) :
    binomialPow (zeta ℚ : IncidenceAlgebra ℚ {x // x ∈ Icc a b}) r
        ⟨a, left_mem_Icc.2 hab⟩ ⟨b, right_mem_Icc.2 hab⟩ = (zetaPoly P a b).eval r := by
  have hchoose (k : ℕ) : (Ring.choose (X : ℚ[X]) k).eval r = Ring.choose r k := by
    simpa using Ring.map_choose (evalRingHom r) X k
  have hN : ((zeta ℚ : IncidenceAlgebra ℚ {x // x ∈ Icc a b}) - 1) ^ #(Icc a b) = 0 := by
    have h := zeta_sub_one_pow_card_eq_zero (𝕜 := ℚ) (P := {x // x ∈ Icc a b})
    rwa [Fintype.card_coe] at h
  rw [binomialPow_eq_sum hN, sum_apply, Finset.sum_apply, zetaPoly, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [constSMul_apply, ← restrictIcc_zeta a b, ← restrictIcc_one a b, ← restrictIcc_sub,
    ← restrictIcc_pow, restrictIcc_apply, zeta_sub_one_pow_apply]
  simp [hchoose, mul_comm]

/-- The zeta polynomial evaluates at `m` to the number of `m`-step multichains and to
`ζ ^ m (a, b)`, and at `-m` to `μ ^ m (a, b)`. The case `m = 1` of the last identity is
P. Hall's theorem. -/
theorem eval_zetaPoly (a b : P) (m : ℕ) :
    (zetaPoly P a b).eval (m : ℚ) = numMultichains P m a b ∧
      (zetaPoly P a b).eval (m : ℚ) = (zeta ℚ ^ m : IncidenceAlgebra ℚ P) a b ∧
      (zetaPoly P a b).eval (-(m : ℚ)) = (mu ℚ ^ m : IncidenceAlgebra ℚ P) a b := by
  by_cases hab : a ≤ b
  · have hu : IsNilpotent ((zeta ℚ : IncidenceAlgebra ℚ {x // x ∈ Icc a b}) - 1) :=
      ⟨_, zeta_sub_one_pow_card_eq_zero⟩
    have hnat : binomialPow (zeta ℚ : IncidenceAlgebra ℚ {x // x ∈ Icc a b}) (m : ℚ) =
        zeta ℚ ^ m :=
      binomialPow_natCast hu m
    have h : binomialPow (zeta ℚ : IncidenceAlgebra ℚ {x // x ∈ Icc a b}) (-(m : ℚ)) *
        zeta ℚ ^ m = 1 := by
      rw [← hnat, binomialPow_neg_mul hu]
    have hneg : binomialPow (zeta ℚ : IncidenceAlgebra ℚ {x // x ∈ Icc a b}) (-(m : ℚ)) =
        mu ℚ ^ m :=
      left_inv_eq_right_inv h (pow_mul_pow_eq_one m zeta_mul_mu)
    rw [← binomialPow_zeta_apply hab, ← binomialPow_zeta_apply hab, hnat, hneg,
      ← restrictIcc_zeta a b, ← restrictIcc_mu a b, ← restrictIcc_pow, ← restrictIcc_pow,
      restrictIcc_apply, restrictIcc_apply]
    exact ⟨zeta_pow_apply m a b, rfl, rfl⟩
  · rw [zetaPoly, Icc_eq_empty hab, card_empty, range_zero, sum_empty, eval_zero, eval_zero,
      ← zeta_pow_apply (𝕜 := ℚ), apply_eq_zero_of_not_le hab, apply_eq_zero_of_not_le hab]
    exact ⟨rfl, rfl, rfl⟩

end ZetaPoly

section Eulerian

variable [LocallyFiniteOrder P] [DecidableEq P]

/-- Reciprocity of the zeta polynomial on an interval: if `P` is Eulerian and `a ≤ b`, then
`Z(a, b; -x) = (-1) ^ (ρ(b) - ρ(a)) Z(a, b; x)`, where `ρ` is the grade. -/
theorem zetaPoly_comp_neg_X_of_le [GradeOrder ℕ P] (hP : IsEulerian P) {a b : P} (hab : a ≤ b) :
    (zetaPoly P a b).comp (-X) = (-1) ^ (grade ℕ b - grade ℕ a) * zetaPoly P a b := by
  classical
  have hρ : grade ℕ a ≤ grade ℕ b := grade_mono hab
  have hsign : (-1 : ℚ) ^ grade ℕ a * (-1) ^ grade ℕ b = (-1) ^ (grade ℕ b - grade ℕ a) := by
    rw [← pow_add, show grade ℕ a + grade ℕ b = grade ℕ b - grade ℕ a + 2 * grade ℕ a by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := (Nat.cast : ℕ → ℚ)) Nat.cast_injective fun m ↦ ?_)
  simp only [Set.mem_ofPred_eq, eval_comp, eval_mul, eval_pow, eval_neg, eval_one, eval_X,
    (eval_zetaPoly a b m).2.2, (eval_zetaPoly a b m).2.1, hP.mu_pow_apply, ← hsign]
  ring

/-- Reciprocity of the zeta polynomial: if `P` is a bounded Eulerian poset of rank `n`, then
`Z(P, -x) = (-1) ^ n Z(P, x)`. -/
theorem zetaPoly_comp_neg_X [BoundedOrder P] [GradeMinOrder ℕ P] (hP : IsEulerian P) :
    (zetaPoly P ⊥ ⊤).comp (-X) = (-1) ^ grade ℕ (⊤ : P) * zetaPoly P ⊥ ⊤ := by
  rw [zetaPoly_comp_neg_X_of_le hP bot_le, grade_bot, Nat.bot_eq_zero, Nat.sub_zero]

end Eulerian

end TauCeti
