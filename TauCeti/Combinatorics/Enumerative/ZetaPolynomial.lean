/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Eulerian
public import TauCeti.Order.ChainCount
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Zeta
import TauCeti.RingTheory.Nilpotent.BinomialPow

/-!
# The zeta polynomial of a finite poset

For elements `a, b` of a finite poset `P`, a chain of length `k` from `a` to `b` is
`a = t₀ < t₁ < ... < t_k = b`, counted as its set of elements, and an `m`-step multichain from `a`
to `b` is `a = t₀ ≤ t₁ ≤ ... ≤ t_m = b`. The zeta polynomial of the pair is
`Z(a, b; x) = ∑_{k < #P} c_k(a, b) (x choose k)`, where `c_k(a, b)` is the number of chains of
length `k` from `a` to `b`. For `a = ⊥` and `b = ⊤` it is the zeta polynomial `Z(P, x)` of `P`.

## Main definitions

* `TauCeti.zetaPoly P a b`: the zeta polynomial `Z(a, b; x)` in `ℚ[X]`.

## Main statements

* `TauCeti.eval_zetaPoly`: for every natural number `m`, `Z(a, b; m)` is the number of
  `m`-step multichains from `a` to `b` and equals `ζ ^ m (a, b)`, and
  `Z(a, b; -m) = μ ^ m (a, b)`. The case `m = 1` of the last identity is P. Hall's theorem
  `μ(a, b) = c_0 - c_1 + c_2 - ...`.
* `TauCeti.zetaPoly_comp_neg_X`: if `P` is a finite bounded Eulerian poset of rank `n`,
  then `Z(P, -x) = (-1) ^ n Z(P, x)`.

## Implementation notes

The chain counts `TauCeti.numChains` and `TauCeti.numMultichains` are in
`TauCeti.Order.ChainCount`, and the values of the powers of `ζ` and `ζ - 1` are in
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Zeta`.

Put `η = ζ - 1` and `N = #P`. Then `η ^ k (a, b) = c_k(a, b)`, so `η ^ N = 0` and `ζ` is
unipotent. Its binomial power `ζ ^ r = ∑_{k < N} (r choose k) η ^ k`
(`TauCeti.binomialPow`) has the value `Z(a, b; r)` at `(a, b)`. It is `ζ ^ m` at a natural
number `m`, and `ζ ^ (-m) ζ ^ m = 1`, so `ζ ^ (-m) = μ ^ m`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University
  Press, 2012: Prop. 3.8.5, Prop. 3.12.1 and Prop. 3.16.1.
-/

public section

open Finset Polynomial IncidenceAlgebra

namespace TauCeti

variable (P : Type*) [PartialOrder P]

/-- The zeta polynomial `Z(a, b; x)` of the pair `a, b`: the sum over `k < #P` of `c_k(a, b)`
times the binomial polynomial `(x choose k) = x (x - 1) ... (x - k + 1) / k!`, where `c_k(a, b)`
counts the chains of length `k` from `a` to `b`. For `a = ⊥` and `b = ⊤` it is the zeta
polynomial of `P`. -/
noncomputable def zetaPoly [Fintype P] [LocallyFiniteOrder P] (a b : P) : ℚ[X] :=
  ∑ k ∈ range (Fintype.card P), (numChains P k a b : ℚ[X]) * Ring.choose (X : ℚ[X]) k

variable {P}

theorem zetaPoly_def [Fintype P] [LocallyFiniteOrder P] (a b : P) :
    zetaPoly P a b =
      ∑ k ∈ range (Fintype.card P), (numChains P k a b : ℚ[X]) * Ring.choose (X : ℚ[X]) k :=
  (rfl)

section ZetaPoly

variable [Fintype P] [DecidableEq P] [LocallyFiniteOrder P] [DecidableLE P]

/-- The value at `(a, b)` of the binomial power `ζ ^ r` is `Z(a, b; r)`. -/
private lemma binomialPow_zeta_apply (r : ℚ) (a b : P) :
    binomialPow (zeta ℚ : IncidenceAlgebra ℚ P) r a b = (zetaPoly P a b).eval r := by
  have hchoose (k : ℕ) : (Ring.choose (X : ℚ[X]) k).eval r = Ring.choose r k := by
    simpa using Ring.map_choose (evalRingHom r) X k
  rw [binomialPow_eq_sum zeta_sub_one_pow_card_eq_zero, incidenceAlgebra_sum_apply, zetaPoly,
    eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [constSMul_apply, zeta_sub_one_pow_apply]
  simp [hchoose, mul_comm]

/-- The zeta polynomial evaluates at `m` to the number of `m`-step multichains and to
`ζ ^ m (a, b)`, and at `-m` to `μ ^ m (a, b)`. The case `m = 1` of the last identity is
P. Hall's theorem. -/
theorem eval_zetaPoly (a b : P) (m : ℕ) :
    (zetaPoly P a b).eval (m : ℚ) = numMultichains P m a b ∧
      (zetaPoly P a b).eval (m : ℚ) = (zeta ℚ ^ m : IncidenceAlgebra ℚ P) a b ∧
      (zetaPoly P a b).eval (-(m : ℚ)) = (mu ℚ ^ m : IncidenceAlgebra ℚ P) a b := by
  have hu : IsNilpotent ((zeta ℚ : IncidenceAlgebra ℚ P) - 1) := ⟨_, zeta_sub_one_pow_card_eq_zero⟩
  have hnat : binomialPow (zeta ℚ : IncidenceAlgebra ℚ P) (m : ℚ) = zeta ℚ ^ m :=
    binomialPow_natCast hu m
  have h : binomialPow (zeta ℚ : IncidenceAlgebra ℚ P) (-(m : ℚ)) * zeta ℚ ^ m = 1 := by
    rw [← hnat, binomialPow_neg_mul hu]
  have hneg : binomialPow (zeta ℚ : IncidenceAlgebra ℚ P) (-(m : ℚ)) = mu ℚ ^ m :=
    left_inv_eq_right_inv h (pow_mul_pow_eq_one m zeta_mul_mu)
  rw [← binomialPow_zeta_apply, ← binomialPow_zeta_apply, hnat, hneg]
  exact ⟨zeta_pow_apply m a b, rfl, rfl⟩

end ZetaPoly

section Eulerian

variable [LocallyFiniteOrder P] [DecidableEq P]

/-- Reciprocity of the zeta polynomial: if `P` is a finite bounded Eulerian poset of rank `n`,
then `Z(P, -x) = (-1) ^ n Z(P, x)`. -/
theorem zetaPoly_comp_neg_X [Fintype P] [BoundedOrder P] [GradeMinOrder ℕ P] (hP : IsEulerian P) :
    (zetaPoly P ⊥ ⊤).comp (-X) = (-1) ^ grade ℕ (⊤ : P) * zetaPoly P ⊥ ⊤ := by
  classical
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := (Nat.cast : ℕ → ℚ)) Nat.cast_injective fun m ↦ ?_)
  simp [eval_comp, (eval_zetaPoly ⊥ ⊤ m).2.2, (eval_zetaPoly ⊥ ⊤ m).2.1, hP.mu_pow_apply,
    mul_comm]

end Eulerian

end TauCeti
