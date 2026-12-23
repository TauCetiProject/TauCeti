/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.Enumerative.CdIndex.AbIndex
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Existence of the cd-index of an Eulerian poset

A finite bounded graded poset `P` is *Eulerian* if `μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`,
where `ρ = grade ℕ`. For such a poset the ab-index `Ψ_P(a, b)` is a noncommutative polynomial in
`c = a + b` and `d = ab + ba`, the **cd-index** of `P` (Bayer and Klapper). For example, the lattice
of subsets of a finite set is Eulerian. The three-element chain is not, since `μ(⊥, ⊤) = 0`; its
ab-index is `a`, which is not a polynomial in `c` and `d`.

The proof is Stanley's. The ab-index is a sum over chains, which satisfies a recursion given by the
last step of a chain (`TauCeti.abChainSum_eq_add_sum_Ioo`). Möbius inversion turns it into a second
recursion (`TauCeti.abChainSum_eq_neg_mu_smul_add_sum_Ioo`), valid in every graded poset. If `P` is
Eulerian, the sum of the two recursions only involves polynomials in `c` and `d`. The sum computes
`2 Ψ_P`, so `2` is assumed to be invertible in the ring of coefficients.

## Main results

* `TauCeti.abChainSum_eq_neg_mu_smul_add_sum_Ioo`: the recursion obtained by Möbius inversion.
* `TauCeti.abIndex_mem_adjoin`: the ab-index of an Eulerian poset lies in the subalgebra generated
  by `a + b` and `ab + ba`.
* `TauCeti.exists_lift_eq_abIndex`: the ab-index of an Eulerian poset is the image of some `Φ(c, d)`
  under the substitution `c ↦ a + b`, `d ↦ ab + ba`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Theorem 3.17.1 and
  (3.81)–(3.83).
* M. M. Bayer and A. Klapper, *A new index for polytopes*, Discrete Comput. Geom. 6 (1991), 33–47.
* The statements and proofs are adapted from the file
  `EnumerativeCombinatorics/Poset/Eulerian/CDIndex.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant).
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

variable {P A : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [OrderBot P]
  [GradeMinOrder ℕ P] [Ring A]

/-- Möbius inversion for sums over `[⊥, t]` weighted by powers of `a`, with the exponents lowered by
one. -/
private theorem sum_Ico_mu_smul_sum_Icc (a : A) (G : P → A) (u : P) :
    ∑ t ∈ Ico ⊥ u, mu ℤ t u •
        ((∑ s ∈ Icc ⊥ t, G s * a ^ (grade ℕ t - grade ℕ s)) * a ^ (grade ℕ u - grade ℕ t - 1)) =
      -∑ s ∈ Ico ⊥ u, G s * a ^ (grade ℕ u - grade ℕ s - 1) := by
  calc _ = ∑ t ∈ Ico ⊥ u, ∑ s ∈ Icc ⊥ t,
        mu ℤ t u • (G s * a ^ (grade ℕ u - grade ℕ s - 1)) := by
        refine sum_congr rfl fun t ht => ?_
        rw [sum_mul, smul_sum]
        refine sum_congr rfl fun s hs => ?_
        have htu : grade ℕ t < grade ℕ u := grade_strictMono (mem_Ico.1 ht).2
        have hst : grade ℕ s ≤ grade ℕ t := grade_mono (mem_Icc.1 hs).2
        rw [mul_assoc, ← pow_add]
        congr 3
        omega
    _ = ∑ s ∈ Ico ⊥ u, ∑ t ∈ Ico s u,
        mu ℤ t u • (G s * a ^ (grade ℕ u - grade ℕ s - 1)) := by
        refine sum_comm' fun t s => ?_
        simp only [mem_Ico, mem_Icc, bot_le, true_and]
        exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.2.trans_lt h.1⟩, fun h => ⟨h.1.2, h.1.1⟩⟩
    _ = _ := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun s hs => ?_
        have hsu : s < u := (mem_Ico.1 hs).2
        have h := sum_Icc_mu_left (𝕜 := ℤ) s u
        rw [← insert_right_Ico hsu.le, sum_insert right_notMem_Ico, mu_self,
          ite_eq_right hsu.ne] at h
        rw [← sum_smul, eq_neg_of_add_eq_zero_right h, neg_one_smul]

/-- **Möbius inversion of the chain recursion.** In a graded poset with least element `⊥`, for
`u ≠ ⊥`, the sums of the words of chains satisfy a second recursion, with coefficients
`-μ(t, u)` and with the letter `b` replaced by `a + b`. -/
theorem abChainSum_eq_neg_mu_smul_add_sum_Ioo (a b : A) {u : P} (hu : u ≠ ⊥) :
    abChainSum a b u = -(mu ℤ ⊥ u • a ^ (grade ℕ u - 1) +
      ∑ t ∈ Ioo ⊥ u, mu ℤ t u •
        (abChainSum a b t * (a + b) * a ^ (grade ℕ u - grade ℕ t - 1))) := by
  -- With the value `1` at `⊥`, the term of `t = ⊥` in both recursions has the same form as the
  -- others.
  let G (x : A) (t : P) : A := if t = ⊥ then 1 else abChainSum a b t * x
  have hsplit (x : A) (c : P → ℤ) {v : P} (hv : v ≠ ⊥) :
      ∑ t ∈ Ico ⊥ v, c t • (G x t * a ^ (grade ℕ v - grade ℕ t - 1)) =
        c ⊥ • a ^ (grade ℕ v - 1) +
          ∑ t ∈ Ioo ⊥ v, c t • (abChainSum a b t * x * a ^ (grade ℕ v - grade ℕ t - 1)) := by
    rw [← insert_left_Ioo (bot_lt_iff_ne_bot.2 hv), sum_insert left_notMem_Ioo]
    congr 1
    · simp [G]
    · exact sum_congr rfl fun t ht => by simp [G, (mem_Ioo.1 ht).1.ne']
  -- The recursion given by the last step of a chain.
  have hrec {v : P} (hv : v ≠ ⊥) :
      abChainSum a b v = ∑ t ∈ Ico ⊥ v, G b t * a ^ (grade ℕ v - grade ℕ t - 1) := by
    simpa [abChainSum_eq_add_sum_Ioo a b hv] using (hsplit b (fun _ => 1) hv).symm
  -- Its form without the shift in the exponents.
  have hG (t : P) : G (a + b) t = ∑ s ∈ Icc ⊥ t, G b s * a ^ (grade ℕ t - grade ℕ s) := by
    by_cases ht : t = ⊥
    · simp [G, ht]
    · rw [← insert_right_Ico bot_le, sum_insert right_notMem_Ico, Nat.sub_self, pow_zero, mul_one]
      simp only [G, ht, ite_false, mul_add]
      rw [add_comm]
      congr 1
      rw [hrec ht, sum_mul]
      refine sum_congr rfl fun s hs => ?_
      have hst : grade ℕ s < grade ℕ t := grade_strictMono (mem_Ico.1 hs).2
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hst)]
  rw [← hsplit (a + b) (fun t => mu ℤ t u) hu, hrec hu]
  simp_rw [hG]
  rw [sum_Ico_mu_smul_sum_Icc, neg_neg]

section Eulerian

variable {R : Type*} [CommRing R] [Algebra R A]

/-- The even powers of `a - b` are polynomials in `a + b` and `ab + ba`, because
`(a - b) ^ 2 = (a + b) ^ 2 - 2 (ab + ba)`. -/
private theorem sub_pow_mem_adjoin (a b : A) {k : ℕ} (hk : Even k) :
    (a - b) ^ k ∈ Algebra.adjoin R {a + b, a * b + b * a} := by
  obtain ⟨j, rfl⟩ := hk
  have h : (a - b) * (a - b) = (a + b) ^ 2 - ((a * b + b * a) + (a * b + b * a)) := by
    noncomm_ring
  have hd : a * b + b * a ∈ Algebra.adjoin R {a + b, a * b + b * a} :=
    Algebra.subset_adjoin (by simp)
  rw [← two_mul, pow_mul, sq, h]
  exact pow_mem (sub_mem (pow_mem (Algebra.subset_adjoin (by simp)) 2) (add_mem hd hd)) j

/-- The term of a step of height `k` in the sum of the two recursions for the ab-index of an
Eulerian poset is a polynomial in `a + b` and `ab + ba`. -/
private theorem step_mem_adjoin (a b : A) {x : A}
    (hx : x ∈ Algebra.adjoin R {a + b, a * b + b * a}) {k : ℕ} (hk : 0 < k) :
    x * b * (a - b) ^ (k - 1) - (-1 : ℤ) ^ k • (x * a * (a - b) ^ (k - 1)) ∈
      Algebra.adjoin R {a + b, a * b + b * a} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rcases Nat.even_or_odd k with hk | hk
  · have h : x * b * (a - b) ^ k - (-1 : ℤ) ^ (k + 1) • (x * a * (a - b) ^ k) =
        x * (a + b) * (a - b) ^ k := by
      rw [hk.add_one.neg_one_pow]
      noncomm_ring
    rw [h]
    exact mul_mem (mul_mem hx (Algebra.subset_adjoin (by simp))) (sub_pow_mem_adjoin a b hk)
  · have h : x * b * (a - b) ^ k - (-1 : ℤ) ^ (k + 1) • (x * a * (a - b) ^ k) =
        -(x * (a - b) ^ (k + 1)) := by
      rw [hk.add_one.neg_one_pow, pow_succ', one_smul]
      noncomm_ring
    rw [h]
    exact neg_mem (mul_mem hx (sub_pow_mem_adjoin a b hk.add_one))

/-- In a graded poset with least element and with `μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`,
the sum of the words of the chains from `⊥` to `u` in the letters `a - b` and `b` is a polynomial in
`a + b` and `ab + ba`. -/
theorem abChainSum_sub_mem_adjoin (h2 : IsUnit (2 : R))
    (hP : ∀ s t : P, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s)) (a b : A) (u : P) :
    abChainSum (a - b) b u ∈ Algebra.adjoin R {a + b, a * b + b * a} := by
  induction hn : grade ℕ u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu : u = ⊥
    · simp [hu, one_mem]
    have hsum : (2 : R) • abChainSum (a - b) b u =
        ((a - b) ^ (grade ℕ u - 1) - (-1 : ℤ) ^ grade ℕ u • (a - b) ^ (grade ℕ u - 1)) +
          ∑ t ∈ Ioo ⊥ u,
            (abChainSum (a - b) b t * b * (a - b) ^ (grade ℕ u - grade ℕ t - 1) -
              (-1 : ℤ) ^ (grade ℕ u - grade ℕ t) •
                (abChainSum (a - b) b t * a * (a - b) ^ (grade ℕ u - grade ℕ t - 1))) := by
      have hμ : ∀ t ∈ Ioo ⊥ u, mu ℤ t u = (-1) ^ (grade ℕ u - grade ℕ t) :=
        fun t ht => hP t u (mem_Ioo.1 ht).2.le
      have h := abChainSum_eq_neg_mu_smul_add_sum_Ioo (a - b) b hu
      rw [hP _ _ bot_le, sub_add_cancel, sum_congr rfl fun t ht => by rw [hμ t ht]] at h
      rw [two_smul, sum_sub_distrib]
      nth_rw 1 [abChainSum_eq_add_sum_Ioo _ _ hu]
      rw [h]
      simp only [grade_bot, bot_eq_zero, Nat.sub_zero]
      abel
    have hmem : (2 : R) • abChainSum (a - b) b u ∈ Algebra.adjoin R {a + b, a * b + b * a} := by
      rw [hsum]
      refine add_mem ?_ (sum_mem fun t ht => ?_)
      · rcases Nat.even_or_odd (grade ℕ u) with h | h
        · simp [h.neg_one_pow]
        · have := sub_pow_mem_adjoin (R := R) a b (Nat.Odd.sub_odd h odd_one)
          simpa [h.neg_one_pow] using add_mem this this
      · have htu : grade ℕ t < grade ℕ u := grade_strictMono (mem_Ioo.1 ht).2
        exact step_mem_adjoin a b (ih _ (hn ▸ htu) t rfl) (by omega)
    exact (Submodule.smul_mem_iff_of_isUnit (Algebra.adjoin R _).toSubmodule h2).1 hmem

end Eulerian

section CdIndex

variable {P R : Type*} [PartialOrder P] [Finite P] [LocallyFiniteOrder P] [DecidableEq P]
  [BoundedOrder P] [GradeMinOrder ℕ P] [CommRing R]

/-- **Existence of the cd-index** (Bayer–Klapper), in terms of subalgebras: the ab-index of a finite
bounded graded poset with `μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`, that is, of an Eulerian
poset, lies in the subalgebra generated by `a + b` and `ab + ba`. -/
theorem abIndex_mem_adjoin (h2 : IsUnit (2 : R))
    (hP : ∀ s t : P, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s)) :
    abIndex P R ∈ Algebra.adjoin R
      {FreeAlgebra.ι R (0 : Fin 2) + FreeAlgebra.ι R 1,
        FreeAlgebra.ι R (0 : Fin 2) * FreeAlgebra.ι R 1 +
          FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0} := by
  rw [abIndex_eq_abChainSum]
  exact abChainSum_sub_mem_adjoin h2 hP _ _ _

/-- **Existence of the cd-index** (Bayer–Klapper): if `P` is a finite bounded graded poset with
`μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`, that is, an Eulerian poset, then there is a
noncommutative polynomial `Φ(c, d)` with `Φ(a + b, ab + ba) = Ψ_P(a, b)`, where `Ψ_P` is the
ab-index of `P`. -/
theorem exists_lift_eq_abIndex (h2 : IsUnit (2 : R))
    (hP : ∀ s t : P, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s)) :
    ∃ Φ : FreeAlgebra R (Fin 2),
      FreeAlgebra.lift R ![FreeAlgebra.ι R (0 : Fin 2) + FreeAlgebra.ι R 1,
        FreeAlgebra.ι R (0 : Fin 2) * FreeAlgebra.ι R 1 +
          FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0] Φ = abIndex P R := by
  have h := abIndex_mem_adjoin h2 hP
  rwa [← Matrix.range_cons_cons_empty _ _ ![], Algebra.adjoin_range_eq_range_freeAlgebra_lift,
    AlgHom.mem_range] at h

end CdIndex

end TauCeti
