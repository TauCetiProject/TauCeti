/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Spline spaces with prescribed multiplicities

A spline of degree `n` on the breakpoints `x 0, x 1, …, x (K + 1)` is a function that is a
polynomial of degree at most `n` on each of the `K + 1` intervals `[x j, x (j + 1)]`, with
prescribed smoothness at the interior breakpoints. We record a spline by its tuple of polynomial
pieces, so that no right end-point convention enters and the dimension of the space of splines is
a `Module.finrank`. A multiplicity `mult i` at the interior breakpoint `x (i + 1)` asks the two
adjacent pieces to agree there to order `n - mult i`: their difference is divisible by
`(X - x (i + 1)) ^ (n + 1 - mult i)`. Multiplicity `1` gives the classical splines of class
`C^(n - 1)`, multiplicity `n + 1` imposes no condition, and multiplicity `0` asks the two pieces to
coincide.

The main result is the dimension count `n + 1 + ∑ i, mult i` of Schumaker. It comes from an
explicit parametrization: a spline is determined by its first piece `p`, of degree at most `n`,
and by the quotients `q i` of its jumps `s (i + 1) - s i` by `(X - x (i + 1)) ^ (n + 1 - mult i)`,
which have degree less than `mult i`; conversely every such `p` and `q` give the spline whose
`j`-th piece is `p + ∑_{i < j} (X - x (i + 1)) ^ (n + 1 - mult i) * q i`. For real increasing
breakpoints this is the representation of a spline by truncated powers. The breakpoints need not
be distinct or increasing for the count, and the coefficients may lie in any nontrivial
commutative ring.

The B-splines of a knot sequence with these multiplicities form another basis of the spline space
(the Curry–Schoenberg theorem); its proof compares their number with the dimension computed here.

## Main definitions

* `TauCeti.splineSpace n K x mult`: the splines of degree `n` on the breakpoints `x` with interior
  multiplicities `mult`, as a submodule of the tuples of `K + 1` polynomials.
* `TauCeti.splineSpaceEquiv`: for `mult i ≤ n + 1`, the linear equivalence of the spline space
  with the polynomials of degree less than `n + 1` times the product of the polynomials of degree
  less than `mult i`, sending a spline to its first piece and the quotients of its jumps.

## Main statements

* `TauCeti.mem_splineSpace`: the membership criterion.
* `TauCeti.finrank_splineSpace`: the spline space has dimension `n + 1 + ∑ i, mult i`.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Definition 4.1 and Theorem 4.4.
-/

public section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The splines of degree `n` on the breakpoints `x 0, …, x (K + 1)` with multiplicities `mult` at
the interior breakpoints, as tuples of polynomial pieces: each of the `K + 1` pieces has degree at
most `n`, and at the interior breakpoint `x (i + 1)` the difference of the two adjacent pieces is
divisible by `(X - x (i + 1)) ^ (n + 1 - mult i)`, that is, the pieces agree there to order
`n - mult i`. The end breakpoints `x 0` and `x (K + 1)` delimit the interval carrying the spline
and impose no condition on the pieces. -/
noncomputable def splineSpace (n K : ℕ) (x : Fin (K + 2) → R) (mult : Fin K → ℕ) :
    Submodule R (Fin (K + 1) → R[X]) :=
  (⨅ j : Fin (K + 1),
      (degreeLE R (n : WithBot ℕ)).comap (LinearMap.proj (R := R) (φ := fun _ => R[X]) j)) ⊓
    ⨅ i : Fin K,
      ((Ideal.span {(X - C (x i.succ.castSucc)) ^ (n + 1 - mult i)}).restrictScalars R).comap
        (LinearMap.proj (R := R) (φ := fun _ => R[X]) i.succ - LinearMap.proj i.castSucc)

variable {n K : ℕ} {x : Fin (K + 2) → R} {mult : Fin K → ℕ}

/-- A tuple of polynomials is a spline when its pieces have degree at most `n` and the jump at
each interior breakpoint `x (i + 1)` is divisible by `(X - x (i + 1)) ^ (n + 1 - mult i)`. -/
theorem mem_splineSpace {s : Fin (K + 1) → R[X]} :
    s ∈ splineSpace n K x mult ↔ (∀ j, (s j).degree ≤ n) ∧
      ∀ i : Fin K,
        (X - C (x i.succ.castSucc)) ^ (n + 1 - mult i) ∣ s i.succ - s i.castSucc := by
  simp [splineSpace, mem_degreeLE, Ideal.mem_span_singleton]

/-! ### The parametrization by the first piece and the jumps -/

/-- The tuple with first piece `p` whose jump at the interior breakpoint `x (i + 1)` is
`(X - x (i + 1)) ^ (n + 1 - mult i) * q i`. -/
private noncomputable def jumpSum (n K : ℕ) (x : Fin (K + 2) → R) (mult : Fin K → ℕ) :
    (degreeLT R (n + 1) × Π i : Fin K, degreeLT R (mult i)) →ₗ[R] Fin (K + 1) → R[X] :=
  LinearMap.pi fun j => (degreeLT R (n + 1)).subtype ∘ₗ LinearMap.fst _ _ _ +
    ∑ i with i.castSucc < j,
      LinearMap.mulLeft R ((X - C (x i.succ.castSucc)) ^ (n + 1 - mult i)) ∘ₗ
        (degreeLT R (mult i)).subtype ∘ₗ LinearMap.proj i ∘ₗ LinearMap.snd _ _ _

private theorem jumpSum_apply (pq : degreeLT R (n + 1) × Π i : Fin K, degreeLT R (mult i))
    (j : Fin (K + 1)) :
    jumpSum n K x mult pq j = (pq.1 : R[X]) +
      ∑ i with i.castSucc < j,
        (X - C (x i.succ.castSucc)) ^ (n + 1 - mult i) * (pq.2 i : R[X]) := by
  simp [jumpSum, LinearMap.sum_apply]

private theorem jumpSum_zero (pq : degreeLT R (n + 1) × Π i : Fin K, degreeLT R (mult i)) :
    jumpSum n K x mult pq 0 = pq.1 := by
  simp [jumpSum_apply]

private theorem jumpSum_succ_sub_castSucc
    (pq : degreeLT R (n + 1) × Π i : Fin K, degreeLT R (mult i)) (i : Fin K) :
    jumpSum n K x mult pq i.succ - jumpSum n K x mult pq i.castSucc =
      (X - C (x i.succ.castSucc)) ^ (n + 1 - mult i) * (pq.2 i : R[X]) := by
  classical
  have hsucc : Finset.univ.filter (fun i' : Fin K => i'.castSucc < i.succ) =
      insert i (Finset.univ.filter (· < i)) := by
    ext i'
    simp [Fin.castSucc_lt_succ_iff, le_iff_eq_or_lt]
  rw [jumpSum_apply, jumpSum_apply, hsucc, Finset.sum_insert (by simp)]
  simp [Fin.castSucc_lt_castSucc_iff]

/-- Two tuples with the same first entry and the same consecutive differences are equal. -/
private theorem eq_of_zero_of_succ_sub_castSucc {M : Type*} [AddCommGroup M]
    {f g : Fin (K + 1) → M} (h0 : f 0 = g 0)
    (hsucc : ∀ i : Fin K, f i.succ - f i.castSucc = g i.succ - g i.castSucc) : f = g := by
  funext j
  induction j using Fin.induction with
  | zero => exact h0
  | succ i ih => rw [← sub_add_cancel (f i.succ), hsucc, ih, sub_add_cancel]

private theorem jumpSum_injective : Function.Injective (jumpSum n K x mult) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro pq hpq
  have h0 := jumpSum_zero (x := x) pq
  rw [hpq, Pi.zero_apply] at h0
  refine Prod.ext (Subtype.ext h0.symm) (funext fun i => Subtype.ext ?_)
  have hi := jumpSum_succ_sub_castSucc (x := x) pq i
  rw [hpq, Pi.zero_apply, Pi.zero_apply, sub_zero, eq_comm,
    ((monic_X_sub_C _).pow _).mul_right_eq_zero_iff] at hi
  exact hi

/-- A polynomial of degree less than `m ≤ n + 1` times `(X - c) ^ (n + 1 - m)` has degree at most
`n`. -/
private theorem degree_X_sub_C_pow_mul_le {m : ℕ} (hm : m ≤ n + 1) (c : R) {q : R[X]}
    (hq : q.degree < m) : ((X - C c) ^ (n + 1 - m) * q).degree ≤ (n : WithBot ℕ) := by
  nontriviality R
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hmon := (monic_X_sub_C c).pow (n + 1 - m)
  have hdeg := (natDegree_lt_iff_degree_lt hq0).mpr hq
  refine degree_le_of_natDegree_le ?_
  rw [hmon.natDegree_mul' hq0, (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
  omega

private theorem jumpSum_mem (hmult : ∀ i, mult i ≤ n + 1)
    (pq : degreeLT R (n + 1) × Π i : Fin K, degreeLT R (mult i)) :
    jumpSum n K x mult pq ∈ splineSpace n K x mult := by
  refine mem_splineSpace.mpr ⟨fun j => ?_, fun i => ?_⟩
  · rw [jumpSum_apply, ← mem_degreeLE]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ => ?_)
    · rw [← degreeLT_succ_eq_degreeLE]
      exact pq.1.property
    · exact mem_degreeLE.mpr
        (degree_X_sub_C_pow_mul_le (hmult i) _ (mem_degreeLT.mp (pq.2 i).property))
  · rw [jumpSum_succ_sub_castSucc]
    exact dvd_mul_right _ _

/-- The jump of a spline at the interior breakpoint `x (i + 1)`, divided by
`(X - x (i + 1)) ^ (n + 1 - mult i)`, has degree less than `mult i`. -/
private theorem degree_jump_divByMonic_lt (hmult : ∀ i, mult i ≤ n + 1)
    {s : Fin (K + 1) → R[X]} (hs : s ∈ splineSpace n K x mult) (i : Fin K) :
    ((s i.succ - s i.castSucc) /ₘ (X - C (x i.succ.castSucc)) ^ (n + 1 - mult i)).degree <
      mult i := by
  nontriviality R
  obtain ⟨hdeg, hdvd⟩ := mem_splineSpace.mp hs
  have hmon := (monic_X_sub_C (x i.succ.castSucc)).pow (n + 1 - mult i)
  obtain ⟨r, hr⟩ := hdvd i
  rw [hr, mul_divByMonic_cancel_left _ hmon]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hle : (s i.succ - s i.castSucc).natDegree ≤ n :=
    natDegree_le_of_degree_le ((degree_sub_le _ _).trans (max_le (hdeg _) (hdeg _)))
  rw [hr, hmon.natDegree_mul' hr0, (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C,
    mul_one] at hle
  exact (natDegree_lt_iff_degree_lt hr0).mp (by have := hmult i; omega)

private theorem jumpSum_surjective (hmult : ∀ i, mult i ≤ n + 1) {s : Fin (K + 1) → R[X]}
    (hs : s ∈ splineSpace n K x mult) : ∃ pq, jumpSum n K x mult pq = s := by
  obtain ⟨hdeg, hdvd⟩ := mem_splineSpace.mp hs
  refine ⟨(⟨s 0, by rw [degreeLT_succ_eq_degreeLE, mem_degreeLE]; exact hdeg 0⟩,
    fun i => ⟨_, mem_degreeLT.mpr (degree_jump_divByMonic_lt hmult hs i)⟩), ?_⟩
  refine eq_of_zero_of_succ_sub_castSucc (jumpSum_zero _) fun i => ?_
  obtain ⟨r, hr⟩ := hdvd i
  rw [jumpSum_succ_sub_castSucc]
  dsimp only
  rw [hr, mul_divByMonic_cancel_left _ ((monic_X_sub_C _).pow _)]

private theorem bijective_codRestrict_jumpSum (hmult : ∀ i, mult i ≤ n + 1) :
    Function.Bijective ((jumpSum n K x mult).codRestrict _ (jumpSum_mem hmult)) :=
  ⟨(LinearMap.injective_codRestrict_iff _).mpr jumpSum_injective, fun s => by
    obtain ⟨pq, hpq⟩ := jumpSum_surjective hmult s.property
    exact ⟨pq, Subtype.ext hpq⟩⟩

/-- For multiplicities `mult i ≤ n + 1`, the spline space is linearly equivalent to the
polynomials of degree less than `n + 1` times the product of the polynomials of degree less than
`mult i`: a spline `s` corresponds to its first piece `s 0` and to the quotients `q i` of its jumps,
`s (i + 1) - s i = (X - x (i + 1)) ^ (n + 1 - mult i) * q i`. -/
noncomputable def splineSpaceEquiv (hmult : ∀ i, mult i ≤ n + 1) :
    splineSpace n K x mult ≃ₗ[R] degreeLT R (n + 1) × Π i : Fin K, degreeLT R (mult i) :=
  (LinearEquiv.ofBijective _ (bijective_codRestrict_jumpSum hmult)).symm

private theorem coe_splineSpaceEquiv_symm (hmult : ∀ i, mult i ≤ n + 1)
    (pq : degreeLT R (n + 1) × Π i : Fin K, degreeLT R (mult i)) :
    ((splineSpaceEquiv (x := x) hmult).symm pq : Fin (K + 1) → R[X]) = jumpSum n K x mult pq := by
  rw [splineSpaceEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    LinearMap.codRestrict_apply]

/-- The inverse of `splineSpaceEquiv` sends a first piece `p` and jump quotients `q` to the spline
whose `j`-th piece is `p + ∑_{i < j} (X - x (i + 1)) ^ (n + 1 - mult i) * q i`. -/
@[simp]
theorem splineSpaceEquiv_symm_apply (hmult : ∀ i, mult i ≤ n + 1)
    (pq : degreeLT R (n + 1) × Π i : Fin K, degreeLT R (mult i)) (j : Fin (K + 1)) :
    ((splineSpaceEquiv (x := x) hmult).symm pq : Fin (K + 1) → R[X]) j = (pq.1 : R[X]) +
      ∑ i with i.castSucc < j,
        (X - C (x i.succ.castSucc)) ^ (n + 1 - mult i) * (pq.2 i : R[X]) := by
  rw [coe_splineSpaceEquiv_symm, jumpSum_apply]

/-- The first component of `splineSpaceEquiv` is the first piece of the spline. -/
@[simp]
theorem coe_splineSpaceEquiv_fst (hmult : ∀ i, mult i ≤ n + 1) (s : splineSpace n K x mult) :
    ((splineSpaceEquiv hmult s).1 : R[X]) = (s : Fin (K + 1) → R[X]) 0 := by
  conv_rhs => rw [← (splineSpaceEquiv hmult).symm_apply_apply s, coe_splineSpaceEquiv_symm,
    jumpSum_zero]

/-- The second component of `splineSpaceEquiv` gives the jumps of the spline: the difference of
its pieces at the interior breakpoint `x (i + 1)` is `(X - x (i + 1)) ^ (n + 1 - mult i)` times
the `i`-th jump quotient. -/
theorem sub_eq_mul_splineSpaceEquiv_snd (hmult : ∀ i, mult i ≤ n + 1)
    (s : splineSpace n K x mult) (i : Fin K) :
    (s : Fin (K + 1) → R[X]) i.succ - (s : Fin (K + 1) → R[X]) i.castSucc =
      (X - C (x i.succ.castSucc)) ^ (n + 1 - mult i) * ((splineSpaceEquiv hmult s).2 i : R[X]) := by
  conv_lhs => rw [← (splineSpaceEquiv hmult).symm_apply_apply s, coe_splineSpaceEquiv_symm,
    jumpSum_succ_sub_castSucc]

/-- **Dimension of a spline space.** The splines of degree `n` with multiplicities
`mult i ≤ n + 1` at the `K` interior breakpoints form a space of dimension
`n + 1 + ∑ i, mult i`: the first piece contributes `n + 1` coefficients and each interior
breakpoint the `mult i` coefficients of the quotient of the jump there. The breakpoints need not be
distinct. -/
theorem finrank_splineSpace [Nontrivial R] (n K : ℕ) (x : Fin (K + 2) → R)
    (mult : Fin K → ℕ) (hmult : ∀ i, mult i ≤ n + 1) :
    Module.finrank R (splineSpace n K x mult) = n + 1 + ∑ i, mult i := by
  rw [(splineSpaceEquiv hmult).finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
    (degreeLTEquiv R (n + 1)).finrank_eq, Module.finrank_fin_fun]
  simp_rw [(degreeLTEquiv R _).finrank_eq, Module.finrank_fin_fun]

end TauCeti
