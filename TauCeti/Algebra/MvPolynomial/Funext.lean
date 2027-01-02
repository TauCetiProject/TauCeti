/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Combinatorics.Nullstellensatz
import TauCeti.LinearAlgebra.Dual.DoubleDual

/-!
# Polynomial nonvanishing and polynomial maps with vector coefficients

Over an infinite integral domain `R`, a nonzero multivariate polynomial takes a nonzero value at
some assignment of the variables (`MvPolynomial.exists_eval_ne_zero`), the contrapositive of
Mathlib's `MvPolynomial.funext`. Over an infinite field, the points where a polynomial `f` does not
vanish separate the elements of the localization away from `f`
(`MvPolynomial.eq_of_forall_algHom_apply_eq_of_away`). Over any integral domain with more elements
than the total degree of a nonzero polynomial in finitely many variables, the polynomial takes a
nonzero value (`MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card`). In characteristic zero, a
nonzero polynomial whose degree in each variable `i` is at most `B i` takes a nonzero value at a
natural point of the box `∏ᵢ {0, …, B i}`
(`MvPolynomial.exists_natCast_eval_ne_zero_of_degreeOf_le`).
Conversely, a nonzero polynomial whose degree in each variable is at most `D` vanishes at every
point with coordinates in a subset `U` of the integral domain only if `U` has at most `D` elements
(`MvPolynomial.finite_and_ncard_le_of_eval_eq_zero`).

A polynomial map `z ↦ ∑ α ∈ s, (∏ i, z i ^ α i) • c α` from `ι → R` to a torsion-free `R`-module
`V`, over an infinite integral domain `R`, determines its coefficients: if it vanishes everywhere,
every `c α` with `α ∈ s` is zero
(`TauCeti.eq_zero_of_forall_sum_prod_pow_smul_eq_zero`). This is Mathlib's `MvPolynomial.funext`
with coefficients in a module rather than in `R`. It is deduced from `MvPolynomial.funext_set` over
the field of fractions `K` of `R` by composing with the `R`-linear maps `V → K`, which separate the
elements of `V`. Over a field it is the algebraic half of the identity theorem for power series in
several variables.
-/

public section

namespace MvPolynomial

/-- Over an infinite integral domain, a nonzero multivariate polynomial takes a nonzero value at
some assignment of the variables. -/
theorem exists_eval_ne_zero {σ R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) : ∃ x : σ → R, eval x p ≠ 0 := by
  contrapose! hp
  exact funext fun x ↦ by simp [hp x]

/-- **Rational points of a principal open subset separate functions.** Over an infinite field `K`,
two elements of a localization `L` of `K[X]` away from one polynomial `f` are equal if they have
the same image under every `K`-algebra homomorphism `L → K`, that is, the same value at every
point where `f` does not vanish. If `f = 0`, then `L = 0`. -/
theorem eq_of_forall_algHom_apply_eq_of_away {σ K L : Type*} [Field K] [Infinite K] [CommRing L]
    [Algebra K L] [Algebra (MvPolynomial σ K) L] [IsScalarTower K (MvPolynomial σ K) L]
    (f : MvPolynomial σ K) [IsLocalization.Away f L] {x y : L} (h : ∀ g : L →ₐ[K] K, g x = g y) :
    x = y := by
  rw [← sub_eq_zero]
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj f (x - y)
  -- Evaluation at a point where `f` does not vanish extends to `L`, so `p` vanishes there.
  have h0 : p * f = 0 := MvPolynomial.funext fun v ↦ by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_right]
    intro hv
    let g : L →ₐ[K] K := IsLocalization.Away.liftAlgHom f (f := aeval v) <| by
      simpa [coe_aeval_eq_eval] using IsUnit.mk0 _ hv
    have hg := congrArg g hp
    rw [map_mul, map_sub, h g, sub_self, zero_mul] at hg
    simpa [g, coe_aeval_eq_eval] using hg.symm
  have hf := IsLocalization.Away.algebraMap_isUnit (S := L) f
  rw [← (hf.pow n).mul_left_eq_zero, hp, ← hf.mul_left_eq_zero, ← map_mul, h0, map_zero]

/-- Over an integral domain with more elements than the total degree of a nonzero polynomial `P`
in finitely many variables, `P` takes a nonzero value: a monomial of top degree, by the
combinatorial Nullstellensatz. -/
theorem exists_eval_ne_zero_of_totalDegree_lt_card {k σ : Type*} [Finite σ] [CommRing k]
    [IsDomain k] {P : MvPolynomial σ k} (hP : P ≠ 0)
    (hdeg : (P.totalDegree : Cardinal) < Cardinal.mk k) : ∃ a : σ → k, eval a P ≠ 0 := by
  classical
  obtain ⟨t, ht, hmax⟩ := P.support.exists_max_image (fun s ↦ s.degree) (support_nonempty.2 hP)
  have htot : P.totalDegree = t.degree := by
    refine le_antisymm (Finset.sup_le fun s hs ↦ ?_) ?_
    · exact hmax s hs
    · exact le_totalDegree ht
  have hS (i : σ) : ∃ S : Finset k, t i + 1 = S.card := by
    refine Cardinal.exists_finset_eq_card ?_
    push_cast
    refine Cardinal.natCast_add_one_le_iff.2 (lt_of_le_of_lt ?_ hdeg)
    exact_mod_cast htot ▸ Finsupp.le_degree i t
  choose S hS using hS
  obtain ⟨a, -, ha⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P t (mem_support_iff.1 ht)
    htot S fun i ↦ by rw [← hS i]; exact Nat.lt_succ_self _
  exact ⟨a, ha⟩

/-- Over an integral domain of characteristic zero, a nonzero polynomial in finitely many variables
whose degree in each variable `i` is at most `B i` takes a nonzero value at some natural point
`x` with `x i ≤ B i` for every `i`, by the combinatorial Nullstellensatz on the box
`∏ᵢ {0, …, B i}`. -/
theorem exists_natCast_eval_ne_zero_of_degreeOf_le {R σ : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Finite σ] {p : MvPolynomial σ R} (hp : p ≠ 0) {B : σ → ℕ}
    (hB : ∀ i, p.degreeOf i ≤ B i) :
    ∃ x : σ → ℕ, (∀ i, x i ≤ B i) ∧ eval (fun i ↦ (x i : R)) p ≠ 0 := by
  classical
  by_contra! h
  refine hp (eq_zero_of_eval_zero_at_prod_finset p (fun i ↦ (Finset.range (B i + 1)).image Nat.cast)
    (fun i ↦ ?_) fun x hx ↦ ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (hB i)
  · choose y hy hyx using fun i ↦ Finset.mem_image.1 (hx i)
    rw [← _root_.funext hyx]
    exact h y fun i ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 (hy i))

/-- Over an integral domain, a nonzero polynomial whose degree in each variable is at most `D`
vanishes at every point with coordinates in `U` only if `U` is finite with at most `D`
elements. -/
theorem finite_and_ncard_le_of_eval_eq_zero {σ R : Type*} [CommRing R] [IsDomain R]
    {P : MvPolynomial σ R} (hP : P ≠ 0) {D : ℕ} (hdeg : ∀ i, P.degreeOf i ≤ D) {U : Set R}
    (hU : ∀ x : σ → R, (∀ i, x i ∈ U) → eval x P = 0) : U.Finite ∧ U.ncard ≤ D := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  -- `P` is renamed from a polynomial `Q` in finitely many variables.
  obtain ⟨n, f, hf, Q, rfl⟩ := exists_fin_rename P
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hP (map_zero _)
  -- A finite subset `V ⊆ U` with more than `D` elements would make `Q` vanish on the grid `V ^ n`.
  have key (V : Finset R) (hV : ↑V ⊆ U) : V.card ≤ D := by
    by_contra! h
    refine hQ (eq_zero_of_eval_zero_at_prod_finset Q (fun _ ↦ V) (fun i ↦ ?_) fun y hy ↦ ?_)
    · rw [← degreeOf_rename_of_injective hf]
      exact (hdeg (f i)).trans_lt h
    · have hx (i : σ) : Function.extend f y (fun _ ↦ u₀) i ∈ U := by
        by_cases hi : ∃ j, f j = i
        · obtain ⟨j, rfl⟩ := hi
          rw [hf.extend_apply]
          exact hV (hy j)
        · rw [Function.extend_apply' _ _ _ hi]
          exact hu₀
      simpa [eval_rename, Function.extend_comp hf] using hU _ hx
  have hfin : U.Finite := by
    by_contra hinf
    obtain ⟨V, hVU, hV⟩ := Set.Infinite.exists_subset_card_eq hinf (D + 1)
    have := key V hVU
    omega
  exact ⟨hfin, (Set.ncard_eq_toFinset_card U hfin).trans_le (key _ (by simp))⟩

end MvPolynomial

namespace TauCeti

open Finset

variable {R ι V : Type*} [CommRing R] [IsDomain R] [Infinite R] [Fintype ι] [AddCommMonoid V]
  [Module R V] [Module.IsTorsionFree R V]

/-- Over an infinite integral domain, a polynomial map `z ↦ ∑ α ∈ s, (∏ i, z i ^ α i) • c α` with
coefficients in a torsion-free module vanishes identically only if all its coefficients `c α`,
`α ∈ s`, vanish. -/
theorem eq_zero_of_forall_sum_prod_pow_smul_eq_zero {s : Finset (ι → ℕ)} {c : (ι → ℕ) → V}
    (h : ∀ z : ι → R, ∑ α ∈ s, (∏ i, z i ^ α i) • c α = 0) {α : ι → ℕ} (hα : α ∈ s) :
    c α = 0 := by
  classical
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  by_contra hc
  let K := FractionRing R
  obtain ⟨φ, hφ⟩ := Module.Dual.exists_linearMap_fractionRing_ne_zero (R := R) hc
  refine hφ ?_
  -- Under the functional `φ`, the polynomial map is the evaluation of a scalar polynomial `P`,
  -- which vanishes at the points with coordinates in `R`.
  let e : (ι →₀ ℕ) ≃ (ι → ℕ) := Finsupp.equivFunOnFinite
  let P : MvPolynomial ι K := ∑ β ∈ s, MvPolynomial.monomial (e.symm β) (φ (c β))
  have hP : P = 0 := by
    refine MvPolynomial.funext_set (fun _ ↦ Set.range (algebraMap R K))
      (fun _ ↦ Set.infinite_range_of_injective (IsFractionRing.injective R K)) fun x hx ↦ ?_
    choose z hz using fun i ↦ hx i (Set.mem_univ i)
    obtain rfl : (fun i ↦ algebraMap R K (z i)) = x := _root_.funext hz
    simpa [P, e, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Algebra.smul_def, mul_comm]
      using congr(φ $(h z))
  simpa [P, e, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hα] using
    congrArg (fun Q : MvPolynomial ι K ↦ Q.coeff (e.symm α)) hP

end TauCeti
