/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# Atomic representations of singular positive Hankel sequences

Let `m : ℕ → ℝ` be a sequence whose infinite Hankel matrix `(m (i + j))_{i,j ∈ ℕ}` is positive
semidefinite, and suppose that its section `hankelMatrix m n` of size `n` is not positive
definite. Then `m` is the moment sequence of finitely many positive point masses: there are a
finite set `s ⊆ ℝ` with fewer than `n` points and weights `w` positive on `s` such that
`m k = ∑_{x ∈ s} w x * x ^ k` for every `k`. The section of every size `N` then has rank
`min N |s|`.

## Proof outline

The proof follows Schmüdgen. Let `r < n` be a size with `hankelMatrix m r` positive definite and
`hankelMatrix m (r + 1)` not (the section of size `0` is positive definite). A nonzero polynomial
`p` of degree at most `r` with `L_m (p * p) = 0` exists, and the Riesz functional `L_m` vanishes
on the ideal `(p)`, since the kernel of a positive Hankel form is an ideal. If a sum of squares
`a * a + b * b` divides `p = (a * a + b * b) * h` with `deg b < deg (a * a + b * b)`, then
`0 = L_m (p * h) = L_m ((a h) ^ 2) + L_m ((b h) ^ 2)` forces `L_m ((b h) ^ 2) = 0` with
`deg (b h) < r`, against positive definiteness. Taking `(X - x) ^ 2` for a real `x`, and
`(X - u) ^ 2 + v ^ 2` for a non-real complex root `u + i v`, shows that `p` is a constant multiple
of the product of `X - x` over its distinct real roots `x`. Modulo `p` every polynomial is
congruent to its Lagrange interpolant at these roots, so `L_m q = ∑_x q(x) L_m(ℓ_x)` for the
Lagrange basis `ℓ_x`, and `L_m(ℓ_x) = L_m(ℓ_x ^ 2) > 0`. The ranks follow from the rank formula
`TauCeti.RepresentsUpTo.rank_hankelMatrix_eq_min` for the measure `∑_x L_m(ℓ_x) δ_x`.

## Main results

* `TauCeti.exists_atomic_of_not_posDef`: a positive semidefinite Hankel sequence with a section
  of size `n` that is not positive definite is the moment sequence of fewer than `n` positive
  point masses, and its sections have the ranks given by the number of atoms.
* `TauCeti.rank_hankelMatrix_sum_mul_pow`: the section of size `N` of the moment sequence of
  `∑_{x ∈ s} w x δ_x`, with weights positive on `s`, has rank `min N |s|`.

## References

* K. Schmüdgen, *Ten Lectures on the Moment Problem*, arXiv:2008.12698, Proposition 1.13, p. 15,
  and Theorem 9.5, p. 69.
-/

public section

open MeasureTheory Polynomial Matrix Lagrange

namespace TauCeti

variable {m : ℕ → ℝ} {r : ℕ} {p : ℝ[X]}

/-- If `p ≠ 0` of degree at most `r` lies in the kernel of `L_m`, which is nonnegative on squares
and positive on the squares of the nonzero polynomials of degree less than `r`, then no sum of
squares `a * a + b * b` with `deg b < deg (a * a + b * b)` and `b ≠ 0` divides `p`. -/
private theorem not_mul_self_add_mul_self_dvd
    (hm : ∀ q : ℝ[X], 0 ≤ rieszFunctional m (q * q)) (hr : (hankelMatrix m r).PosDef)
    (hp0 : p ≠ 0) (hpr : p.natDegree ≤ r) (hp : ∀ q, rieszFunctional m (p * q) = 0)
    {a b : ℝ[X]} (hb : b ≠ 0) (hab : b.natDegree < (a * a + b * b).natDegree) :
    ¬ a * a + b * b ∣ p := by
  rintro ⟨h, rfl⟩
  have hh : h ≠ 0 := right_ne_zero_of_mul hp0
  have hbh : b * h ≠ 0 := mul_ne_zero hb hh
  rw [natDegree_mul (left_ne_zero_of_mul hp0) hh] at hpr
  have hdeg : (b * h).degree < r :=
    (natDegree_lt_iff_degree_lt hbh).mp (by rw [natDegree_mul hb hh]; omega)
  have hsum := hp h
  rw [show (a * a + b * b) * h * h = a * h * (a * h) + b * h * (b * h) by ring, map_add] at hsum
  linarith [hm (a * h), (posDef_hankelMatrix_iff m r).mp hr _ hbh hdeg]

/-- Under the hypotheses of `not_mul_self_add_mul_self_dvd`, `p` is a nonzero constant multiple of
the product of `X - x` over its distinct real roots `x`. -/
private theorem exists_eq_C_mul_nodal
    (hm : ∀ q : ℝ[X], 0 ≤ rieszFunctional m (q * q)) (hr : (hankelMatrix m r).PosDef)
    (hp0 : p ≠ 0) (hpr : p.natDegree ≤ r) (hp : ∀ q, rieszFunctional m (p * q) = 0) :
    ∃ c ≠ 0, p = C c * nodal p.roots.toFinset id := by
  classical
  set Z := p.roots.toFinset
  obtain ⟨q, hq⟩ : nodal Z id ∣ p := by
    rw [nodal_eq, Finset.prod_eq_multiset_prod]
    exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hp0 _).mpr (Multiset.dedup_le _)
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hp0)
  have hqdeg : q.natDegree = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q
      (fun h => hne (natDegree_eq_of_degree_eq_some h))
    by_cases him : z.im = 0
    · -- a real root `x` of `q` is a root of `nodal Z id`, so `(X - x) ^ 2` divides `p`
      have hzx : z = algebraMap ℝ ℂ z.re := Complex.ext (by simp) (by simp [him])
      rw [hzx, aeval_algebraMap_apply_eq_algebraMap_eval] at hz
      have hx : q.IsRoot z.re := by simpa using hz
      have hxZ : z.re ∈ Z := by
        rw [Multiset.mem_toFinset, mem_roots hp0, hq, IsRoot, eval_mul, hx.eq_zero, mul_zero]
      refine not_mul_self_add_mul_self_dvd hm hr hp0 hpr hp (a := 0) (X_sub_C_ne_zero z.re) ?_ ?_
      · rw [zero_mul, zero_add, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
          natDegree_X_sub_C]
        omega
      · rw [zero_mul, zero_add, hq]
        exact mul_dvd_mul (X_sub_C_dvd_nodal id hxZ) (dvd_iff_isRoot.mpr hx)
    · -- a non-real root `u + i v` gives the factor `(X - u) ^ 2 + v ^ 2` of `p`
      have hquad : (X - C z.re) * (X - C z.re) + C z.im * C z.im =
          X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) := by
        rw [Complex.sq_norm, Complex.normSq_apply, C_mul, C_add, C_mul, C_mul, C_ofNat]
        ring
      refine not_mul_self_add_mul_self_dvd hm hr hp0 hpr hp (a := X - C z.re)
        (C_ne_zero.mpr him) ?_ ?_
      · rw [natDegree_C, ← C_mul, natDegree_add_C, natDegree_mul (X_sub_C_ne_zero _)
          (X_sub_C_ne_zero _), natDegree_X_sub_C]
        omega
      · rw [hquad, hq]
        exact (quadratic_dvd_of_aeval_eq_zero_im_ne_zero q hz him).mul_left _
  rw [eq_C_of_natDegree_eq_zero hqdeg] at hq
  exact ⟨q.coeff 0, fun h => hq0 (by rw [eq_C_of_natDegree_eq_zero hqdeg, h, C_0]),
    by rw [hq, mul_comm]⟩

/-- If `L_m` vanishes on the multiples of `C c * nodal Z id` with `c ≠ 0`, then
`L_m q = ∑_{x ∈ Z} q(x) L_m(ℓ_x)` for every polynomial `q`, where `ℓ_x` is the Lagrange basis
at the points of `Z`. -/
private theorem rieszFunctional_eq_sum_eval_mul {Z : Finset ℝ} {c : ℝ} (hc : c ≠ 0)
    (hp : ∀ q, rieszFunctional m (C c * nodal Z id * q) = 0) (q : ℝ[X]) :
    rieszFunctional m q = ∑ x ∈ Z, q.eval x * rieszFunctional m (Lagrange.basis Z id x) := by
  have hnodal (t : ℝ[X]) : rieszFunctional m (nodal Z id * t) = 0 := by
    have h := hp (C c⁻¹ * t)
    rwa [mul_comm (C c), mul_assoc, ← mul_assoc (C c), ← C_mul, mul_inv_cancel₀ hc, C_1,
      one_mul] at h
  conv_lhs => rw [← modByMonic_add_div q (nodal Z id)]
  rw [map_add, hnodal, add_zero, modByMonic_nodal_eq_interpolate Function.injective_id.injOn,
    interpolate_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← smul_eq_C_mul, map_smul, smul_eq_mul, id_eq]

/-- If the infinite Hankel matrix of `m` is positive semidefinite and its section of size `n` is
not positive definite, then for some `r < n` the section of size `r` is positive definite and a
nonzero polynomial `p` of degree at most `r` has `L_m (p * q) = 0` for every `q`. -/
private theorem exists_rieszFunctional_mul_eq_zero {n : ℕ}
    (hm : (Matrix.of fun i j : ℕ => m (i + j)).PosSemidef) (hn : ¬ (hankelMatrix m n).PosDef) :
    ∃ r < n, (hankelMatrix m r).PosDef ∧ ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ r ∧
      ∀ q, rieszFunctional m (p * q) = 0 := by
  classical
  -- the first size `r + 1 ≤ n` at which the section is not positive definite
  have hex : ∃ j, ¬ (hankelMatrix m j).PosDef := ⟨n, hn⟩
  have h0 : Nat.find hex ≠ 0 := fun h => Nat.find_spec hex (h ▸ (posDef_hankelMatrix_iff m 0).mpr
    fun p hp0 hp => absurd hp (by rw [Nat.cast_zero, not_lt]; exact zero_le_degree_iff.mpr hp0))
  obtain ⟨r, hr1⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hr1' := Nat.find_spec hex
  rw [hr1, posDef_hankelMatrix_iff] at hr1'
  push Not at hr1'
  obtain ⟨p, hp0, hpdeg, hpp⟩ := hr1'
  refine ⟨r, by have := Nat.find_min' hex hn; omega, not_not.mp (Nat.find_min hex (by omega)), p,
    hp0, Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hp0).mpr (by exact_mod_cast hpdeg)),
    rieszFunctional_mul_eq_zero_of_posSemidef_hankel hm
      (le_antisymm hpp ((posSemidef_hankel_iff m).mp hm p))⟩

/-- **The ranks of an atomic moment sequence.** If the weights `w` are positive on the finite set
`s`, the Hankel section of size `N` of the moment sequence `k ↦ ∑_{x ∈ s} w x * x ^ k` of
`∑_{x ∈ s} w x δ_x` has rank `min N |s|`. -/
theorem rank_hankelMatrix_sum_mul_pow {s : Finset ℝ} {w : ℝ → ℝ} (hw : ∀ x ∈ s, 0 < w x)
    (N : ℕ) : (hankelMatrix (fun k => ∑ x ∈ s, w x * x ^ k) N).rank = min N s.card := by
  cases N with
  | zero => simpa using rank_le_width (hankelMatrix (fun k => ∑ x ∈ s, w x * x ^ k) 0)
  | succ N =>
    have hx (x : ℝ) (hx : x ∈ s) : (ENNReal.ofReal (w x) • Measure.dirac x).support = {x} := by
      rw [Measure.support_smul_measure _ _ (ENNReal.ofReal_pos.mpr (hw x hx)).ne',
        Measure.support_dirac, closure_singleton]
    have hsupp : (∑ x ∈ s, ENNReal.ofReal (w x) • Measure.dirac x).support = s := by
      ext y
      simp only [Measure.support_finset_sum, Set.mem_iUnion, Finset.mem_coe]
      refine ⟨fun ⟨x, hxs, hy⟩ => ?_, fun hy => ⟨y, hy, by rw [hx y hy]; exact Set.mem_singleton y⟩⟩
      rw [hx x hxs, Set.mem_singleton_iff] at hy
      exact hy ▸ hxs
    have := ((represents_sum_smul_dirac s fun x hx => (hw x hx).le).representsUpTo
      (2 * N)).rank_hankelMatrix_eq_min
    rw [hsupp, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this.trans (Nat.mono_cast.map_min (a := N + 1) (b := s.card)).symm

/-- **Atomic representation of a singular positive Hankel sequence.** If the infinite Hankel
matrix of `m` is positive semidefinite and its section of size `n` is not positive definite, then
there are a finite set `s` with fewer than `n` points and weights `w` positive on `s` with
`m k = ∑_{x ∈ s} w x * x ^ k` for every `k`, and the section of every size `N` has rank
`min N |s|`. See Schmüdgen, Proposition 1.13 and Theorem 9.5. -/
theorem exists_atomic_of_not_posDef {n : ℕ}
    (hm : (Matrix.of fun i j : ℕ => m (i + j)).PosSemidef)
    (hn : ¬ (hankelMatrix m n).PosDef) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card < n ∧ (∀ x ∈ s, 0 < w x) ∧
      (∀ k, m k = ∑ x ∈ s, w x * x ^ k) ∧ ∀ N, (hankelMatrix m N).rank = min N s.card := by
  classical
  obtain ⟨r, hrn, hr, p, hp0, hpr, hp⟩ := exists_rieszFunctional_mul_eq_zero hm hn
  obtain ⟨c, hc, hpc⟩ := exists_eq_C_mul_nodal ((posSemidef_hankel_iff m).mp hm) hr hp0 hpr hp
  set Z := p.roots.toFinset
  have hZr : Z.card ≤ r := by
    rwa [hpc, natDegree_C_mul hc, natDegree_nodal] at hpr
  have hL := rieszFunctional_eq_sum_eval_mul hc (m := m) (Z := Z) fun q => hpc ▸ hp q
  -- the weights `L_m(ℓ_x) = L_m(ℓ_x ^ 2)` are positive
  set w : ℝ → ℝ := fun x => rieszFunctional m (Lagrange.basis Z id x)
  have hinj : Set.InjOn id (Z : Set ℝ) := Function.injective_id.injOn
  have hw : ∀ x ∈ Z, 0 < w x := by
    intro x hx
    have hsq_eq : rieszFunctional m (Lagrange.basis Z id x * Lagrange.basis Z id x) = w x := by
      rw [hL, Finset.sum_eq_single_of_mem x hx]
      · have h1 : eval x (Lagrange.basis Z id x) = 1 := eval_basis_self (v := id) hinj hx
        rw [eval_mul, h1, one_mul, one_mul]
      · intro y hy hyx
        have h0 : eval y (Lagrange.basis Z id x) = 0 := eval_basis_of_ne (v := id) hyx.symm hy
        rw [eval_mul, h0, zero_mul, zero_mul]
    rw [← hsq_eq]
    refine (posDef_hankelMatrix_iff m r).mp hr _ (basis_ne_zero hinj hx) ?_
    rw [degree_basis hinj hx, Nat.cast_lt]
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  have hmk : m = fun k => ∑ x ∈ Z, w x * x ^ k := funext fun k => by
    rw [← rieszFunctional_X_pow m k, hL]
    exact Finset.sum_congr rfl fun x _ => by rw [eval_X_pow, mul_comm]
  refine ⟨Z, w, hZr.trans_lt hrn, hw, fun k => congrFun hmk k, fun N => ?_⟩
  rw [hmk]
  exact rank_hankelMatrix_sum_mul_pow hw N

/-! ### Checks -/

/-- Positive semidefiniteness is needed: the section `[-1]` of size `1` of `m = -1, 0, 0, …` is
not positive definite, but `m` is not a positive combination of powers, whose value at `k = 0`
is nonnegative. -/
example :
    ¬ (hankelMatrix (fun k => if k = 0 then (-1 : ℝ) else 0) 1).PosDef ∧
      ¬ ∃ (s : Finset ℝ) (w : ℝ → ℝ), (∀ x ∈ s, 0 < w x) ∧
        ∀ k, (if k = 0 then (-1 : ℝ) else 0) = ∑ x ∈ s, w x * x ^ k := by
  refine ⟨fun h => ?_, fun ⟨s, w, hw, h⟩ => ?_⟩
  · have := h.diag_pos (i := 0)
    norm_num at this
  · have h0 := h 0
    simp only [↓reduceIte, pow_zero, mul_one] at h0
    linarith [Finset.sum_nonneg fun x hx => (hw x hx).le]

end TauCeti
