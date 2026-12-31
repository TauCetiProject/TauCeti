/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.Rational.Basic
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Existence of best rational approximations

Every continuous function `f` on `[a, b]` has a best uniform approximation by real rational
functions of type `(m, n)` without poles on `[a, b]`: some `g ∈ TauCeti.rationalSet a b m n` has
`‖f - g‖ = Metric.infDist f (rationalSet a b m n)`. In particular `rationalSet a b m n` is closed in
`C(Set.Icc a b, ℝ)`.

The set `rationalSet a b m n` is not a linear subspace, so the existence of a nearest point does not
follow from finite-dimensionality as it does for the polynomials (`TauCeti.polyDegLE`). The argument
is the classical one. Write the members of a minimizing sequence as `p_k / q_k` with `q_k` of norm
`1` on `[a, b]`; the numerators are then bounded too, and a subsequence of the pairs converges
uniformly on `[a, b]` to a pair `(p, q)` with `q ≠ 0` and `|p| ≤ M |q|` on `[a, b]`. The limit
`q` may vanish on `[a, b]`, but the bound `|p| ≤ M |q|` forces every such zero to cancel in lowest
terms (`TauCeti.isRationalOn_div_of_forall_abs_eval_le`), so `p / q` is pole-free, and it is within
`Metric.infDist f (rationalSet a b m n)` of `f` away from the finitely many zeros of `q`, hence
everywhere by continuity.

## Main statements

* `TauCeti.isRationalOn_div_of_forall_abs_eval_le`: a quotient `p / q` with `|p| ≤ M |q|` on
  `[a, b]`, `a < b`, has no pole on `[a, b]`.
* `TauCeti.exists_norm_sub_eq_infDist_rationalSet`: existence of a best rational approximation.
* `TauCeti.isClosed_rationalSet`: `rationalSet a b m n` is closed.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 24,
  Theorem 24.1 (existence part).
-/

public section

open Filter Metric Polynomial Set Topology

namespace TauCeti

variable {a b : ℝ} {m n : ℕ}

/-- For `a < b`, the points of `[a, b]` at which a nonzero real polynomial does not vanish are dense
in `[a, b]`. -/
theorem dense_setOf_eval_ne_zero (hab : a < b) {c : ℝ[X]} (hc : c ≠ 0) :
    Dense {x : Icc a b | c.eval (x : ℝ) ≠ 0} := by
  have : Nontrivial (Icc a b) :=
    ⟨⟨a, left_mem_Icc.2 hab.le⟩, ⟨b, right_mem_Icc.2 hab.le⟩, by simp [hab.ne]⟩
  have hfin : {x : Icc a b | c.eval (x : ℝ) = 0}.Finite :=
    (c.rootSet_finite ℝ).preimage Subtype.val_injective.injOn |>.subset fun x hx ↦ by
      simp_all [mem_rootSet]
  convert dense_univ.sdiff_finite hfin using 1
  ext
  simp

/-- Off the zeros of a nonzero polynomial `c`, an inequality between continuous functions on
`[a, b]`, `a < b`, extends to all of `[a, b]`. -/
private theorem le_of_forall_eval_ne_zero_le (hab : a < b) {c : ℝ[X]} (hc : c ≠ 0)
    {u v : Icc a b → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x : Icc a b, c.eval (x : ℝ) ≠ 0 → u x ≤ v x) (x : Icc a b) : u x ≤ v x := by
  have hsub : closure {x : Icc a b | c.eval (x : ℝ) ≠ 0} ⊆ {x | u x ≤ v x} :=
    (isClosed_le hu hv).closure_subset_iff.mpr h
  rw [(dense_setOf_eval_ne_zero hab hc).closure_eq] at hsub
  exact hsub (mem_univ x)

/-- If `|p| ≤ M |q|` on `[a, b]`, with `a < b`, then `p / q` has no pole on `[a, b]`: every zero
of `q` in `[a, b]` cancels against a zero of `p` of at least the same order. Together with the
degree bounds, `p / q` is of type `(m, n)` without poles on `[a, b]`. (For `q = 0` the quotient is
`0`.) -/
theorem isRationalOn_div_of_forall_abs_eval_le (hab : a < b) {p q : ℝ[X]} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) {M : ℝ} (hpq : ∀ x ∈ Icc a b, |p.eval x| ≤ M * |q.eval x|) :
    IsRationalOn a b m n (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · simp
  generalize hz : algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q = z
  obtain ⟨c, rfl, rfl⟩ := RatFunc.exists_eq_mul_num_and_eq_mul_denom hq₀ hz.symm
  have hc : c ≠ 0 := left_ne_zero_of_mul hq₀
  refine isRationalOn_iff.mpr
    ⟨?_, (natDegree_le_of_dvd (dvd_mul_left _ _) hq₀).trans hq, fun x₀ hx₀ h₀ ↦ ?_⟩
  · rcases eq_or_ne z.num 0 with h | h
    · simp [h]
    · exact (natDegree_le_of_dvd (dvd_mul_left _ _) (mul_ne_zero hc h)).trans hp
  -- Cancelling `c`, the bound `|num z| ≤ M |denom z|` holds where `c` does not vanish, hence on
  -- all of `[a, b]` by density, and so `num z` vanishes with `denom z` at `x₀`.
  have hle : |z.num.eval x₀| ≤ M * |z.denom.eval x₀| := by
    refine le_of_forall_eval_ne_zero_le hab hc (u := fun x ↦ |z.num.eval (x : ℝ)|)
      (v := fun x ↦ M * |z.denom.eval (x : ℝ)|) (by fun_prop) (by fun_prop) (fun x hx ↦ ?_)
      ⟨x₀, hx₀⟩
    have := hpq x x.property
    simp only [eval_mul, abs_mul] at this
    rw [mul_left_comm] at this
    exact le_of_mul_le_mul_left this (abs_pos.mpr hx)
  rw [h₀, abs_zero, mul_zero, abs_nonpos_iff] at hle
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom z
  simpa [hle, h₀] using congrArg (eval x₀) huv

/-- For `a < b`, a rational function of type `(m, n)` on `[a, b]` is a quotient `p / q` of
polynomials of degrees at most `m` and `n` with `q` of norm `1` on `[a, b]` and without zeros
there. -/
private theorem exists_eq_div_norm_eq_one (hab : a < b) {g : C(Icc a b, ℝ)}
    (hg : g ∈ rationalSet a b m n) :
    ∃ p q : ℝ[X], p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ (∀ x ∈ Icc a b, q.eval x ≠ 0) ∧
      ‖q.toContinuousMapOn (Icc a b)‖ = 1 ∧
      ∀ x : Icc a b, g x = p.eval (x : ℝ) / q.eval (x : ℝ) := by
  obtain ⟨p, q, hp, hq, hq₀, hg⟩ := mem_rationalSet_iff_exists_polynomial.mp hg
  set N := ‖q.toContinuousMapOn (Icc a b)‖
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hN : N ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    exact hq₀ a ha (by simpa using congrArg (· ⟨a, ha⟩) h)
  have hsmul :
      (C N⁻¹ * q).toContinuousMapOn (Icc a b) = N⁻¹ • q.toContinuousMapOn (Icc a b) := by
    ext x
    simp
  refine ⟨C N⁻¹ * p, C N⁻¹ * q, (natDegree_C_mul_le _ _).trans hp,
    (natDegree_C_mul_le _ _).trans hq, fun x hx ↦ by simpa [hN] using hq₀ x hx, ?_, fun x ↦ ?_⟩
  · rw [hsmul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN]
  · rw [hg x, eval_mul, eval_mul, mul_div_mul_left _ _ (by simpa using hN)]

/-- A sequence of pairs of polynomials of degrees at most `m` and `n`, bounded on `[a, b]` with the
second of norm `1` there, has a subsequence converging pointwise on `[a, b]` to a pair `(P, Q)` of
polynomials of degrees at most `m` and `n` with `Q ≠ 0`. -/
private theorem exists_strictMono_tendsto_eval {p q : ℕ → ℝ[X]} (hp : ∀ k, (p k).natDegree ≤ m)
    (hq : ∀ k, (q k).natDegree ≤ n) {M : ℝ}
    (hpM : ∀ k, ‖(p k).toContinuousMapOn (Icc a b)‖ ≤ M)
    (hq₁ : ∀ k, ‖(q k).toContinuousMapOn (Icc a b)‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P Q : ℝ[X], P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q ≠ 0 ∧
      ∀ x : Icc a b, Tendsto (fun k ↦ (p (φ k)).eval (x : ℝ)) atTop (𝓝 (P.eval (x : ℝ))) ∧
        Tendsto (fun k ↦ (q (φ k)).eval (x : ℝ)) atTop (𝓝 (Q.eval (x : ℝ))) := by
  -- Bolzano–Weierstrass in the finite-dimensional space `polyDegLE a b m × polyDegLE a b n`.
  let u : ℕ → polyDegLE a b m × polyDegLE a b n := fun k ↦
    (⟨_, toContinuousMapOn_mem_polyDegLE (hp k)⟩, ⟨_, toContinuousMapOn_mem_polyDegLE (hq k)⟩)
  have hu : ∀ k, u k ∈ closedBall 0 (max M 1) := fun k ↦ by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le_max (hpM k) (hq₁ k).le
  obtain ⟨⟨U, V⟩, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hu
  obtain ⟨P, hP, hPU⟩ := mem_polyDegLE.mp U.property
  obtain ⟨Q, hQ, hQV⟩ := mem_polyDegLE.mp V.property
  have hV : ‖(V : C(Icc a b, ℝ))‖ = 1 := by
    refine tendsto_nhds_unique ((continuous_norm.comp (continuous_subtypeVal.comp
      continuous_snd)).continuousAt.tendsto.comp hlim) ?_
    simp [u, Function.comp_def, hq₁]
  refine ⟨φ, hφ, P, Q, hP, hQ, ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro rfl
    have h0 : (0 : ℝ[X]).toContinuousMapOn (Icc a b) = 0 := by
      ext
      simp
    simp [← hQV, h0] at hV
  · have := ((continuous_eval_const x).comp (continuous_subtypeVal.comp
      continuous_fst)).continuousAt.tendsto.comp hlim
    simpa [u, Function.comp_def, ← hPU] using this
  · have := ((continuous_eval_const x).comp (continuous_subtypeVal.comp
      continuous_snd)).continuousAt.tendsto.comp hlim
    simpa [u, Function.comp_def, ← hQV] using this

/-- Let `P` and `Q ≠ 0` be polynomials of degrees at most `m` and `n` with `|P| ≤ M |Q|` on
`[a, b]`, `a < b`. If `f` is within `E` of `P / Q` at the points of `[a, b]` where `Q` does not
vanish, then some rational function of type `(m, n)` without poles on `[a, b]` is within `E` of `f`
on all of `[a, b]`. -/
private theorem exists_mem_rationalSet_norm_sub_le (hab : a < b) (f : C(Icc a b, ℝ)) {P Q : ℝ[X]}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) (hQ₀ : Q ≠ 0) {M : ℝ}
    (hPQ : ∀ x ∈ Icc a b, |P.eval x| ≤ M * |Q.eval x|) {E : ℝ} (hE : 0 ≤ E)
    (hf : ∀ x : Icc a b, Q.eval (x : ℝ) ≠ 0 → |f x - P.eval (x : ℝ) / Q.eval (x : ℝ)| ≤ E) :
    ∃ g ∈ rationalSet a b m n, ‖f - g‖ ≤ E := by
  set r := algebraMap ℝ[X] (RatFunc ℝ) P / algebraMap ℝ[X] (RatFunc ℝ) Q
  have hr : IsRationalOn a b m n r := isRationalOn_div_of_forall_abs_eval_le hab hP hQ hPQ
  let G : C(Icc a b, ℝ) := ⟨fun x ↦ r.num.eval (x : ℝ) / r.denom.eval (x : ℝ),
    (by fun_prop : Continuous _).div (by fun_prop) fun x ↦
      (isRationalOn_iff.mp hr).2.2 x x.property⟩
  refine ⟨G, mem_rationalSet.mpr ⟨r, hr, fun _ ↦ rfl⟩, (ContinuousMap.norm_le _ hE).mpr fun x ↦ ?_⟩
  -- Off the zeros of `Q`, `G = P / Q`; the bound extends to the zeros by continuity.
  refine le_of_forall_eval_ne_zero_le hab hQ₀ (u := fun x ↦ |f x - G x|) (by fun_prop)
    continuous_const (fun x hx ↦ ?_) x
  have hGx : G x = P.eval (x : ℝ) / Q.eval (x : ℝ) := by
    simp only [G, ContinuousMap.coe_mk]
    rw [← RatFunc.eval_id_eq_div, RingHom.eval_algebraMap_div_algebraMap _ (by simpa using hx),
      eval₂_id, eval₂_id]
  simpa [hGx] using hf x hx

/-- **Existence of a best rational approximation**, for `a < b`. -/
private theorem exists_norm_sub_eq_infDist_rationalSet_of_lt (hab : a < b) (f : C(Icc a b, ℝ)) :
    ∃ g ∈ rationalSet a b m n, ‖f - g‖ = infDist f (rationalSet a b m n) := by
  set E := infDist f (rationalSet a b m n)
  -- A minimizing sequence `p k / q k`, with `‖q k‖ = 1` on `[a, b]`.
  have hseq : ∀ k : ℕ, ∃ p q : ℝ[X], p.natDegree ≤ m ∧ q.natDegree ≤ n ∧
      (∀ x ∈ Icc a b, q.eval x ≠ 0) ∧ ‖q.toContinuousMapOn (Icc a b)‖ = 1 ∧
      ∀ x : Icc a b, |f x - p.eval (x : ℝ) / q.eval (x : ℝ)| < E + 1 / (k + 1) := fun k ↦ by
    obtain ⟨g, hg, hfg⟩ := (infDist_lt_iff rationalSet_nonempty).mp
      (lt_add_of_pos_right E (Nat.one_div_pos_of_nat (n := k)))
    obtain ⟨p, q, hp, hq, hq₀, hq₁, hgpq⟩ := exists_eq_div_norm_eq_one hab hg
    refine ⟨p, q, hp, hq, hq₀, hq₁, fun x ↦ ?_⟩
    rw [← hgpq, dist_eq_norm] at *
    exact ((f - g).norm_coe_le_norm x).trans_lt hfg
  choose p q hp hq hq₀ hq₁ hfpq using hseq
  -- The numerators are bounded by `M` times the denominators.
  set M := ‖f‖ + E + 1
  have hM : 0 ≤ M := by linarith [norm_nonneg f, (infDist_nonneg : 0 ≤ E)]
  have hpq : ∀ k (x : Icc a b), |(p k).eval (x : ℝ)| ≤ M * |(q k).eval (x : ℝ)| := fun k x ↦ by
    have hqx : (q k).eval (x : ℝ) ≠ 0 := hq₀ k x x.property
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    have : |(p k).eval (x : ℝ) / (q k).eval (x : ℝ)| ≤ M := by
      have := abs_sub_abs_le_abs_sub ((p k).eval (x : ℝ) / (q k).eval (x : ℝ)) (f x)
      rw [abs_sub_comm] at this
      linarith [hfpq k x, f.norm_coe_le_norm x, Real.norm_eq_abs (f x)]
    rwa [abs_div, div_le_iff₀ (abs_pos.mpr hqx)] at this
  have hpM : ∀ k, ‖(p k).toContinuousMapOn (Icc a b)‖ ≤ M := fun k ↦
    (ContinuousMap.norm_le _ hM).mpr fun x ↦ by
      have := (q k).toContinuousMapOn (Icc a b) |>.norm_coe_le_norm x
      rw [hq₁ k, Real.norm_eq_abs] at this
      simpa using (hpq k x).trans (mul_le_of_le_one_right hM this)
  -- A subsequence converges to `P / Q`, which is pole-free.
  obtain ⟨φ, hφ, P, Q, hP, hQ, hQ₀, hlim⟩ := exists_strictMono_tendsto_eval hp hq hpM hq₁
  have hPQ : ∀ x ∈ Icc a b, |P.eval x| ≤ M * |Q.eval x| := fun x hx ↦
    le_of_tendsto_of_tendsto' (hlim ⟨x, hx⟩).1.abs ((hlim ⟨x, hx⟩).2.abs.const_mul M)
      fun k ↦ hpq (φ k) ⟨x, hx⟩
  have hE : Tendsto (fun k ↦ E + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 E) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add E
  obtain ⟨g, hg, hfg⟩ := exists_mem_rationalSet_norm_sub_le hab f hP hQ hQ₀ hPQ infDist_nonneg
    fun x hx ↦ le_of_tendsto_of_tendsto' (((hlim x).1.div (hlim x).2 hx).const_sub (f x)).abs hE
      fun k ↦ (hfpq (φ k) x).le
  exact ⟨g, hg, hfg.antisymm (by simpa [dist_eq_norm] using infDist_le_dist_of_mem (x := f) hg)⟩

/-- **Existence of a best rational approximation.** Every continuous function `f` on `[a, b]` has a
best uniform approximation by real rational functions of type `(m, n)` without poles on `[a, b]`:
some `g ∈ rationalSet a b m n` has `‖f - g‖ = E_{mn}(f)`. -/
theorem exists_norm_sub_eq_infDist_rationalSet (f : C(Icc a b, ℝ)) :
    ∃ g ∈ rationalSet a b m n, ‖f - g‖ = infDist f (rationalSet a b m n) := by
  rcases lt_or_ge a b with hab | hba
  · exact exists_norm_sub_eq_infDist_rationalSet_of_lt hab f
  -- If `b ≤ a`, then `f` is constant, a polynomial of degree `0`.
  obtain ⟨p, hp, hfp⟩ := exists_norm_sub_eq_bestApproxError (n := 0) f
  rw [bestApproxError_eq_zero_of_le hba, norm_sub_eq_zero_iff] at hfp
  have hf : f ∈ rationalSet a b m n :=
    hfp ▸ polyDegLE_subset_rationalSet (toContinuousMapOn_mem_polyDegLE (hp.trans m.zero_le))
  exact ⟨f, hf, by rw [sub_self, norm_zero, infDist_zero_of_mem hf]⟩

/-- The rational functions of type `(m, n)` without poles on `[a, b]` form a closed subset of
`C(Set.Icc a b, ℝ)`. -/
theorem isClosed_rationalSet : IsClosed (rationalSet a b m n) := by
  refine isClosed_iff_clusterPt.mpr fun f hf ↦ ?_
  obtain ⟨g, hg, hfg⟩ := exists_norm_sub_eq_infDist_rationalSet (m := m) (n := n) f
  rw [infDist_zero_of_mem_closure (mem_closure_iff_clusterPt.mpr hf), norm_sub_eq_zero_iff] at hfg
  exact hfg ▸ hg

end TauCeti
