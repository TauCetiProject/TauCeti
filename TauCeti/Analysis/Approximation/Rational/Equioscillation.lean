/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import TauCeti.Analysis.Approximation.HaarSpace.Alternation
public import TauCeti.Analysis.Approximation.Rational.Basic
public import TauCeti.FieldTheory.RatFunc.Defect
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Instances.Sign
import TauCeti.Analysis.Approximation.HaarSpace.Mul
import TauCeti.Analysis.Approximation.Rational.ValleePoussin
import TauCeti.Analysis.Calculus.TangentCone.NearestPoint
import TauCeti.LinearAlgebra.Lagrange.Alternation

/-!
# Equioscillation of best rational approximations

Let `f` be a continuous function on `[a, b]`, and `r` a rational function of type `(m, n)` without
poles on `[a, b]`, of defect `d` in `R_{mn}` (`RatFunc.rationalDefect`), inducing the continuous
function `g`.

## Main results

* `TauCeti.norm_sub_eq_infDist_rationalSet_iff`: for `a < b`, `g` is a best uniform approximation of
  `f` by rational functions of type `(m, n)` without poles on `[a, b]` if and only if `f - g`
  equioscillates between `m + n + 2 - d` extreme points.
* `TauCeti.eq_of_norm_sub_eq_infDist_rationalSet`: there is at most one best uniform approximation
  of `f` by such functions. If `b ≤ a`, then `f` is itself such a function
  (`TauCeti.infDist_rationalSet_eq_zero_of_le`).

Existence of a best approximation is not proved here.

## Implementation notes

The sufficiency of equioscillation is de la Vallée Poussin's bound
(`TauCeti.le_infDist_rationalSet_of_alternating`). For its necessity, let `r = p₀ / q₀` in lowest
terms. The derivatives at `t = 0` of the curves `(p₀ + t p) / (q₀ + t q)` are `(p q₀ - p₀ q) / q₀²`
(`TauCeti.mem_posTangentConeAt_rationalSet`). The numerators run through all polynomials of degree
at most `m + n - d` (`RatFunc.exists_mul_denom_sub_num_mul_eq`), so these derivatives form a Haar
space of dimension `m + n + 1 - d`. If `g` is a best approximation of `f`, then `0` is a best
approximation of `f - g` from this space, and the alternation theorem in a Haar space applies.

If `h = p / q` is a second best approximation, then `h - g` has weakly alternating signs at the
`m + n + 2 - d` extreme points of `f - g`, and so has `p q₀ - p₀ q`, a polynomial of degree at most
`m + n - d`, which is therefore zero.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 24,
  Theorem 24.1.
* D. Braess, *Nonlinear Approximation Theory*, Springer, 1986, Chapter V, §2.
-/

public section

open Filter Metric Polynomial RatFunc Set Topology

namespace TauCeti

variable {a b : ℝ} {m n : ℕ} {f g : C(Icc a b, ℝ)} {r : RatFunc ℝ}

/-- **Tangent vectors of the rational functions.** Let `r = p₀ / q₀` be of type `(m, n)` without
poles on `[a, b]` and `g` the function it induces. For polynomials `p`, `q` of degrees at most `m`
and `n`, the function `(p q₀ - p₀ q) / q₀²` belongs to the positive tangent cone at `g` of the
rational functions of type `(m, n)` without poles. -/
theorem mem_posTangentConeAt_rationalSet (hr : IsRationalOn a b m n r)
    (hg : ∀ x : Icc a b, g x = r.num.eval (x : ℝ) / r.denom.eval (x : ℝ)) {p q : ℝ[X]}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) {w : C(Icc a b, ℝ)}
    (hw : ∀ x : Icc a b, w x =
      (p * r.denom - r.num * q).eval (x : ℝ) / r.denom.eval (x : ℝ) ^ 2) :
    w ∈ posTangentConeAt (rationalSet a b m n) g := by
  obtain ⟨hnum, hden, hden₀⟩ := isRationalOn_iff.1 hr
  let u : C(Icc a b, ℝ) := ⟨fun x ↦ q.eval (x : ℝ) / r.denom.eval (x : ℝ),
    (by fun_prop : Continuous fun x : Icc a b ↦ q.eval (x : ℝ)).div₀ (by fun_prop)
      fun x ↦ hden₀ x x.property⟩
  have hu (x : Icc a b) : u x = q.eval (x : ℝ) / r.denom.eval (x : ℝ) := by simp [u]
  -- The curve is `g + t • φ t` with `φ t = w / (1 + t u) → w`.
  let φ : ℝ → C(Icc a b, ℝ) := fun t ↦ w * Ring.inverse (1 + t • u)
  have hlin : Tendsto (fun t : ℝ ↦ 1 + t • u) (𝓝[>] 0) (𝓝 (1 : C(Icc a b, ℝ))) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ 1 + t • u).tendsto' 0 1 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hφ : Tendsto φ (𝓝[>] 0) (𝓝 w) := by
    simpa [φ] using ((NormedRing.inverse_continuousAt
      (1 : C(Icc a b, ℝ)ˣ)).tendsto.comp hlin).const_mul w
  refine mem_tangentConeAt_of_seq (𝓝[>] 0) (fun t : ℝ ↦ t⁻¹.toNNReal) (fun t ↦ t • φ t) ?_ ?_ ?_
  · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) _).smul hφ
  · filter_upwards [hlin.eventually (Units.isOpen.mem_nhds isUnit_one)] with t ht
    have hone (x : Icc a b) : (1 + t * u x) * Ring.inverse (1 + t • u) x = 1 := by
      simpa using DFunLike.congr_fun (Ring.mul_inverse_cancel _ ht) x
    have hunit (x : Icc a b) : 1 + t * u x ≠ 0 := left_ne_zero_of_mul_eq_one (hone x)
    have hinv (x : Icc a b) : Ring.inverse (1 + t • u) x = (1 + t * u x)⁻¹ :=
      eq_inv_of_mul_eq_one_right (hone x)
    have hden' (x : Icc a b) : (r.denom + C t * q).eval (x : ℝ) =
        r.denom.eval (x : ℝ) * (1 + t * u x) := by
      have := hden₀ x x.property
      rw [hu, eval_add, eval_mul, eval_C]
      field_simp
    refine mem_rationalSet_iff_exists_polynomial.2 ⟨r.num + C t * p, r.denom + C t * q,
      natDegree_add_le_of_degree_le hnum ((natDegree_C_mul_le _ _).trans hp),
      natDegree_add_le_of_degree_le hden ((natDegree_C_mul_le _ _).trans hq), fun x hx ↦ ?_,
      fun x ↦ ?_⟩
    · rw [hden' ⟨x, hx⟩]
      exact mul_ne_zero (hden₀ x hx) (hunit ⟨x, hx⟩)
    · have hUne := hunit x
      have hdU := hden' x
      rw [add_apply, smul_apply, mul_apply, hinv, hw, hg,
        hdU, smul_eq_mul]
      rw [eval_add, eval_mul, eval_C] at hdU
      generalize 1 + t * u x = U at hUne hdU ⊢
      have := hden₀ x x.property
      simp only [eval_add, eval_sub, eval_mul, eval_C]
      field_simp
      linear_combination -r.num.eval (x : ℝ) * hdU
  · refine hφ.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 ht'.le), inv_smul_smul₀ ht'.ne']

/-- **Necessity of equioscillation.** Let `a < b`, let `r` be a rational function of type `(m, n)`
without poles on `[a, b]`, of defect `d` in `R_{mn}`, and let the function `g` it induces be a best
uniform approximation of `f` by such functions. Then `f - g` equioscillates between `m + n + 2 - d`
extreme points. -/
theorem equioscillates_of_norm_sub_eq_infDist_rationalSet (hab : a < b)
    (hr : IsRationalOn a b m n r)
    (hg : ∀ x : Icc a b, g x = r.num.eval (x : ℝ) / r.denom.eval (x : ℝ))
    (h : ‖f - g‖ = infDist f (rationalSet a b m n)) :
    Equioscillates (f - g) (m + n + 2 - rationalDefect m n r) := by
  obtain ⟨hnum, hden, hden₀⟩ := isRationalOn_iff.1 hr
  let v : C(Icc a b, ℝ) := ⟨fun x ↦ (r.denom.eval (x : ℝ) ^ 2)⁻¹,
    (by fun_prop : Continuous fun x : Icc a b ↦ r.denom.eval (x : ℝ) ^ 2).inv₀
      fun x ↦ pow_ne_zero 2 (hden₀ x x.property)⟩
  have hv (x : Icc a b) : v x = (r.denom.eval (x : ℝ) ^ 2)⁻¹ := by simp [v]
  set N := m + n - rationalDefect m n r
  have hV := (isHaarSpace_polyDegLE (a := a) (b := b) (n := N)).map_mulLeft (h := v)
    fun x ↦ by rw [hv]; exact inv_ne_zero (pow_ne_zero 2 (hden₀ x x.property))
  set V := (polyDegLE a b N).map (LinearMap.mulLeft ℝ v)
  -- `0` is a best approximation of `f - g` from the space `V` of tangent vectors.
  have hle (w) (hw : w ∈ V) : ‖f - g‖ ≤ ‖f - g - w‖ := by
    obtain ⟨_, hs, rfl⟩ := Submodule.mem_map.1 hw
    obtain ⟨s, hsN, rfl⟩ := mem_polyDegLE.1 hs
    obtain ⟨p, q, hp, hq, hpq⟩ := exists_mul_denom_sub_num_mul_eq hnum hden hsN
    refine norm_sub_le_norm_sub_sub_of_mem_posTangentConeAt
      (fun u hu ↦ h.trans_le ((infDist_le_dist_of_mem hu).trans_eq (dist_eq_norm _ _)))
      (mem_posTangentConeAt_rationalSet hr hg hp hq fun x ↦ ?_)
    rw [hpq, LinearMap.mulLeft_apply, mul_apply, hv, div_eq_inv_mul]
    simp
  have h0 : ‖f - g - 0‖ = infDist (f - g) (V : Set C(Icc a b, ℝ)) := by
    refine le_antisymm ((le_infDist ⟨0, V.zero_mem⟩).2 fun w hw ↦ ?_)
      ((infDist_le_dist_of_mem V.zero_mem).trans_eq (dist_eq_norm _ _))
    rw [sub_zero, dist_eq_norm]
    exact hle w hw
  have := equioscillates_of_norm_sub_eq_infDist hab hV V.zero_mem h0
  have hd := rationalDefect_le m n r
  rwa [sub_zero, show N + 2 = m + n + 2 - rationalDefect m n r by omega] at this

/-- **Characterization of best rational approximation by equioscillation.** Let `a < b`, let `r` be
a rational function of type `(m, n)` without poles on `[a, b]`, of defect `d` in `R_{mn}`, and `g`
the function it induces. Then `g` is a best uniform approximation of `f` by such functions if and
only if `f - g` equioscillates between `m + n + 2 - d` extreme points. -/
theorem norm_sub_eq_infDist_rationalSet_iff (hab : a < b) (m n : ℕ) (f : C(Icc a b, ℝ))
    {r : RatFunc ℝ} (hr : IsRationalOn a b m n r) {g : C(Icc a b, ℝ)}
    (hg : ∀ x : Icc a b, g x = r.num.eval (x : ℝ) / r.denom.eval (x : ℝ)) :
    ‖f - g‖ = infDist f (rationalSet a b m n) ↔
      Equioscillates (f - g) (m + n + 2 - rationalDefect m n r) := by
  refine ⟨equioscillates_of_norm_sub_eq_infDist_rationalSet hab hr hg, fun h ↦ ?_⟩
  refine le_antisymm ?_ ((infDist_le_dist_of_mem (mem_rationalSet.2 ⟨r, hr, hg⟩)).trans_eq
    (dist_eq_norm f g))
  rcases eq_or_ne (f - g) 0 with h0 | h0
  · rw [h0, norm_zero]
    exact infDist_nonneg
  have hd := rationalDefect_le m n r
  rw [show m + n + 2 - rationalDefect m n r = m + n + 1 - rationalDefect m n r + 1 by omega] at h
  obtain ⟨x, hx, habs, hneg⟩ := h.exists_abs_apply_eq_norm_and_mul_apply_neg h0
  exact le_infDist_rationalSet_of_alternating f hr hg le_rfl x hx.monotone (fun i ↦ (hneg i).le)
    fun i ↦ (habs i).ge

/-- On an interval `[a, b]` with `b ≤ a`, which has at most one point, every function is at distance
zero from the rational functions of type `(m, n)`. -/
theorem infDist_rationalSet_eq_zero_of_le (hba : b ≤ a) (f : C(Icc a b, ℝ)) :
    infDist f (rationalSet a b m n) = 0 :=
  le_antisymm ((infDist_le_infDist_of_subset polyDegLE_subset_rationalSet
    ⟨0, (polyDegLE a b m).zero_mem⟩).trans_eq
      ((bestApproxError_def f).symm.trans (bestApproxError_eq_zero_of_le hba f))) infDist_nonneg

/-- If `f - g` takes the value `ε ‖f - g‖`, `|ε| = 1`, at `x`, and `h` is at least as close to `f`
as `g`, then `h - g` has the sign of `ε` or vanishes at `x`. -/
private theorem mul_sub_apply_nonneg {h : C(Icc a b, ℝ)} {ε : ℝ} (hε : |ε| = 1) {x : Icc a b}
    (hx : (f - g) x = ε * ‖f - g‖) (hh : ‖f - h‖ ≤ ‖f - g‖) : 0 ≤ ε * (h - g) x := by
  have hε₂ : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
  have hle : ε * (f - h) x ≤ ‖f - g‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hε, one_mul]
    exact ((f - h).norm_coe_le_norm x).trans hh
  have hgh : (h - g) x = (f - g) x - (f - h) x := by simp
  rw [hgh, hx]
  linear_combination hle - ‖f - g‖ * hε₂

/-- **Uniqueness of best rational approximation.** A continuous function on `[a, b]` has at most one
best uniform approximation by rational functions of type `(m, n)` without poles on `[a, b]`. -/
theorem eq_of_norm_sub_eq_infDist_rationalSet {h : C(Icc a b, ℝ)}
    (hgS : g ∈ rationalSet a b m n) (hg : ‖f - g‖ = infDist f (rationalSet a b m n))
    (hhS : h ∈ rationalSet a b m n) (hh : ‖f - h‖ = infDist f (rationalSet a b m n)) :
    g = h := by
  rcases le_or_gt b a with hba | hab
  · rw [infDist_rationalSet_eq_zero_of_le hba, norm_eq_zero, sub_eq_zero] at hg hh
    exact hg.symm.trans hh
  obtain ⟨r, hr, hgr⟩ := mem_rationalSet.1 hgS
  obtain ⟨p, q, hp, hq, hq₀, hpq⟩ := mem_rationalSet_iff_exists_polynomial.1 hhS
  obtain ⟨hnum, hden, hden₀⟩ := isRationalOn_iff.1 hr
  obtain ⟨x, hx, σ, hσ, hval⟩ := equioscillates_iff.1
    (equioscillates_of_norm_sub_eq_infDist_rationalSet hab hr hgr hg)
  -- `q q₀` has a constant sign `τ` on `[a, b]`.
  obtain ⟨τ, hτ₀, hτ⟩ : ∃ τ : ℝ, τ ≠ 0 ∧
      ∀ y ∈ Icc a b, 0 < τ * (q.eval y * r.denom.eval y) := by
    have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
    have hne (y) (hy : y ∈ Icc a b) : q.eval y * r.denom.eval y ≠ 0 :=
      mul_ne_zero (hq₀ y hy) (hden₀ y hy)
    refine ⟨q.eval a * r.denom.eval a, hne a ha, fun y hy ↦ ?_⟩
    have hs := isPreconnected_Icc.sign_eq_of_continuousOn (by fun_prop) hne ha hy
    rw [← sign_eq_one_iff, sign_mul, hs, ← sign_mul, sign_eq_one_iff]
    exact mul_self_pos.2 (hne y hy)
  have hdiff (y : Icc a b) : (p * r.denom - r.num * q).eval (y : ℝ) =
      (h - g) y * (q.eval (y : ℝ) * r.denom.eval (y : ℝ)) := by
    have h1 := hq₀ y y.property
    have h2 := hden₀ y y.property
    rw [sub_apply, hpq, hgr, eval_sub, eval_mul, eval_mul]
    field_simp
  -- `σ τ (p q₀ - p₀ q)` alternates weakly in sign at the extreme points `xᵢ` of `f - g`.
  have hzero : C (σ * τ) * (p * r.denom - r.num * q) = 0 := by
    refine eq_zero_of_forall_neg_one_pow_mul_eval_nonneg ?_
      (x := fun i ↦ (x i : ℝ)) (fun i j hij ↦ hx hij) fun i ↦ ?_
    · have := (natDegree_C_mul_le (σ * τ) _).trans
        (natDegree_mul_denom_sub_num_mul_le hnum hden hp hq)
      have := rationalDefect_le m n r
      omega
    · have hsign : 0 ≤ (-1) ^ (i : ℕ) * σ * (h - g) (x i) :=
        mul_sub_apply_nonneg (by rcases hσ with rfl | rfl <;> simp) (by rw [hval, mul_comm σ])
          (hh.trans hg.symm).le
      rw [eval_mul, eval_C, hdiff]
      calc 0 ≤ (-1) ^ (i : ℕ) * σ * (h - g) (x i) *
            (τ * (q.eval (x i : ℝ) * r.denom.eval (x i : ℝ))) :=
          mul_nonneg hsign (hτ _ (x i).property).le
        _ = _ := by ring
  have hσ₀ : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hS : p * r.denom - r.num * q = 0 :=
    (mul_eq_zero.1 hzero).resolve_left (C_ne_zero.2 (mul_ne_zero hσ₀ hτ₀))
  refine ContinuousMap.ext fun y ↦ ?_
  have hy := hdiff y
  rw [hS, eval_zero, eq_comm, mul_eq_zero, sub_apply, sub_eq_zero] at hy
  exact (hy.resolve_right (mul_ne_zero (hq₀ y y.property) (hden₀ y y.property))).symm

end TauCeti
