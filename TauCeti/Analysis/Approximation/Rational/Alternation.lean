/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.HaarSpace.Alternation
public import TauCeti.Analysis.Approximation.Rational.Basic
public import TauCeti.FieldTheory.RatFunc.Defect
import TauCeti.Analysis.Approximation.BestUniformApproximation
import TauCeti.Analysis.Approximation.Rational.Existence
import TauCeti.Analysis.Approximation.Rational.ValleePoussin
import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.Topology.Order.IntermediateValue

/-!
# The alternation theorem for best rational approximation

Let `r` be a real rational function of type `(m, n)` without poles on `[a, b]`, `a < b`, let `d`
be its defect in `R_{mn}` (`RatFunc.rationalDefect`) and let `g` be the continuous function it
induces on `[a, b]`. Then `g` is a best uniform approximation of `f ∈ C([a, b], ℝ)` by rational
functions of type `(m, n)` exactly when `f - g` equioscillates between `m + n + 2 - d` extreme
points (`TauCeti.Equioscillates`). The best approximation is unique.

## Main statements

* `TauCeti.exists_mem_rationalSet_norm_sub_lt`: if a polynomial of degree at most `m + n - d` has
  the sign of `f - g` at every extremal point of `f - g`, some rational function of type `(m, n)`
  approximates `f` strictly better than `g`.
* `TauCeti.equioscillates_of_norm_sub_eq_infDist_rationalSet`: the best approximation
  equioscillates between `m + n + 2 - d` extreme points.
* `TauCeti.norm_sub_eq_infDist_rationalSet_of_equioscillates`: conversely, equioscillation between
  `m + n + 2 - d` extreme points makes `g` a best approximation.
* `TauCeti.norm_sub_eq_infDist_rationalSet_iff`: **the alternation theorem with defect**.
* `TauCeti.eq_of_norm_sub_eq_infDist_rationalSet`: **uniqueness** of the best rational
  approximation of type `(m, n)` on `[a, b]`.
* `TauCeti.existsUnique_norm_sub_eq_infDist_rationalSet`: **existence and uniqueness**.

## Implementation notes

Write `r = p / q` in lowest terms. The rational functions `(p + ε u) / (q + ε v)`, with `u` and `v`
of degrees at most `m` and `n`, differ from `r` by `ε w / (q (q + ε v))`, `w = u q - p v`, and the
polynomials `u q - p v` are exactly those of degree at most `m + n - d`
(`RatFunc.exists_mul_denom_sub_num_mul_eq`). For small `ε` the weight `1 / (q (q + ε v))` is
squeezed between two positive constants, so if `w` has the sign of `f - g` at the extremal points,
the reweighted perturbation estimate
`ContinuousMap.exists_pos_forall_norm_sub_smul_lt_norm_of_inner_pos` improves on `g`. If `g` is
best, no such `w` exists; by Kolmogorov's criterion
(`TauCeti.norm_sub_eq_infDist_iff_forall_exists_mul_nonpos`), `0` is then a best approximation of
`f - g` by the polynomials of degree at most `m + n - d`, and the alternation theorem in that Haar
space (`TauCeti.equioscillates_of_norm_sub_eq_infDist`) gives the `m + n + 2 - d` extreme points.
Sufficiency is de la Vallée Poussin's bound `TauCeti.le_infDist_rationalSet_of_alternating`.

For uniqueness, write two best approximations as `p₁ / q₁` and `p₂ / q₂` with `q₁, q₂ > 0` on
`[a, b]`. Their mediant `(p₁ + p₂) / (q₁ + q₂)` is a convex combination of them with positive
weights, so it is a best approximation too; at its `m + n + 2 - d'` extreme points both errors
must equal its error, and uniqueness of rational interpolation
(`TauCeti.IsRationalOn.eq_of_apply_eq`) identifies both with the mediant.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 24,
  Theorem 24.1.
* D. Braess, *Nonlinear Approximation Theory*, Springer, 1986, Chapter V, §2 (the characterization
  and uniqueness theorems for rational approximation).
* E. W. Cheney, *Introduction to Approximation Theory*, McGraw–Hill, 1966, Chapter 5, §2.
-/

public section

open Metric Polynomial RatFunc Set

namespace TauCeti

variable {a b : ℝ} {m n : ℕ}

/-- A rational function of type `(m, n)` without poles on `[a, b]` is a quotient `p / q` of
polynomials of degrees at most `m` and `n` with `q` positive on `[a, b]`. -/
theorem exists_eq_div_forall_eval_pos_of_mem_rationalSet {g : C(Icc a b, ℝ)}
    (hg : g ∈ rationalSet a b m n) :
    ∃ p q : ℝ[X], p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ (∀ x ∈ Icc a b, 0 < q.eval x) ∧
      ∀ x : Icc a b, g x = p.eval (x : ℝ) / q.eval (x : ℝ) := by
  rcases lt_or_ge b a with hba | hab
  · -- `[a, b]` is empty.
    have hx (x : ℝ) (hx : x ∈ Icc a b) : False := (hx.1.trans hx.2).not_gt hba
    exact ⟨0, 1, by simp, by simp, fun x h ↦ (hx x h).elim, fun x ↦ (hx x x.property).elim⟩
  obtain ⟨p, q, hp, hq, hq₀, hpq⟩ := mem_rationalSet_iff_exists_polynomial.1 hg
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  -- Having no zero on `[a, b]`, `q` has the sign of `q a` there.
  have hpos (x : ℝ) (hx : x ∈ Icc a b) : 0 < q.eval a * q.eval x := by
    by_contra! h
    obtain ⟨z, -, hz⟩ := (q.continuous.comp continuous_subtypeVal :
      Continuous fun y : Icc a b ↦ q.eval (y : ℝ)).exists_mem_Icc_eq_zero_of_mul_nonpos
      (show (⟨a, ha⟩ : Icc a b) ≤ ⟨x, hx⟩ from hx.1) h
    exact hq₀ z z.property hz
  refine ⟨C (q.eval a) * p, C (q.eval a) * q, (natDegree_C_mul_le _ _).trans hp,
    (natDegree_C_mul_le _ _).trans hq, fun x hx ↦ by simpa using hpos x hx, fun x ↦ ?_⟩
  rw [hpq x, eval_mul, eval_mul, eval_C, mul_div_mul_left _ _ (hq₀ a ha)]

/-- If `μ ≤ |q| ≤ Q` and `|t| ≤ |q| / 2`, then `q + t ≠ 0` and `1 / (q (q + t))` lies between
`1 / (2 Q ^ 2)` and `2 / μ ^ 2`. -/
private theorem inv_mul_add_mem_Icc {q t μ Q : ℝ} (hμ : 0 < μ) (hμq : μ ≤ |q|) (hqQ : |q| ≤ Q)
    (ht : |t| ≤ |q| / 2) :
    q + t ≠ 0 ∧ (q * (q + t))⁻¹ ∈ Icc (1 / (2 * Q ^ 2)) (2 / μ ^ 2) := by
  have hqt : |q * t| ≤ q ^ 2 / 2 := by
    rw [abs_mul, ← sq_abs q]
    nlinarith [abs_nonneg q]
  have hsq : μ ^ 2 ≤ q ^ 2 := by rw [← sq_abs q]; gcongr
  have hsqQ : q ^ 2 ≤ Q ^ 2 := by rw [← sq_abs q]; gcongr
  have hlo : μ ^ 2 / 2 ≤ q * (q + t) := by nlinarith [neg_abs_le (q * t)]
  have hhi : q * (q + t) ≤ 2 * Q ^ 2 := by nlinarith [le_abs_self (q * t)]
  have hpos : 0 < q * (q + t) := (by positivity : (0 : ℝ) < μ ^ 2 / 2).trans_le hlo
  refine ⟨right_ne_zero_of_mul hpos.ne', ?_, ?_⟩
  · rw [one_div]
    exact inv_anti₀ hpos hhi
  · rw [← inv_div]
    exact inv_anti₀ (by positivity) hlo

/-- Let `q` have no zero on `[a, b]`, `a ≤ b`. For every polynomial `v` there are bounds
`0 < α ≤ β` and `ε₁ > 0` such that for `0 < ε ≤ ε₁`, the perturbed denominator `q + ε v` has no zero
on `[a, b]` and the weight `1 / (q (q + ε v))` lies in `[α, β]` there. -/
private theorem exists_forall_inv_mul_eval_add_mem_Icc (hab : a ≤ b) {q : ℝ[X]}
    (hq : ∀ x ∈ Icc a b, q.eval x ≠ 0) (v : ℝ[X]) :
    ∃ α : ℝ, 0 < α ∧ ∃ β ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε ∈ Ioc 0 ε₁, ∀ x ∈ Icc a b,
      (q + C ε * v).eval x ≠ 0 ∧ (q.eval x * (q + C ε * v).eval x)⁻¹ ∈ Icc α β := by
  have : Nonempty (Icc a b) := (nonempty_Icc.2 hab).to_subtype
  -- On `[a, b]`, `μ ≤ |q| ≤ Q` and `|v| ≤ V`.
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (f := fun x : Icc a b ↦ |q.eval (x : ℝ)|) (by fun_prop)
  set μ := |q.eval (x₀ : ℝ)|
  set Q := ‖q.toContinuousMapOn (Icc a b)‖
  set V := ‖v.toContinuousMapOn (Icc a b)‖
  have hμ : 0 < μ := abs_pos.2 (hq _ x₀.property)
  have hμq (x : ℝ) (hx : x ∈ Icc a b) : μ ≤ |q.eval x| := hx₀ (mem_univ ⟨x, hx⟩)
  have hqQ (x : ℝ) (hx : x ∈ Icc a b) : |q.eval x| ≤ Q := by
    simpa using (q.toContinuousMapOn (Icc a b)).norm_coe_le_norm ⟨x, hx⟩
  have hvV (x : ℝ) (hx : x ∈ Icc a b) : |v.eval x| ≤ V := by
    simpa using (v.toContinuousMapOn (Icc a b)).norm_coe_le_norm ⟨x, hx⟩
  have hQ : 0 < Q := hμ.trans_le (hqQ _ x₀.property)
  have hV : 0 ≤ V := norm_nonneg _
  refine ⟨1 / (2 * Q ^ 2), one_div_pos.2 (mul_pos two_pos (pow_pos hQ 2)), 2 / μ ^ 2,
    μ / (2 * (V + 1)), by positivity, fun ε ⟨hε, hεε₁⟩ x hx ↦ ?_⟩
  -- The perturbation `ε v` of the denominator is at most `|q| / 2`.
  have hsmall : |ε * v.eval x| ≤ |q.eval x| / 2 := by
    rw [abs_mul, abs_of_pos hε]
    calc ε * |v.eval x| ≤ μ / (2 * (V + 1)) * (V + 1) := by
          gcongr
          linarith [hvV x hx]
      _ = μ / 2 := by field_simp
      _ ≤ |q.eval x| / 2 := by linarith [hμq x hx]
  simpa using inv_mul_add_mem_Icc hμ (hμq x hx) (hqQ x hx) hsmall

/-- **Local improvement of a rational approximation.** Let `r` be a rational function of type
`(m, n)` without poles on `[a, b]`, `a ≤ b`, with defect `d` in `R_{mn}`, and let `g` be the
function it induces on `[a, b]`. If a polynomial `w` of degree at most `m + n - d` has the sign of
`f - g` at every extremal point of `f - g`, then some rational function of type `(m, n)` without
poles on `[a, b]` approximates `f` strictly better than `g`. -/
theorem exists_mem_rationalSet_norm_sub_lt (hab : a ≤ b) (f : C(Icc a b, ℝ)) {r : RatFunc ℝ}
    (hr : IsRationalOn a b m n r) {g : C(Icc a b, ℝ)}
    (hg : ∀ x : Icc a b, g x = r.num.eval (x : ℝ) / r.denom.eval (x : ℝ)) {w : ℝ[X]}
    (hw : w.natDegree ≤ m + n - rationalDefect m n r)
    (hpos : ∀ x, |(f - g) x| = ‖f - g‖ → 0 < (f - g) x * w.eval (x : ℝ)) :
    ∃ h ∈ rationalSet a b m n, ‖f - h‖ < ‖f - g‖ := by
  have : Nonempty (Icc a b) := (nonempty_Icc.2 hab).to_subtype
  obtain ⟨hnum, hden, hden₀⟩ := isRationalOn_iff.1 hr
  have he : f - g ≠ 0 := fun he ↦ by
    obtain ⟨x⟩ := ‹Nonempty (Icc a b)›
    simpa [he] using hpos x (by simp [he])
  -- `w = u q - p v`, with `r = p / q` in lowest terms, and `(p + ε u) / (q + ε v)` is the
  -- perturbation of `r = p / q` by `ε w / (q (q + ε v))`.
  obtain ⟨u, v, hu, hv, huv⟩ := exists_mul_denom_sub_num_mul_eq hnum hden hw
  obtain ⟨α, hα, β, ε₁, hε₁, hbound⟩ := exists_forall_inv_mul_eval_add_mem_Icc hab hden₀ v
  -- The reweighted perturbation estimate, with the weights `1 / (q (q + ε v))`.
  obtain ⟨ε₀, hε₀, hlt⟩ := (f - g).exists_pos_forall_norm_sub_smul_lt_norm_of_inner_pos
    (w.toContinuousMapOn (Icc a b)) he (fun x hx ↦ by
      simpa [Real.inner_apply, mul_comm] using hpos x (by simpa using hx)) (β := β) hα
  set ε := min ε₀ ε₁
  have hε : ε ∈ Ioc 0 ε₁ := ⟨lt_min hε₀ hε₁, min_le_right _ _⟩
  have hden' (x : Icc a b) : (r.denom + C ε * v).eval (x : ℝ) ≠ 0 :=
    (hbound ε hε x x.property).1
  let G : C(Icc a b, ℝ) :=
    ⟨fun x ↦ (r.denom.eval (x : ℝ) * (r.denom + C ε * v).eval (x : ℝ))⁻¹,
    (by fun_prop : Continuous fun x : Icc a b ↦
      r.denom.eval (x : ℝ) * (r.denom + C ε * v).eval (x : ℝ)).inv₀
      fun x ↦ mul_ne_zero (hden₀ _ x.property) (hden' x)⟩
  let h : C(Icc a b, ℝ) :=
    ⟨fun x ↦ (r.num + C ε * u).eval (x : ℝ) / (r.denom + C ε * v).eval (x : ℝ),
    (by fun_prop : Continuous fun x : Icc a b ↦ (r.num + C ε * u).eval (x : ℝ)).div
      (by fun_prop) hden'⟩
  refine ⟨h, mem_rationalSet_iff_exists_polynomial.2 ⟨_, _,
    (natDegree_add_le _ _).trans (max_le hnum ((natDegree_C_mul_le _ _).trans hu)),
    (natDegree_add_le _ _).trans (max_le hden ((natDegree_C_mul_le _ _).trans hv)),
    fun x hx ↦ hden' ⟨x, hx⟩, fun _ ↦ rfl⟩, ?_⟩
  -- `f - h = (f - g) - ε • (G • w)` on `[a, b]`.
  have hfh : f - h = f - g - ε • (G • w.toContinuousMapOn (Icc a b)) := by
    ext x
    have hw := congrArg (eval (x : ℝ)) huv
    simp only [eval_sub, eval_mul] at hw
    have h1 := hden₀ _ x.property
    have h2 := hden' x
    simp only [eval_add, eval_mul, eval_C] at h2
    rw [sub_apply, sub_apply, sub_apply, smul_apply, ContinuousMap.smul_apply', hg x]
    simp only [G, h, ContinuousMap.coe_mk, toContinuousMapOn_apply, toContinuousMap_apply,
      eval_add, eval_mul, eval_C, smul_eq_mul]
    rw [← hw]
    field_simp
    ring
  rw [hfh]
  exact hlt ε ⟨hε.1, min_le_left _ _⟩ G fun x ↦ (hbound ε hε x x.property).2

/-- **Necessity of equioscillation.** Let `r` be a rational function of type `(m, n)` without poles
on `[a, b]`, `a < b`, with defect `d` in `R_{mn}`, and let `g` be the function it induces on
`[a, b]`. If `g` is a best uniform approximation of `f` by rational functions of type `(m, n)`,
then `f - g` equioscillates between `m + n + 2 - d` extreme points. -/
theorem equioscillates_of_norm_sub_eq_infDist_rationalSet (hab : a < b) (f : C(Icc a b, ℝ))
    {r : RatFunc ℝ} (hr : IsRationalOn a b m n r) {g : C(Icc a b, ℝ)}
    (hg : ∀ x : Icc a b, g x = r.num.eval (x : ℝ) / r.denom.eval (x : ℝ))
    (h : ‖f - g‖ = infDist f (rationalSet a b m n)) :
    Equioscillates (f - g) (m + n + 2 - rationalDefect m n r) := by
  have : Nonempty (Icc a b) := (nonempty_Icc.2 hab.le).to_subtype
  set N := m + n - rationalDefect m n r
  -- No polynomial of degree at most `N` has the sign of `f - g` at all extremal points, so `0` is a
  -- best approximation of `f - g` by the polynomials of degree at most `N`.
  have hbest : ‖f - g - 0‖ = infDist (f - g) (polyDegLE a b N : Set C(Icc a b, ℝ)) := by
    refine (norm_sub_eq_infDist_iff_forall_exists_mul_nonpos (polyDegLE a b N).zero_mem).2
      fun w hw ↦ ?_
    obtain ⟨W, hW, rfl⟩ := mem_polyDegLE.1 hw
    by_contra! hpos
    obtain ⟨k, hk, hlt⟩ := exists_mem_rationalSet_norm_sub_lt hab.le f hr hg hW
      fun x hx ↦ by simpa using hpos x (by simpa using hx)
    have := infDist_le_dist_of_mem (x := f) hk
    rw [dist_eq_norm, ← h] at this
    exact hlt.not_ge this
  have := equioscillates_of_norm_sub_eq_infDist hab isHaarSpace_polyDegLE
    (polyDegLE a b N).zero_mem hbest
  rw [sub_zero] at this
  convert this using 2
  have := rationalDefect_le m n r
  omega

/-- **Sufficiency of equioscillation.** Let `r` be a rational function of type `(m, n)` without
poles on `[a, b]`, with defect `d` in `R_{mn}`, and let `g` be the function it induces on
`[a, b]`. If `f - g` equioscillates between `m + n + 2 - d` extreme points, then `g` is a best
uniform approximation of `f` by rational functions of type `(m, n)`. -/
theorem norm_sub_eq_infDist_rationalSet_of_equioscillates (f : C(Icc a b, ℝ)) {r : RatFunc ℝ}
    (hr : IsRationalOn a b m n r) {g : C(Icc a b, ℝ)}
    (hg : ∀ x : Icc a b, g x = r.num.eval (x : ℝ) / r.denom.eval (x : ℝ))
    (h : Equioscillates (f - g) (m + n + 2 - rationalDefect m n r)) :
    ‖f - g‖ = infDist f (rationalSet a b m n) := by
  refine le_antisymm ?_
    ((infDist_le_dist_of_mem (mem_rationalSet.2 ⟨r, hr, hg⟩)).trans_eq (dist_eq_norm f g))
  have hd := rationalDefect_le m n r
  rw [show m + n + 2 - rationalDefect m n r = (m + n + 1 - rationalDefect m n r) + 1 by omega]
    at h
  obtain ⟨x, hx, σ, hσ, hval⟩ := equioscillates_iff.1 h
  refine le_infDist_rationalSet_of_alternating f hr hg le_rfl x hx.monotone (fun i ↦ ?_)
    fun i ↦ ?_
  · rw [hval, hval, Fin.val_succ, Fin.val_castSucc, pow_succ]
    nlinarith [sq_nonneg (σ * (-1) ^ (i : ℕ) * ‖f - g‖)]
  · rw [hval]
    rcases hσ with rfl | rfl <;> simp [abs_mul]

/-- **The alternation theorem for rational approximation, with defect.** Let `r` be a rational
function of type `(m, n)` without poles on `[a, b]`, `a < b`, with defect `d` in `R_{mn}`, and let
`g` be the function it induces on `[a, b]`. Then `g` is a best uniform approximation of `f` by
rational functions of type `(m, n)` iff `f - g` equioscillates between `m + n + 2 - d` extreme
points. -/
theorem norm_sub_eq_infDist_rationalSet_iff (hab : a < b) (f : C(Icc a b, ℝ)) {r : RatFunc ℝ}
    (hr : IsRationalOn a b m n r) {g : C(Icc a b, ℝ)}
    (hg : ∀ x : Icc a b, g x = r.num.eval (x : ℝ) / r.denom.eval (x : ℝ)) :
    ‖f - g‖ = infDist f (rationalSet a b m n) ↔
      Equioscillates (f - g) (m + n + 2 - rationalDefect m n r) :=
  ⟨equioscillates_of_norm_sub_eq_infDist_rationalSet hab f hr hg,
    norm_sub_eq_infDist_rationalSet_of_equioscillates f hr hg⟩

/-- If `c₁, c₂ > 0`, `|A|, |B| ≤ E`, `|C| = E` and `(c₁ + c₂) C = c₁ A + c₂ B`, then `A = C`. -/
private theorem eq_of_add_mul_eq_mul_add_mul {c₁ c₂ A B C E : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA : |A| ≤ E) (hB : |B| ≤ E) (hC : |C| = E) (h : (c₁ + c₂) * C = c₁ * A + c₂ * B) :
    A = C := by
  obtain ⟨hA₁, hA₂⟩ := abs_le.1 hA
  obtain ⟨hB₁, hB₂⟩ := abs_le.1 hB
  rcases eq_or_eq_neg_of_abs_eq hC with rfl | rfl
  · nlinarith
  · nlinarith

/-- Two rational functions `g₁`, `g₂` of type `(m, n)` without poles on `[a, b]` within `E` of `f`
have a mediant `g` of the same type, also within `E` of `f`, that agrees with both of them wherever
`|f - g| = E`. -/
private theorem exists_mem_rationalSet_forall_eq_of_abs_eq (f : C(Icc a b, ℝ))
    {g₁ g₂ : C(Icc a b, ℝ)} (hg₁ : g₁ ∈ rationalSet a b m n) (hg₂ : g₂ ∈ rationalSet a b m n)
    {E : ℝ} (h₁ : ‖f - g₁‖ ≤ E) (h₂ : ‖f - g₂‖ ≤ E) :
    ∃ g ∈ rationalSet a b m n, ‖f - g‖ ≤ E ∧ ∀ x, |(f - g) x| = E → g₁ x = g x ∧ g₂ x = g x := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hq₁₀, hpq₁⟩ := exists_eq_div_forall_eval_pos_of_mem_rationalSet hg₁
  obtain ⟨p₂, q₂, hp₂, hq₂, hq₂₀, hpq₂⟩ := exists_eq_div_forall_eval_pos_of_mem_rationalSet hg₂
  have hq (x : Icc a b) : 0 < (q₁ + q₂).eval (x : ℝ) := by
    rw [eval_add]
    exact add_pos (hq₁₀ _ x.property) (hq₂₀ _ x.property)
  let g : C(Icc a b, ℝ) := ⟨fun x ↦ (p₁ + p₂).eval (x : ℝ) / (q₁ + q₂).eval (x : ℝ),
    (by fun_prop : Continuous fun x : Icc a b ↦ (p₁ + p₂).eval (x : ℝ)).div (by fun_prop)
      fun x ↦ (hq x).ne'⟩
  -- The error of `g` is the average of those of `g₁` and `g₂` with the weights `q₁` and `q₂`.
  have hmed (x : Icc a b) : (q₁.eval (x : ℝ) + q₂.eval (x : ℝ)) * (f - g) x =
      q₁.eval (x : ℝ) * (f - g₁) x + q₂.eval (x : ℝ) * (f - g₂) x := by
    have := (hq₁₀ _ x.property).ne'
    have := (hq₂₀ _ x.property).ne'
    have := (hq x).ne'
    simp only [eval_add] at this
    simp only [sub_apply, ContinuousMap.coe_mk, g, hpq₁, hpq₂, eval_add]
    field_simp
    ring
  have hE₁ (x : Icc a b) : |(f - g₁) x| ≤ E := ((f - g₁).abs_apply_le_norm x).trans h₁
  have hE₂ (x : Icc a b) : |(f - g₂) x| ≤ E := ((f - g₂).abs_apply_le_norm x).trans h₂
  have hE : 0 ≤ E := (norm_nonneg _).trans h₁
  refine ⟨g, mem_rationalSet_iff_exists_polynomial.2 ⟨p₁ + p₂, q₁ + q₂,
      (natDegree_add_le _ _).trans (max_le hp₁ hp₂), (natDegree_add_le _ _).trans (max_le hq₁ hq₂),
      fun x hx ↦ (hq ⟨x, hx⟩).ne', fun _ ↦ rfl⟩,
    (ContinuousMap.norm_le _ hE).2 fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hpos := hq x
    rw [eval_add] at hpos
    rw [Real.norm_eq_abs, ← mul_le_mul_iff_of_pos_left hpos, ← abs_of_pos hpos, ← abs_mul,
      abs_of_pos hpos, hmed x]
    calc |q₁.eval (x : ℝ) * (f - g₁) x + q₂.eval (x : ℝ) * (f - g₂) x|
        ≤ q₁.eval (x : ℝ) * |(f - g₁) x| + q₂.eval (x : ℝ) * |(f - g₂) x| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos (hq₁₀ _ x.property), abs_of_pos (hq₂₀ _ x.property)]
      _ ≤ _ := by
          have := hq₁₀ _ x.property
          have := hq₂₀ _ x.property
          nlinarith [hE₁ x, hE₂ x]
  · have h₁x := eq_of_add_mul_eq_mul_add_mul (hq₁₀ _ x.property) (hq₂₀ _ x.property) (hE₁ x)
      (hE₂ x) hx (hmed x)
    have h₂x := eq_of_add_mul_eq_mul_add_mul (hq₂₀ _ x.property) (hq₁₀ _ x.property) (hE₂ x)
      (hE₁ x) hx (by linarith [hmed x])
    simp only [sub_apply, sub_right_inj] at h₁x h₂x
    exact ⟨h₁x, h₂x⟩

/-- **Uniqueness of the best rational approximation.** On `[a, b]`, two best uniform approximations
of `f` by rational functions of type `(m, n)` without poles on `[a, b]` are equal. -/
theorem eq_of_norm_sub_eq_infDist_rationalSet (f : C(Icc a b, ℝ)) {g₁ g₂ : C(Icc a b, ℝ)}
    (hg₁ : g₁ ∈ rationalSet a b m n) (hg₂ : g₂ ∈ rationalSet a b m n)
    (h₁ : ‖f - g₁‖ = infDist f (rationalSet a b m n))
    (h₂ : ‖f - g₂‖ = infDist f (rationalSet a b m n)) : g₁ = g₂ := by
  rcases le_or_gt b a with hba | hab
  · have hf := mem_rationalSet_of_le (m := m) (n := n) hba f
    rw [infDist_zero_of_mem hf, norm_sub_eq_zero_iff] at h₁ h₂
    exact h₁.symm.trans h₂
  -- The mediant `g` of `g₁` and `g₂` is a best approximation as well.
  obtain ⟨g, hg, hgE, hgeq⟩ := exists_mem_rationalSet_forall_eq_of_abs_eq f hg₁ hg₂
    h₁.le h₂.le
  have hbest : ‖f - g‖ = infDist f (rationalSet a b m n) :=
    hgE.antisymm (by simpa [dist_eq_norm] using infDist_le_dist_of_mem (x := f) hg)
  obtain ⟨r, hr, hgr⟩ := mem_rationalSet.1 hg
  -- At the `m + n + 2 - d` extreme points of `f - g`, both `g₁` and `g₂` agree with `g`.
  obtain ⟨x, hx, habs⟩ :=
    (equioscillates_of_norm_sub_eq_infDist_rationalSet hab f hr hgr hbest).exists_abs_apply_eq_norm
  have hk : m + n + 1 - rationalDefect m n r ≤ m + n + 2 - rationalDefect m n r := by omega
  rw [hr.eq_of_apply_eq hgr hg₁ hk hx.injective fun i ↦ (hgeq _ ((habs i).trans hbest)).1,
    hr.eq_of_apply_eq hgr hg₂ hk hx.injective fun i ↦ (hgeq _ ((habs i).trans hbest)).2]

/-- **Existence and uniqueness of the best rational approximation.** On `[a, b]`, every continuous
`f` has exactly one best uniform approximation by rational functions of type `(m, n)` without poles
on `[a, b]`. -/
theorem existsUnique_norm_sub_eq_infDist_rationalSet (m n : ℕ) (f : C(Icc a b, ℝ)) :
    ∃! g, g ∈ rationalSet a b m n ∧ ‖f - g‖ = infDist f (rationalSet a b m n) := by
  obtain ⟨g, hg, hfg⟩ := exists_norm_sub_eq_infDist_rationalSet (m := m) (n := n) f
  exact ⟨g, ⟨hg, hfg⟩, fun _ ⟨hg', hfg'⟩ ↦ eq_of_norm_sub_eq_infDist_rationalSet f hg' hg hfg' hfg⟩

end TauCeti
