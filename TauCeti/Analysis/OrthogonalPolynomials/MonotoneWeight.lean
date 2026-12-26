/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Eval.OutsideRoots
import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# A bound for orthogonal polynomials with a monotone weight

Let `s` be an interval with greatest point `b` (so `s = [a, b]`, `(a, b]`, `(-∞, b]` or `{b}`),
and let `w` be nondecreasing on `s`, with finite moments for the measure `w(x) dx` on `s`
(where `w` is negative the density is read as `0`). Then every member `p_n` of an orthogonal
system for this measure satisfies `√w(x) |p_n(x)| ≤ √w(b) |p_n(b)|` for `x ∈ s` (DLMF §18.2(xii)).
The mirror statement holds for a nonincreasing weight on an interval with least point `a`.

## Main results

* `TauCeti.OrthogonalPolynomials.sqrt_weight_mul_abs_le`: the bound for a nondecreasing weight,
  with the maximum at the greatest point `b`.
* `TauCeti.OrthogonalPolynomials.sqrt_weight_mul_abs_le_of_antitoneOn`: the bound for a
  nonincreasing weight, with the maximum at the least point `a`.
* `TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_withDensity_of_le`: `w(t) dt` on `s` is an
  orthogonality measure if it has finite moments and `w` is bounded below by a positive constant
  on a nondegenerate open interval contained in `s`.

## Implementation notes

The proof is Szegő's. Fix `x ∈ s` with `w(x) > 0`; then `w(x) dx` is an orthogonality measure,
so `p_n` has real zeros. Write `p_n = g q`, where `g` collects the zeros `≤ x` and `q` the zeros
`> x`. Orthogonality to `g q'` gives `∫_s w g² q q' = 0`. Left of `x` the integrand is `≤ 0`,
since `q q' ≤ 0` to the left of all zeros of `q`; hence `∫_x^b W (q²)' ≥ 0` for the weight
`W = w g²`, which is nondecreasing on `[x, b]`. Integration by parts against the monotone `W`
(`TauCeti.intervalIntegral.integral_mul_deriv_le_of_monotoneOn`) bounds this integral by
`W(b) q(b)² - W(x) q(x)²`, which is the claim squared. The weight need not be continuous, and
`s` need not be bounded: only the finite moments are used. The mirror statement follows by the
reflection `x ↦ -x`.

The argument follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/OrthogonalPolynomials/MonotoneWeights.lean`
(`weighted_sq_eval_le_at_right_of_orthogonal_of_split`), which treats a continuous,
differentiable weight on a bounded interval; there the integration by parts uses the derivative
of the weight.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society Colloquium
  Publications 23, 1975, Theorem 7.2.
* *NIST Digital Library of Mathematical Functions*, §18.2(xii).
-/

public section

open MeasureTheory Polynomial Set

namespace TauCeti.OrthogonalPolynomials

variable {s : Set ℝ} {w : ℝ → ℝ}

/-- On an interval `s` with greatest point `b` and an almost everywhere measurable weight `w`, the
part right of `x ∈ s` of an integral against `w(t) dt` on `s` is an interval integral against
`max w 0`. -/
private theorem setIntegral_Ici_withDensity_eq {b x : ℝ} (hs : s.OrdConnected)
    (hb : IsGreatest s b) (hw : AEMeasurable w (volume.restrict s)) (hx : x ∈ s) (φ : ℝ → ℝ) :
    ∫ t in Ici x, φ t ∂(volume.restrict s).withDensity (fun t => ENNReal.ofReal (w t)) =
      ∫ t in x..b, max (w t) 0 * φ t := by
  have hIcc : Icc x b ⊆ s := hs.out hx hb.1
  have hIci : Ici x ∩ s = Icc x b :=
    Subset.antisymm (fun t ht => ⟨ht.1, hb.2 ht.2⟩) fun t ht => ⟨ht.1, hIcc ht⟩
  have hρ : AEMeasurable (fun t => ENNReal.ofReal (w t)) (volume.restrict (Icc x b)) :=
    (hw.mono_measure (Measure.restrict_mono hIcc le_rfl)).ennreal_ofReal
  rw [restrict_withDensity measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hIci,
    integral_withDensity_eq_integral_toReal_smul₀ hρ (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (hb.2 hx), ← integral_Icc_eq_integral_Ioc]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- The squared bound for a product `g q`, where `|g|` is monotone right of `x`, every zero of
the split `q` lies right of `x`, and `g q` is orthogonal to `g q'`; the weight is read as
`max w 0`. -/
private theorem max_mul_eval_mul_sq_le {b x : ℝ} (hs : s.OrdConnected) (hb : IsGreatest s b)
    (hw : MonotoneOn w s)
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k)
      ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)))
    {g q : ℝ[X]} (hg : MonotoneOn (fun t => |g.eval t|) (Ici x)) (hq : q.Splits)
    (hqx : ∀ z ∈ q.roots, x < z)
    (horth : pairing ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)) (g * q)
      (g * derivative q) = 0)
    (hx : x ∈ s) :
    max (w x) 0 * (g * q).eval x ^ 2 ≤ max (w b) 0 * (g * q).eval b ^ 2 := by
  set μ := (volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)
  have hIcc : Icc x b ⊆ s := hs.out hx hb.1
  -- the integrand of the pairing is `G = g² q q'`
  set G : ℝ → ℝ := fun t => g.eval t ^ 2 * (q.eval t * q.derivative.eval t)
  have hfG (t : ℝ) : (g * q).eval t * (g * derivative q).eval t = G t := by
    simp only [G, eval_mul]
    ring
  have hGi : Integrable G μ :=
    (integrable_eval_mul_eval hint _ _).congr (ae_of_all _ hfG)
  -- left of `x` the integrand is nonpositive, so the part right of `x` is nonnegative
  have hleft : ∫ t in Iio x, G t ∂μ ≤ 0 :=
    setIntegral_nonpos measurableSet_Iio fun t ht => mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg _) (hq.eval_mul_eval_derivative_nonpos fun z hz => (ht.trans (hqx z hz)).le)
  have hright : 0 ≤ ∫ t in x..b, max (w t) 0 * G t := by
    have hI : ∫ t, G t ∂μ = 0 := by
      rw [← integral_congr_ae (ae_of_all _ hfG), ← pairing_def, horth]
    have h := integral_add_compl (measurableSet_Iio (a := x)) hGi
    rw [compl_Iio, hI, setIntegral_Ici_withDensity_eq hs hb
      (aemeasurable_restrict_of_monotoneOn hs.measurableSet hw) hx] at h
    linarith
  -- integration by parts against the monotone weight `W = w⁺ g²`, with `F = q²`
  set W : ℝ → ℝ := fun t => max (w t) 0 * g.eval t ^ 2
  have hWmono : MonotoneOn W (Icc x b) := fun t ht u hu htu =>
    mul_le_mul (max_le_max_right 0 (hw (hIcc ht) (hIcc hu) htu)) (sq_le_sq.2 (hg ht.1 hu.1 htu))
      (sq_nonneg _) (le_max_right _ _)
  have hibp := TauCeti.intervalIntegral.integral_mul_deriv_le_of_monotoneOn (hb.2 hx) hWmono
    (q ^ 2).continuous.continuousOn (fun t _ => (q ^ 2).hasDerivAt t)
    ((q ^ 2).derivative.continuous.intervalIntegrable _ _)
    fun t _ => by simp only [eval_pow]; positivity
  have hWF (t : ℝ) : W t * (q ^ 2).derivative.eval t = 2 * (max (w t) 0 * G t) := by
    simp only [W, G, derivative_sq, eval_mul, eval_C]
    ring
  have hWq (t : ℝ) : W t * (q ^ 2).eval t = max (w t) 0 * (g * q).eval t ^ 2 := by
    simp only [W, eval_mul, eval_pow]
    ring
  rw [intervalIntegral.integral_congr fun t _ => hWF t, intervalIntegral.integral_const_mul,
    hWq, hWq] at hibp
  linarith

/-- The squared bound for a split polynomial orthogonal to all polynomials of lower degree, with
the weight read as `max w 0`. -/
private theorem max_mul_eval_sq_le {b x : ℝ} (hs : s.OrdConnected) (hb : IsGreatest s b)
    (hw : MonotoneOn w s)
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k)
      ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)))
    {f : ℝ[X]} (hf : f.Splits)
    (horth : ∀ r : ℝ[X], r.natDegree < f.natDegree →
      pairing ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)) f r = 0)
    (hx : x ∈ s) : max (w x) 0 * f.eval x ^ 2 ≤ max (w b) 0 * f.eval b ^ 2 := by
  classical
  have hsplit (m : Multiset ℝ) : ((m.map (X - C ·)).prod).Splits :=
    Splits.multisetProd fun _ h => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h
      exact Splits.X_sub_C a
  -- split `f = g q`, where `g` carries the zeros `≤ x` and `q` the zeros `> x`
  set q : ℝ[X] := ((f.roots.filter fun z => ¬z ≤ x).map (X - C ·)).prod
  set g : ℝ[X] := C f.leadingCoeff * ((f.roots.filter (· ≤ x)).map (X - C ·)).prod
  have hfgq : f = g * q := by
    conv_lhs => rw [hf.eq_prod_roots, ← Multiset.filter_add_not (· ≤ x) f.roots]
    rw [Multiset.map_add, Multiset.prod_add, ← mul_assoc]
  have hg : MonotoneOn (fun t => |g.eval t|) (Ici x) := fun t ht u hu htu => by
    have h := (hsplit (f.roots.filter (· ≤ x))).monotoneOn_abs_eval (x := x) (by
      rw [roots_multiset_prod_X_sub_C]
      exact fun z hz => (Multiset.mem_filter.1 hz).2) ht hu htu
    simp only [g, eval_mul, eval_C, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hqx : ∀ z ∈ q.roots, x < z := by
    rw [roots_multiset_prod_X_sub_C]
    exact fun z hz => not_le.1 (Multiset.mem_filter.1 hz).2
  -- `f` is orthogonal to `g q'`, which has lower degree unless it vanishes
  have horth' : pairing ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)) (g * q)
      (g * derivative q) = 0 := by
    by_cases h0 : g * derivative q = 0
    · rw [h0, pairing_zero_right]
    have hg0 : g ≠ 0 := left_ne_zero_of_mul h0
    have hq0 : derivative q ≠ 0 := right_ne_zero_of_mul h0
    rw [← hfgq]
    refine horth _ ?_
    rw [hfgq, natDegree_mul hg0 hq0, natDegree_mul hg0 (fun h => hq0 (by rw [h, derivative_zero]))]
    exact Nat.add_lt_add_left
      (natDegree_derivative_lt fun h => hq0 (derivative_of_natDegree_zero h)) _
  rw [hfgq]
  exact max_mul_eval_mul_sq_le hs hb hw hint hg (hsplit _) hqx horth' hx

/-- If the measure `w(t) dt` on `s` has finite moments and `w ≥ c > 0` on a nondegenerate open
interval `(x, b) ⊆ s`, then it is an orthogonality measure. No measurability of `w` is needed. -/
theorem isOrthogonalityMeasure_withDensity_of_le
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k)
      ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)))
    {x b c : ℝ} (hxb : x < b) (hs : Ioo x b ⊆ s) (hc : 0 < c) (hwc : ∀ t ∈ Ioo x b, c ≤ w t) :
    IsOrthogonalityMeasure ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)) := by
  -- every point of `(x, b)` lies in the support
  refine ⟨hint, (Ioo_infinite hxb).mono fun t ht => ?_⟩
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hV : IsOpen (interior U ∩ Ioo x b) := isOpen_interior.inter isOpen_Ioo
  calc
    0 < ENNReal.ofReal c * volume (interior U ∩ Ioo x b) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne'
        (hV.measure_ne_zero volume ⟨t, mem_interior_iff_mem_nhds.2 hU, ht⟩)
    _ = ∫⁻ _ in interior U ∩ Ioo x b, ENNReal.ofReal c ∂volume.restrict s := by
      rw [setLIntegral_const, Measure.restrict_apply hV.measurableSet,
        inter_eq_left.2 (inter_subset_right.trans hs)]
    _ ≤ ∫⁻ t in interior U ∩ Ioo x b, ENNReal.ofReal (w t) ∂volume.restrict s :=
      setLIntegral_mono' hV.measurableSet fun t ht => ENNReal.ofReal_le_ofReal (hwc t ht.2)
    _ ≤ _ := by
      rw [← withDensity_apply _ hV.measurableSet]
      exact measure_mono (inter_subset_left.trans interior_subset)

/-- **Monotonic weights** (DLMF §18.2(xii); Szegő, Theorem 7.2). Let `s` be an order-connected
set with greatest point `b`, and `w` nondecreasing on `s` such that the measure `w(x) dx` on `s`
(density `max w 0`) has finite moments. Then every member `p_n` of an orthogonal system for this
measure satisfies `√w(x) |p_n(x)| ≤ √w(b) |p_n(b)|` for all `x ∈ s`. -/
theorem sqrt_weight_mul_abs_le (hs : s.OrdConnected) {b : ℝ} (hb : IsGreatest s b)
    (hw : MonotoneOn w s)
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k)
      ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)))
    {p : ℕ → ℝ[X]}
    (hp : IsOrthogonal ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)) p)
    (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    Real.sqrt (w x) * |(p n).eval x| ≤ Real.sqrt (w b) * |(p n).eval b| := by
  rcases (hb.2 hx).eq_or_lt with rfl | hxb
  · exact le_rfl
  rcases le_or_gt (w x) 0 with hwx | hwx
  · rw [Real.sqrt_eq_zero_of_nonpos hwx, zero_mul]
    positivity
  have hIoo : Ioo x b ⊆ s := Ioo_subset_Icc_self.trans (hs.out hx hb.1)
  have hμ := isOrthogonalityMeasure_withDensity_of_le hint hxb hIoo hwx fun t ht =>
    hw hx (hIoo ht) ht.1.le
  have hsplit : (p n).Splits := splits_iff_card_roots.2 (by
    rw [hp.roots_eq_map_zeros hμ, hp.natDegree_eq, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Fintype.card_fin])
  have h := max_mul_eval_sq_le hs hb hw hint hsplit
    (fun r hr => hp.pairing_eq_zero_of_natDegree_lt hint (by rwa [hp.natDegree_eq] at hr)) hx
  have hwb : 0 < w b := hwx.trans_le (hw hx hb.1 hxb.le)
  rw [max_eq_left hwx.le, max_eq_left hwb.le] at h
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hwx.le,
    ← Real.sqrt_mul hwb.le]
  exact Real.sqrt_le_sqrt h

/-- **Monotonic weights, mirror form.** Let `s` be an order-connected set with least point `a`,
and `w` nonincreasing on `s` such that the measure `w(x) dx` on `s` (density `max w 0`) has
finite moments. Then every member `p_n` of an orthogonal system for this measure satisfies
`√w(x) |p_n(x)| ≤ √w(a) |p_n(a)|` for all `x ∈ s`. -/
theorem sqrt_weight_mul_abs_le_of_antitoneOn (hs : s.OrdConnected) {a : ℝ} (ha : IsLeast s a)
    (hw : AntitoneOn w s)
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k)
      ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)))
    {p : ℕ → ℝ[X]}
    (hp : IsOrthogonal ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)) p)
    (n : ℕ) {x : ℝ} (hx : x ∈ s) :
    Real.sqrt (w x) * |(p n).eval x| ≤ Real.sqrt (w a) * |(p n).eval a| := by
  -- the reflection `t ↦ -t` carries `w(t) dt` on `s` to `w(-t) dt` on `-s`
  have hmap : (volume.restrict (Neg.neg ⁻¹' s)).withDensity (fun t => ENNReal.ofReal (w (-t))) =
      ((volume.restrict s).withDensity fun t => ENNReal.ofReal (w t)).map
        (MeasurableEquiv.neg ℝ) := by
    have hmp : (volume.restrict s).map (MeasurableEquiv.neg ℝ) =
        volume.restrict (Neg.neg ⁻¹' s) := by
      have h := ((Measure.measurePreserving_neg volume).restrict_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (Neg.neg ⁻¹' s)).map_eq
      rw [show Neg.neg ⁻¹' (Neg.neg ⁻¹' s) = s by ext; simp] at h
      simpa using h
    rw [← hmp, ← (MeasurableEquiv.neg ℝ).measurableEmbedding.map_withDensity_comp]
    congr 2
    funext t
    simp
  have hint' (k : ℕ) : Integrable (fun t : ℝ => t ^ k)
      ((volume.restrict (Neg.neg ⁻¹' s)).withDensity fun t => ENNReal.ofReal (w (-t))) := by
    rw [hmap, integrable_map_equiv]
    refine ((hint k).const_mul ((-1 : ℝ) ^ k)).congr (ae_of_all _ fun t => ?_)
    simp only [Function.comp_apply, MeasurableEquiv.neg_apply]
    exact (neg_pow t k).symm
  have hp' : IsOrthogonal
      ((volume.restrict (Neg.neg ⁻¹' s)).withDensity fun t => ENNReal.ofReal (w (-t)))
      fun k => (p k).comp (-X) := by
    refine ⟨fun k => ?_, fun k h => hp.ne_zero k (Polynomial.funext fun t => ?_), fun m k hmk => ?_⟩
    · rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, hp.natDegree_eq]
    · simpa [eval_comp] using congrArg (eval (-t)) h
    · rw [pairing_def, hmap, integral_map_equiv]
      simpa [eval_comp, pairing_def] using hp.pairing_eq_zero m k hmk
  have h := sqrt_weight_mul_abs_le (hs.preimage_anti fun _ _ h => neg_le_neg h) (b := -a)
    ⟨by simpa using ha.1, fun t ht => le_neg_of_le_neg (ha.2 ht)⟩
    (fun t ht u hu htu => hw hu ht (neg_le_neg htu)) hint' hp' n (x := -x) (by simpa using hx)
  simpa [eval_comp] using h

end TauCeti.OrthogonalPolynomials
