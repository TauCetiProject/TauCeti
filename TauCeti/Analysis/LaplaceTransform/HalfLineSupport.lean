/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.LaplaceTransform.Truncated
import TauCeti.Analysis.LaplaceTransform.Uniqueness
import TauCeti.MeasureTheory.Integral.Exp.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Functions vanishing on a half-line and their Laplace transforms

Let `f` be a locally integrable function on `[0, ∞)` with values in a complex Banach space, whose
Laplace integral `∫₀^∞ e^{-s₀t} f(t) dt` converges as the limit of the truncated integrals `∫₀^T`,
possibly only conditionally. For `h ≥ 0`, this file shows that `f` vanishes almost everywhere on
`(h, ∞)` if and only if its Laplace transform extends to an entire function `G` with
`‖G(s)‖ ≤ C` for `Re s ≥ 0` and `‖G(s)‖ ≤ C e^{h |Re s|}` for `Re s ≤ 0` (Doetsch, Theorem 27.3).
The two bounds are written together as `‖G(s)‖ ≤ C e^{h max(0, -Re s)}`. So the extent of the
support of `f` can be read off from the growth of the transform on the left half-plane.

The proof does not use an inversion formula. After replacing `f` by `e^{-s₀t} f(t)` we may assume
`s₀ = 0`. Then `K(z) = e^{hz} (G(z) - ∫₀^h e^{-zt} f(t) dt)` is entire, it is bounded for
`Re z ≤ 1`, and for `Re z > 0` it equals `z ∫₀^∞ e^{-zt} Q(t) dt` with the bounded function
`Q(t) = ∫_h^{h+t} f`, by integration by parts. Hence `K` is constant by Liouville's theorem, so `Q`
has the transform of a constant and is constant by Lerch's theorem. As `Q(0) = 0`, the integrals of
`f` over all intervals `[h, h + t]` vanish.

## Main results

* `TauCeti.ae_eq_zero_Ioi_of_norm_le_mul_exp`: the growth bound implies that `f` vanishes almost
  everywhere on `(h, ∞)`. Instead of convergence at `s₀` it is enough that the truncated integrals
  at `s₀` are bounded.
* `TauCeti.ae_eq_zero_Ioi_iff_exists_entire`: the characterization, for a conditionally convergent
  Laplace integral.
* `TauCeti.HasLaplace.ae_eq_zero_Ioi_iff_exists_entire`: the characterization, for an absolutely
  convergent Laplace integral.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer,
  1974, Theorem 27.3, p. 181, where the sufficiency is proved by deforming the Bromwich integral.
-/

public section

open Asymptotics Bornology Filter MeasureTheory Set
open scoped Complex Interval Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {G : ℂ → E} {h : ℝ}

/-- An entire function bounded by `M` for `Re z ≤ 1` and by `M ‖z‖` for `Re z ≥ 1` is constant. -/
private theorem apply_eq_apply_of_norm_le [CompleteSpace E] {K : ℂ → E} {M : ℝ}
    (hK : Differentiable ℂ K) (h₁ : ∀ z : ℂ, z.re ≤ 1 → ‖K z‖ ≤ M)
    (h₂ : ∀ z : ℂ, 1 ≤ z.re → ‖K z‖ ≤ M * ‖z‖) (z w : ℂ) : K z = K w := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h₁ 0 (by simp))
  have hneg : Tendsto (fun x : ℝ ↦ (-x : ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_abs_atTop_atTop
  refine hK.apply_eq_apply_of_isBigO_id_of_isLittleO_id (l := map (fun x : ℝ ↦ (-x : ℂ)) atTop)
    (.of_bound M ?_) hneg ?_ z w
  · filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz
    rcases le_total 1 z.re with h | h
    · exact h₂ z h
    · exact (h₁ z h).trans (le_mul_of_one_le_right hM hz)
  · have hO : K =O[map (fun x : ℝ ↦ (-x : ℂ)) atTop] (fun _ ↦ (1 : ℝ)) := by
      refine .of_bound M (eventually_map.2 ((eventually_ge_atTop 0).mono fun x hx ↦ ?_))
      have hx' : (-x : ℂ).re ≤ 1 := by
        rw [Complex.neg_re, Complex.ofReal_re]
        linarith
      simpa using h₁ _ hx'
    exact hO.trans_isLittleO (isLittleO_const_left.2
      (.inr (tendsto_norm_cobounded_atTop.mono_left hneg)))

/-- The bound on `e^{hz} (w - ∫₀^h e^{-zt} f(t) dt)` for `Re z ≤ 1` when `w` satisfies the growth
bound with constant `C`. -/
private theorem norm_cexp_smul_sub_le {C : ℝ} {z : ℂ} {w : E} (hh : 0 ≤ h)
    (hf : IntervalIntegrable f volume 0 h) (hz : z.re ≤ 1)
    (hw : ‖w‖ ≤ C * Real.exp (h * max 0 (-z.re))) :
    ‖cexp (z * h) • (w - ∫ t in (0 : ℝ)..h, cexp (-z * t) • f t)‖ ≤
      Real.exp h * (C + ∫ t in (0 : ℝ)..h, ‖f t‖) := by
  set I := ∫ t in (0 : ℝ)..h, ‖f t‖
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hh fun _ _ ↦ norm_nonneg _
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hw) (Real.exp_pos _)
  have hexp : z.re * h + h * max 0 (-z.re) ≤ h := by
    rcases max_cases 0 (-z.re) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> nlinarith
  calc ‖cexp (z * h) • (w - ∫ t in (0 : ℝ)..h, cexp (-z * t) • f t)‖
      ≤ Real.exp (z.re * h) *
          (C * Real.exp (h * max 0 (-z.re)) + Real.exp (h * max 0 (-z.re)) * I) := by
        rw [norm_smul, Complex.norm_exp, Complex.re_mul_ofReal]
        gcongr
        exact (norm_sub_le _ _).trans
          (add_le_add hw (norm_intervalIntegral_cexp_neg_mul_smul_le hh hf z))
    _ = Real.exp (z.re * h + h * max 0 (-z.re)) * (C + I) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp h * (C + I) := by gcongr

variable [CompleteSpace E]

/-- If the primitive `Q` of `q` is bounded on `[0, ∞)`, then for `Re z > 0` the truncated Laplace
integrals of `q` converge to `z` times the Laplace transform of `Q`. -/
private theorem tendsto_intervalIntegral_cexp_neg_mul_smul {q Q : ℝ → E} {B : ℝ} {z : ℂ}
    (hq : ∀ T, 0 ≤ T → IntervalIntegrable q volume 0 T)
    (hQ : ∀ T, 0 ≤ T → Q T = ∫ t in (0 : ℝ)..T, q t) (hQc : ContinuousOn Q (Ici 0))
    (hB : ∀ T, 0 ≤ T → ‖Q T‖ ≤ B) (hz : 0 < z.re) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-z * t) • q t) atTop
      (𝓝 (z • ∫ t in Ioi (0 : ℝ), cexp (-z * t) • Q t)) := by
  have hQ0 : Q 0 = 0 := by simpa using hQ 0 le_rfl
  have hint : IntegrableOn (fun t : ℝ ↦ cexp (-z * t) • Q t) (Ioi 0) :=
    integrable_cexp_neg_mul_smul_of_norm_le_mul_exp (σ := 0) (M := B)
      ((hQc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by simpa using hB t (le_of_lt ht)) hz
  have hbd : Tendsto (fun T : ℝ ↦ cexp (-z * T) • Q T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T ↦ B * Real.exp (-(z.re * T)))
      ((eventually_ge_atTop 0).mono fun T hT ↦ ?_) ?_
    · simpa using norm_cexp_neg_mul_smul_le_mul_exp (s := z) (σ := 0) (M := B) (f := Q) (t := T)
        (by simpa using hB T hT)
    · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hz)).const_mul B
  have hlim := hbd.add
    ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_smul z)
  rw [zero_add] at hlim
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun T hT ↦ ?_)
  have hparts := intervalIntegral_cexp_neg_mul_smul_of_eq_add_intervalIntegral (f := Q) z hT
    (hq T hT) fun t ht ↦ by rw [hQ0, zero_add, hQ t ht.1]
  simp only [id, hparts, hQ0, sub_zero]

/-- A bounded continuous function `Q` on `[0, ∞)` with `Q(0) = 0` whose Laplace transform is `k / x`
at every `x > 0` vanishes. -/
private theorem eq_zero_of_forall_smul_integral_eq {Q : ℝ → E} {B : ℝ} {k : E}
    (hQ0 : Q 0 = 0) (hQc : ContinuousOn Q (Ici 0)) (hB : ∀ t, 0 ≤ t → ‖Q t‖ ≤ B)
    (hk : ∀ x : ℝ, 0 < x → (x : ℂ) • ∫ t in Ioi (0 : ℝ), cexp (-x * t) • Q t = k)
    {t : ℝ} (ht : 0 ≤ t) : Q t = 0 := by
  have hcexp (s t : ℝ) (v : E) : cexp (-s * t) • v = Real.exp (-s * t) • v := by
    rw [← Complex.coe_smul]
    push_cast
    rfl
  have hint {g : ℝ → E} (hg : ContinuousOn g (Ioi 0)) {M : ℝ} (hM : ∀ t, 0 < t → ‖g t‖ ≤ M) :
      IntegrableOn (fun t ↦ Real.exp (-1 * t) • g t) (Ioi 0) := by
    simpa only [hcexp, IntegrableOn] using integrable_cexp_neg_mul_smul_of_norm_le_mul_exp
      (s := (1 : ℝ)) (σ := 0) (M := M) (hg.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by simpa using hM t ht) (by simp)
  have hQc' := hQc.mono Ioi_subset_Ici_self
  -- `Q` and the constant `k` have the same transform.
  have heq : EqOn Q (fun _ ↦ k) (Ioi 0) := by
    refine eqOn_of_eventually_integral_exp_mul_eq (hint hQc' fun t ht ↦ hB t ht.le)
      (hint continuousOn_const fun _ _ ↦ le_rfl) hQc' continuousOn_const
      ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have h1 : ∫ t in Ioi (0 : ℝ), cexp (-(x * t)) = (x : ℂ)⁻¹ := by
      simpa [neg_mul] using integral_exp_mul_complex_Ioi (a := -(x : ℂ)) (by simpa using hx) 0
    rw [integral_smul_const, h1, eq_inv_smul_iff₀ hx0]
    simpa only [neg_mul] using hk x hx
  -- By continuity at `0` the constant is `Q 0 = 0`.
  have hk0 : k = 0 := by
    have h1 : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
      simpa [hQ0] using ((hQc 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ (heq ht).symm)) h1
  rcases ht.eq_or_lt with rfl | ht
  · exact hQ0
  · exact (heq ht).trans hk0

/-- If the truncated Laplace integrals of `f` at `z`, `Re z > 0`, converge to `F` and the primitive
of `f` is bounded, then `e^{hz} (F - ∫₀^h e^{-zt} f(t) dt)` is `z` times the Laplace transform of
`T ↦ ∫_h^{h+T} f`. -/
private theorem cexp_smul_sub_eq_smul_integral {B : ℝ} {z : ℂ} {F : E} (hh : 0 ≤ h)
    (hf : LocallyIntegrableOn f (Ici 0)) (hz : 0 < z.re)
    (hB : ∀ T, 0 ≤ T → ‖∫ t in h..h + T, f t‖ ≤ B)
    (hF : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-z * t) • f t) atTop (𝓝 F)) :
    cexp (z * h) • (F - ∫ t in (0 : ℝ)..h, cexp (-z * t) • f t) =
      z • ∫ T in Ioi (0 : ℝ), cexp (-z * T) • ∫ t in h..h + T, f t := by
  have hfi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    hf.intervalIntegrable (ordConnected_Ici.uIcc_subset ha hb)
  have hzi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    (intervalIntegrable_cexp_neg_mul_smul_iff z).2 (hfi ha hb)
  have hshift (u : ℝ → E) (T : ℝ) : ∫ t in (0 : ℝ)..T, u (h + t) = ∫ t in h..h + T, u t := by
    rw [intervalIntegral.integral_comp_add_left, add_zero]
  have hc : ContinuousOn (fun T ↦ ∫ t in h..h + T, f t) (Ici 0) :=
    (hf.continuousOn_primitive_of_ordConnected ordConnected_Ici h).comp
      (by fun_prop) fun t (ht : 0 ≤ t) ↦ add_nonneg hh ht
  refine tendsto_nhds_unique ?_ (tendsto_intervalIntegral_cexp_neg_mul_smul
    (q := fun t ↦ f (h + t)) (fun T hT ↦ ?_) (fun T _ ↦ (hshift f T).symm) hc hB hz)
  · refine (((hF.comp (tendsto_atTop_add_const_left atTop h tendsto_id)).sub_const _).const_smul
      (cexp (z * h))).congr' ((eventually_ge_atTop 0).mono fun T hT ↦ ?_)
    simp only [Function.comp_apply, id]
    rw [intervalIntegral.integral_interval_sub_left (hzi le_rfl (add_nonneg hh hT))
      (hzi le_rfl hh), ← intervalIntegral.integral_smul, ← hshift]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [smul_smul, ← Complex.exp_add]
    push_cast
    ring_nf
  · simpa using (hfi hh (add_nonneg hh hT)).comp_add_left h

/-- The case `s₀ = 0` of `TauCeti.ae_eq_zero_Ioi_of_norm_le_mul_exp`. -/
private theorem ae_eq_zero_Ioi_of_norm_le_mul_exp_aux {B C : ℝ} (hh : 0 ≤ h)
    (hf : LocallyIntegrableOn f (Ici 0)) (hB : ∀ T, 0 ≤ T → ‖∫ t in (0 : ℝ)..T, f t‖ ≤ B)
    (hG : Differentiable ℂ G)
    (hGf : ∀ z : ℂ, 0 < z.re →
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-z * t) • f t) atTop (𝓝 (G z)))
    (hC : ∀ z, ‖G z‖ ≤ C * Real.exp (h * max 0 (-z.re))) :
    ∀ᵐ t ∂volume.restrict (Ioi h), f t = 0 := by
  have hfi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    hf.intervalIntegrable (ordConnected_Ici.uIcc_subset ha hb)
  let Q : ℝ → E := fun T ↦ ∫ t in h..h + T, f t
  let K : ℂ → E := fun z ↦ cexp (z * h) • (G z - ∫ t in (0 : ℝ)..h, cexp (-z * t) • f t)
  have hQc : ContinuousOn Q (Ici 0) :=
    (hf.continuousOn_primitive_of_ordConnected ordConnected_Ici h).comp
      (by fun_prop) fun t (ht : 0 ≤ t) ↦ add_nonneg hh ht
  have hQB (T : ℝ) (hT : 0 ≤ T) : ‖Q T‖ ≤ B + B := by
    have hsub : Q T = (∫ t in (0 : ℝ)..h + T, f t) - ∫ t in (0 : ℝ)..h, f t :=
      (intervalIntegral.integral_interval_sub_left (hfi le_rfl (add_nonneg hh hT))
        (hfi le_rfl hh)).symm
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (hB _ (add_nonneg hh hT)) (hB _ hh))
  have hKQ (z : ℂ) (hz : 0 < z.re) : K z = z • ∫ T in Ioi (0 : ℝ), cexp (-z * T) • Q T :=
    cexp_smul_sub_eq_smul_integral hh hf hz hQB (hGf z hz)
  have hK : Differentiable ℂ K := (by fun_prop : Differentiable ℂ fun z : ℂ ↦ cexp (z * h)).smul
    (hG.sub differentiable_intervalIntegral_cexp_neg_mul_smul)
  have hB0 : 0 ≤ B + B := (norm_nonneg _).trans (hQB 0 le_rfl)
  -- `K z = O(z)` for `Re z ≥ 1`, by the bound on `Q`.
  have hright (z : ℂ) (hz : 1 ≤ z.re) : ‖K z‖ ≤ (B + B) * ‖z‖ := by
    have hbound := norm_integral_cexp_neg_mul_smul_le_of_norm_le_mul_exp (f := Q) (s := z) (σ := 0)
      (M := B + B) (c := 0) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        simpa using hQB t (le_of_lt ht)) (by linarith)
    rw [hKQ z (by linarith), norm_smul, mul_comm]
    gcongr
    refine hbound.trans ?_
    simpa using div_le_self hB0 hz
  have hconst := apply_eq_apply_of_norm_le hK
    (fun z hz ↦ (norm_cexp_smul_sub_le hh (hfi le_rfl hh) hz (hC z)).trans
      (le_max_left _ (B + B)))
    fun z hz ↦ (hright z hz).trans (by gcongr; exact le_max_right _ _)
  have hQ0 (T : ℝ) (hT : 0 ≤ T) : Q T = 0 :=
    eq_zero_of_forall_smul_integral_eq (k := K 0) (by simp [Q]) hQc hQB
      (fun x hx ↦ (hKQ x (by simpa using hx)).symm.trans (hconst x 0)) hT
  refine ae_eq_zero_Ioi_of_forall_intervalIntegral_eq_zero
    (fun T hT ↦ hfi hh (hh.trans hT)) fun T hT ↦ ?_
  simpa [Q] using hQ0 (T - h) (sub_nonneg.2 hT)

/-- **A growth bound on the Laplace transform bounds the support.** Let `f` be locally integrable on
`[0, ∞)` with bounded truncated integrals `∫₀^T e^{-s₀t} f(t) dt`, and let `G` be an entire function
that equals the Laplace transform of `f`, as a limit of truncated integrals, for `Re s > Re s₀`. If
`‖G(s)‖ ≤ C e^{h max(0, -Re s)}` for all `s`, then `f` vanishes almost everywhere on `(h, ∞)`. -/
theorem ae_eq_zero_Ioi_of_norm_le_mul_exp {s₀ : ℂ} {B C : ℝ} (hh : 0 ≤ h)
    (hf : LocallyIntegrableOn f (Ici 0))
    (hB : ∀ T : ℝ, 0 ≤ T → ‖∫ t in (0 : ℝ)..T, cexp (-s₀ * t) • f t‖ ≤ B)
    (hG : Differentiable ℂ G)
    (hGf : ∀ s : ℂ, s₀.re < s.re →
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t) atTop (𝓝 (G s)))
    (hC : ∀ s, ‖G s‖ ≤ C * Real.exp (h * max 0 (-s.re))) :
    ∀ᵐ t ∂volume.restrict (Ioi h), f t = 0 := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hshift (z : ℂ) (t : ℝ) :
      cexp (-z * t) • cexp (-s₀ * t) • f t = cexp (-(s₀ + z) * t) • f t := by
    rw [smul_smul, ← Complex.exp_add]
    ring_nf
  have key := ae_eq_zero_Ioi_of_norm_le_mul_exp_aux (f := fun t : ℝ ↦ cexp (-s₀ * t) • f t)
    (G := fun z ↦ G (s₀ + z)) (C := C * Real.exp (h * max 0 (-s₀.re))) hh
    (hf.continuousOn_smul isClosed_Ici.isLocallyClosed (by fun_prop)) hB
    (hG.comp (differentiable_id.const_add s₀))
    (fun z hz ↦ by simpa only [hshift] using hGf (s₀ + z) (by simpa using hz)) fun z ↦ ?_
  · exact key.mono fun t ht ↦ (smul_eq_zero.1 ht).resolve_left (Complex.exp_ne_zero _)
  · refine (hC (s₀ + z)).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    gcongr
    rw [Complex.add_re]
    refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
    linarith [le_max_right 0 (-s₀.re), le_max_right 0 (-z.re)]

/-- **Functions vanishing on a half-line** (Doetsch, Theorem 27.3). Let `f` be locally integrable on
`[0, ∞)` with values in a complex Banach space, let `∫₀^T e^{-s₀t} f(t) dt` converge as `T → ∞`, and
let `h ≥ 0`. Then `f` vanishes almost everywhere on `(h, ∞)` if and only if there is an entire
function `G` that equals the Laplace transform of `f`, as a limit of truncated integrals, for
`Re s > Re s₀`, and satisfies `‖G(s)‖ ≤ C` for `Re s ≥ 0` and `‖G(s)‖ ≤ C e^{h |Re s|}` for
`Re s ≤ 0`. -/
theorem ae_eq_zero_Ioi_iff_exists_entire {s₀ : ℂ} {F₀ : E} (hh : 0 ≤ h)
    (hf : LocallyIntegrableOn f (Ici 0))
    (hF₀ : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s₀ * t) • f t) atTop (𝓝 F₀)) :
    (∀ᵐ t ∂volume.restrict (Ioi h), f t = 0) ↔
      ∃ G : ℂ → E, Differentiable ℂ G ∧
        (∀ s : ℂ, s₀.re < s.re →
          Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t) atTop (𝓝 (G s))) ∧
        ∃ C : ℝ, ∀ s, ‖G s‖ ≤ C * Real.exp (h * max 0 (-s.re)) := by
  have hfi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    hf.intervalIntegrable (ordConnected_Ici.uIcc_subset ha hb)
  refine ⟨fun h0 ↦ ⟨fun s ↦ ∫ t in (0 : ℝ)..h, cexp (-s * t) • f t,
    differentiable_intervalIntegral_cexp_neg_mul_smul, fun s _ ↦ ?_, ∫ t in (0 : ℝ)..h, ‖f t‖,
    fun s ↦ (norm_intervalIntegral_cexp_neg_mul_smul_le hh (hfi le_rfl hh) s).trans_eq
      (mul_comm _ _)⟩, ?_⟩
  · -- The truncated integrals are constant for `T ≥ h`.
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop h).mono fun T hT ↦ ?_)
    have hsi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :=
      (intervalIntegrable_cexp_neg_mul_smul_iff s).2 (hfi ha hb)
    beta_reduce
    rw [← intervalIntegral.integral_add_adjacent_intervals (hsi le_rfl hh)
      (hsi hh (hh.trans hT)), left_eq_add, intervalIntegral.integral_of_le hT]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h0] with t ht
    simp [ht]
  · rintro ⟨G, hG, hGf, C, hC⟩
    -- A continuous function on `[0, ∞)` with a limit at infinity is bounded.
    have hc : ContinuousOn (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s₀ * t) • f t) (Ici 0) :=
      (hf.continuousOn_smul isClosed_Ici.isLocallyClosed
        (by fun_prop)).continuousOn_primitive_of_ordConnected ordConnected_Ici 0
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hF₀.norm.eventually_le_const (lt_add_one ‖F₀‖))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.mono (Icc_subset_Ici_self : Icc 0 T₀ ⊆ Ici 0))
    refine ae_eq_zero_Ioi_of_norm_le_mul_exp (B := max B (‖F₀‖ + 1)) hh hf (fun T hT ↦ ?_) hG hGf hC
    rcases le_total T T₀ with hle | hle
    · exact (hB T ⟨hT, hle⟩).trans (le_max_left _ _)
    · exact (hT₀ T hle).trans (le_max_right _ _)

/-- **Functions vanishing on a half-line**, for an absolutely convergent Laplace integral. If the
Laplace integral of `f` converges absolutely at `s₀` and `h ≥ 0`, then `f` vanishes almost
everywhere on `(h, ∞)` if and only if there is an entire function `G` that equals the Laplace
transform of `f` for `Re s > Re s₀` and satisfies `‖G(s)‖ ≤ C` for `Re s ≥ 0` and
`‖G(s)‖ ≤ C e^{h |Re s|}` for `Re s ≤ 0`. -/
theorem HasLaplace.ae_eq_zero_Ioi_iff_exists_entire {s₀ : ℂ} {F₀ : E} (hf : HasLaplace f s₀ F₀)
    (hh : 0 ≤ h) :
    (∀ᵐ t ∂volume.restrict (Ioi h), f t = 0) ↔
      ∃ G : ℂ → E, Differentiable ℂ G ∧ (∀ s : ℂ, s₀.re < s.re → HasLaplace f s (G s)) ∧
        ∃ C : ℝ, ∀ s, ‖G s‖ ≤ C * Real.exp (h * max 0 (-s.re)) := by
  have hloc : LocallyIntegrableOn f (Ici 0) := by
    have h1 := ((integrableOn_Ici_iff_integrableOn_Ioi).2 hf.integrable).locallyIntegrableOn
    refine (h1.continuousOn_smul (g := fun t : ℝ ↦ cexp (s₀ * t))
      isClosed_Ici.isLocallyClosed (by fun_prop)).congr (.of_forall fun t ↦ ?_)
    simp [smul_smul, ← Complex.exp_add]
  have hlim {s : ℂ} {F : E} (hs : HasLaplace f s F) :
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t) atTop (𝓝 F) :=
    hs.integral_eq ▸ intervalIntegral_tendsto_integral_Ioi 0 hs.integrable tendsto_id
  rw [TauCeti.ae_eq_zero_Ioi_iff_exists_entire hh hloc (hlim hf)]
  refine exists_congr fun G ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₂_congr fun s hs ↦ ⟨fun hG ↦ ?_, hlim⟩
  have hFs := MeasureTheory.Integrable.hasLaplace (hf.integrableOn_of_re_le hs.le)
  rwa [tendsto_nhds_unique hG (hlim hFs)]

end TauCeti
