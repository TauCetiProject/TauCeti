/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.Truncated
import TauCeti.Analysis.LaplaceTransform.Uniqueness
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.MeasureTheory.Integral.Exp.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic

/-!
# Functions vanishing on a half-line and their Laplace transforms

Let `f` be a locally integrable function on `[0, ∞)` with values in a complex Banach space, and let
`σ` be real. For `h ≥ 0`, this file shows that `f` vanishes almost everywhere on `(h, ∞)` if and
only if there is an entire function `G` that is the Laplace transform of `f` for `Re s > σ`, with
`‖G(s)‖ ≤ C` for `Re s ≥ 0` and `‖G(s)‖ ≤ C e^{h |Re s|}` for `Re s ≤ 0` (Doetsch, Theorem 27.3).
Here the Laplace integral `∫₀^∞ e^{-st} f(t) dt` is the limit of the truncated integrals `∫₀^T`, so
it may converge only conditionally. Doetsch assumes that it converges at some point; this need not
be assumed, because either side of the equivalence implies it.
The two bounds are written together as `‖G(s)‖ ≤ C e^{h max(0, -Re s)}`. So the extent of the
support of `f` can be read off from the growth of the transform on the left half-plane.

The proof does not use an inversion formula. The truncated integrals are bounded at every `s₀` with
`Re s₀ > σ`, as they converge there. After replacing `f` by `e^{-s₀t} f(t)` we may assume `s₀ = 0`.
Then `K(z) = e^{hz} (G(z) - ∫₀^h e^{-zt} f(t) dt)` is entire, it is bounded for `Re z ≤ 1`, and for
`Re z > 0` it equals `z ∫₀^∞ e^{-zt} Q(t) dt` with the bounded function `Q(t) = ∫_h^{h+t} f`, by
integration by parts. Hence `K` is constant by Liouville's theorem, so `Q` has the transform of a
constant and is constant by Lerch's theorem. As `Q(0) = 0`, the integrals of `f` over all intervals
`[h, h + t]` vanish.

## Main results

* `TauCeti.ae_eq_zero_Ioi_of_norm_le_mul_exp`: the growth bound implies that `f` vanishes almost
  everywhere on `(h, ∞)`.
* `TauCeti.ae_eq_zero_Ioi_iff_exists_entire`: the characterization, with the Laplace transform as
  the limit of the truncated integrals.
* `TauCeti.ae_eq_zero_Ioi_iff_exists_entire_hasLaplace`: the characterization, with an absolutely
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

/-- The bound on `e^{hz} (w - ∫₀^h e^{-zt} f(t) dt)` for `Re z ≤ 1` when `w` satisfies the growth
bound with constant `C`. -/
private theorem norm_cexp_smul_sub_le {C : ℝ} {z : ℂ} {w : E} (hh : 0 ≤ h) (hz : z.re ≤ 1)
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
          (add_le_add hw (norm_intervalIntegral_cexp_neg_mul_smul_le hh z))
    _ = Real.exp (z.re * h + h * max 0 (-z.re)) * (C + I) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp h * (C + I) := by gcongr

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
  simp only [← hshift f] at hB ⊢
  refine tendsto_nhds_unique ?_ (tendsto_intervalIntegral_cexp_neg_mul_smul (σ := 0) (M := B)
    (fun T hT ↦ ?_) (by simpa using hB) hz)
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

variable [CompleteSpace E]

/-- A bounded continuous function `Q` on `[0, ∞)` with `Q(0) = 0` whose Laplace transform is `k / x`
at every `x > 0` vanishes. -/
private theorem eq_zero_of_forall_smul_integral_eq {Q : ℝ → E} {B : ℝ} {k : E}
    (hQ0 : Q 0 = 0) (hQc : ContinuousOn Q (Ici 0)) (hB : ∀ t, 0 ≤ t → ‖Q t‖ ≤ B)
    (hk : ∀ x : ℝ, 0 < x → (x : ℂ) • ∫ t in Ioi (0 : ℝ), cexp (-x * t) • Q t = k)
    {t : ℝ} (ht : 0 ≤ t) : Q t = 0 := by
  have hcexp (s t : ℝ) (v : E) : cexp (-s * t) • v = Real.exp (-s * t) • v := by
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.coe_smul]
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
    simp_rw [← neg_mul]
    rw [(hasLaplace_const k (s := (x : ℂ)) (by simpa using hx)).integral_eq, eq_inv_smul_iff₀ hx0]
    exact hk x hx
  -- By continuity at `0` the constant is `Q 0 = 0`.
  have hk0 : k = 0 := by
    have h1 : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
      simpa [hQ0] using ((hQc 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ (heq ht).symm)) h1
  rcases ht.eq_or_lt with rfl | ht
  · exact hQ0
  · exact (heq ht).trans hk0

/-- The main step of `TauCeti.ae_eq_zero_Ioi_of_norm_le_mul_exp`: the case that the integrals
`∫₀^T f` are bounded and `G` is the Laplace transform of `f` for `Re z > 0`. -/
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
  -- `K` is bounded for `Re z ≤ 1`, by the growth bound on `G`.
  have hleft : K =O[cobounded ℂ ⊓ 𝓟 {z | z.re ≤ 1}] (fun _ ↦ (1 : ℝ)) :=
    .of_bound (Real.exp h * (C + ∫ t in (0 : ℝ)..h, ‖f t‖)) (eventually_inf_principal.2
      (.of_forall fun z hz ↦ (norm_cexp_smul_sub_le hh hz (hC z)).trans_eq (by simp)))
  -- `K z = O(z)` for `Re z ≥ 1`, by the bound on `Q`.
  have hright (z : ℂ) (hz : 1 ≤ z.re) : ‖K z‖ ≤ (B + B) * ‖z‖ := by
    have hbound := norm_integral_cexp_neg_mul_smul_le_of_norm_le_mul_exp (f := Q) (s := z) (σ := 0)
      (M := B + B) (c := 0) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        simpa using hQB t (le_of_lt ht)) (by linarith)
    rw [hKQ z (by linarith), norm_smul, mul_comm]
    gcongr
    refine hbound.trans ?_
    simpa using div_le_self hB0 hz
  have hKc : ∀ z w, K z = K w := hK.apply_eq_apply_of_isLittleO_id_of_re_le
    (hleft.trans_isLittleO (isLittleO_const_left.2
      (.inr (tendsto_norm_cobounded_atTop.mono_left inf_le_left))))
    (.of_bound (B + B) (eventually_inf_principal.2 (.of_forall hright)))
  have hQ0 (T : ℝ) (hT : 0 ≤ T) : Q T = 0 :=
    eq_zero_of_forall_smul_integral_eq (k := K 0) (by simp [Q]) hQc hQB
      (fun x hx ↦ (hKQ x (by simpa using hx)).symm.trans (hKc x 0)) hT
  refine ae_eq_zero_Ioi_of_forall_intervalIntegral_eq_zero
    (fun T hT ↦ hfi hh (hh.trans hT)) fun T hT ↦ ?_
  simpa [Q] using hQ0 (T - h) (sub_nonneg.2 hT)

/-- **A growth bound on the Laplace transform bounds the support.** Let `h ≥ 0`, let `f` be
locally integrable on `[0, ∞)` with values in a complex Banach space, and let `G` be an entire
function that equals the Laplace transform of `f`, as a limit of truncated integrals, for
`Re s > σ`. If `‖G(s)‖ ≤ C e^{h max(0, -Re s)}` for all `s`, then `f` vanishes almost everywhere on
`(h, ∞)`. -/
theorem ae_eq_zero_Ioi_of_norm_le_mul_exp {σ C : ℝ} (hh : 0 ≤ h)
    (hf : LocallyIntegrableOn f (Ici 0)) (hG : Differentiable ℂ G)
    (hGf : ∀ s : ℂ, σ < s.re →
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t) atTop (𝓝 (G s)))
    (hC : ∀ s, ‖G s‖ ≤ C * Real.exp (h * max 0 (-s.re))) :
    ∀ᵐ t ∂volume.restrict (Ioi h), f t = 0 := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℂ, σ < s₀.re := ⟨(σ + 1 : ℝ), by simp⟩
  have hf₀ : LocallyIntegrableOn (fun t : ℝ ↦ cexp (-s₀ * t) • f t) (Ici 0) :=
    hf.continuousOn_smul isClosed_Ici.isLocallyClosed (by fun_prop)
  -- The truncated integrals at `s₀` are continuous and converge, so they are bounded.
  have hc := hf₀.continuousOn_primitive_of_ordConnected ordConnected_Ici 0
  obtain ⟨B, hB⟩ := hc.exists_forall_ge_norm_le_of_tendsto (hGf s₀ hs₀)
  have hshift (z : ℂ) (t : ℝ) :
      cexp (-z * t) • cexp (-s₀ * t) • f t = cexp (-(s₀ + z) * t) • f t := by
    rw [smul_smul, ← Complex.exp_add]
    ring_nf
  have key := ae_eq_zero_Ioi_of_norm_le_mul_exp_aux (f := fun t : ℝ ↦ cexp (-s₀ * t) • f t)
    (G := fun z ↦ G (s₀ + z)) (C := C * Real.exp (h * max 0 (-s₀.re))) hh hf₀ hB
    (hG.comp (differentiable_id.const_add s₀))
    (fun z hz ↦ by simpa only [hshift] using hGf (s₀ + z) (hs₀.trans (by simpa using hz)))
    fun z ↦ ?_
  · exact key.mono fun t ht ↦ (smul_eq_zero.1 ht).resolve_left (Complex.exp_ne_zero _)
  · refine (hC (s₀ + z)).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    gcongr
    rw [Complex.add_re]
    refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
    linarith [le_max_right 0 (-s₀.re), le_max_right 0 (-z.re)]

/-- **Functions vanishing on a half-line** (Doetsch, Theorem 27.3). Let `f` be locally integrable on
`[0, ∞)` with values in a complex Banach space, let `h ≥ 0` and let `σ` be real. Then `f` vanishes
almost everywhere on `(h, ∞)` if and only if there is an entire function `G` that equals the Laplace
transform of `f`, as a limit of truncated integrals, for `Re s > σ`, and satisfies `‖G(s)‖ ≤ C` for
`Re s ≥ 0` and `‖G(s)‖ ≤ C e^{h |Re s|}` for `Re s ≤ 0`. Convergence of the Laplace integral at some
point is not assumed, because either side implies it. -/
theorem ae_eq_zero_Ioi_iff_exists_entire (σ : ℝ) (hh : 0 ≤ h)
    (hf : LocallyIntegrableOn f (Ici 0)) :
    (∀ᵐ t ∂volume.restrict (Ioi h), f t = 0) ↔
      ∃ G : ℂ → E, Differentiable ℂ G ∧
        (∀ s : ℂ, σ < s.re →
          Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t) atTop (𝓝 (G s))) ∧
        ∃ C : ℝ, ∀ s, ‖G s‖ ≤ C * Real.exp (h * max 0 (-s.re)) := by
  have hfi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    hf.intervalIntegrable (ordConnected_Ici.uIcc_subset ha hb)
  refine ⟨fun h0 ↦ ⟨fun s ↦ ∫ t in (0 : ℝ)..h, cexp (-s * t) • f t,
    differentiable_intervalIntegral_cexp_neg_mul_smul, fun s _ ↦ ?_, ∫ t in (0 : ℝ)..h, ‖f t‖,
    fun s ↦ (norm_intervalIntegral_cexp_neg_mul_smul_le hh s).trans_eq
      (mul_comm _ _)⟩, fun ⟨_, hG, hGf, _, hC⟩ ↦ ae_eq_zero_Ioi_of_norm_le_mul_exp hh hf hG hGf hC⟩
  -- The truncated integrals are constant for `T ≥ h`.
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop h).mono fun T hT ↦ ?_)
  have hsi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    (intervalIntegrable_cexp_neg_mul_smul_iff s).2 (hfi ha hb)
  beta_reduce
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsi le_rfl hh)
    (hsi hh (hh.trans hT)), left_eq_add, intervalIntegral.integral_of_le hT]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h0] with t ht
  simp [ht]

/-- **Functions vanishing on a half-line**, with an absolutely convergent Laplace integral. Let `f`
be locally integrable on `[0, ∞)` with values in a complex Banach space, let `h ≥ 0` and let `σ` be
real. Then `f` vanishes almost everywhere on `(h, ∞)` if and only if there is an entire function `G`
such that for `Re s > σ` the Laplace integral of `f` converges absolutely to `G(s)`, with
`‖G(s)‖ ≤ C` for `Re s ≥ 0` and `‖G(s)‖ ≤ C e^{h |Re s|}` for `Re s ≤ 0`. -/
theorem ae_eq_zero_Ioi_iff_exists_entire_hasLaplace (σ : ℝ) (hh : 0 ≤ h)
    (hf : LocallyIntegrableOn f (Ici 0)) :
    (∀ᵐ t ∂volume.restrict (Ioi h), f t = 0) ↔
      ∃ G : ℂ → E, Differentiable ℂ G ∧ (∀ s : ℂ, σ < s.re → HasLaplace f s (G s)) ∧
        ∃ C : ℝ, ∀ s, ‖G s‖ ≤ C * Real.exp (h * max 0 (-s.re)) := by
  have hlim {s : ℂ} {F : E} (hs : HasLaplace f s F) :
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-s * t) • f t) atTop (𝓝 F) :=
    hs.integral_eq ▸ intervalIntegral_tendsto_integral_Ioi 0 hs.integrable tendsto_id
  refine ⟨fun h0 ↦ ?_, fun ⟨_, hG, hGf, _, hC⟩ ↦
    ae_eq_zero_Ioi_of_norm_le_mul_exp hh hf hG (fun s hs ↦ hlim (hGf s hs)) hC⟩
  obtain ⟨G, hG, hGf, hC⟩ := (ae_eq_zero_Ioi_iff_exists_entire σ hh hf).1 h0
  refine ⟨G, hG, fun s hs ↦ ?_, hC⟩
  have hi : IntegrableOn (fun t : ℝ ↦ cexp (-s * t) • f t) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hh]
    exact ((intervalIntegrable_cexp_neg_mul_smul_iff s).2
      (hf.intervalIntegrable (ordConnected_Ici.uIcc_subset self_mem_Ici hh))).1.union
      (integrableOn_zero.congr_fun_ae (h0.mono fun t ht ↦ by simp [ht]))
  have hFs := MeasureTheory.Integrable.hasLaplace hi
  rwa [tendsto_nhds_unique (hGf s hs) (hlim hFs)]

end TauCeti
