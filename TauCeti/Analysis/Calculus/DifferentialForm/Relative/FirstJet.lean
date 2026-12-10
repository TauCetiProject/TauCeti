/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Relative.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# First jets of relative Poincaré primitives

The relative Poincaré operator `fiberwisePoincareHomotopy` integrates contraction with the
normal coordinate on `E × N`. If the input form is continuous and vanishes as a full ambient
tensor at `(q, 0)`, its primitive has zero value and zero Fréchet derivative there. Continuity
at that single point suffices: contraction contributes a factor `‖p‖`, while the input form
tends to zero uniformly along the shrinking normal segment.

For closed forms on an adapted open set this gives a relative primitive of the same
regularity with zero first jet along the zero section. Full ambient vanishing is essential;
vanishing of the tangential pullback alone only guarantees the value of the primitive is zero.
The zero first jet is the input to the relative Moser argument that preserves the ambient
differential along a fixed submanifold.

The construction is the existing `fiberwisePoincareHomotopy`; no new primitive is chosen.
Neither finite dimensionality nor completeness of the base and normal spaces is needed.

The same holds for the cylinder homotopy operator `TauCeti.cylinderHomotopy` along any homotopy
which is stationary at a point, not only along fibre scaling: if a `C¹` map `Φ` on `s × [0, 1]` is
constant, equal to `c`, along `{x₀} × [0, 1]`, and a form `ω` is differentiable at `c` and vanishes
there, the cylinder homotopy operator of the pullback of `ω` along `Φ` has zero first jet at `x₀`
(`TauCeti.hasFDerivAt_cylinderHomotopy_pullback_of_forall_apply_eq`). Here the factor `‖y - x₀‖`
comes from `ω (Φ (y, t))` rather than from the contraction, and the time derivative of `Φ` tends to
zero uniformly on the compact time interval. This is the chart form of the homotopy primitive along
the fibre scaling of an associated bundle `G ×_K Z`, which has no vector bundle structure.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Springer, 2001, §§6–7
  (relative Poincaré primitives and Moser's argument).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §4
  (integration along the scaling homotopy).
-/

public section

noncomputable section

open Set Filter Metric
open scoped Topology

namespace TauCeti

variable {E N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- If a form is continuous within a set stable under scaling the normal coordinate and zero as
a full ambient tensor at a point of the zero section, its relative Poincaré primitive has zero
Fréchet derivative within that set there. Only continuity at this point is required, with no
closedness or differentiability hypothesis on the input. -/
theorem hasFDerivWithinAt_fiberwisePoincareHomotopy_zeroSection
    {ω : E × N → (E × N) [⋀^Fin (k + 1)]→L[ℝ] F} {s : Set (E × N)} {q : E}
    (hω : ContinuousWithinAt ω s (q, 0)) (hzero : ω (q, 0) = 0)
    (hscale : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, (x.1, t • x.2) ∈ s) :
    HasFDerivWithinAt (fiberwisePoincareHomotopy ω)
      (0 : (E × N) →L[ℝ] (E × N) [⋀^Fin k]→L[ℝ] F) s (q, 0) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousWithinAt_iff.1 hω ε hε
  filter_upwards [inter_mem_nhdsWithin s (ball_mem_nhds (q, (0 : N)) hδ)] with x hx
  simp only [fiberwisePoincareHomotopy_zeroSection, sub_zero,
    zero_apply]
  refine (norm_fiberwisePoincareHomotopy_le (B := ε) fun t ht ↦ ?_).trans ?_
  · have hdist : dist (x.1, t • x.2) (q, (0 : N)) ≤ dist x (q, (0 : N)) := by
      simp only [Prod.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)
    have := hbound (hscale x hx.1 t ht) (hdist.trans_lt hx.2)
    simpa [hzero, dist_zero_right] using this.le
  · exact mul_le_mul_of_nonneg_left (by
      simpa using (norm_snd_le (x - (q, (0 : N))))) hε.le

/-- If a form is continuous and zero as a full ambient tensor at a point of the zero section,
its relative Poincaré primitive has zero Fréchet derivative there. Only continuity at this
point is required, with no closedness or differentiability hypothesis on the input. -/
theorem hasFDerivAt_fiberwisePoincareHomotopy_zeroSection
    {ω : E × N → (E × N) [⋀^Fin (k + 1)]→L[ℝ] F} {q : E}
    (hω : ContinuousAt ω (q, 0)) (hzero : ω (q, 0) = 0) :
    HasFDerivAt (fiberwisePoincareHomotopy ω)
      (0 : (E × N) →L[ℝ] (E × N) [⋀^Fin k]→L[ℝ] F) (q, 0) :=
  hasFDerivWithinAt_univ.1 <| hasFDerivWithinAt_fiberwisePoincareHomotopy_zeroSection
    hω.continuousWithinAt hzero fun _ _ _ _ ↦ mem_univ _

/-! ### The cylinder homotopy operator along a stationary homotopy -/

section Stationary

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A map on `s × [0, 1]` which is constant along the time segment `{x₀} × [0, 1]` has zero time
derivative there, within `s × [0, 1]`. -/
private theorem fderivWithin_apply_zero_one_eq_zero_of_forall_eq {Φ : E × ℝ → E'} {s : Set E}
    {x₀ : E} {c : E'} (hx₀ : x₀ ∈ s) (hΦ : DifferentiableOn ℝ Φ (s ×ˢ Icc 0 1))
    (hΦx₀ : ∀ t ∈ Icc (0 : ℝ) 1, Φ (x₀, t) = c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fderivWithin ℝ Φ (s ×ˢ Icc 0 1) (x₀, t) (0, 1) = 0 := by
  have hγ : HasDerivWithinAt (fun τ : ℝ ↦ (x₀, τ)) ((0 : E), (1 : ℝ)) (Icc 0 1) t :=
    (HasDerivAt.prodMk (hasDerivAt_const t x₀) (hasDerivAt_id t)).hasDerivWithinAt
  have h₁ := (hΦ (x₀, t) ⟨hx₀, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t hγ
    fun τ hτ ↦ ⟨hx₀, hτ⟩
  have h₂ : HasDerivWithinAt (fun τ : ℝ ↦ Φ (x₀, τ)) 0 (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ c).congr (fun τ hτ ↦ hΦx₀ τ hτ) (hΦx₀ t ht)
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h₁ h₂

omit [NormedSpace ℝ E] in
/-- A function continuous on `s × [0, 1]`, for an open neighbourhood `s` of `x₀`, which is smaller
than `a` in norm along the time segment `{x₀} × [0, 1]`, stays smaller than `a` along the
segments `{y} × [0, 1]` for all `y` near `x₀`. -/
private theorem eventually_forall_Icc_norm_lt {X : Type*} [SeminormedAddCommGroup X]
    {G : E × ℝ → X} {s : Set E} {x₀ : E} (hs : IsOpen s) (hx₀ : x₀ ∈ s)
    (hG : ContinuousOn G (s ×ˢ Icc 0 1)) {a : ℝ} (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖G (x₀, t)‖ < a) :
    ∀ᶠ y in 𝓝 x₀, y ∈ s ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖G (y, t)‖ < a := by
  refine (hs.eventually_mem hx₀).and (isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun y t ↦ t ∈ Icc (0 : ℝ) 1 → ‖G (y, t)‖ < a) fun t ht ↦ ?_) |>.mono
    fun y hy ↦ ⟨hy.1, fun t ht ↦ hy.2 t ht ht⟩
  have h := eventually_nhdsWithin_iff.1
    ((hG (x₀, t) ⟨hx₀, ht⟩).norm.eventually (gt_mem_nhds (ha t ht)))
  filter_upwards [h, continuous_fst.continuousAt.preimage_mem_nhds (hs.mem_nhds hx₀)]
    with z hz hzs hzt
  exact hz ⟨hzs, hzt⟩

/-- A `C¹` map on `s × [0, 1]`, for an open neighbourhood `s` of `x₀`, which is constant, equal to
`c`, along the time segment `{x₀} × [0, 1]`, is Lipschitz in the space variable near `x₀`,
uniformly in time: its spatial derivative and `‖Φ (y, t) - c‖ / ‖y - x₀‖` are bounded by a common
`L` for all `y` in a ball around `x₀`. -/
private theorem exists_forall_norm_sub_le_of_forall_apply_eq {Φ : E × ℝ → E'} {s : Set E}
    {x₀ : E} {c : E'} (hs : IsOpen s) (hx₀ : x₀ ∈ s) (hΦ : ContDiffOn ℝ 1 Φ (s ×ˢ Icc 0 1))
    (hΦx₀ : ∀ t ∈ Icc (0 : ℝ) 1, Φ (x₀, t) = c) :
    ∃ L > 0, ∃ r > 0, ∀ y ∈ Metric.ball x₀ r, y ∈ s ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fderivWithin ℝ Φ (s ×ˢ Icc 0 1) (y, t)).comp (.inl ℝ E ℝ)‖ ≤ L ∧
        ‖Φ (y, t) - c‖ ≤ L * ‖y - x₀‖ := by
  set K := s ×ˢ Icc (0 : ℝ) 1
  have hK : UniqueDiffOn ℝ K := UniqueDiffOn.prod hs.uniqueDiffOn (uniqueDiffOn_Icc zero_lt_one)
  have hΦd : DifferentiableOn ℝ Φ K := hΦ.differentiableOn one_ne_zero
  -- A uniform bound `L` for the spatial derivative of `Φ` near `{x₀} × [0, 1]`.
  have hDl : ContinuousOn (fun p ↦ (fderivWithin ℝ Φ K p).comp (.inl ℝ E ℝ)) K :=
    (hΦ.continuousOn_fderivWithin hK le_rfl).clm_comp continuousOn_const
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hDl.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx₀, ht⟩)
  refine ⟨max C₀ 0 + 1, by positivity, ?_⟩
  obtain ⟨r, hr, hrL⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_forall_Icc_norm_lt hs hx₀ hDl fun t ht ↦
      (hC₀ t ht).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _)))
  refine ⟨r, hr, fun y hy ↦ ⟨(hrL y hy).1, fun t ht ↦ ⟨((hrL y hy).2 t ht).le, ?_⟩⟩⟩
  -- The mean value inequality on the ball, along the slice at time `t`.
  rw [← hΦx₀ t ht]
  refine (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y ↦ Φ (y, t)) (fun z hz ↦ ?_) (fun z hz ↦ ((hrL z hz).2 t ht).le)
    (Metric.mem_ball_self hr) hy
  exact (hΦd (z, t) ⟨(hrL z hz).1, ht⟩).hasFDerivWithinAt.comp z
    ((hasFDerivAt_prodMk_left z t).hasFDerivWithinAt)
    (show MapsTo (fun y ↦ (y, t)) (Metric.ball x₀ r) K from fun w hw ↦ ⟨(hrL w hw).1, ht⟩)

/-- **The cylinder homotopy operator along a stationary homotopy has zero first jet.** Let `Φ` be
a `C¹` map on `s × [0, 1]`, for an open neighbourhood `s` of `x₀`, which is constant, equal to `c`,
along the time segment `{x₀} × [0, 1]`, and let `ω` be a form differentiable at `c` and vanishing
there. Then the cylinder homotopy operator of the pullback `p ↦ ω (Φ p) ∘ DΦ p`, with `DΦ` the
derivative of `Φ` within `s × [0, 1]`, has zero Fréchet derivative at `x₀`.

Near `x₀` the pullback contracted with the time vector is bounded by `‖ω (Φ (y, t))‖` times
`‖∂ₜ Φ (y, t)‖`. The first factor is `O(‖y - x₀‖)`, since `ω` is differentiable at `c` and `Φ` is
uniformly Lipschitz in `y`, and the second tends to zero uniformly in `t`, since `∂ₜ Φ` vanishes
on the compact segment `{x₀} × [0, 1]`. -/
theorem hasFDerivAt_cylinderHomotopy_pullback_of_forall_apply_eq {Φ : E × ℝ → E'} {s : Set E}
    {x₀ : E} {c : E'} {ω : E' → E' [⋀^Fin (k + 1)]→L[ℝ] F} (hs : IsOpen s) (hx₀ : x₀ ∈ s)
    (hΦ : ContDiffOn ℝ 1 Φ (s ×ˢ Icc 0 1)) (hΦx₀ : ∀ t ∈ Icc (0 : ℝ) 1, Φ (x₀, t) = c)
    (hω : DifferentiableAt ℝ ω c) (hωc : ω c = 0) :
    HasFDerivAt (cylinderHomotopy fun p ↦
        (ω (Φ p)).compContinuousLinearMap (fderivWithin ℝ Φ (s ×ˢ Icc 0 1) p))
      (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) x₀ := by
  set K := s ×ˢ Icc (0 : ℝ) 1
  set D := fderivWithin ℝ Φ K
  have hK : UniqueDiffOn ℝ K := UniqueDiffOn.prod hs.uniqueDiffOn (uniqueDiffOn_Icc zero_lt_one)
  -- `ω` is `O(‖z - c‖)` near `c`, and `Φ` is uniformly `L`-Lipschitz in `y` near `x₀`.
  obtain ⟨Cω, hCω, hωO⟩ := hω.isBigO_sub.exists_pos
  obtain ⟨ρ, hρ, hωρ⟩ := Metric.eventually_nhds_iff.1 hωO.bound
  obtain ⟨L, hL, r, hr, hlip⟩ := exists_forall_norm_sub_le_of_forall_apply_eq hs hx₀ hΦ hΦx₀
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  -- The time derivative of `Φ` is uniformly small near `{x₀} × [0, 1]`.
  set δ := ε / (Cω * L ^ (k + 1))
  have hδ : 0 < δ := by positivity
  have hA := eventually_forall_Icc_norm_lt (G := fun p ↦ D p (0, 1)) (a := δ) hs hx₀
    ((hΦ.continuousOn_fderivWithin hK le_rfl).clm_apply continuousOn_const) fun t ht ↦ by
      rw [show D (x₀, t) (0, 1) = 0 from fderivWithin_apply_zero_one_eq_zero_of_forall_eq hx₀
        (hΦ.differentiableOn one_ne_zero) hΦx₀ ht, norm_zero]
      exact hδ
  -- The bound `ε ‖y - x₀‖` on the cylinder homotopy operator, for `y` near `x₀`.
  have hbound : ∀ᶠ y in 𝓝 x₀, ‖cylinderHomotopy (fun p ↦ (ω (Φ p)).compContinuousLinearMap
      (D p)) y‖ ≤ ε * ‖y - x₀‖ := by
    filter_upwards [hA, Metric.ball_mem_nhds x₀ hr,
      Metric.ball_mem_nhds x₀ (div_pos hρ hL)] with y hyA hyr hyρ
    have hΦρ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (Φ (y, t)) c < ρ := by
      rw [dist_eq_norm]
      refine ((hlip y hyr).2 t ht).2.trans_lt ?_
      rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hL] at hyρ
      linarith
    refine (norm_cylinderHomotopy_pullback_le (B := Cω * (L * ‖y - x₀‖)) (A := δ) (L := L)
      (fun t ht ↦ ?_) (fun t ht ↦ (hyA.2 t ht).le) fun t ht ↦ ((hlip y hyr).2 t ht).1).trans ?_
    · have h := hωρ (hΦρ t ht)
      rw [hωc, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left ((hlip y hyr).2 t ht).2 hCω.le)
    · rw [show Cω * (L * ‖y - x₀‖) * δ * L ^ k = ε * ‖y - x₀‖ * (Cω * L ^ (k + 1) / (Cω *
        L ^ (k + 1))) by simp only [δ]; ring, div_self (by positivity), mul_one]
  have h0 : cylinderHomotopy (fun p ↦ (ω (Φ p)).compContinuousLinearMap (D p)) x₀ = 0 :=
    norm_le_zero_iff.1 (by simpa using hbound.self_of_nhds)
  filter_upwards [nhdsWithin_le_nhds hbound] with y hy
  simpa [h0] using hy

end Stationary

end TauCeti

open TauCeti

variable {E N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ}

/-- A closed form of positive degree on an adapted open set, vanishing as a full ambient
tensor on the zero section, has a relative primitive of the same regularity whose value and
Fréchet derivative both vanish along that section. -/
theorem IsOpen.exists_contDiffOn_relative_primitive_fderiv_eq_zero {s : Set (E × N)}
    (hso : IsOpen s) {r : ℕ∞} (hr : 1 ≤ r)
    {ω : E × N → (E × N) [⋀^Fin (k + 1)]→L[ℝ] F}
    (hω : ContDiffOn ℝ r ω s)
    (hscale : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, (x.1, t • x.2) ∈ s)
    (hclosed : ∀ x ∈ s, extDeriv ω x = 0)
    (hzero : ∀ q : E, (q, (0 : N)) ∈ s → ω (q, 0) = 0) :
    ∃ β : E × N → (E × N) [⋀^Fin k]→L[ℝ] F,
      ContDiffOn ℝ r β s ∧ (∀ q : E, β (q, 0) = 0) ∧
      (∀ q : E, (q, (0 : N)) ∈ s → fderiv ℝ β (q, 0) = 0) ∧
      ∀ x ∈ s, extDeriv β x = ω x := by
  refine ⟨fiberwisePoincareHomotopy ω,
    hso.contDiffOn_fiberwisePoincareHomotopy hω hscale,
    fiberwisePoincareHomotopy_zeroSection ω, ?_, ?_⟩
  · intro q hq
    exact (hasFDerivAt_fiberwisePoincareHomotopy_zeroSection
      (hω.continuousOn.continuousAt (hso.mem_nhds hq)) (hzero q hq)).fderiv
  · intro x hx
    exact hso.extDeriv_fiberwisePoincareHomotopy_eq
      (hω.of_le (by exact_mod_cast hr)) hscale hclosed
      (fun q hq ↦ by ext v; simp [hzero q hq]) hx
