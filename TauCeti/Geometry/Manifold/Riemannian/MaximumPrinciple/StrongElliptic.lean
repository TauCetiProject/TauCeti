/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.ChainRule
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The strong maximum principle for nonnegative supersolutions

Let `M` be a boundaryless Riemannian manifold, `c : M → ℝ` continuous, and `φ ≥ 0` a `C²`
function with

`Δφ ≤ c φ`,

where `Δ = div grad` is `TauCeti.Manifold.laplaceBeltrami`; equivalently `φ` is a nonnegative
supersolution of the Schrödinger operator `Δ⁺ + c`, `Δ⁺ = -Δ`. If `M` is preconnected and `φ` is
positive at one point, then `φ` is positive everywhere
(`TauCeti.Manifold.pos_of_laplaceBeltrami_le_mul`). No sign condition on `c` is needed, since
`c φ ≤ K φ` for any upper bound `K` of `c` on a compact set. This is the positivity statement
behind simplicity and positivity of the lowest eigenfunction of `Δ⁺ + c` on a closed manifold.

The proof is Hopf's barrier argument, run on the manifold. Around a point where `φ > 0`, read
`M` in a chart `G` with values in a Euclidean space and let `s = ‖G - G y‖²`. On a compact chart
annulus `r ≤ ‖G - G y‖ ≤ R` the function `s` has no critical point, so the chain rule
`Δ(e^{-α s}) = e^{-α s} (α² ‖∇s‖² - α Δs)` makes
`V = e^{-α s} - e^{-α R²}` satisfy `ΔV > K V` for `α` large. With `m > 0` below `φ` on the inner
sphere, `w = m V - φ` is nonpositive on both spheres and cannot have a nonnegative interior
maximum, since there `Δw ≤ 0` while `Δw > K w`. Hence `φ ≥ m V > 0` on the whole open chart ball
of radius `R`. So the positivity set of `φ` is open and closed.

`TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.Strong` proves the corresponding
statement for heat supersolutions with evolving metrics on manifolds modelled on an inner
product space; the statement here holds for every boundaryless model.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 3.4 and Theorem 3.5.
* E. Hopf, *A remark on linear elliptic differential equations of second order*, Proc. Amer.
  Math. Soc. 3 (1952), 791–793.
-/

public section

open Bundle Filter Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On a compact set `C`, a `C²` function which is nonpositive on `C \ interior C`, and negative
at every interior point where its Laplacian is nonpositive, is nonpositive on `C`. -/
private theorem nonpos_of_forall_mem_interior_of_laplaceBeltrami_nonpos [I.Boundaryless]
    {C : Set M} (hC : IsCompact C) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 2 w)
    (hint : ∀ x ∈ interior C, laplaceBeltrami I w x ≤ 0 → w x < 0)
    (hbdry : ∀ x ∈ C \ interior C, w x ≤ 0) {z : M} (hz : z ∈ C) : w z ≤ 0 := by
  obtain ⟨x₀, hx₀, hmax⟩ := hC.exists_isMaxOn ⟨z, hz⟩ hw.continuous.continuousOn
  refine (hmax hz).trans ?_
  by_cases hx₀i : x₀ ∈ interior C
  · exact (hint x₀ hx₀i (laplaceBeltrami_nonpos_of_isLocalMax (hw x₀)
      BoundarylessManifold.isInteriorPoint
      (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hx₀i)))).le
  · exact hbdry x₀ ⟨hx₀, hx₀i⟩

/-- The Laplacian of `e^{-α s} - a` is `e^{-α s} (α² ‖∇s‖² - α Δs)`. -/
private theorem laplaceBeltrami_exp_neg_mul_sub {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) 2 s)
    (α a : ℝ) (x : M) :
    laplaceBeltrami I (fun y ↦ Real.exp (-α * s y) - a) x =
      Real.exp (-α * s x) * (α ^ 2 * ‖mgradient I s x‖ ^ 2 - α * laplaceBeltrami I s x) := by
  let h : ℝ → ℝ := fun t ↦ Real.exp (-α * t) - a
  have hh : ContDiff ℝ 2 h :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  have hd (t : ℝ) : HasDerivAt h (-α * Real.exp (-α * t)) t := by
    have := (((hasDerivAt_id t).const_mul (-α)).exp).sub_const a
    simpa [h, mul_comm] using this
  have hd' : deriv h = fun t ↦ -α * Real.exp (-α * t) := funext fun t ↦ (hd t).deriv
  have hd'' (t : ℝ) : deriv (deriv h) t = α ^ 2 * Real.exp (-α * t) := by
    rw [hd']
    have : HasDerivAt (fun t ↦ -α * Real.exp (-α * t)) (-α * (Real.exp (-α * t) * -α)) t := by
      simpa using (((hasDerivAt_id t).const_mul (-α)).exp).const_mul (-α)
    rw [this.deriv]
    ring
  have hcomp := laplaceBeltrami_comp_of_contMDiffAt hh.contDiffAt (hs x)
  rw [hd'', hd'] at hcomp
  -- The function is `h ∘ s` up to beta reduction.
  calc laplaceBeltrami I (fun y ↦ Real.exp (-α * s y) - a) x = laplaceBeltrami I (h ∘ s) x := rfl
    _ = _ := by rw [hcomp]; ring

/-- On a compact set where `s` has no critical point, `α² ‖∇s‖² - α Δs` exceeds any given
constant once `α` is large. -/
private theorem exists_lt_sq_mul_norm_sq_mgradient_sub_mul_laplaceBeltrami
    {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) 2 s) {C : Set M} (hC : IsCompact C)
    (hcrit : ∀ x ∈ C, mvfderiv I s x ≠ 0) (K : ℝ) :
    ∃ α > 0, ∀ x ∈ C, K < α ^ 2 * ‖mgradient I s x‖ ^ 2 - α * laplaceBeltrami I s x := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₁, hx₁, hmin⟩ := hC.exists_isMinOn hne
    (continuous_norm_sq_mgradient (hs.of_le one_le_two)).continuousOn
  have hδ : 0 < ‖mgradient I s x₁‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 fun h ↦ hcrit x₁ hx₁ (mgradient_eq_zero_iff.1 h))
  obtain ⟨Λ, hΛ⟩ := hC.bddAbove_image (continuous_laplaceBeltrami hs).continuousOn
  set δ := ‖mgradient I s x₁‖ ^ 2
  set L := max Λ 0
  set α := max 1 ((L + |K| + 1) / δ)
  have hα1 : 1 ≤ α := le_max_left _ _
  have hαδ : L + |K| + 1 ≤ α * δ := (div_le_iff₀ hδ).1 (le_max_right _ _)
  refine ⟨α, one_pos.trans_le hα1, fun x hx ↦ ?_⟩
  have hg : δ ≤ ‖mgradient I s x‖ ^ 2 := hmin hx
  have hl : laplaceBeltrami I s x ≤ L := (hΛ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hα0 : 0 ≤ α := zero_le_one.trans hα1
  have h1 := mul_le_mul_of_nonneg_left hg (sq_nonneg α)
  have h2 := mul_le_mul_of_nonneg_left hl hα0
  have h3 : α * (|K| + 1) ≤ α * (α * δ - L) := mul_le_mul_of_nonneg_left (by linarith) hα0
  have h4 : |K| + 1 ≤ α * (|K| + 1) := le_mul_of_one_le_left (by positivity) hα1
  nlinarith [le_abs_self K]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- If `Φ` inverts `G` from a closed ball onto `W`, then the part of `W` that `G` maps into a
compact subset of the ball is compact. -/
private theorem isCompact_inter_preimage {G : M → F} {W : Set M} {Φ : F → M} {b : F} {ρ : ℝ}
    (hΦ : ContinuousOn Φ (closedBall b ρ)) (hΦW : MapsTo Φ (closedBall b ρ) W)
    (hGΦ : ∀ v ∈ closedBall b ρ, G (Φ v) = v) (hΦG : ∀ x ∈ W, Φ (G x) = x) {A : Set F}
    (hA : IsCompact A) (hAb : A ⊆ closedBall b ρ) : IsCompact (W ∩ G ⁻¹' A) := by
  have heq : W ∩ G ⁻¹' A = Φ '' A := by
    ext x
    refine ⟨fun hx ↦ ⟨G x, hx.2, hΦG x hx.1⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact ⟨hΦW (hAb hv), by simpa only [mem_preimage, hGΦ v (hAb hv)] using hv⟩
  rw [heq]
  exact hA.image_of_continuousOn (hΦ.mono hAb)

/-- **Barrier comparison.** Let `V = e^{-α s} - a` with `a ≥ 0`, where `K < α² ‖∇s‖² - α Δs` on
the interior of a compact set `C`, and let `φ` satisfy `Δφ ≤ K φ` there. If `m V ≤ φ` on
`C \ interior C` with `m > 0` and `K > 0`, then `m V ≤ φ` on `C`. -/
private theorem mul_le_of_barrier [I.Boundaryless] {C : Set M} (hC : IsCompact C)
    {s φ : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) 2 s) (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {α a m K : ℝ}
    (ha : 0 ≤ a) (hm : 0 < m) (hK : 0 < K)
    (hα : ∀ x ∈ interior C, K < α ^ 2 * ‖mgradient I s x‖ ^ 2 - α * laplaceBeltrami I s x)
    (hΔ : ∀ x ∈ interior C, laplaceBeltrami I φ x ≤ K * φ x)
    (hbdry : ∀ x ∈ C \ interior C, m * (Real.exp (-α * s x) - a) ≤ φ x)
    {z : M} (hz : z ∈ C) : m * (Real.exp (-α * s z) - a) ≤ φ z := by
  have hV : ContMDiff I 𝓘(ℝ) 2 (fun x ↦ Real.exp (-α * s x) - a) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).contMDiff.comp hs
  have hmV : ContMDiff I 𝓘(ℝ) 2 (m • fun x ↦ Real.exp (-α * s x) - a) :=
    contMDiff_const.mul hV
  have hw : ContMDiff I 𝓘(ℝ) 2 ((m • fun x ↦ Real.exp (-α * s x) - a) - φ) := hmV.sub hφ
  have h := nonpos_of_forall_mem_interior_of_laplaceBeltrami_nonpos hC
    hw (fun x hx hΔw ↦ ?_) (fun x hx ↦ ?_) hz
  · simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonpos] using h
  · rw [laplaceBeltrami_sub I hmV hφ, laplaceBeltrami_smul I m hV,
      laplaceBeltrami_exp_neg_mul_sub hs] at hΔw
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hexp := Real.exp_pos (-α * s x)
    -- `m K e^{-α s} < m ΔV ≤ Δφ ≤ K φ`, so `m V ≤ m e^{-α s} < φ`.
    have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hα x hx) hexp) hm
    have h2 : m * Real.exp (-α * s x) < φ x := by nlinarith [hΔ x hx]
    nlinarith
  · simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonpos] using hbdry x hx

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The squared distance to `a`, read in a chart through `toEuclidean`, has nonzero differential
at every point of the chart source where it does not vanish. -/
private theorem mvfderiv_norm_toEuclidean_extChartAt_sub_sq_ne_zero (p : M) {x : M}
    (hx : x ∈ (extChartAt I p).source) {a : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hne : toEuclidean (extChartAt I p x) ≠ a) :
    mvfderiv I (fun y ↦ ‖toEuclidean (extChartAt I p y) - a‖ ^ 2) x ≠ 0 := by
  set T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  set u := T (extChartAt I p x) - a
  let ψ : E → ℝ := fun w ↦ ‖T w - a‖ ^ 2
  have hψ : HasFDerivAt ψ (2 • (innerSL ℝ u).comp (T : E →L[ℝ] _)) (extChartAt I p x) :=
    (T.hasFDerivAt.sub_const a).norm_sq
  have hcomp : (fun y ↦ ‖T (extChartAt I p y) - a‖ ^ 2) = ψ ∘ extChartAt I p := rfl
  rw [hcomp, Ne, mvfderiv_comp_eq_zero_iff_of_isInvertible hψ.differentiableAt.mdifferentiableAt
    (isInvertible_mfderiv_extChartAt hx), mvfderiv_eq_fderiv, hψ.fderiv,
    ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff]
  intro h
  have h' := DFunLike.congr_fun h (T.symm u)
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply, smul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero,
    u] at h'
  exact hne h'

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- **Euclidean coordinates around a point.** There are a smooth map `G` from `M` to a Euclidean
space, an open neighbourhood `W` of `p`, and a closed ball about `G p` on which a continuous `Φ`
inverts `G` with values in `W`. On `W` the squared distances `‖G - a‖²` have no critical points
off `G ⁻¹' {a}`. -/
private theorem exists_euclidean_coordinates [I.Boundaryless] [T2Space M] (p : M) :
    ∃ (G : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (W : Set M)
      (Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M) (ρ : ℝ),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 2 G ∧ IsOpen W ∧ p ∈ W ∧
      0 < ρ ∧ (∀ x ∈ W, ∀ a, G x ≠ a → mvfderiv I (fun y ↦ ‖G y - a‖ ^ 2) x ≠ 0) ∧
      ContinuousOn Φ (closedBall (G p) ρ) ∧ MapsTo Φ (closedBall (G p) ρ) W ∧
      (∀ v ∈ closedBall (G p) ρ, G (Φ v) = v) ∧ ∀ x ∈ W, Φ (G x) = x := by
  set e := extChartAt I p
  set T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  -- A globally smooth map with the germ of the chart at `p`, composed with `T`.
  obtain ⟨F₀, hF₀⟩ := exists_contMDiffMap_eventuallyEq_extChartAt (I := I) p
  obtain ⟨W₀, hW₀e, hW₀, hpW₀⟩ := eventually_nhds_iff.1 hF₀
  set W := W₀ ∩ e.source
  have hW : IsOpen W := hW₀.inter (isOpen_extChartAt_source p)
  have hpW : p ∈ W := ⟨hpW₀, mem_extChartAt_source p⟩
  set G : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x ↦ T (F₀ x)
  have hGW (x : M) (hx : x ∈ W) : G x = T (e x) := congrArg T (hW₀e x hx.1)
  set Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M := fun v ↦ e.symm (T.symm v)
  have hΦc : ContinuousOn Φ (T.symm ⁻¹' e.target) :=
    (continuousOn_extChartAt_symm p).comp T.symm.continuous.continuousOn fun _ hv ↦ hv
  have hO := hΦc.isOpen_inter_preimage
    ((isOpen_extChartAt_target p).preimage T.symm.continuous) hW
  have hpO : G p ∈ T.symm ⁻¹' e.target ∩ Φ ⁻¹' W := by
    simp only [mem_inter_iff, mem_preimage, hGW p hpW, ContinuousLinearEquiv.symm_apply_apply, Φ,
      e.left_inv (mem_extChartAt_source p)]
    exact ⟨mem_extChartAt_target p, hpW⟩
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hO (G p) hpO
  have hsub : closedBall (G p) (ρ₀ / 2) ⊆ T.symm ⁻¹' e.target ∩ Φ ⁻¹' W :=
    (closedBall_subset_ball (half_lt_self hρ₀)).trans hball
  refine ⟨G, W, Φ, ρ₀ / 2, T.contDiff.contMDiff.comp (F₀.contMDiff.of_le (by simp)), hW, hpW,
    half_pos hρ₀, fun x hx a hne ↦ ?_, hΦc.mono fun v hv ↦ (hsub hv).1,
    fun v hv ↦ (hsub hv).2, fun v hv ↦ ?_, fun x hx ↦ ?_⟩
  · have heq : (fun y ↦ ‖G y - a‖ ^ 2) =ᶠ[𝓝 x] fun y ↦ ‖T (e y) - a‖ ^ 2 :=
      eventually_of_mem (hW.mem_nhds hx) fun y hy ↦ by simp only [hGW y hy]
    rw [heq.mvfderiv_eq]
    exact mvfderiv_norm_toEuclidean_extChartAt_sub_sq_ne_zero p hx.2 (by rwa [← hGW x hx])
  · rw [hGW _ (hsub hv).2, e.right_inv (hsub hv).1, ContinuousLinearEquiv.apply_symm_apply]
  · simp only [Φ, hGW x hx, ContinuousLinearEquiv.symm_apply_apply, e.left_inv hx.2]

/-- **The barrier on a chart annulus.** Let `Φ` invert `G` from a closed ball into the open set
`W`, on which `‖G - G y‖²` has no critical points off `G ⁻¹' {G y}`, and let the closed ball of
radius `R` about `G y` lie in that ball. If `φ ≥ 0` with `Δφ ≤ c φ` is at least `m > 0` at the
points of `W` within `r > 0` of `G y`, then `φ` is positive at every `z ∈ W` with
`r ≤ ‖G z - G y‖ < R`. -/
private theorem pos_of_le_norm_sub_of_norm_sub_lt [I.Boundaryless] {φ c : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hc : Continuous c) (hnonneg : ∀ x, 0 ≤ φ x)
    (hΔ : ∀ x, laplaceBeltrami I φ x ≤ c x * φ x) {G : M → F} (hG : ContMDiff I 𝓘(ℝ, F) 2 G)
    {W : Set M} (hW : IsOpen W)
    (hcrit : ∀ x ∈ W, ∀ a, G x ≠ a → mvfderiv I (fun y ↦ ‖G y - a‖ ^ 2) x ≠ 0)
    {Φ : F → M} {b : F} {ρ : ℝ} (hΦ : ContinuousOn Φ (closedBall b ρ))
    (hΦW : MapsTo Φ (closedBall b ρ) W) (hGΦ : ∀ v ∈ closedBall b ρ, G (Φ v) = v)
    (hΦG : ∀ x ∈ W, Φ (G x) = x) {y z : M} (hz : z ∈ W) {r R m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hball : closedBall (G y) R ⊆ closedBall b ρ)
    (hinner : ∀ x ∈ W, ‖G x - G y‖ ≤ r → m ≤ φ x) (hrz : r ≤ ‖G z - G y‖)
    (hzR : ‖G z - G y‖ < R) : 0 < φ z := by
  have hn : Continuous fun v : F ↦ ‖v - G y‖ := (continuous_id.sub continuous_const).norm
  set C := W ∩ G ⁻¹' ({v | r ≤ ‖v - G y‖} ∩ closedBall (G y) R)
  have hC : IsCompact C := isCompact_inter_preimage hΦ hΦW hGΦ hΦG
    ((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const hn))
    (inter_subset_right.trans hball)
  -- Points of `W` strictly inside the annulus are interior points of `C`.
  have hint (x : M) (hx : x ∈ W) (hrx : r < ‖G x - G y‖) (hxR : ‖G x - G y‖ < R) :
      x ∈ interior C :=
    interior_maximal (s := C) (t := W ∩ G ⁻¹' ({v | r < ‖v - G y‖} ∩ {v | ‖v - G y‖ < R}))
      (fun x' hx' ↦ by
        simp only [C, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_closedBall_iff_norm] at hx' ⊢
        exact ⟨hx'.1, hx'.2.1.le, hx'.2.2.le⟩)
      (hW.inter (((isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)).preimage
        hG.continuous)) ⟨hx, hrx, hxR⟩
  set s : M → ℝ := fun x ↦ ‖G x - G y‖ ^ 2
  have hs : ContMDiff I 𝓘(ℝ) 2 s :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contMDiff.comp hG
  obtain ⟨K₀, hK₀⟩ := hC.bddAbove_image hc.continuousOn
  obtain ⟨α, hα, hαC⟩ := exists_lt_sq_mul_norm_sq_mgradient_sub_mul_laplaceBeltrami hs hC
    (fun x hx ↦ hcrit x hx.1 _ fun h ↦ by
      have h' : r ≤ ‖G x - G y‖ := hx.2.1
      rw [h, sub_self, norm_zero] at h'
      linarith)
    (max K₀ 0 + 1)
  have hkey := mul_le_of_barrier hC hs hφ (Real.exp_pos (-α * R ^ 2)).le hm (by positivity)
    (fun x hx ↦ hαC x (interior_subset hx))
    (fun x hx ↦ (hΔ x).trans (mul_le_mul_of_nonneg_right ((hK₀ ⟨x, interior_subset hx, rfl⟩).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))) (hnonneg x)))
    (fun x hx ↦ ?_) (z := z) ⟨hz, hrz, mem_closedBall_iff_norm.2 hzR.le⟩
  · -- `s z < R²`, so the barrier is positive at `z`.
    have hsz : s z < R ^ 2 := pow_lt_pow_left₀ hzR (norm_nonneg _) two_ne_zero
    have := Real.exp_lt_exp.2 (show -α * R ^ 2 < -α * s z by nlinarith)
    nlinarith
  · obtain ⟨⟨hxW, -, hxR⟩, hxi⟩ := hx
    rw [mem_closedBall_iff_norm] at hxR
    by_cases hxr : ‖G x - G y‖ ≤ r
    · -- On the inner sphere `m V ≤ m ≤ φ`.
      have : Real.exp (-α * s x) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ s x := sq_nonneg _
        nlinarith)
      nlinarith [hinner x hxW hxr, Real.exp_pos (-α * R ^ 2)]
    · -- On the outer sphere `V = 0`.
      have hxR' : ‖G x - G y‖ = R :=
        le_antisymm hxR (not_lt.1 fun h ↦ hxi (hint x hxW (not_le.1 hxr) h))
      simp only [s, hxR', sub_self, mul_zero]
      exact hnonneg x

/-- **Positivity spreads over a neighbourhood.** Every point has a neighbourhood `U` on which `φ`
is positive as soon as it is positive at one point of `U`. -/
private theorem exists_mem_nhds_forall_pos [I.Boundaryless] [T2Space M] {φ c : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hc : Continuous c) (hnonneg : ∀ x, 0 ≤ φ x)
    (hΔ : ∀ x, laplaceBeltrami I φ x ≤ c x * φ x) (p : M) :
    ∃ U ∈ 𝓝 p, ∀ y ∈ U, 0 < φ y → ∀ z ∈ U, 0 < φ z := by
  obtain ⟨G, W, Φ, ρ, hG, hW, hpW, hρ, hcrit, hΦ, hΦW, hGΦ, hΦG⟩ :=
    exists_euclidean_coordinates (I := I) p
  refine ⟨W ∩ G ⁻¹' ball (G p) (ρ / 4),
    (hW.inter (isOpen_ball.preimage hG.continuous)).mem_nhds ⟨hpW, mem_ball_self (by positivity)⟩,
    fun y hy hpos z hz ↦ ?_⟩
  have hyp : dist (G y) (G p) < ρ / 4 := hy.2
  have hzp : dist (G z) (G p) < ρ / 4 := hz.2
  have hball : closedBall (G y) (ρ / 2) ⊆ closedBall (G p) ρ :=
    closedBall_subset_closedBall' (by linarith)
  have hzy : ‖G z - G y‖ < ρ / 2 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (G z) (G y) (G p)]
  -- `φ > φ y / 2` near `G y`; this seeds the barrier on an annulus about `G y`.
  have hcont : ContinuousAt (φ ∘ Φ) (G y) := (hφ.continuous.comp_continuousOn hΦ).continuousAt
    (mem_of_superset (closedBall_mem_nhds _ (by positivity)) hball)
  obtain ⟨r', hr', hr'φ⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds
    (show φ y / 2 < (φ ∘ Φ) (G y) by rw [comp_apply, hΦG y hy.1]; linarith)))
  have hinner (x : M) (hx : x ∈ W) (hxr : ‖G x - G y‖ < r') : φ y / 2 < φ x := by
    have h := hr'φ (by rwa [dist_eq_norm])
    rwa [comp_apply, hΦG x hx] at h
  by_cases hzr : ‖G z - G y‖ < r'
  · exact (half_pos hpos).trans (hinner z hz.1 hzr)
  exact pos_of_le_norm_sub_of_norm_sub_lt hφ hc hnonneg hΔ hG hW hcrit hΦ hΦW hGΦ hΦG hz.1
    (half_pos hr') (half_pos hpos) hball (fun x hx hxr ↦ (hinner x hx (by linarith)).le)
    (by linarith) hzy

/-- **The strong maximum principle for nonnegative supersolutions.** On a preconnected
boundaryless Riemannian manifold, let `c` be continuous and let `φ ≥ 0` be a `C²` function with
`Δφ ≤ c φ`, where `Δ = div grad`. If `φ` is positive at one point, then it is positive
everywhere. -/
theorem pos_of_laplaceBeltrami_le_mul [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
    {φ c : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hc : Continuous c) (hnonneg : ∀ x, 0 ≤ φ x)
    (hΔ : ∀ x, laplaceBeltrami I φ x ≤ c x * φ x) {p : M} (hp : 0 < φ p) (x : M) : 0 < φ x := by
  -- The positivity set is open, and closed by the local spreading of positivity.
  have hclosed : IsClosed {x | 0 < φ x} := by
    refine closure_subset_iff_isClosed.1 fun q hq ↦ ?_
    obtain ⟨U, hU, hUpos⟩ := exists_mem_nhds_forall_pos hφ hc hnonneg hΔ q
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff_nhds.1 hq U hU
    exact hUpos y hyU hy q (mem_of_mem_nhds hU)
  have h := IsClopen.eq_univ ⟨hclosed, isOpen_lt continuous_const hφ.continuous⟩ ⟨p, hp⟩
  have hx : x ∈ {x | 0 < φ x} := h ▸ mem_univ x
  exact hx

end TauCeti.Manifold
