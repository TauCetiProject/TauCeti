/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Integrals of two-forms over cylinders in a Euclidean retract

Let `M` be a compact manifold realized as a retract in a normed space `E'`: a map `e : M → E'` with
values in an open set `V` and a map `R : E' → M`, `C¹` on `V`, with `R ∘ e = id`. Every closed
manifold is one, by a tubular neighbourhood of a Whitney embedding
(`IsCompact.exists_euclidean_retraction`). The integral of a two-form `φ` over a map `u` of a
rectangle into `M` is controlled through the composite `e ∘ u`, since `u^* φ` is the pullback by
`e ∘ u` of the form `R^* φ` on `V`.

* The integrand `φ(∂ₛu, ∂ₜu)` is at most `A ‖d(e ∘ u)‖²`, for a constant `A` that depends only on
  `φ`.
* If `φ` is closed and the loops `u(s, ·)`, `s ∈ [s₁, s₂]`, of a cylinder all stay `ε`-close to the
  first one, for a small `ε` that does not depend on the cylinder, then the integral of `φ` over the
  cylinder is bounded by a constant which depends only on a bound for the derivative of `e ∘ u`
  along its two end loops. Neither the length `s₂ - s₁` nor the derivative of `u` inside the
  cylinder enters: the cylinder can be contracted to its first loop through the segments of `E'`,
  retracted to `M` by `R`, and by Stokes' theorem its integral is minus that over the annulus swept
  out by its last loop.

The second bound is the form in which a long thin neck of a holomorphic curve or of a Floer
trajectory carries a bounded amount of every closed two-form.

## Main results

* `TauCeti.IsSmoothForm.exists_forall_norm_apply_mfderiv_le_of_isCompact`: over a compact set, the
  pullback of a continuous two-form by a `C¹` map is a bounded two-form.
* `TauCeti.IsSmoothForm.exists_forall_norm_apply_mfderiv_le_sq`: the integrand of a two-form over
  `u` is at most `A ‖d(e ∘ u)‖²`.
* `TauCeti.exists_pos_forall_exists_forall_norm_rectangleIntegral_le`: the integral of a closed
  two-form over a narrow cylinder is bounded through its two end loops.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 4.7 (long thin cylinders).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Chapters 6 (tubular
  neighbourhoods) and 16 (Stokes' theorem).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped Interval Manifold

namespace TauCeti

variable {E H M F E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {φ : RoughForm I M F 2} {e : M → E'} {R : E' → M} {V K : Set E'}

/-! ### Bounds for the integrand -/

/-- **The pullback of a continuous two-form is bounded over compact sets.** Let `R` be a map from a
normed space `E'` into a manifold `M`, `C¹` on an open set `V`, and `φ` a continuous two-form on
`M`. Over a compact subset `K` of `V` there is a constant `A ≥ 0` with
`‖φ(dR v, dR w)‖ ≤ A ‖v‖ ‖w‖`. -/
theorem IsSmoothForm.exists_forall_norm_apply_mfderiv_le_of_isCompact [IsManifold I 1 M]
    (hφ : IsSmoothForm I 0 φ) (hV : IsOpen V) (hR : ContMDiffOn 𝓘(ℝ, E') I 1 R V)
    (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ A, 0 ≤ A ∧ ∀ y ∈ K, ∀ v w : E', ‖φ (R y) ![mfderiv 𝓘(ℝ, E') I R y v,
      mfderiv 𝓘(ℝ, E') I R y w]‖ ≤ A * ‖v‖ * ‖w‖ := by
  -- The pullback is a continuous family of alternating forms on `E'` over `V`.
  let ψ : E' → E' [⋀^Fin 2]→L[ℝ] F := TauCeti.mpullback 𝓘(ℝ, E') I R φ
  have hψ : ContinuousOn ψ V := fun y hy ↦
    (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
      ((hφ.contMDiff (R y)).mpullback_form (hR.contMDiffAt (hV.mem_nhds hy))
        (by norm_num)).contMDiffWithinAt).continuousWithinAt
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hψ.mono hKV)
  refine ⟨max A 0, le_max_right _ _, fun y hy v w ↦ ?_⟩
  calc ‖φ (R y) ![mfderiv 𝓘(ℝ, E') I R y v, mfderiv 𝓘(ℝ, E') I R y w]‖
      = ‖ψ y ![v, w]‖ := congrArg norm (mpullback_apply_pair R φ y v w).symm
    _ ≤ ‖ψ y‖ * ∏ i, ‖(![v, w] : Fin 2 → E') i‖ := (ψ y).le_opNorm _
    _ = ‖ψ y‖ * ‖v‖ * ‖w‖ := by simp [Fin.prod_univ_two, mul_assoc]
    _ ≤ max A 0 * ‖v‖ * ‖w‖ := by gcongr; exact (hA y hy).trans (le_max_left _ _)

/-- The derivative of a composite `R ∘ L` of a differentiable map `L` of the plane into a normed
space and a differentiable map `R` into a manifold, on a vector. -/
private theorem mfderiv_comp_apply_of_differentiableAt {L : ℝ × ℝ → E'} {z : ℝ × ℝ}
    (hL : DifferentiableAt ℝ L z) (hR : MDifferentiableAt 𝓘(ℝ, E') I R (L z)) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (R ∘ L) z v = mfderiv 𝓘(ℝ, E') I R (L z) (fderiv ℝ L z v) := by
  rw [(hR.hasMFDerivAt.comp z hL.hasFDerivAt.hasMFDerivAt).mfderiv]
  exact ContinuousLinearMap.comp_apply _ _ _

/-- **The integrand of a two-form is quadratic in the derivative.** Let `M` be a compact manifold
which is a retract of an open subset `V` of a normed space, through `e : M → V` and `R : V → M` of
class `C¹` with `R ∘ e = id`. For every continuous two-form `φ` on `M` there is a constant `A ≥ 0`
such that `‖φ(∂ₛu, ∂ₜu)‖ ≤ A ‖d(e ∘ u)‖²` for every map `u` of the plane into `M`, at every point
where `u` is differentiable. -/
theorem IsSmoothForm.exists_forall_norm_apply_mfderiv_le_sq [IsManifold I 1 M] [CompactSpace M]
    (hφ : IsSmoothForm I 0 φ) (he : ContMDiff I 𝓘(ℝ, E') 1 e) (hV : IsOpen V)
    (heV : ∀ x, e x ∈ V) (hR : ContMDiffOn 𝓘(ℝ, E') I 1 R V) (hRe : ∀ x, R (e x) = x) :
    ∃ A, 0 ≤ A ∧ ∀ (u : ℝ × ℝ → M) (z : ℝ × ℝ), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      ‖φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤
        A * ‖fderiv ℝ (e ∘ u) z‖ ^ 2 := by
  obtain ⟨A, hA₀, hA⟩ := hφ.exists_forall_norm_apply_mfderiv_le_of_isCompact hV hR
    (isCompact_range he.continuous) (range_subset_iff.2 heV)
  refine ⟨A, hA₀, fun u z hu ↦ ?_⟩
  have hL : DifferentiableAt ℝ (e ∘ u) z :=
    mdifferentiableAt_iff_differentiableAt.1 ((he.mdifferentiableAt one_ne_zero).comp z hu)
  have hRu : R ∘ e ∘ u = u := funext fun w ↦ hRe (u w)
  have hd (v : ℝ × ℝ) := mfderiv_comp_apply_of_differentiableAt hL
    ((hR.contMDiffAt (hV.mem_nhds (heV (u z)))).mdifferentiableAt one_ne_zero) v
  rw [hRu] at hd
  have h := hA (e (u z)) (mem_range_self _) (fderiv ℝ (e ∘ u) z (1, 0)) (fderiv ℝ (e ∘ u) z (0, 1))
  rw [hRe] at h
  rw [hd, hd]
  refine h.trans ?_
  have h₁ : ‖fderiv ℝ (e ∘ u) z (1, 0)‖ ≤ ‖fderiv ℝ (e ∘ u) z‖ := by
    simpa using (fderiv ℝ (e ∘ u) z).le_opNorm (1, 0)
  have h₂ : ‖fderiv ℝ (e ∘ u) z (0, 1)‖ ≤ ‖fderiv ℝ (e ∘ u) z‖ := by
    simpa using (fderiv ℝ (e ∘ u) z).le_opNorm (0, 1)
  rw [sq, ← mul_assoc]
  gcongr

/-! ### Narrow cylinders -/

/-- The annulus swept out by contracting the loop `δ` to the loop `γ` along the segments of `E'`:
the point at the parameter `p(c)`, for the profile `p = Real.smoothTransition`, of the segment from
`γ t` to `δ t`. -/
private def segmentSweep (γ δ : ℝ → E') (p : ℝ × ℝ) : E' :=
  AffineMap.lineMap (γ p.1) (δ p.1) (smoothTransition p.2)

/-- The partial derivatives of the annulus `segmentSweep γ δ` at `(t, c)`: in `t` it interpolates
between the velocities of `γ` and `δ`, and in `c` it is a multiple of `δ t - γ t`. -/
private theorem hasFDerivAt_segmentSweep {γ δ : ℝ → E'} {γ' δ' : E'} {p : ℝ × ℝ}
    (hγ : HasDerivAt γ γ' p.1) (hδ : HasDerivAt δ δ' p.1) :
    DifferentiableAt ℝ (segmentSweep γ δ) p ∧
      fderiv ℝ (segmentSweep γ δ) p (1, 0) = AffineMap.lineMap γ' δ' (smoothTransition p.2) ∧
      fderiv ℝ (segmentSweep γ δ) p (0, 1) = deriv smoothTransition p.2 • (δ p.1 - γ p.1) := by
  have hp : HasDerivAt smoothTransition (deriv smoothTransition p.2) p.2 :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero p.2).hasDerivAt
  have heq : segmentSweep γ δ = fun q ↦ γ q.1 + smoothTransition q.2 • (δ q.1 - γ q.1) :=
    funext fun q ↦ by rw [segmentSweep, AffineMap.lineMap_apply_module', add_comm]
  have hc : HasFDerivAt (fun q : ℝ × ℝ ↦ γ q.1 + smoothTransition q.2 • (δ q.1 - γ q.1)) _ p :=
    (hγ.hasFDerivAt.comp p hasFDerivAt_fst).add ((hp.hasFDerivAt.comp p hasFDerivAt_snd).smul
      ((hδ.hasFDerivAt.comp p hasFDerivAt_fst).sub (hγ.hasFDerivAt.comp p hasFDerivAt_fst)))
  rw [heq]
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.fderiv]
  constructor <;> simp [AffineMap.lineMap_apply_module', add_comm]

/-- **The annulus between two nearby loops has bounded integral.** Let `R` be differentiable on a
set containing the segments from `γ t` to `δ t`, `t ∈ [0, 1]`, where `φ(dR v, dR w)` is at most
`A ‖v‖ ‖w‖`. If the velocities of `γ` and `δ` are at most `C`, their distance is at most `ε` and the
derivative of the profile is at most `S`, the integral of `φ` over the retracted annulus is at most
`A C (S ε)`. -/
private theorem norm_rectangleIntegral_comp_segmentSweep_le {γ δ : ℝ → E'} {A C S ε : ℝ}
    (hR : ∀ y ∈ K, MDifferentiableAt 𝓘(ℝ, E') I R y) (hA₀ : 0 ≤ A) (hS₀ : 0 ≤ S)
    (hA : ∀ y ∈ K, ∀ v w : E', ‖φ (R y) ![mfderiv 𝓘(ℝ, E') I R y v,
      mfderiv 𝓘(ℝ, E') I R y w]‖ ≤ A * ‖v‖ * ‖w‖)
    (hK : ∀ p, segmentSweep γ δ p ∈ K) (hS : ∀ c ∈ Icc (0 : ℝ) 1, |deriv smoothTransition c| ≤ S)
    (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ) (hγC : ∀ t, ‖deriv γ t‖ ≤ C)
    (hδC : ∀ t, ‖deriv δ t‖ ≤ C) (hε : ∀ t, dist (γ t) (δ t) ≤ ε) :
    ‖rectangleIntegral φ (R ∘ segmentSweep γ δ) (0, 0) (1, 1)‖ ≤ A * C * (S * ε) := by
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hγC 0)
  have hpt (t c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : ‖mpullback 𝓘(ℝ, ℝ × ℝ) I (R ∘ segmentSweep γ δ) φ
      (t, c) ![(1, 0), (0, 1)]‖ ≤ A * C * (S * ε) := by
    obtain ⟨hd, h₁, h₂⟩ := hasFDerivAt_segmentSweep (p := (t, c)) (hγ t).hasDerivAt
      (hδ t).hasDerivAt
    have hmf := mfderiv_comp_apply_of_differentiableAt hd (hR _ (hK (t, c)))
    have hb₁ : ‖fderiv ℝ (segmentSweep γ δ) (t, c) (1, 0)‖ ≤ C := by
      rw [h₁]
      exact mem_closedBall_zero_iff.1 ((convex_closedBall (0 : E') C).lineMap_mem
        (mem_closedBall_zero_iff.2 (hγC t)) (mem_closedBall_zero_iff.2 (hδC t))
        ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩)
    have hb₂ : ‖fderiv ℝ (segmentSweep γ δ) (t, c) (0, 1)‖ ≤ S * ε := by
      rw [h₂, norm_smul, Real.norm_eq_abs]
      gcongr
      · exact hS c hc
      · rw [← dist_eq_norm']
        exact hε t
    rw [(mpullback_apply_pair (I := 𝓘(ℝ, ℝ × ℝ)) (R ∘ segmentSweep γ δ) φ (t, c) (1, 0) (0, 1)),
      hmf, hmf]
    refine (hA _ (hK (t, c)) _ _).trans ?_
    gcongr
  have hin (t : ℝ) : ‖∫ c in (0 : ℝ)..1, mpullback 𝓘(ℝ, ℝ × ℝ) I (R ∘ segmentSweep γ δ) φ
      (t, c) ![(1, 0), (0, 1)]‖ ≤ A * C * (S * ε) := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      fun c hc ↦ hpt t c (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hc))
  rw [rectangleIntegral_def]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    fun t _ ↦ hin t

/-- **A narrow cylinder has the integral of the annulus of its last loop.** Let `u` be a `C²` map of
the plane into `M`, of period one in `t`, such that the segments from `e(u(s₁, t))` to `e(u(s, t))`
lie in `V` for `s` between `s₁` and `s₂`. Contracting the loops `u(s, ·)` to `u(s₁, ·)` through
these segments shows that the integral of the closed two-form `φ` over `[s₁, s₂] × [0, 1]` is minus
its integral over the retracted annulus swept out by the last loop. -/
private theorem rectangleIntegral_eq_neg_comp_segmentSweep [IsManifold I 2 M]
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (he : ContMDiff I 𝓘(ℝ, E') 2 e)
    (hR : ContMDiffOn 𝓘(ℝ, E') I 2 R V) (hRe : ∀ x, R (e x) = x) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t)) {s₁ s₂ : ℝ}
    (hV : ∀ s ∈ [[s₁, s₂]], ∀ p,
      segmentSweep (fun t ↦ e (u (s₁, t))) (fun t ↦ e (u (s, t))) p ∈ V) :
    rectangleIntegral φ u (s₁, 0) (s₂, 1) = -rectangleIntegral φ
      (R ∘ segmentSweep (fun t ↦ e (u (s₁, t))) fun t ↦ e (u (s₂, t))) (0, 0) (1, 1) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  -- Reparametrize `[s₁, s₂]` smoothly by the whole line.
  set θ : ℝ → ℝ := fun r ↦ s₁ + (s₂ - s₁) * smoothTransition r with hθ
  have hθs : ContDiff ℝ 2 θ :=
    contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff (n := (2 : ℕ∞))))
  have hθ₀ : θ 0 = s₁ := by simp [hθ, smoothTransition.zero]
  have hθ₁ : θ 1 = s₂ := by simp [hθ, smoothTransition.one]
  let Φ : (ℝ × ℝ) × ℝ → M := fun q ↦
    R (segmentSweep (fun t ↦ e (u (s₁, t))) (fun t ↦ e (u (θ q.1.1, t))) (q.1.2, q.2))
  have hΦ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I 2 Φ := by
    refine hR.comp_contMDiff ?_ fun q ↦ hV _ (add_sub_mul_smoothTransition_mem_uIcc _ _ _) _
    refine ((he.comp (hu.comp (contDiff_const.prodMk contDiff_fst.snd).contMDiff)).lineMap
      (he.comp (hu.comp ((hθs.comp contDiff_fst.fst).prodMk contDiff_fst.snd).contMDiff))
      ((smoothTransition.contDiff (n := (2 : ℕ∞))).comp contDiff_snd).contMDiff)
  have h := rectangleIntegral_sub_rectangleIntegral_eq_sides hφ hdφ hΦ (0, 0) (1, 1)
  -- The last member of the homotopy is the reparametrized cylinder, the first one is a loop.
  have hone : (fun z ↦ Φ (z, 1)) = u ∘ Prod.map θ id := funext fun z ↦ by
    simp [Φ, segmentSweep, smoothTransition.one, hRe, Prod.map]
  have hzero : (fun z ↦ Φ (z, 0)) = (fun t ↦ u (s₁, t)) ∘ Prod.snd := funext fun z ↦ by
    simp [Φ, segmentSweep, smoothTransition.zero, hRe]
  -- The side `s = s₁` does not move, and the sides `t = 0` and `t = 1` agree.
  have hleft : (fun p : ℝ × ℝ ↦ Φ ((0, p.1), p.2)) = (fun t ↦ u (s₁, t)) ∘ Prod.fst :=
    funext fun p ↦ by simp [Φ, segmentSweep, hθ₀, hRe]
  have hseam : (fun p : ℝ × ℝ ↦ Φ ((p.1, 1), p.2)) = fun p ↦ Φ ((p.1, 0), p.2) :=
    funext fun p ↦ by
      have hp (s : ℝ) : u (s, 1) = u (s, 0) := by simpa using hper s 0
      simp only [Φ, segmentSweep, hp]
  have hright : (fun p : ℝ × ℝ ↦ Φ ((1, p.1), p.2)) =
      R ∘ segmentSweep (fun t ↦ e (u (s₁, t))) fun t ↦ e (u (s₂, t)) :=
    funext fun p ↦ by simp only [Φ, hθ₁, comp_apply]
  simp only [hone, hzero, hleft, hseam, hright, rectangleIntegral_comp_snd,
    rectangleIntegral_comp_fst, sub_zero, sub_self, zero_sub] at h
  rw [← h, rectangleIntegral_comp_prodMap_of_contDiff (hφ.of_le (by norm_num))
    (hu.of_le one_le_two) (hθs.of_le one_le_two)]
  simp only [hθ₀, hθ₁]

/-- **The integral of a closed two-form over a narrow cylinder.** Let `M` be a compact manifold
which is a retract of an open subset `V` of a finite-dimensional normed space, through `e : M → V`
and `R : V → M` of class `C²` with `R ∘ e = id`, and let `φ` be a closed `C¹` two-form on `M`.

There is `ε > 0` such that for every `C` there is a constant `A` with the following property. Let
`u` be a `C²` map of a band `(a, b) × ℝ` into `M`, of period one in `t` there, and let `s₁`, `s₂`
be heights in `(a, b)`. If the loops `e(u(s, ·))` between `s₁` and `s₂` are `ε`-close to the loop
`e(u(s₁, ·))`, and the derivative of `e ∘ u` is at most `C` along the loops at `s₁` and `s₂`, then
the integral of `φ` over `[s₁, s₂] × [0, 1]` is at most `A`. The constant depends neither on the
length of the cylinder nor on the derivative of `u` inside it. -/
theorem exists_pos_forall_exists_forall_norm_rectangleIntegral_le [IsManifold I 2 M]
    [CompactSpace M] [FiniteDimensional ℝ E'] (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (he : ContMDiff I 𝓘(ℝ, E') 2 e) (hV : IsOpen V) (heV : ∀ x, e x ∈ V)
    (hR : ContMDiffOn 𝓘(ℝ, E') I 2 R V) (hRe : ∀ x, R (e x) = x) :
    ∃ ε > 0, ∀ C, ∃ A, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b s₁ s₂ : ℝ⦄, s₁ ∈ Ioo a b → s₂ ∈ Ioo a b →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, ∀ t, u (s, t + 1) = u (s, t)) →
      (∀ s ∈ [[s₁, s₂]], ∀ t, dist (e (u (s₁, t))) (e (u (s, t))) ≤ ε) →
      (∀ t, ‖fderiv ℝ (e ∘ u) (s₁, t)‖ ≤ C) → (∀ t, ‖fderiv ℝ (e ∘ u) (s₂, t)‖ ≤ C) →
      ‖rectangleIntegral φ u (s₁, 0) (s₂, 1)‖ ≤ A := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : ProperSpace E' := FiniteDimensional.proper ℝ E'
  -- A closed tube around `e(M)` inside `V`, over which `R^* φ` is bounded.
  have hKc : IsCompact (range e) := isCompact_range he.continuous
  obtain ⟨ε, hε, hεV⟩ := hKc.exists_cthickening_subset_open hV (range_subset_iff.2 heV)
  obtain ⟨A, hA₀, hA⟩ := IsSmoothForm.exists_forall_norm_apply_mfderiv_le_of_isCompact
    (hφ.of_le (by norm_num)) hV (hR.of_le one_le_two) hKc.cthickening hεV
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  have hS₀ : 0 ≤ S := (norm_nonneg _).trans (hS 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨ε, hε, fun C ↦ ⟨A * C * (S * ε), fun u a b s₁ s₂ hs₁ hs₂ hu hper hclose hC₁ hC₂ ↦ ?_⟩⟩
  -- Replace `u` by a map on the whole cylinder which agrees with it between `s₁` and `s₂`.
  obtain ⟨u', hu', hper', heq⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioo_prod
    (n := (2 : ℕ∞)) (lt_min hs₁.1 hs₂.1) (max_lt hs₁.2 hs₂.2) hu hper
  have heqs (s : ℝ) (hs : s ∈ [[s₁, s₂]]) (t : ℝ) : u' (s, t) = u (s, t) := heq (s, t) hs
  have htube (s : ℝ) (hs : s ∈ [[s₁, s₂]]) (p : ℝ × ℝ) :
      segmentSweep (fun t ↦ e (u' (s₁, t))) (fun t ↦ e (u' (s, t))) p ∈
        cthickening ε (range e) := by
    refine mem_cthickening_of_dist_le _ _ _ _ (mem_range_self (u' (s₁, p.1))) ?_
    rw [segmentSweep, dist_lineMap_left, Real.norm_of_nonneg (smoothTransition.nonneg _),
      heqs _ left_mem_uIcc, heqs _ hs]
    exact (mul_le_of_le_one_left dist_nonneg (smoothTransition.le_one _)).trans (hclose s hs p.1)
  have hcyl : rectangleIntegral φ u (s₁, 0) (s₂, 1) = rectangleIntegral φ u' (s₁, 0) (s₂, 1) :=
    rectangleIntegral_congr fun z hz ↦ (heqs z.1 hz.1 z.2).symm
  rw [hcyl, rectangleIntegral_eq_neg_comp_segmentSweep hφ hdφ he hR hRe hu' hper'
    (fun s hs p ↦ hεV (htube s hs p)), norm_neg]
  -- The velocities of the two end loops are partial derivatives of `e ∘ u`.
  have hvel (s : ℝ) (hs : s ∈ [[s₁, s₂]]) (hsab : s ∈ Ioo a b)
      (hC : ∀ t, ‖fderiv ℝ (e ∘ u) (s, t)‖ ≤ C) : Differentiable ℝ (fun t ↦ e (u' (s, t))) ∧
      ∀ t, ‖deriv (fun t ↦ e (u' (s, t))) t‖ ≤ C := by
    have hd (t : ℝ) : HasDerivAt (fun t ↦ e (u' (s, t))) (fderiv ℝ (e ∘ u) (s, t) (0, 1)) t := by
      have hdiff : DifferentiableAt ℝ (e ∘ u) (s, t) := mdifferentiableAt_iff_differentiableAt.1
        ((he.mdifferentiableAt two_ne_zero).comp (s, t) ((hu.contMDiffAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hsab, mem_univ t⟩)).mdifferentiableAt
            two_ne_zero))
      simp only [heqs s hs]
      exact hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    refine ⟨fun t ↦ (hd t).differentiableAt, fun t ↦ ?_⟩
    rw [(hd t).deriv]
    exact ((fderiv ℝ (e ∘ u) (s, t)).le_opNorm (0, 1)).trans (by simpa using hC t)
  obtain ⟨hd₁, hv₁⟩ := hvel s₁ left_mem_uIcc hs₁ hC₁
  obtain ⟨hd₂, hv₂⟩ := hvel s₂ right_mem_uIcc hs₂ hC₂
  refine norm_rectangleIntegral_comp_segmentSweep_le
    (fun y hy ↦ (hR.contMDiffAt (hV.mem_nhds (hεV hy))).mdifferentiableAt two_ne_zero) hA₀ hS₀ hA
    (htube s₂ right_mem_uIcc) hS hd₁ hd₂ hv₁ hv₂ fun t ↦ ?_
  rw [heqs _ left_mem_uIcc, heqs _ right_mem_uIcc]
  exact hclose s₂ right_mem_uIcc t

end TauCeti
