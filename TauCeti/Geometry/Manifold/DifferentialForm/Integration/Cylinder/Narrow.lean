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
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath.Deriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Reflection
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Bound

/-!
# Integrals of closed two-forms over narrow cylinders

Let `M` be a compact manifold realized as a retract in a normed space `E'`: a map `e : M → E'` with
values in an open set `V` and a map `R : E' → M`, `C²` on `V`, with `R ∘ e = id`. Every closed
manifold is one, by a tubular neighbourhood of a Whitney embedding
(`IsCompact.exists_euclidean_retraction`).

If `φ` is a closed two-form and the loops `u(s, ·)`, `s ∈ [s₁, s₂]`, of a cylinder all stay
`ε`-close to the first one after `e`, for a small `ε` that does not depend on the cylinder, then the
integral of `φ` over the cylinder is at most `A η`, where `η` is the distance of its two end loops
and `A` depends only on a bound for the derivative of `e ∘ u` along them. Neither the length
`s₂ - s₁` nor the derivative of `u` inside the cylinder enters: the cylinder can be contracted to
its first loop through the segments of `E'` (`TauCeti.loopInterpolation`), retracted to `M` by `R`,
and by Stokes' theorem its integral is that over the annulus swept out between its first and last
loops.

This is the form in which a long thin neck of a holomorphic curve or of a Floer trajectory carries a
bounded amount of every closed two-form, and a small amount if its two end loops are close.

## Main results

* `TauCeti.exists_pos_forall_exists_forall_norm_rectangleIntegral_le`: the integral of a closed
  two-form over a narrow cylinder is bounded through its two end loops, linearly in their distance.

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

/-- **The annulus between two nearby loops has bounded integral.** Let `R` be differentiable on a
set containing the segments from `γ t` to `δ t`, where `φ(dR v, dR w)` is at most `A ‖v‖ ‖w‖`. If
the derivative of the profile is at most `S`, the distance of `γ` and `δ` is at most `ε` and their
velocities are at most `C`, the integral of `φ` over the retracted annulus between them is at most
`A (S ε) C`. -/
private theorem norm_rectangleIntegral_comp_loopInterpolation_le {γ δ : ℝ → E'} {A C S ε : ℝ}
    (hR : ∀ y ∈ K, MDifferentiableAt 𝓘(ℝ, E') I R y) (hA₀ : 0 ≤ A) (hS₀ : 0 ≤ S)
    (hA : ∀ y ∈ K, ∀ v w : E', ‖φ (R y) ![mfderiv 𝓘(ℝ, E') I R y v,
      mfderiv 𝓘(ℝ, E') I R y w]‖ ≤ A * ‖v‖ * ‖w‖)
    (hK : ∀ p, loopInterpolation γ δ p ∈ K) (hS : ∀ c, ‖deriv smoothTransition c‖ ≤ S)
    (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ) (hγC : ∀ t, ‖deriv γ t‖ ≤ C)
    (hδC : ∀ t, ‖deriv δ t‖ ≤ C) (hε : ∀ t, dist (γ t) (δ t) ≤ ε) :
    ‖rectangleIntegral φ (R ∘ loopInterpolation γ δ) (0, 0) (1, 1)‖ ≤ A * (S * ε) * C := by
  -- The partial derivatives of the cylinder, as values of its derivative on the plane.
  have hL (a b : E') (v : ℝ × ℝ) : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b) v = v.1 • a + v.2 • b := by simp
  have hpt (c t : ℝ) : ‖mpullback 𝓘(ℝ, ℝ × ℝ) I (R ∘ loopInterpolation γ δ) φ
      (c, t) ![(1, 0), (0, 1)]‖ ≤ A * (S * ε) * C := by
    have hd := hasFDerivAt_loopInterpolation (z := (c, t)) (hγ t).hasDerivAt (hδ t).hasDerivAt
    have hmf (v : ℝ × ℝ) := mfderiv_comp_apply (c, t) (hR _ (hK (c, t)))
      hd.differentiableAt.mdifferentiableAt v
    rw [hd.hasMFDerivAt.mfderiv] at hmf
    have hb₁ : ‖deriv smoothTransition c • (δ t - γ t)‖ ≤ S * ε := by
      rw [norm_smul, ← dist_eq_norm']
      exact mul_le_mul (hS c) (hε t) dist_nonneg hS₀
    have hb₂ : ‖deriv γ t + smoothTransition c • (deriv δ t - deriv γ t)‖ ≤ C := by
      rw [add_comm, ← AffineMap.lineMap_apply_module']
      exact mem_closedBall_zero_iff.1 ((convex_closedBall (0 : E') C).lineMap_mem
        (mem_closedBall_zero_iff.2 (hγC t)) (mem_closedBall_zero_iff.2 (hδC t))
        ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩)
    rw [mpullback_apply_pair (I := 𝓘(ℝ, ℝ × ℝ)) _ φ (c, t) (1, 0) (0, 1), hmf, hmf]
    refine (hA _ (hK (c, t)) _ _).trans ?_
    convert mul_le_mul (mul_le_mul_of_nonneg_left hb₁ hA₀) hb₂ (norm_nonneg _)
      (mul_nonneg hA₀ ((norm_nonneg _).trans hb₁)) using 3
    · exact congrArg norm ((hL _ _ (1, 0)).trans (by simp))
    · exact congrArg norm ((hL _ _ (0, 1)).trans (by simp))
  have hin (c : ℝ) : ‖∫ t in (0 : ℝ)..1, mpullback 𝓘(ℝ, ℝ × ℝ) I (R ∘ loopInterpolation γ δ) φ
      (c, t) ![(1, 0), (0, 1)]‖ ≤ A * (S * ε) * C := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      fun t _ ↦ hpt c t
  rw [rectangleIntegral_def]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    fun c _ ↦ hin c

/-- **A narrow cylinder has the integral of the annulus between its end loops.** Let `u` be a `C²`
map of the plane into `M`, of period one in `t`, such that the segments from `e(u(s₁, t))` to
`e(u(s, t))` lie in `V` for `s` between `s₁` and `s₂`. Contracting the loops `u(s, ·)` to
`u(s₁, ·)` through these segments shows that the integral of the closed two-form `φ` over
`[s₁, s₂] × [0, 1]` is its integral over the retracted annulus between the first and the last
loop. -/
private theorem rectangleIntegral_eq_comp_loopInterpolation [IsManifold I 2 M]
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (he : ContMDiff I 𝓘(ℝ, E') 2 e)
    (hR : ContMDiffOn 𝓘(ℝ, E') I 2 R V) (hRe : ∀ x, R (e x) = x) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ s t, u (s, t + 1) = u (s, t)) {s₁ s₂ : ℝ}
    (hV : ∀ s ∈ [[s₁, s₂]], ∀ p,
      loopInterpolation (fun t ↦ e (u (s₁, t))) (fun t ↦ e (u (s, t))) p ∈ V) :
    rectangleIntegral φ u (s₁, 0) (s₂, 1) = rectangleIntegral φ
      (R ∘ loopInterpolation (fun t ↦ e (u (s₁, t))) fun t ↦ e (u (s₂, t))) (0, 0) (1, 1) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  -- Reparametrize `[s₁, s₂]` smoothly by the whole line.
  set θ : ℝ → ℝ := fun r ↦ s₁ + (s₂ - s₁) * smoothTransition r with hθ
  have hθs : ContDiff ℝ 2 θ :=
    contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff (n := (2 : ℕ∞))))
  have hθ₀ : θ 0 = s₁ := by simp [hθ, smoothTransition.zero]
  have hθ₁ : θ 1 = s₂ := by simp [hθ, smoothTransition.one]
  let Φ : (ℝ × ℝ) × ℝ → M := fun q ↦
    R (loopInterpolation (fun t ↦ e (u (s₁, t))) (fun t ↦ e (u (θ q.1.1, t))) (q.2, q.1.2))
  have hΦ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I 2 Φ := by
    refine hR.comp_contMDiff ?_ fun q ↦ hV _ (add_sub_mul_smoothTransition_mem_uIcc _ _ _) _
    simp only [loopInterpolation_eq_lineMap]
    exact (he.comp (hu.comp (contDiff_const.prodMk contDiff_fst.snd).contMDiff)).lineMap
      (he.comp (hu.comp ((hθs.comp contDiff_fst.fst).prodMk contDiff_fst.snd).contMDiff))
      ((smoothTransition.contDiff (n := (2 : ℕ∞))).comp contDiff_snd).contMDiff
  have h := rectangleIntegral_sub_rectangleIntegral_eq_sides hφ hdφ hΦ (0, 0) (1, 1)
  -- The last member of the homotopy is the reparametrized cylinder, the first one is a loop.
  have hone : (fun z ↦ Φ (z, 1)) = u ∘ Prod.map θ id := funext fun z ↦ by
    simp [Φ, loopInterpolation_eq_lineMap, smoothTransition.one, hRe, Prod.map]
  have hzero : (fun z ↦ Φ (z, 0)) = (fun t ↦ u (s₁, t)) ∘ Prod.snd := funext fun z ↦ by
    simp [Φ, loopInterpolation_eq_lineMap, smoothTransition.zero, hRe]
  -- The side `s = s₁` does not move, and the sides `t = 0` and `t = 1` agree.
  have hleft : (fun p : ℝ × ℝ ↦ Φ ((0, p.1), p.2)) = (fun t ↦ u (s₁, t)) ∘ Prod.fst :=
    funext fun p ↦ by simp [Φ, loopInterpolation_eq_lineMap, hθ₀, hRe]
  have hseam : (fun p : ℝ × ℝ ↦ Φ ((p.1, 1), p.2)) = fun p ↦ Φ ((p.1, 0), p.2) :=
    funext fun p ↦ by
      have hp (s : ℝ) : u (s, 1) = u (s, 0) := by simpa using hper s 0
      simp only [Φ, loopInterpolation_eq_lineMap, hp]
  -- The side `s = s₂` is the annulus with its coordinates exchanged.
  have hright : (fun p : ℝ × ℝ ↦ Φ ((1, p.1), p.2)) =
      (R ∘ loopInterpolation (fun t ↦ e (u (s₁, t))) fun t ↦ e (u (s₂, t))) ∘ Prod.swap :=
    funext fun p ↦ by simp only [Φ, hθ₁, comp_apply, Prod.swap]
  have hann : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1
      (R ∘ loopInterpolation (fun t ↦ e (u (s₁, t))) fun t ↦ e (u (s₂, t))) := by
    have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 fun p : ℝ × ℝ ↦ Φ ((1, p.2), p.1) :=
      hΦ.comp ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst).contMDiff
    exact (hc.congr fun p ↦ by simp only [Φ, hθ₁, comp_apply]).of_le one_le_two
  simp only [hone, hzero, hleft, hseam, hright, rectangleIntegral_comp_snd,
    rectangleIntegral_comp_fst, rectangleIntegral_comp_prod_swap hφ₀ hann, Prod.swap_prod_mk,
    sub_zero, sub_self, zero_sub, neg_neg] at h
  rw [← h, rectangleIntegral_comp_prodMap_of_contDiff hφ₀ (hu.of_le one_le_two)
    (hθs.of_le one_le_two)]
  simp only [hθ₀, hθ₁]

/-- **The integral of a closed two-form over a narrow cylinder.** Let `M` be a compact manifold
which is a retract of an open subset `V` of a finite-dimensional normed space, through `e : M → V`
and `R : V → M` of class `C²` with `R ∘ e = id`, and let `φ` be a closed `C¹` two-form on `M`.

There is `ε > 0` such that for every `C` there is a constant `A ≥ 0` with the following property.
Let `u` be a `C²` map of a band `(a, b) × ℝ` into `M`, of period one in `t` there, and let `s₁`,
`s₂` be heights in `(a, b)`. If the loops `e(u(s, ·))` between `s₁` and `s₂` are `ε`-close to the
loop `e(u(s₁, ·))`, the loops at `s₁` and `s₂` are `η`-close to each other, and the derivative of
`e ∘ u` is at most `C` along these two loops, then the integral of `φ` over `[s₁, s₂] × [0, 1]` is
at most `A η`. The constant depends neither on the length of the cylinder nor on the derivative of
`u` inside it. -/
theorem exists_pos_forall_exists_forall_norm_rectangleIntegral_le [IsManifold I 2 M]
    [CompactSpace M] [FiniteDimensional ℝ E'] (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (he : ContMDiff I 𝓘(ℝ, E') 2 e) (hV : IsOpen V) (heV : ∀ x, e x ∈ V)
    (hR : ContMDiffOn 𝓘(ℝ, E') I 2 R V) (hRe : ∀ x, R (e x) = x) :
    ∃ ε > 0, ∀ C, ∃ A ≥ 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b s₁ s₂ η : ℝ⦄, s₁ ∈ Ioo a b → s₂ ∈ Ioo a b →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, ∀ t, u (s, t + 1) = u (s, t)) →
      (∀ s ∈ [[s₁, s₂]], ∀ t, dist (e (u (s₁, t))) (e (u (s, t))) ≤ ε) →
      (∀ t, dist (e (u (s₁, t))) (e (u (s₂, t))) ≤ η) →
      (∀ t, ‖fderiv ℝ (e ∘ u) (s₁, t)‖ ≤ C) → (∀ t, ‖fderiv ℝ (e ∘ u) (s₂, t)‖ ≤ C) →
      ‖rectangleIntegral φ u (s₁, 0) (s₂, 1)‖ ≤ A * η := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : ProperSpace E' := FiniteDimensional.proper ℝ E'
  -- A closed tube around `e(M)` inside `V`, over which `R^* φ` is bounded.
  have hKc : IsCompact (range e) := isCompact_range he.continuous
  obtain ⟨ε, hε, hεV⟩ := hKc.exists_cthickening_subset_open hV (range_subset_iff.2 heV)
  obtain ⟨A, hA₀, hA⟩ := IsSmoothForm.exists_forall_norm_apply_mfderiv_le_of_isCompact
    (hφ.of_le (by norm_num)) hV (hR.of_le one_le_two) hKc.cthickening hεV
  obtain ⟨S, hS⟩ := smoothTransition.exists_forall_norm_deriv_le
  have hS₀ : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  refine ⟨ε, hε, fun C ↦ ⟨A * S * max C 0, by positivity,
    fun u a b s₁ s₂ η hs₁ hs₂ hu hper hclose hη hC₁ hC₂ ↦ ?_⟩⟩
  -- Replace `u` by a map on the whole cylinder which agrees with it between `s₁` and `s₂`.
  obtain ⟨u', hu', hper', heq⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioo_prod
    (n := (2 : ℕ∞)) (lt_min hs₁.1 hs₂.1) (max_lt hs₁.2 hs₂.2) hu hper
  have heqs (s : ℝ) (hs : s ∈ [[s₁, s₂]]) (t : ℝ) : u' (s, t) = u (s, t) := heq (s, t) hs
  have htube (s : ℝ) (hs : s ∈ [[s₁, s₂]]) (p : ℝ × ℝ) :
      loopInterpolation (fun t ↦ e (u' (s₁, t))) (fun t ↦ e (u' (s, t))) p ∈
        cthickening ε (range e) := by
    refine mem_cthickening_of_dist_le _ _ _ _ (mem_range_self (u' (s₁, p.2))) ?_
    rw [loopInterpolation_eq_lineMap, dist_lineMap_left,
      Real.norm_of_nonneg (smoothTransition.nonneg _), heqs _ left_mem_uIcc, heqs _ hs]
    exact (mul_le_of_le_one_left dist_nonneg (smoothTransition.le_one _)).trans (hclose s hs p.2)
  have hcyl : rectangleIntegral φ u (s₁, 0) (s₂, 1) = rectangleIntegral φ u' (s₁, 0) (s₂, 1) :=
    rectangleIntegral_congr fun z hz ↦ (heqs z.1 hz.1 z.2).symm
  rw [hcyl, rectangleIntegral_eq_comp_loopInterpolation hφ hdφ he hR hRe hu' hper'
    (fun s hs p ↦ hεV (htube s hs p))]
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
  have hη₀ : 0 ≤ η := dist_nonneg.trans (hη 0)
  refine (norm_rectangleIntegral_comp_loopInterpolation_le (ε := η)
    (fun y hy ↦ (hR.contMDiffAt (hV.mem_nhds (hεV hy))).mdifferentiableAt two_ne_zero) hA₀ hS₀ hA
    (htube s₂ right_mem_uIcc) hS hd₁ hd₂ hv₁ hv₂ fun t ↦ ?_).trans ?_
  · rw [heqs _ left_mem_uIcc, heqs _ right_mem_uIcc]
    exact hη t
  · calc A * (S * η) * C ≤ A * (S * η) * max C 0 := by gcongr; exact le_max_left C 0
      _ = A * S * max C 0 * η := by ring

end TauCeti
