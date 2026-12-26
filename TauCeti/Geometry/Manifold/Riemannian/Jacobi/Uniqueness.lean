/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Energy
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LHopital

/-!
# Uniqueness of Jacobi fields

A Jacobi field along a geodesic is determined by its value and covariant derivative at one
parameter: on a preconnected parameter set, two Jacobi fields with the same initial data at one
parameter agree everywhere. In particular, two Jacobi fields defined on overlapping parameter sets
agree on the overlap as soon as their initial data agree at one point of a preconnected overlap.

Between two parameters the geodesic has constant speed and its image is compact, so the
Riemann curvature norm is bounded there. The estimate in
`IsJacobiFieldOn.norm_sq_add_norm_sq_le_of_riemannCurvatureNorm_le` then propagates zero
energy `‖J‖² + ‖DJ‖²` in either time direction.

## Main results

* `TauCeti.Manifold.IsJacobiFieldOn.hasDerivWithinAt_inner_alongCurveWithin_self`: the
  differentiated pairing `(⟨DJ, J⟩)' = |DJ|² - ⟨R(J, γ')γ', J⟩`.
* `TauCeti.Manifold.IsJacobiFieldOn.tendsto_norm_div_sub_nhdsGT`: a Jacobi field vanishing at `a`
  satisfies `|J(t)| / (t - a) → |D_t J(a)|` as `t` decreases to `a`, by l'Hôpital's rule applied
  to `|J|² / (t - a)²`.
* `TauCeti.Manifold.IsJacobiFieldOn.eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero`: a Jacobi
  field with vanishing initial data vanishes on a preconnected parameter set.
* `TauCeti.Manifold.IsJacobiFieldOn.eq_zero_of_forall_mem_Icc_eq_zero`: a Jacobi field vanishing on
  a nondegenerate closed interval vanishes on a preconnected parameter set.
* `TauCeti.Manifold.IsJacobiFieldOn.eq_of_eq_of_alongCurveWithin_eq`: Jacobi fields with the same
  initial data agree on a preconnected parameter set.
* `TauCeti.Manifold.IsJacobiFieldOn.eq_of_eq_of_alongCurveWithin_eq_inter`: Jacobi fields on two
  parameter sets with the same initial data at a point of a preconnected overlap agree on the
  overlap.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 10 (existence and uniqueness of Jacobi fields).
-/

public section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff Manifold InnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {s u : Set ℝ} {t₀ t : ℝ}

/-- Away from its zeros, the norm of a Jacobi field has derivative `⟨DJ, J⟩ / ‖J‖`. -/
theorem IsJacobiFieldOn.hasDerivWithinAt_norm (h : IsJacobiFieldOn I γ V s)
    (ht : t ∈ s) (hV : V t ≠ 0) :
    HasDerivWithinAt (fun r ↦ ‖V r‖)
      (inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V s t) (V t) / ‖V t‖) s t := by
  have hd := (h.hasDerivWithinAt_norm_sq ht).sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hV))
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero' ℝ)] using hd

/-- The differentiated metric pairing of a Jacobi field with its covariant derivative:
`(⟨DJ, J⟩)' = |DJ|² - ⟨R(J, γ')γ', J⟩`. -/
theorem IsJacobiFieldOn.hasDerivWithinAt_inner_alongCurveWithin_self
    (h : IsJacobiFieldOn I γ V s) (ht : t ∈ s) :
    HasDerivWithinAt
      (fun r ↦ ⟪alongCurveWithin (leviCivitaConnection I M) γ V s r, V r⟫_ℝ)
      (‖alongCurveWithin (leviCivitaConnection I M) γ V s t‖ ^ 2 -
        ⟪(leviCivitaConnection I M).curvatureTensor (γ t) (V t)
          (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t), V t⟫_ℝ) s t := by
  simpa only [real_inner_self_eq_norm_sq] using
    h.hasDerivWithinAt_inner_alongCurveWithin ht
      ((h.contMDiffOn t ht).mdifferentiableWithinAt (by norm_num))

/-- A Jacobi field vanishing at `a` grows at `a⁺` with rate the norm of its initial covariant
derivative: `|J(t)| / (t - a) → |D_t J(a)|` as `t` decreases to `a`. -/
theorem IsJacobiFieldOn.tendsto_norm_div_sub_nhdsGT {a : ℝ} (h : IsJacobiFieldOn I γ V s)
    (hs : s ∈ 𝓝[≥] a) (hVa : V a = 0) :
    Tendsto (fun t ↦ ‖V t‖ / (t - a)) (𝓝[>] a)
      (𝓝 ‖alongCurveWithin (leviCivitaConnection I M) γ V s a‖) := by
  have ha : a ∈ s := mem_of_mem_nhdsWithin self_mem_Ici hs
  obtain ⟨b, hab, hbs⟩ := (mem_nhdsGE_iff_exists_Icc_subset.1 hs)
  have hle : 𝓝[>] a ≤ 𝓝[s \ {a}] a := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hab]
    exact nhdsWithin_mono a fun t ht ↦ ⟨hbs (Ioc_subset_Icc_self ht), ht.1.ne'⟩
  have hslope : Tendsto
      (fun t ↦ ⟪alongCurveWithin (leviCivitaConnection I M) γ V s t, V t⟫_ℝ / (t - a)) (𝓝[>] a)
      (𝓝 (‖alongCurveWithin (leviCivitaConnection I M) γ V s a‖ ^ 2)) := by
    have hd := h.hasDerivWithinAt_inner_alongCurveWithin_self ha
    simp only [hVa, map_zero, inner_zero_right, sub_zero] at hd
    refine ((hasDerivWithinAt_iff_tendsto_slope.1 hd).mono_left hle).congr fun t ↦ ?_
    simp [slope_def_field, hVa]
  have hsq : Tendsto (fun t ↦ ‖V t‖ ^ 2 / (t - a) ^ 2) (𝓝[>] a)
      (𝓝 (‖alongCurveWithin (leviCivitaConnection I M) γ V s a‖ ^ 2)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ioo hab
      (f' := fun t ↦ 2 * ⟪alongCurveWithin (leviCivitaConnection I M) γ V s t, V t⟫_ℝ)
      (g' := fun t ↦ 2 * (t - a))
      (fun t ht ↦ (h.hasDerivWithinAt_norm_sq (hbs (Ioo_subset_Icc_self ht))).hasDerivAt
        (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hbs))
      (fun t _ ↦ by simpa using (hasDerivAt_pow 2 (t - a)).comp_sub_const t a)
      (fun t ht ↦ mul_ne_zero two_ne_zero (sub_ne_zero.2 ht.1.ne'))
      ?_ ?_ (hslope.congr fun t ↦ (mul_div_mul_left _ _ two_ne_zero).symm)
    · have hc := (h.hasDerivWithinAt_norm_sq ha).continuousWithinAt.tendsto
      rw [hVa, norm_zero, zero_pow two_ne_zero] at hc
      exact hc.mono_left (hle.trans (nhdsWithin_mono a sdiff_subset))
    · have hc := (by fun_prop : Continuous fun t : ℝ ↦ (t - a) ^ 2).tendsto a
      rw [sub_self, zero_pow two_ne_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg _) (sub_pos.2 ht).le)]

/-- A Jacobi field whose value and covariant derivative vanish at one parameter of a preconnected
parameter set vanishes on that set. -/
theorem IsJacobiFieldOn.eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero
    (h : IsJacobiFieldOn I γ V s) (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (hV : V t₀ = 0)
    (hDV : alongCurveWithin (leviCivitaConnection I M) γ V s t₀ = 0) (ht : t ∈ s) :
    V t = 0 := by
  -- The geodesic between `t₀` and `t` stays in a compact set, where the curvature is bounded,
  -- and it has constant speed `c`.
  have hab : Icc (min t₀ t) (max t₀ t) ⊆ s := hs.Icc_subset
    (by rcases min_choice t₀ t with h | h <;> rw [h] <;> assumption)
    (by rcases max_choice t₀ t with h | h <;> rw [h] <;> assumption)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨C, _, hC⟩ := (leviCivitaConnection I M).exists_riemannCurvatureNorm_le_of_isCompact
    (isCompact_Icc.image_of_continuousOn
      (h.isGeodesicCurveOn.contMDiffOn.continuousOn.mono hab))
  have henergy := h.norm_sq_add_norm_sq_le_of_riemannCurvatureNorm_le hab
    ⟨min_le_left t₀ t, le_max_left t₀ t⟩ ⟨min_le_right t₀ t, le_max_right t₀ t⟩
    (fun r hr ↦ (h.isGeodesicCurveOn.norm_curveVelocityWithin_eq hs (hab hr) ht₀).le)
    (fun r hr ↦ hC (γ r) (mem_image_of_mem γ hr))
  simp only [hV, hDV, norm_zero, zero_pow two_ne_zero, add_zero, zero_mul] at henergy
  have hsq : ‖V t‖ ^ 2 = 0 := le_antisymm
    ((le_add_of_nonneg_right (sq_nonneg _)).trans henergy) (sq_nonneg _)
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)

/-- A Jacobi field vanishing on a nondegenerate closed interval of a preconnected parameter set
vanishes on that set. -/
theorem IsJacobiFieldOn.eq_zero_of_forall_mem_Icc_eq_zero {a b : ℝ}
    (h : IsJacobiFieldOn I γ V s) (hs : IsPreconnected s) (hab : a < b) (hsub : Icc a b ⊆ s)
    (hV : ∀ r ∈ Icc a b, V r = 0) (ht : t ∈ s) : V t = 0 := by
  have ha : a ∈ s := hsub (left_mem_Icc.2 hab.le)
  -- Vanishing on the interval forces the covariant derivative to vanish at its left end.
  have hd := (h.hasDerivWithinAt_inner_alongCurveWithin_self ha).mono hsub
  have hd₀ : HasDerivWithinAt
      (fun r ↦ ⟪alongCurveWithin (leviCivitaConnection I M) γ V s r, V r⟫_ℝ)
      0 (Icc a b) a :=
    (hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr_of_mem
      (fun r hr ↦ by simp [hV r hr]) (left_mem_Icc.2 hab.le)
  have heq := (uniqueDiffOn_Icc hab a (left_mem_Icc.2 hab.le)).eq_deriv _ hd hd₀
  simp only [hV a (left_mem_Icc.2 hab.le), map_zero, LinearMap.zero_apply, inner_zero_right,
    sub_zero] at heq
  have hDV : alongCurveWithin (leviCivitaConnection I M) γ V s a = 0 :=
    norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 heq)
  exact h.eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero hs ha (hV a (left_mem_Icc.2 hab.le))
    hDV ht

/-- **Uniqueness of Jacobi fields.** Two Jacobi fields along the same geodesic with the same value
and covariant derivative at one parameter of a preconnected parameter set agree on that set. -/
theorem IsJacobiFieldOn.eq_of_eq_of_alongCurveWithin_eq (hV : IsJacobiFieldOn I γ V s)
    (hW : IsJacobiFieldOn I γ W s) (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (h₀ : V t₀ = W t₀)
    (h₁ : alongCurveWithin (leviCivitaConnection I M) γ V s t₀ =
      alongCurveWithin (leviCivitaConnection I M) γ W s t₀) (ht : t ∈ s) :
    V t = W t := by
  have hW' := hW.const_smul (-1)
  have hD : alongCurveWithin (leviCivitaConnection I M) γ (fun r ↦ V r + (-1 : ℝ) • W r) s t₀ =
      alongCurveWithin (leviCivitaConnection I M) γ V s t₀ +
        (-1 : ℝ) • alongCurveWithin (leviCivitaConnection I M) γ W s t₀ := by
    rw [alongCurveWithin_add _ γ V _ s (hV.differentiableWithinAt_sectionCoord ht₀)
      (hW'.differentiableWithinAt_sectionCoord ht₀), alongCurveWithin_const_smul]
  have h := (hV.add hW').eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero hs ht₀
    (by simp [h₀]) (by rw [hD, h₁, neg_one_smul, add_neg_cancel]) ht
  simpa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] using h

/-- **Uniqueness of Jacobi fields on overlapping parameter sets.** Two Jacobi fields along the
same geodesic, on parameter sets whose intersection is preconnected, agree on the intersection as
soon as their values and covariant derivatives agree at one point of it. -/
theorem IsJacobiFieldOn.eq_of_eq_of_alongCurveWithin_eq_inter (hV : IsJacobiFieldOn I γ V s)
    (hW : IsJacobiFieldOn I γ W u) (hsu : IsPreconnected (s ∩ u))
    (ht₀ : t₀ ∈ s ∩ u) (h₀ : V t₀ = W t₀)
    (h₁ : alongCurveWithin (leviCivitaConnection I M) γ V s t₀ =
      alongCurveWithin (leviCivitaConnection I M) γ W u t₀) (ht : t ∈ s ∩ u) :
    V t = W t := by
  by_cases hnt : (s ∩ u).Nontrivial
  · obtain ⟨a, ha, b, hb, hab⟩ := hnt
    have hsu' : UniqueDiffOn ℝ (s ∩ u) := hsu.uniqueDiffOn ha hb hab
    exact (hV.mono hsu' inter_subset_left).eq_of_eq_of_alongCurveWithin_eq
      (hW.mono hsu' inter_subset_right) hsu ht₀ h₀
      (by rw [hV.alongCurveWithin_subset (hsu' t₀ ht₀) inter_subset_left ht₀,
        hW.alongCurveWithin_subset (hsu' t₀ ht₀) inter_subset_right ht₀, h₁]) ht
  · rw [Set.not_nontrivial_iff] at hnt
    rw [hnt ht ht₀]
    exact h₀

end TauCeti.Manifold
