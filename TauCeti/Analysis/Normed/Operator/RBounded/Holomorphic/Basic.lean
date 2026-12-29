/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.Complex.PhragmenLindelof.Sector
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.BoundedWeight
import TauCeti.Analysis.Normed.Operator.RBounded.Hull
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Family bounds of holomorphic operator ranges

Let `F` be a function from a complex domain to the bounded operators `X →L[ℂ] Y`. This file
compares the family bounds `TauCeti.RBounded.familyBound ν p q` of the ranges of `F` over a domain
and over its boundary, and bounds the range over a compact set. The coefficient law `ν` is any
field-symmetric probability law on `ℂ`, such as the law of uniform phases (R-bounds) or of a
standard complex Gaussian (γ-bounds).

The first three results are maximum principles. They hold for every output moment `1 ≤ p` and
every input moment `q`. Holomorphy and continuity are only required of the scalar pairings
`z ↦ f (F z x)`, with `x : X` and `f` a continuous linear functional on `Y`, and no completeness
is needed.

* `TauCeti.RBounded.familyBound_image_closure_eq_frontier`: on a bounded set `D` of a nontrivial
  complex normed space, if the pairings are holomorphic on `D` and continuous on its closure, then
  the ranges of `F` over the closure and over the frontier of `D` have the same family bound.
* `TauCeti.RBounded.familyBound_image_preimage_im_Ioo`: on a horizontal strip `a < im z < b` with
  `a < b`, if the pairings are holomorphic in the strip, continuous on its closure and of at most
  the growth allowed by the Phragmén–Lindelöf principle, then the ranges of `F` over the open strip
  and over its two boundary lines have the same family bound.
* `TauCeti.RBounded.familyBound_image_setOf_abs_arg_lt`: on a sector `{z ≠ 0 | |arg z| < b}` with
  `0 < b ≤ π`, if the pairings are holomorphic in the sector, continuous on the closed sector
  without the vertex and of at most the growth allowed by the Phragmén–Lindelöf principle at zero
  and at infinity, then the ranges of `F` over the open sector and over its two boundary rays have
  the same family bound. No limit at the vertex is required.

The growth conditions hold when `F` is bounded in operator norm, or when each pairing is bounded.

* `TauCeti.RBounded.familyBound_image_closedBall_le`: **Cauchy estimate.** If every orbit
  `z ↦ F z x` is holomorphic on the open disc of radius `R` about `c` and continuous on its
  closure, then for `0 ≤ r < R` the range of `F` over the closed disc of radius `r` has equal-moment
  family bound at most `R / (R - r)` times the supremum of `‖F‖` on the circle of radius `R`, at
  every moment `1 ≤ p ≤ ∞`.
* `TauCeti.RBounded.familyBound_image_lt_top_of_isCompact`: consequently, if `F` is holomorphic on
  an open set, its range over every compact subset has finite equal-moment family bound.

For the maximum principles, the maximum modulus principle or its Phragmén–Lindelöf form for
unbounded domains bounds each scalar pairing by its supremum on the boundary, and this scalar test
bounds the family bound (`TauCeti.RBounded.familyBound_le_of_forall_norm_apply_le`). The converse
estimates on strips and sectors follow from the same test, since by continuity a bound for a pairing
inside the domain holds on the boundary. For the Cauchy estimate, the Cauchy
integral formula writes each `F w` with `w` in the smaller disc as an integral mean of the scaled
values `(R / (R - r)) • F z`, for `z` on the circle of radius `R`, against weights of modulus at
most one, and the bound for integral means against bounded weights applies
(`TauCeti.RBounded.familyBound_le_lintegral_eNorm_of_forall_eq_integral_smul`). The integrals are
taken in the completion of `Y`, which changes neither side of the estimate
(`LinearIsometry.familyBound_image_postcomp`). Finitely many discs cover a compact set, and family
bounds are subadditive under unions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.5.b, Propositions 8.5.8–8.5.11, pp. 222–224. There the boundary identities
  for strips and sectors are derived from the Poisson formula; here they follow from the
  Phragmén–Lindelöf principle.
-/

public section

open Asymptotics MeasureTheory Metric Set Complex Filter
open scoped ENNReal Real Topology

namespace TauCeti.RBounded

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ν : Measure ℂ} [IsProbabilityMeasure ν] {p q : ℝ≥0∞}

/-- **Maximum principle for family bounds.** Let `D` be a bounded subset of a nontrivial complex
normed space `E` and let `F : E → X →L[ℂ] Y` be such that every scalar pairing `z ↦ f (F z x)`
is holomorphic on `D` and continuous on its closure. Then for every field-symmetric probability
law, output moment `1 ≤ p` and input moment `q`, the range of `F` over the closure of `D` has the
same family bound as its range over the frontier of `D`. The hypothesis holds when every orbit
`z ↦ F z x` is holomorphic on `D` and continuous on its closure
(`Differentiable.comp_diffContOnCl`). -/
theorem familyBound_image_closure_eq_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] (hν : SymmetricLaw ℂ id ν) (hp : 1 ≤ p)
    {D : Set E} (hD : Bornology.IsBounded D) {F : E → X →L[ℂ] Y}
    (hF : ∀ x (f : StrongDual ℂ Y), DiffContOnCl ℂ (fun z ↦ f (F z x)) D) :
    familyBound ν p q (F '' closure D) = familyBound ν p q (F '' frontier D) := by
  refine le_antisymm (familyBound_le_of_forall_norm_apply_le hν hp fun x f C _ hC ↦ ?_)
    (familyBound_mono (image_mono frontier_subset_closure))
  rintro _ ⟨z, hz, rfl⟩
  exact norm_le_of_forall_mem_frontier_norm_le hD (hF x f)
    (fun w hw ↦ hC _ (mem_image_of_mem F hw)) hz

/-- **Maximum principle for family bounds on a strip.** Let `a < b` and let `F : ℂ → X →L[ℂ] Y`
be such that every scalar pairing `z ↦ f (F z x)` is holomorphic on the open strip `a < im z < b`,
continuous on its closure, and bounded on the open strip by a multiple of
`exp (B * exp (c * |re z|))` for large `|re z|`, for some `B` and some `c < π / (b - a)` depending
on the pairing. Then for every field-symmetric probability law, output moment `1 ≤ p` and input
moment `q`, the range of `F` over the open strip has the same family bound as its range over the
two boundary lines. The growth condition holds in particular for bounded pairings. -/
theorem familyBound_image_preimage_im_Ioo (hν : SymmetricLaw ℂ id ν) (hp : 1 ≤ p) {a b : ℝ}
    (hab : a < b) {F : ℂ → X →L[ℂ] Y}
    (hF : ∀ x (f : StrongDual ℂ Y), DiffContOnCl ℂ (fun z ↦ f (F z x)) (im ⁻¹' Ioo a b))
    (hB : ∀ x (f : StrongDual ℂ Y), ∃ c < π / (b - a), ∃ B, (fun z ↦ f (F z x))
      =O[comap (_root_.abs ∘ re) atTop ⊓ 𝓟 (im ⁻¹' Ioo a b)]
        fun z ↦ Real.exp (B * Real.exp (c * |z.re|))) :
    familyBound ν p q (F '' (im ⁻¹' Ioo a b)) = familyBound ν p q (F '' (im ⁻¹' {a, b})) := by
  have hsub : im ⁻¹' {a, b} ⊆ closure (im ⁻¹' Ioo a b) := by
    rw [closure_preimage_im, closure_Ioo hab.ne]
    exact preimage_mono (pair_subset (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le))
  refine le_antisymm (familyBound_le_of_forall_norm_apply_le hν hp fun x f C _ hC ↦ ?_)
    (familyBound_le_of_forall_norm_apply_le hν hp fun x f C _ hC ↦ ?_)
  · rintro _ ⟨z, hz, rfl⟩
    exact PhragmenLindelof.horizontal_strip (hF x f) (hB x f)
      (fun w hw ↦ hC _ (mem_image_of_mem F (by simp [hw])))
      (fun w hw ↦ hC _ (mem_image_of_mem F (by simp [hw]))) hz.1.le hz.2.le
  · rintro _ ⟨z, hz, rfl⟩
    exact (((hF x f).continuousOn z (hsub hz)).mono subset_closure).norm.closure_le (hsub hz)
      continuousWithinAt_const fun w hw ↦ hC _ (mem_image_of_mem F hw)

/-- **Maximum principle for family bounds on a sector.** Let `0 < b ≤ π` and let
`F : ℂ → X →L[ℂ] Y` be such that every scalar pairing `z ↦ f (F z x)` is holomorphic on the open
sector `{z ≠ 0 | |arg z| < b}`, continuous on the closed sector `{z ≠ 0 | |arg z| ≤ b}` without the
vertex, and bounded on the open sector by a multiple of `exp (B * ‖z‖ ^ c)` near infinity and of
`exp (B * ‖z‖ ^ (-c))` near zero, for some `B` and some `c < π / (2 * b)` depending on the pairing
and on the end. Then for every field-symmetric probability law, output moment `1 ≤ p` and input
moment `q`, the range of `F` over the open sector has the same family bound as its range over the
two boundary rays without the vertex. No limit at zero is required, and the growth conditions hold
in particular for bounded pairings. -/
theorem familyBound_image_setOf_abs_arg_lt (hν : SymmetricLaw ℂ id ν) (hp : 1 ≤ p) {b : ℝ}
    (hb₀ : 0 < b) (hb : b ≤ π) {F : ℂ → X →L[ℂ] Y}
    (hd : ∀ x (f : StrongDual ℂ Y),
      DifferentiableOn ℂ (fun z ↦ f (F z x)) {z | z ≠ 0 ∧ |arg z| < b})
    (hc : ∀ x (f : StrongDual ℂ Y),
      ContinuousOn (fun z ↦ f (F z x)) {z | z ≠ 0 ∧ |arg z| ≤ b})
    (htop : ∀ x (f : StrongDual ℂ Y), ∃ c < π / (2 * b), ∃ B, (fun z ↦ f (F z x))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | z ≠ 0 ∧ |arg z| < b}] fun z ↦ Real.exp (B * ‖z‖ ^ c))
    (hzero : ∀ x (f : StrongDual ℂ Y), ∃ c < π / (2 * b), ∃ B, (fun z ↦ f (F z x))
      =O[𝓝 0 ⊓ 𝓟 {z | z ≠ 0 ∧ |arg z| < b}] fun z ↦ Real.exp (B * ‖z‖ ^ (-c))) :
    familyBound ν p q (F '' {z | z ≠ 0 ∧ |arg z| < b}) =
      familyBound ν p q (F '' {z | z ≠ 0 ∧ |arg z| = b}) := by
  have hsub : {z : ℂ | z ≠ 0 ∧ |arg z| = b} ⊆ closure {z | z ≠ 0 ∧ |arg z| < b} := fun z hz ↦
    setOf_abs_arg_le_subset_closure hb₀.ne' ⟨hz.1, hz.2.le⟩
  have hle : {z : ℂ | z ≠ 0 ∧ |arg z| < b} ⊆ {z | z ≠ 0 ∧ |arg z| ≤ b} := fun z hz ↦
    ⟨hz.1, hz.2.le⟩
  refine le_antisymm (familyBound_le_of_forall_norm_apply_le hν hp fun x f C _ hC ↦ ?_)
    (familyBound_le_of_forall_norm_apply_le hν hp fun x f C _ hC ↦ ?_)
  · rintro _ ⟨z, hz, rfl⟩
    exact PhragmenLindelof.sector hb (hd x f) (hc x f) (htop x f) (hzero x f)
      (fun w hw₀ hw ↦ hC _ (mem_image_of_mem F ⟨hw₀, hw⟩)) hz.1 hz.2.le
  · rintro _ ⟨z, hz, rfl⟩
    exact ((hc x f z ⟨hz.1, hz.2.le⟩).mono hle).norm.closure_le (hsub hz)
      continuousWithinAt_const fun w hw ↦ hC _ (mem_image_of_mem F hw)

/-- The Cauchy estimate `familyBound_image_closedBall_le` for complete `Y`, where the Cauchy
integral formula holds. -/
private theorem familyBound_image_closedBall_le_of_completeSpace [CompleteSpace Y]
    (hν : SymmetricLaw ℂ id ν) (hp : 1 ≤ p) {F : ℂ → X →L[ℂ] Y} {c : ℂ} {r R : ℝ} (hrR : r < R)
    (hF : ∀ x, DiffContOnCl ℂ (fun z ↦ F z x) (ball c R)) :
    familyBound ν p p (F '' closedBall c r) ≤
      ENNReal.ofReal (R / (R - r)) * ⨆ z ∈ sphere c R, ‖F z‖ₑ := by
  rcases (closedBall c r).eq_empty_or_nonempty with h | ⟨w₀, hw₀⟩
  · simp [h]
  have hR : 0 < R := (nonneg_of_mem_closedBall hw₀).trans_lt hrR
  have hRr : 0 < R - r := sub_pos.2 hrR
  -- The values of `F` on the circle, scaled so that the Cauchy weights have modulus at most one.
  set A : AddCircle (1 : ℝ) → X →L[ℂ] Y := fun t ↦
    ((R / (R - r) : ℝ) : ℂ) • F (R * (t.toCircle : ℂ) + c) with hA
  have hdist (t : AddCircle (1 : ℝ)) : ‖R * (t.toCircle : ℂ) + c - c‖ = R := by
    simp [abs_of_pos hR]
  refine (familyBound_le_lintegral_eNorm_of_forall_eq_integral_smul
    (μ := AddCircle.haarAddCircle) (A := A) hν hp ?_).trans ?_
  · rintro _ ⟨w, hw, rfl⟩
    -- The Cauchy weights at the point `w`, of modulus at most `(R - r) * (R - r)⁻¹ = 1`.
    refine ⟨fun t ↦ (((R - r) / R : ℝ) : ℂ) *
      (R * (t.toCircle : ℂ) / (R * (t.toCircle : ℂ) + c - w)),
      ae_of_all _ fun t ↦ ?_, fun x ↦ ?_⟩
    · have hinv := norm_inv_sub_le_of_mem_closedBall hw (hrR.trans_eq (hdist t).symm)
      rw [hdist] at hinv
      have hnum : ‖R * (t.toCircle : ℂ)‖ = R := by simpa using hdist t
      rw [norm_mul, norm_div, hnum, Complex.norm_real, Real.norm_of_nonneg (div_pos hRr hR).le,
        div_mul_div_cancel₀ hR.ne', div_eq_mul_inv, ← norm_inv]
      exact (mul_le_mul_of_nonneg_left hinv hRr.le).trans_eq (mul_inv_cancel₀ hRr.ne')
    -- The Cauchy integral formula, as an integral mean over the circle.
    have hF' := hF x
    have hwR := closedBall_subset_ball hrR hw
    rw [← abs_of_pos hR] at hF' hwR
    rw [← AddCircle.integral_haarAddCircle_comp_toCircle_smul_div_eq_apply (T := 1) hF' hwR]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hcancel : (((R - r) / R : ℝ) : ℂ) * ((R / (R - r) : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, div_mul_div_cancel₀ hR.ne', div_self hRr.ne', ofReal_one]
    simp only [hA, smul_apply, smul_smul]
    rw [mul_right_comm, hcancel, one_mul]
  · -- The scaled operator norms are bounded on the circle, which has total mass one.
    refine lintegral_le_const (ae_of_all _ fun t ↦ ?_)
    rw [hA, eNorm_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_right (le_iSup₂ (f := fun z _ ↦ ‖F z‖ₑ) _
      (mem_sphere_iff_norm.2 (hdist t))) _

/-- **Cauchy estimate for family bounds.** Let every orbit `z ↦ F z x` be holomorphic on the open
disc `ball c R` and continuous on its closure. Then for `0 ≤ r < R` and every field-symmetric
probability law, the range of `F` over `closedBall c r` has family bound at most `R / (R - r)`
times the supremum of `‖F‖` on `sphere c R`, at every equal moment `1 ≤ p ≤ ∞`. For `r < 0` the
smaller disc is empty and the estimate is trivial. Completeness of `Y` is not needed. -/
theorem familyBound_image_closedBall_le (hν : SymmetricLaw ℂ id ν) (hp : 1 ≤ p)
    {F : ℂ → X →L[ℂ] Y} {c : ℂ} {r R : ℝ} (hrR : r < R)
    (hF : ∀ x, DiffContOnCl ℂ (fun z ↦ F z x) (ball c R)) :
    familyBound ν p p (F '' closedBall c r) ≤
      ENNReal.ofReal (R / (R - r)) * ⨆ z ∈ sphere c R, ‖F z‖ₑ := by
  -- Pass to the completion of `Y`, which preserves family bounds and operator norms.
  let J : Y →ₗᵢ[ℂ] UniformSpace.Completion Y := UniformSpace.Completion.toComplₗᵢ
  have h := familyBound_image_closedBall_le_of_completeSpace (F := fun z ↦ J.postcomp (F z))
    hν hp hrR fun x ↦ by
      simpa only [LinearIsometry.postcomp_apply, Function.comp_def,
        LinearIsometry.coe_toContinuousLinearMap] using
        J.toContinuousLinearMap.differentiable.comp_diffContOnCl (hF x)
  simpa only [← image_image J.postcomp F, J.familyBound_image_postcomp,
    LinearIsometry.eNorm_map] using h

/-- **Holomorphic ranges over compact sets.** Let `F : ℂ → X →L[ℂ] Y` be holomorphic on an open
set `D`. Then for every field-symmetric probability law and every equal moment `1 ≤ p ≤ ∞`, the
range of `F` over each compact subset of `D` has finite family bound. Completeness of `Y` is not
needed. -/
theorem familyBound_image_lt_top_of_isCompact (hν : SymmetricLaw ℂ id ν)
    (hp : 1 ≤ p) {D K : Set ℂ} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {F : ℂ → X →L[ℂ] Y} (hF : DifferentiableOn ℂ F D) :
    familyBound ν p p (F '' K) < ∞ := by
  have := hν.isNegInvariant
  refine hK.induction_on (p := fun s ↦ familyBound ν p p (F '' s) < ∞) (by simp)
    (fun _ _ hst ht ↦ (familyBound_mono (image_mono hst)).trans_lt ht)
    (fun s t hs ht ↦ ?_) fun z hz ↦ ?_
  · rw [image_union]
    exact (familyBound_union_le hp).trans_lt (ENNReal.add_lt_top.2 ⟨hs, ht⟩)
  -- Around `z`, take a closed disc inside `D`, and apply the Cauchy estimate at half its radius.
  obtain ⟨ε, hε, hεD⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds (hKD hz))
  refine ⟨closedBall z (ε / 2),
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z (half_pos hε)), ?_⟩
  have hc : ContinuousOn F (sphere z ε) :=
    hF.continuousOn.mono (sphere_subset_closedBall.trans hεD)
  refine (familyBound_image_closedBall_le hν hp (half_lt_self hε) fun x ↦
    (hF.clm_apply (differentiableOn_const x)).diffContOnCl_ball hεD).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [← sSup_image, (isCompact_sphere z ε).sSup_lt_iff_of_continuous
    (NormedSpace.sphere_nonempty.mpr hε.le) hc.eNorm]
  exact fun _ _ ↦ eNorm_lt_top

end TauCeti.RBounded
