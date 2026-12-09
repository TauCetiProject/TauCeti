/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.Topology.Order.ProjIcc

/-!
# Integrals of derivatives along segments, with a parameter

Let `s` be a convex subset of a real normed space `E` and `c ∈ s`. For a family
`D : E × G → (E →L[ℝ] V)` of linear maps depending on a point of `E` and a parameter in a normed
space `G`, this file studies the segment integral

`Q (y, q) = ∫₀¹ D (c + τ (y - c), q) (y - c) dτ`.

If `D` is `C^r` on `s ×ˢ u` for a convex set `u` of parameters, where both sets have unique
derivatives (for instance intersections of balls with the range of a model with corners), then
`Q` is `C^r` on `s ×ˢ u` (`Convex.contDiffOn_intervalIntegral_lineMap_apply`). Neither set needs to
be open, so the statement applies in boundary charts. If moreover `D (·, q)` is the derivative
within `s` of a function `g`, then `Q (y, q) = g y - g c` for every `y ∈ s`, by the fundamental
theorem of calculus along the segment from `c` to `y`
(`StarConvex.sub_eq_intervalIntegral_lineMap_apply`).

Together these say that the normalized primitives `y ↦ g y - g c` of a family of exact one-forms
on a convex set depend on the parameter as smoothly as the forms do. This is the local step in
the construction of smooth families of primitives on manifolds
(`TauCeti.exists_contMDiff_mvfderiv_eq_of_forall_exists`).

The same normalization shows that an integral of exact one-forms over a compact interval of
parameters is exact, when the forms depend continuously on the parameter and the point
(`TauCeti.exists_hasFDerivAt_intervalIntegral`). No regularity of the given primitives in the
parameter is needed.

Over a field `𝕜` which is `ℝ` or `ℂ`, the fundamental theorem of calculus along the segment from
`a` to `b` reads `f b - f a = ∫₀¹ f' (a + t (b - a)) (b - a) dt` for `f` which is `C¹` at every
point of the segment (`TauCeti.sub_eq_intervalIntegral_fderiv_apply`); this is the form used for
analytic functions in `TauCeti.Analysis.Analytic.Hadamard`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 11.49 (line integrals of exact
  covector fields) and Chapter 17 (the Poincaré lemma, whose primitive this is in degree one).
-/

public section

noncomputable section

open AffineMap MeasureTheory Set
open scoped unitInterval

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace StarConvex

variable {s : Set E} {c : E}

/-- **The fundamental theorem of calculus along segments.** On a set `s` star-convex with respect
to `c`, a function `g` with derivative `D z` within `s` at every point `z ∈ s`, where `D` is
continuous on `s`, satisfies `g y - g c = ∫₀¹ D (c + τ (y - c)) (y - c) dτ` for every `y ∈ s`. -/
theorem sub_eq_intervalIntegral_lineMap_apply [CompleteSpace V] (hs : StarConvex ℝ c s)
    {g : E → V} {D : E → E →L[ℝ] V} (hD : ContinuousOn D s)
    (hg : ∀ z ∈ s, HasFDerivWithinAt g (D z) s z) {y : E} (hy : y ∈ s) :
    g y - g c = ∫ τ in (0 : ℝ)..1, D (lineMap c y τ) (y - c) := by
  have hmaps : MapsTo (lineMap c y) (Icc (0 : ℝ) 1) s := fun _ ht ↦
    hs.segment_subset hy (lineMap_mem_segment ℝ c y ht)
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ g (lineMap c y t)) (D (lineMap c y t) (y - c)) t := by
    have h : HasDerivWithinAt (fun t : ℝ ↦ g (lineMap c y t)) (D (lineMap c y t) (y - c))
        (Icc 0 1) t :=
      (hg _ (hmaps (Ioo_subset_Icc_self ht))).comp_hasDerivWithinAt t
        hasDerivAt_lineMap.hasDerivWithinAt hmaps
    exact h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hgc : ContinuousOn g s := fun z hz ↦ (hg z hz).continuousWithinAt
  have hcont : ContinuousOn (fun t : ℝ ↦ g (lineMap c y t)) (Icc 0 1) :=
    hgc.comp lineMap_continuous.continuousOn hmaps
  have hint : IntervalIntegrable (fun t : ℝ ↦ D (lineMap c y t) (y - c)) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ V (y - c)).continuous.comp_continuousOn
      (hD.comp lineMap_continuous.continuousOn hmaps)).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp

end StarConvex

namespace Convex

variable {s : Set E} {c : E}

/-- **Smoothness of segment integrals in a parameter.** Let `s` and `u` be convex sets with unique
derivatives in `E` and `G`, with `c ∈ s`. If `D` is `C^r` on `s ×ˢ u`, then so is
`(y, q) ↦ ∫₀¹ D (c + τ (y - c), q) (y - c) dτ`. -/
theorem contDiffOn_intervalIntegral_lineMap_apply (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    (hc : c ∈ s) {u : Set G} (hu : Convex ℝ u) (huu : UniqueDiffOn ℝ u) {r : ℕ∞}
    {D : E × G → E →L[ℝ] V} (hD : ContDiffOn ℝ r D (s ×ˢ u)) :
    ContDiffOn ℝ r (fun z : E × G ↦ ∫ τ in (0 : ℝ)..1, D (lineMap c z.1 τ, z.2) (z.1 - c))
      (s ×ˢ u) := by
  have hmaps : MapsTo (fun p : (E × G) × ℝ ↦ (lineMap c p.1.1 p.2, p.1.2))
      ((s ×ˢ u) ×ˢ Icc (0 : ℝ) 1) (s ×ˢ u) := fun p hp ↦
    ⟨hs.segment_subset hc hp.1.1 (lineMap_mem_segment ℝ c p.1.1 hp.2), hp.1.2⟩
  have hF : ContDiffOn ℝ r (fun p : (E × G) × ℝ ↦ D (lineMap c p.1.1 p.2, p.1.2) (p.1.1 - c))
      ((s ×ˢ u) ×ˢ Icc (0 : ℝ) 1) :=
    (hD.comp ((contDiff_const.lineMap (contDiff_fst.comp contDiff_fst) contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst)).contDiffOn hmaps).clm_apply
      ((contDiff_fst.comp contDiff_fst).sub contDiff_const).contDiffOn
  have hone : Integrable (fun _ : I ↦ (1 : ℝ)) volume :=
    continuous_const.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ((hs.prod hu).contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I)) hone
    continuous_subtypeVal (hsu.prod huu) ((hsu.prod huu).prod uniqueDiffOn_Icc_zero_one) hF
    fun z hz t ↦ ⟨hz, t.property⟩).congr fun z _ ↦ ?_
  simp only [one_smul]
  exact TauCeti.intervalIntegral_eq_integral_unitInterval _

end Convex

namespace TauCeti

/-- **An integral of exact one-forms is exact.** If `G t` has derivative `G' t y` at every point
`y`, and `(t, y) ↦ G' t y` is continuous for `t` in the interval between `a` and `b`, then the
one-form `y ↦ ∫ t in a..b, G' t y` is the derivative of some function. The primitives `G t` need
not be measurable in `t`; for instance, an arbitrary function of `t` may be added to them. -/
theorem exists_hasFDerivAt_intervalIntegral [CompleteSpace V] {G : ℝ → E → V}
    {G' : ℝ → E → E →L[ℝ] V} {a b : ℝ} (hG : ∀ t ∈ uIcc a b, ∀ y, HasFDerivAt (G t) (G' t y) y)
    (hG' : ContinuousOn (fun p : ℝ × E ↦ G' p.1 p.2) (uIcc a b ×ˢ univ)) :
    ∃ g : E → V, ∀ y, HasFDerivAt g (∫ t in a..b, G' t y) y := by
  -- Freeze `G'` outside the interval; the normalized primitives are then continuous in `(y, t)`.
  obtain ⟨clamp, hclamp, hmem, hfix⟩ := exists_continuous_retraction_uIcc a b
  have hP : Continuous fun p : ℝ × E ↦ G' (clamp p.1) p.2 :=
    hG'.comp_continuous ((hclamp.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨hmem p.1, mem_univ _⟩
  have hnorm (y : E) (t : ℝ) (ht : t ∈ uIcc a b) :
      G t y - G t 0 = ∫ τ in (0 : ℝ)..1, G' (clamp t) (lineMap 0 y τ) (y - 0) := by
    rw [hfix ht]
    exact (starConvex_univ (0 : E)).sub_eq_intervalIntegral_lineMap_apply
      (D := G' t) (hG'.uncurry_left (f := G') t ht)
      (fun z _ ↦ (hG t ht z).hasFDerivWithinAt) (mem_univ y)
  refine ⟨fun y ↦ ∫ t in a..b, (G t y - G t 0), fun y ↦ ?_⟩
  have hfd (t : ℝ) (ht : t ∈ uIcc a b) (z : E) :
      HasFDerivAt (fun z ↦ G t z - G t 0) (G' t z) z := (hG t ht z).sub_const _
  have key := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
    (μ := volume) (f := fun z t ↦ G t z - G t 0) (x₀ := y) Filter.univ_mem (a := a) (b := b)
    ?_ (fun t ht z _ ↦ (hfd t ht z).differentiableAt.differentiableWithinAt) ?_
  · rwa [intervalIntegral.integral_congr fun t ht ↦ (hfd t ht y).fderiv] at key
  · have hcont : Continuous fun q : E × ℝ ↦
        ∫ τ in (0 : ℝ)..1, G' (clamp q.2) (lineMap 0 q.1 τ) (q.1 - 0) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      exact (hP.comp (f := fun r : (E × ℝ) × ℝ ↦ (r.1.2, lineMap 0 r.1.1 r.2))
        (by fun_prop)).clm_apply (by fun_prop)
    exact hcont.continuousOn.congr fun q hq ↦ hnorm q.1 q.2 hq.2
  · have hmaps : MapsTo (fun q : E × ℝ ↦ (q.2, q.1)) (univ ×ˢ uIcc a b) (uIcc a b ×ˢ univ) :=
      fun q hq ↦ ⟨hq.2, mem_univ _⟩
    exact (hG'.comp (by fun_prop) hmaps).congr fun q hq ↦ (hfd q.2 hq.2 q.1).fderiv

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The fundamental theorem of calculus along a segment: if `f` is `C¹` at every point of the
segment from `a` to `b`, then `f b - f a` is the integral over `t ∈ [0, 1]` of the derivative of
`f` at `a + t • (b - a)` in the direction `b - a`. -/
theorem sub_eq_intervalIntegral_fderiv_apply [NormedSpace ℝ F] {f : E → F} {a b : E}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt 𝕜 1 f (a + (t : 𝕜) • (b - a))) :
    f b - f a = ∫ t in (0 : ℝ)..1, fderiv 𝕜 f (a + (t : 𝕜) • (b - a)) (b - a) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ fderiv 𝕜 f (a + (t : 𝕜) • (b - a))) (Icc 0 1) :=
    fun t ht ↦ (ContinuousAt.comp (f := fun t : ℝ ↦ a + (t : 𝕜) • (b - a))
      ((hf t ht).fderiv_right (m := 0) (by norm_num)).continuousAt (by fun_prop)).continuousWithinAt
  -- the fundamental theorem of calculus for `s ↦ f (a + s • (b - a))` on the unit interval
  have hFTC := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (f := fun s : 𝕜 ↦ f (a + s • (b - a)))
    (f' := fun s ↦ fderiv 𝕜 f (a + s • (b - a)) (b - a)) (z₀ := 0) (z₁ := 1)
    (by simpa [RCLike.real_smul_eq_coe_mul] using
      hcont.clm_apply (continuousOn_const (c := b - a)))
    (fun t ht ↦ by
      simpa [RCLike.real_smul_eq_coe_mul, Function.comp_def] using
        ((hf t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (t : 𝕜)
          ((HasDerivAt.smul_const (hasDerivAt_id (t : 𝕜)) (b - a)).const_add a))
  simpa [RCLike.real_smul_eq_coe_mul] using hFTC.symm

end RCLike

end TauCeti
