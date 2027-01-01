/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LineDeriv.Increment
public import TauCeti.Analysis.Complex.HasPrimitives.Basic
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Complex.Conformal.Morera
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.MeasureTheory.Integral.Prod.GapInterpolation
import TauCeti.MeasureTheory.Measure.BalancedCells

/-!
# The Looman–Menchoff theorem

A continuous function on an open subset of `ℂ` is holomorphic as soon as its two partial
derivatives exist at every point and satisfy the Cauchy–Riemann equation `∂f/∂y = i ∂f/∂x`. Neither
real differentiability nor any continuity, integrability or boundedness of the partial derivatives
is assumed.

## Main results

* `IsOpen.differentiableOn_complex_of_hasLineDerivAt`: the Looman–Menchoff theorem.
* `IsOpen.differentiableOn_complex_iff_hasLineDerivAt`: the resulting characterization of the
  holomorphic functions on an open set.
* `IsOpen.exists_rectangle_wedgeIntegral_add_ne_zero_of_not_differentiableOn`: the localization
  step. If a continuous function with the specified directional derivatives fails to be
  holomorphic, there is a rectangle on which its increments from every nonanalytic point obey
  common linear bounds, and a nondegenerate subrectangle with nonzero boundary integral.

## Implementation notes

Let `S` be the set of points at which `f` is not analytic. It is relatively closed without any
regularity of the partial derivatives. By the localization step, which combines the Baire category
theorem with Morera's theorem, it is enough to show that boundary integrals of `f` vanish on a
rectangle `K` in which the increments of `f` from the points of `S` are at most `N` times the
displacement.

If a small rectangle `R` in `K` has proportions between `1/2` and `2`, its boundary integral equals
that over the smallest rectangle containing `S ∩ R`, by Cauchy's theorem. There the estimates of
`TauCeti.MeasureTheory.Integral.Prod.GapInterpolation` compare it with the integral over `S ∩ R` of
`i ∂f/∂x - ∂f/∂y = 0`, so that it is at most `10 N` times the area of `R \ S`.

To conclude, there is no need to extend the boundary integral to a measure and differentiate it.
Cut a rectangle `R` into balanced cells of side at most `δ`. Only the cells which meet `S`
contribute, and they lie within distance `δ` of `S ∩ R`. So the boundary integral over `R` is at
most `10 N` times the area of the shell of points outside `S ∩ R` within distance `δ` of it, which
tends to zero with `δ`.

## References

* J. D. Gray and S. A. Morris, *When Is a Function That Satisfies the Cauchy–Riemann Equations
  Analytic?*, Amer. Math. Monthly 85 (1978), Theorem 3 (p. 247) and Appendix (pp. 252–254).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace IsOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℂ → E} {U D : Set ℂ}

/-- Failure of holomorphy forces a nonzero positively oriented rectangle integral
inside a box where the directional estimates hold uniformly. The estimates apply even
on the boundary of the box and allow the second endpoint anywhere in the domain. -/
theorem exists_rectangle_wedgeIntegral_add_ne_zero_of_not_differentiableOn
    (hU : IsOpen U) (hf : ContinuousOn f U) (hD : D.Finite)
    (hd : ∀ x ∈ U, ¬ AnalyticAt ℂ f x → ∀ v ∈ D, LineDifferentiableAt ℝ f x v)
    (hbad : ¬ DifferentiableOn ℂ f U) :
    ∃ (n : ℕ) (a b c d : ℝ), 0 < n ∧ Icc a b ×ℂ Icc c d ⊆ U ∧
      (∀ x ∈ Icc a b ×ℂ Icc c d, ¬ AnalyticAt ℂ f x →
        ∀ v ∈ D, ∀ t : ℝ, |t| ≤ (n : ℝ)⁻¹ → x + t • v ∈ U →
          ‖f (x + t • v) - f x‖ ≤ n * |t|) ∧
      ∃ z w : ℂ, z.re < w.re ∧ z.im < w.im ∧ Rectangle z w ⊆ Ioo a b ×ℂ Ioo c d ∧
        wedgeIntegral z w f + wedgeIntegral w z f ≠ 0 := by
  let S := U ∩ {x | AnalyticAt ℂ f x}ᶜ
  have hS : S.Nonempty :=
    Set.nonempty_of_not_subset (mt (Complex.analyticOnNhd_iff_differentiableOn hU).mp hbad)
  have hloc : IsLocallyClosed S :=
    hU.isLocallyClosed.inter (isOpen_analyticAt ℂ f).isClosed_compl.isLocallyClosed
  let : LocallyCompactSpace S := hloc.locallyCompactSpace
  obtain ⟨n, V, hn, hV, ⟨x, hx, hxV⟩, hbound⟩ :=
    hf.exists_open_norm_sub_le_mul_of_lineDifferentiableWithinAt (𝕜 := ℝ) hU inter_subset_left hS hD
      (fun y hy v hv => (hd y hy.1 hy.2 v hv).lineDifferentiableWithinAt)
  -- Shrink the ambient patch in product coordinates, retaining the bad point inside.
  have hcoord (y : ℂ) : equivRealProdCLM.symm (y.re, y.im) = y := by
    rw [equivRealProdCLM_symm_apply, re_add_im]
  have hp : equivRealProdCLM.symm ⁻¹' (U ∩ V) ∈ 𝓝 (x.re, x.im) :=
    equivRealProdCLM.symm.continuous.continuousAt.preimage_mem_nhds (by
      rw [hcoord]
      exact (hU.inter hV).mem_nhds ⟨hx.1, hxV⟩)
  obtain ⟨A, hA, B, hB, hbox⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨a, b, _, hab, ha⟩ := exists_Icc_mem_subset_of_mem_nhds hA
  obtain ⟨c, d, _, hcd, hc⟩ := exists_Icc_mem_subset_of_mem_nhds hB
  have hclosed : Icc a b ×ℂ Icc c d ⊆ U ∩ V := by
    intro y hy
    simpa only [mem_preimage, hcoord] using hbox (a := (y.re, y.im)) ⟨ha hy.1, hc hy.2⟩
  refine ⟨n, a, b, c, d, hn, hclosed.trans inter_subset_left, ?_, ?_⟩
  · intro y hy hna
    simpa only [Real.norm_eq_abs] using
      hbound y ⟨⟨(hclosed hy).1, hna⟩, (hclosed hy).2⟩
  · rw [← mem_interior_iff_mem_nhds, interior_Icc] at hab hcd
    have hopen : IsOpen (Ioo a b ×ℂ Ioo c d) := isOpen_Ioo.reProdIm isOpen_Ioo
    have hsub : Ioo a b ×ℂ Ioo c d ⊆ U :=
      fun y hy => (hclosed ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩).1
    by_contra! hzero
    have hcons := TauCeti.isConservativeOn_iff_wedgeIntegral_add_eq_zero.mpr hzero
    exact hx.2 ((TauCeti.morera hopen (hf.mono hsub) hcons).analyticAt (hopen.mem_nhds ⟨hab, hcd⟩))

end IsOpen

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}
  {x₀ x₁ y₀ y₁ a b α β : ℝ} {N : ℝ≥0}

/-- Cauchy's theorem for a function continuous on a rectangle and analytic inside it. -/
private theorem wedgeIntegral_add_eq_zero_of_analyticAt {z w : ℂ}
    (hf : ContinuousOn f (Rectangle z w))
    (ha : ∀ s ∈ interior (Rectangle z w), AnalyticAt ℂ f s) :
    wedgeIntegral z w f + wedgeIntegral w z f = 0 :=
  add_eq_zero_iff_eq_neg.mpr (isConservativeOn_of_continuousOn_of_differentiableOn_interior hf
    (fun s hs ↦ (ha s hs).differentiableAt.differentiableWithinAt) z w Subset.rfl)

/-- If every nonanalytic point of a rectangle lies in the smaller rectangle `[a, b] × [α, β]`, the
four strips around the latter do not contribute to the boundary integral. -/
private theorem wedgeIntegral_add_eq_of_nonanalytic_subset
    (hf : ContinuousOn f (Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩))
    (ha : x₀ ≤ a) (hab : a ≤ b) (hb : b ≤ x₁) (hα : y₀ ≤ α) (hαβ : α ≤ β) (hβ : β ≤ y₁)
    (hS : ∀ s ∈ Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩, ¬ AnalyticAt ℂ f s →
      s ∈ Rectangle ⟨a, α⟩ ⟨b, β⟩) :
    wedgeIntegral ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ f + wedgeIntegral ⟨x₁, y₁⟩ ⟨x₀, y₀⟩ f =
      wedgeIntegral ⟨a, α⟩ ⟨b, β⟩ f + wedgeIntegral ⟨b, β⟩ ⟨a, α⟩ f := by
  -- Rectangles inside the large one, and those whose interior misses the small one.
  have hsub {p q r s : ℝ} (hp : x₀ ≤ p) (hpq : p ≤ q) (hq : q ≤ x₁) (hr : y₀ ≤ r) (hrs : r ≤ s)
      (hs : s ≤ y₁) : Rectangle ⟨p, r⟩ ⟨q, s⟩ ⊆ Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ :=
    rectangle_subset_rectangle
      ⟨Icc_subset_uIcc ⟨hp, hpq.trans hq⟩, Icc_subset_uIcc ⟨hr, hrs.trans hs⟩⟩
      ⟨Icc_subset_uIcc ⟨hp.trans hpq, hq⟩, Icc_subset_uIcc ⟨hr.trans hrs, hs⟩⟩
  have hzero {p q r s : ℝ} (hp : x₀ ≤ p) (hpq : p ≤ q) (hq : q ≤ x₁) (hr : y₀ ≤ r) (hrs : r ≤ s)
      (hs : s ≤ y₁) (hout : q ≤ a ∨ b ≤ p ∨ s ≤ α ∨ β ≤ r) :
      wedgeIntegral ⟨p, r⟩ ⟨q, s⟩ f + wedgeIntegral ⟨q, s⟩ ⟨p, r⟩ f = 0 := by
    refine wedgeIntegral_add_eq_zero_of_analyticAt (hf.mono (hsub hp hpq hq hr hrs hs))
      fun u hu ↦ ?_
    by_contra hna
    have hmem := hS u (hsub hp hpq hq hr hrs hs (interior_subset hu)) hna
    rw [mem_rectangle_iff hab hαβ] at hmem
    rw [interior_rectangle hpq hrs] at hu
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hu
    obtain ⟨⟨h₅, h₆⟩, h₇, h₈⟩ := hmem
    dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rcases hout with h | h | h | h <;> linarith
  have hax : a ≤ x₁ := hab.trans hb
  have hαy : α ≤ y₁ := hαβ.trans hβ
  have hy : y₀ ≤ y₁ := hα.trans hαy
  -- Cut off the left, right, bottom and top strips in turn.
  rw [hf.wedgeIntegral_add_wedgeIntegral_eq_add_re (Icc_subset_uIcc ⟨ha, hax⟩),
    hzero le_rfl ha hax le_rfl hy le_rfl (.inl le_rfl), zero_add,
    (hf.mono (hsub ha hax le_rfl le_rfl hy le_rfl)).wedgeIntegral_add_wedgeIntegral_eq_add_re
      (Icc_subset_uIcc ⟨hab, hb⟩),
    hzero (ha.trans hab) hb le_rfl le_rfl hy le_rfl (.inr (.inl le_rfl)), add_zero,
    (hf.mono (hsub ha hab hb le_rfl hy le_rfl)).wedgeIntegral_add_wedgeIntegral_eq_add_im
      (Icc_subset_uIcc ⟨hα, hαy⟩),
    hzero ha hab hb le_rfl hα hαy (.inr (.inr (.inl le_rfl))), zero_add,
    (hf.mono (hsub ha hab hb hα hαy le_rfl)).wedgeIntegral_add_wedgeIntegral_eq_add_im
      (Icc_subset_uIcc ⟨hαβ, hβ⟩),
    hzero ha hab hb (hα.trans hαβ) hβ le_rfl (.inr (.inr (.inr le_rfl))), add_zero]

/-- A point whose coordinates lie between those of two corners lies in the rectangle. -/
private theorem add_mul_I_mem_rectangle {x y : ℝ} (hx : x ∈ Icc x₀ x₁) (hy : y ∈ Icc y₀ y₁) :
    (x + y * I : ℂ) ∈ Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ :=
  ⟨by simpa using Icc_subset_uIcc hx, by simpa using Icc_subset_uIcc hy⟩

/-- The boundary integral over the smallest rectangle `[a, b] × [α, β]` containing a closed set `F`
on which the Cauchy–Riemann equation holds. The integrals of the two partial derivatives over `F`
cancel, leaving an error of `10 N` times the area of the part of the balanced rectangle
`[x₀, x₁] × [y₀, y₁]` outside `F`. -/
private theorem norm_wedgeIntegral_add_le_of_isClosed {F : Set (ℝ × ℝ)}
    (hf : ContinuousOn f (Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩)) (hF : IsClosed F)
    (hFJ : F ⊆ Icc a b ×ˢ Icc α β) (ha₀ : x₀ ≤ a) (hb₁ : b ≤ x₁) (hα₀ : y₀ ≤ α) (hβ₁ : β ≤ y₁)
    (ha : ∃ y, (a, y) ∈ F) (hb : ∃ y, (b, y) ∈ F) (hα : ∃ x, (x, α) ∈ F) (hβ : ∃ x, (x, β) ∈ F)
    (hd : ∀ p ∈ F, ∃ f', HasLineDerivAt ℝ f f' (p.1 + p.2 * I) 1 ∧
      HasLineDerivAt ℝ f (I • f') (p.1 + p.2 * I) I)
    (hN : ∀ p ∈ F, (∀ ξ ∈ Icc x₀ x₁, ‖f (ξ + p.2 * I) - f (p.1 + p.2 * I)‖ ≤ N * |ξ - p.1|) ∧
      ∀ η ∈ Icc y₀ y₁, ‖f (p.1 + η * I) - f (p.1 + p.2 * I)‖ ≤ N * |η - p.2|)
    (hxy : x₁ - x₀ ≤ 2 * (y₁ - y₀)) (hyx : y₁ - y₀ ≤ 2 * (x₁ - x₀)) :
    ‖wedgeIntegral ⟨a, α⟩ ⟨b, β⟩ f + wedgeIntegral ⟨b, β⟩ ⟨a, α⟩ f‖ ≤
      10 * N * volume.real (Icc x₀ x₁ ×ˢ Icc y₀ y₁ \ F) := by
  have hab : a ≤ b := (hFJ ha.choose_spec).1.2
  have hαβ : α ≤ β := (hFJ hα.choose_spec).2.2
  have hφ : ContinuousOn (fun p : ℝ × ℝ ↦ f (p.1 + p.2 * I)) (Icc x₀ x₁ ×ˢ Icc y₀ y₁) :=
    hf.comp (by fun_prop) fun p hp ↦ add_mul_I_mem_rectangle hp.1 hp.2
  choose! g hg using hd
  -- Restricted to horizontal and vertical lines, the line derivatives are ordinary derivatives.
  have hdx (p) (hp : p ∈ F) : HasDerivAt (fun x : ℝ ↦ f (x + p.2 * I)) (g p) p.1 := by
    simpa [mk_eq_add_mul_I] using (hg p hp).1.hasDerivAt_re_slice
  have hdy (p) (hp : p ∈ F) : HasDerivAt (fun y : ℝ ↦ f (p.1 + y * I)) (I • g p) p.2 := by
    simpa [mk_eq_add_mul_I] using (hg p hp).2.hasDerivAt_im_slice
  have h₁ := hφ.norm_intervalIntegral_sub_sub_setIntegral_le_of_hasDerivWithinAt_snd hF hFJ ha₀ hb₁
    hα₀ hβ₁ hα hβ (fun p hp ↦ (hdy p hp).hasDerivWithinAt) hN hxy
  have h₂ := hφ.norm_intervalIntegral_sub_sub_setIntegral_le_of_hasDerivWithinAt_fst hF hFJ ha₀ hb₁
    hα₀ hβ₁ ha hb (fun p hp ↦ (hdx p hp).hasDerivWithinAt) hN hyx
  -- The edges of the small rectangle lie in the large one.
  have hintx {y : ℝ} (hy : y ∈ Icc y₀ y₁) :
      IntervalIntegrable (fun x : ℝ ↦ f (x + y * I)) volume a b :=
    hf.intervalIntegrable_horizontal ordConnected_uIcc (Icc_subset_uIcc ⟨ha₀, hab.trans hb₁⟩)
      (Icc_subset_uIcc ⟨ha₀.trans hab, hb₁⟩) (Icc_subset_uIcc hy)
  have hinty {x : ℝ} (hx : x ∈ Icc x₀ x₁) :
      IntervalIntegrable (fun y : ℝ ↦ f (x + y * I)) volume α β :=
    hf.intervalIntegrable_vertical ordConnected_uIcc (Icc_subset_uIcc hx)
      (Icc_subset_uIcc ⟨hα₀, hαβ.trans hβ₁⟩) (Icc_subset_uIcc ⟨hα₀.trans hαβ, hβ₁⟩)
  rw [intervalIntegral.integral_sub (hintx ⟨hα₀.trans hαβ, hβ₁⟩) (hintx ⟨hα₀, hαβ.trans hβ₁⟩),
    integral_smul] at h₁
  rw [intervalIntegral.integral_sub (hinty ⟨ha₀.trans hab, hb₁⟩) (hinty ⟨ha₀, hab.trans hb₁⟩)] at h₂
  rw [wedgeIntegral_add_wedgeIntegral_eq]
  set A := ∫ p in F, g p
  set J₁ := ∫ x : ℝ in a..b, f (x + β * I)
  set J₂ := ∫ x : ℝ in a..b, f (x + α * I)
  set J₃ := ∫ y : ℝ in α..β, f (b + y * I)
  set J₄ := ∫ y : ℝ in α..β, f (a + y * I)
  calc ‖J₂ - J₁ + I • J₃ - I • J₄‖ = ‖I • (J₃ - J₄ - A) - (J₁ - J₂ - I • A)‖ := by
        congr 1; module
    _ ≤ ‖J₃ - J₄ - A‖ + ‖J₁ - J₂ - I • A‖ := by
        simpa [norm_smul] using norm_sub_le (I • (J₃ - J₄ - A)) (J₁ - J₂ - I • A)
    _ ≤ 10 * N * volume.real (Icc x₀ x₁ ×ˢ Icc y₀ y₁ \ F) := by linarith

/-- **The estimate on a balanced cell.** Suppose that at the nonanalytic points of a balanced
rectangle the Cauchy–Riemann equation holds and the increments along the two axes are at most `N`
times the displacement. Then the boundary integral is at most `10 N` times the area of the set of
points of the rectangle where `f` is analytic. -/
private theorem norm_wedgeIntegral_add_le_of_balanced [CompleteSpace E]
    (hf : ContinuousOn f (Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩))
    (hd : ∀ z ∈ Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩, ¬ AnalyticAt ℂ f z →
      ∃ f', HasLineDerivAt ℝ f f' z 1 ∧ HasLineDerivAt ℝ f (I • f') z I)
    (hN : ∀ z ∈ Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩, ¬ AnalyticAt ℂ f z →
      (∀ ξ ∈ Icc x₀ x₁, ‖f (ξ + z.im * I) - f z‖ ≤ N * |ξ - z.re|) ∧
        ∀ η ∈ Icc y₀ y₁, ‖f (z.re + η * I) - f z‖ ≤ N * |η - z.im|)
    (hxy : x₁ - x₀ ≤ 2 * (y₁ - y₀)) (hyx : y₁ - y₀ ≤ 2 * (x₁ - x₀)) :
    ‖wedgeIntegral ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ f + wedgeIntegral ⟨x₁, y₁⟩ ⟨x₀, y₀⟩ f‖ ≤
      10 * N * volume.real (Icc x₀ x₁ ×ˢ Icc y₀ y₁ \
        {p : ℝ × ℝ | ¬ AnalyticAt ℂ f (p.1 + p.2 * I)}) := by
  have hx : x₀ ≤ x₁ := by linarith
  have hy : y₀ ≤ y₁ := by linarith
  set S : Set (ℝ × ℝ) := {p | ¬ AnalyticAt ℂ f (p.1 + p.2 * I)} with hS
  have hSc : IsClosed S :=
    (isOpen_analyticAt ℂ f).isClosed_compl.preimage (by fun_prop : Continuous _)
  set F := Icc x₀ x₁ ×ˢ Icc y₀ y₁ ∩ S
  have hFc : IsCompact F := (isCompact_Icc.prod isCompact_Icc).inter_right hSc
  have hmem {s : ℂ} (hs : s ∈ Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩) (hna : ¬ AnalyticAt ℂ f s) :
      (s.re, s.im) ∈ F := by
    rw [mem_rectangle_iff hx hy] at hs
    exact ⟨⟨hs.1, hs.2⟩, by simpa [hS] using hna⟩
  have hmem' {p : ℝ × ℝ} (hp : p ∈ F) :
      (p.1 + p.2 * I : ℂ) ∈ Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ :=
    add_mul_I_mem_rectangle hp.1.1 hp.1.2
  rw [← sdiff_self_inter]
  rcases F.eq_empty_or_nonempty with hF | hF
  · -- Without nonanalytic points the boundary integral vanishes.
    rw [wedgeIntegral_add_eq_zero_of_analyticAt hf fun s hs ↦ by_contra fun hna ↦
      notMem_empty _ (hF ▸ hmem (interior_subset hs) hna), norm_zero]
    positivity
  -- The smallest rectangle containing the nonanalytic points.
  obtain ⟨pa, hpa, hamin⟩ := hFc.exists_isMinOn hF continuous_fst.continuousOn
  obtain ⟨pb, hpb, hbmax⟩ := hFc.exists_isMaxOn hF continuous_fst.continuousOn
  obtain ⟨pα, hpα, hαmin⟩ := hFc.exists_isMinOn hF continuous_snd.continuousOn
  obtain ⟨pβ, hpβ, hβmax⟩ := hFc.exists_isMaxOn hF continuous_snd.continuousOn
  have hFJ : F ⊆ Icc pa.1 pb.1 ×ˢ Icc pα.2 pβ.2 := fun p hp ↦
    ⟨⟨hamin hp, hbmax hp⟩, hαmin hp, hβmax hp⟩
  rw [wedgeIntegral_add_eq_of_nonanalytic_subset hf hpa.1.1.1 (hamin hpb) hpb.1.1.2 hpα.1.2.1
    (hαmin hpβ) hpβ.1.2.2 fun s hs hna ↦ by
      rw [mem_rectangle_iff (hamin hpb) (hαmin hpβ)]
      exact ⟨(hFJ (hmem hs hna)).1, (hFJ (hmem hs hna)).2⟩]
  exact norm_wedgeIntegral_add_le_of_isClosed hf hFc.isClosed hFJ hpa.1.1.1 hpb.1.1.2
    hpα.1.2.1 hpβ.1.2.2 ⟨_, hpa⟩ ⟨_, hpb⟩ ⟨_, hpα⟩ ⟨_, hpβ⟩ (fun p hp ↦ hd _ (hmem' hp) hp.2)
    (fun p hp ↦ by simpa using hN _ (hmem' hp) hp.2) hxy hyx

/-- A balanced cell of side at most `δ` in a rectangle `[x₀, x₁] × [y₀, y₁]`, for which the
hypotheses of `norm_wedgeIntegral_add_le_of_balanced` hold. Its boundary integral is at most `10 N`
times the part of its area in the shell of points within distance `δ` of the set of nonanalytic
points of the large rectangle, outside this set. -/
private theorem norm_wedgeIntegral_add_le_measureReal_shell [CompleteSpace E] {δ : ℝ}
    {T : Set (ℝ × ℝ)} (hT : T = Icc x₀ x₁ ×ˢ Icc y₀ y₁ ∩ {p | ¬ AnalyticAt ℂ f (p.1 + p.2 * I)})
    (ha : x₀ ≤ a) (hb : b ≤ x₁) (hα : y₀ ≤ α) (hβ : β ≤ y₁)
    (hf : ContinuousOn f (Rectangle ⟨a, α⟩ ⟨b, β⟩))
    (hd : ∀ z ∈ Rectangle ⟨a, α⟩ ⟨b, β⟩, ¬ AnalyticAt ℂ f z →
      ∃ f', HasLineDerivAt ℝ f f' z 1 ∧ HasLineDerivAt ℝ f (I • f') z I)
    (hN : ∀ z ∈ Rectangle ⟨a, α⟩ ⟨b, β⟩, ¬ AnalyticAt ℂ f z →
      (∀ ξ ∈ Icc a b, ‖f (ξ + z.im * I) - f z‖ ≤ N * |ξ - z.re|) ∧
        ∀ η ∈ Icc α β, ‖f (z.re + η * I) - f z‖ ≤ N * |η - z.im|)
    (hw : b - a ≤ δ) (hh : β - α ≤ δ) (hwh : b - a ≤ 2 * (β - α)) (hhw : β - α ≤ 2 * (b - a)) :
    ‖wedgeIntegral ⟨a, α⟩ ⟨b, β⟩ f + wedgeIntegral ⟨b, β⟩ ⟨a, α⟩ f‖ ≤
      ((10 * N) • volume.restrict (cthickening δ T \ T)).real (Ioc a b ×ˢ Ioc α β) := by
  have hab : a ≤ b := by linarith
  have hαβ : α ≤ β := by linarith
  rcases (Icc a b ×ˢ Icc α β ∩ T).eq_empty_or_nonempty with hempty | ⟨q, hq, hqT⟩
  · -- A cell without nonanalytic points does not contribute.
    rw [wedgeIntegral_add_eq_zero_of_analyticAt hf fun s hs ↦ by_contra fun hna ↦ ?_, norm_zero]
    · exact measureReal_nonneg
    have hs' := interior_subset hs
    rw [mem_rectangle_iff hab hαβ] at hs'
    refine notMem_empty (s.re, s.im) (hempty ▸ ⟨⟨hs'.1, hs'.2⟩, hT ▸ ⟨⟨?_, ?_⟩, ?_⟩⟩)
    · exact ⟨ha.trans hs'.1.1, hs'.1.2.trans hb⟩
    · exact ⟨hα.trans hs'.2.1, hs'.2.2.trans hβ⟩
    · simpa using hna
  -- Any other cell lies within distance `δ` of them.
  have hsub : (Ioc a b ×ˢ Ioc α β \ {p : ℝ × ℝ | ¬ AnalyticAt ℂ f (p.1 + p.2 * I)}) ⊆
      Ioc a b ×ˢ Ioc α β ∩ (cthickening δ T \ T) := by
    refine fun p hp ↦ ⟨hp.1, mem_cthickening_of_dist_le p q δ T hqT ?_,
      fun hpT ↦ hp.2 (hT ▸ hpT).2⟩
    have h₁ := Real.dist_le_of_mem_Icc (Ioc_subset_Icc_self hp.1.1) hq.1
    have h₂ := Real.dist_le_of_mem_Icc (Ioc_subset_Icc_self hp.1.2) hq.2
    exact max_le (h₁.trans hw) (h₂.trans hh)
  have hae : (Icc a b ×ˢ Icc α β : Set (ℝ × ℝ)) =ᵐ[volume] Ioc a b ×ˢ Ioc α β :=
    Measure.set_prod_ae_eq Ioc_ae_eq_Icc.symm Ioc_ae_eq_Icc.symm
  have hfin : volume (Ioc a b ×ˢ Ioc α β ∩ (cthickening δ T \ T)) ≠ ⊤ :=
    measure_ne_top_of_subset (inter_subset_left.trans (prod_mono Ioc_subset_Icc_self
      Ioc_subset_Icc_self)) (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  rw [measureReal_nnreal_smul_apply,
    measureReal_restrict_apply (measurableSet_Ioc.prod measurableSet_Ioc), NNReal.coe_mul]
  refine (norm_wedgeIntegral_add_le_of_balanced hf hd hN hwh hhw).trans ?_
  rw [measureReal_congr (hae.diff .rfl), NNReal.coe_ofNat]
  exact mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) (by positivity)

/-- **Vanishing of the boundary integral.** Suppose that at the nonanalytic points of a rectangle
the Cauchy–Riemann equation holds and the increments along the two axes are at most `N` times the
displacement, for displacements at most `δ₀`. Then the boundary integral is zero. -/
private theorem wedgeIntegral_add_eq_zero_of_forall_norm_sub_le [CompleteSpace E] {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀)
    (hf : ContinuousOn f (Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩)) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hd : ∀ z ∈ Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩, ¬ AnalyticAt ℂ f z →
      ∃ f', HasLineDerivAt ℝ f f' z 1 ∧ HasLineDerivAt ℝ f (I • f') z I)
    (hN : ∀ z ∈ Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩, ¬ AnalyticAt ℂ f z →
      (∀ ξ ∈ Icc x₀ x₁, |ξ - z.re| ≤ δ₀ → ‖f (ξ + z.im * I) - f z‖ ≤ N * |ξ - z.re|) ∧
        ∀ η ∈ Icc y₀ y₁, |η - z.im| ≤ δ₀ → ‖f (z.re + η * I) - f z‖ ≤ N * |η - z.im|) :
    wedgeIntegral ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ f + wedgeIntegral ⟨x₁, y₁⟩ ⟨x₀, y₀⟩ f = 0 := by
  set T : Set (ℝ × ℝ) := Icc x₀ x₁ ×ˢ Icc y₀ y₁ ∩ {p | ¬ AnalyticAt ℂ f (p.1 + p.2 * I)} with hT
  have hTc : IsCompact T := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isOpen_analyticAt ℂ f).isClosed_compl.preimage (by fun_prop : Continuous _))
  have hsub {p q r s : ℝ} (hp : p ∈ Icc x₀ x₁) (hq : q ∈ Icc p x₁) (hr : r ∈ Icc y₀ y₁)
      (hs : s ∈ Icc r y₁) : Rectangle ⟨p, r⟩ ⟨q, s⟩ ⊆ Rectangle ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ :=
    rectangle_subset_rectangle ⟨Icc_subset_uIcc hp, Icc_subset_uIcc hr⟩
      ⟨Icc_subset_uIcc ⟨hp.1.trans hq.1, hq.2⟩, Icc_subset_uIcc ⟨hr.1.trans hs.1, hs.2⟩⟩
  -- For small `δ` the boundary integral is at most `10 N` times the area of the shell of width `δ`.
  have hbound (δ : ℝ) (hδ : 0 < δ) (hδδ₀ : δ ≤ δ₀) :
      ‖wedgeIntegral ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ f + wedgeIntegral ⟨x₁, y₁⟩ ⟨x₀, y₀⟩ f‖ ≤
        10 * N * volume.real (cthickening δ T \ T) := by
    have hfin : volume (cthickening δ T \ T) ≠ ⊤ :=
      measure_ne_top_of_subset sdiff_subset hTc.cthickening.measure_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (cthickening δ T \ T)) :=
      isFiniteMeasure_restrict.mpr hfin
    refine (norm_le_measureReal_Ioc_prod_Ioc_of_forall_small
      (Λ := fun p q r s ↦ wedgeIntegral ⟨p, r⟩ ⟨q, s⟩ f + wedgeIntegral ⟨q, s⟩ ⟨p, r⟩ f)
      (ν := (10 * N) • volume.restrict (cthickening δ T \ T)) hx hy hδ (measure_ne_top _ _)
      (fun p hp q hq t ht r hr s hs ↦ ?_) (fun r hr s hs t ht p hp q hq ↦ ?_)
      fun p hp q hq r hr s hs h₁ h₂ h₃ h₄ ↦ ?_).trans ?_
    · exact ((hf.mono (hsub hp ⟨ht.1.trans ht.2, hq.2⟩ hr hs)
        ).wedgeIntegral_add_wedgeIntegral_eq_add_re (Icc_subset_uIcc ht)).symm
    · exact ((hf.mono (hsub hp hq hr ⟨ht.1.trans ht.2, hs.2⟩)
        ).wedgeIntegral_add_wedgeIntegral_eq_add_im (Icc_subset_uIcc ht)).symm
    · have hcell := hsub hp (Ioc_subset_Icc_self hq) hr (Ioc_subset_Icc_self hs)
      refine norm_wedgeIntegral_add_le_measureReal_shell hT hp.1 hq.2 hr.1 hs.2 (hf.mono hcell)
        (fun z hz ↦ hd z (hcell hz)) (fun z hz hna ↦ ?_) h₁ h₂ h₃ h₄
      have hz' := hz
      rw [mem_rectangle_iff hq.1.le hs.1.le] at hz'
      exact ⟨fun ξ hξ ↦ (hN z (hcell hz) hna).1 ξ ⟨hp.1.trans hξ.1, hξ.2.trans hq.2⟩
          (((Real.dist_le_of_mem_Icc hξ hz'.1).trans h₁).trans hδδ₀),
        fun η hη ↦ (hN z (hcell hz) hna).2 η ⟨hr.1.trans hη.1, hη.2.trans hs.2⟩
          (((Real.dist_le_of_mem_Icc hη hz'.2).trans h₂).trans hδδ₀)⟩
    · rw [measureReal_nnreal_smul_apply, NNReal.coe_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [measureReal_restrict_apply (measurableSet_Ioc.prod measurableSet_Ioc)]
      exact measureReal_mono inter_subset_right hfin
  -- The area of the shell tends to zero with its width.
  have hlim : Tendsto (fun δ ↦ 10 * N * volume.real (cthickening δ T \ T)) (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hTc.isClosed.tendsto_measure_cthickening_sdiff (μ := volume)
        ⟨1, one_pos, hTc.cthickening.measure_lt_top.ne⟩)
    simpa [Measure.real, Function.comp_def] using
      (h.mono_left nhdsWithin_le_nhds).const_mul (10 * N : ℝ)
  refine norm_le_zero_iff.mp (ge_of_tendsto hlim ?_)
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ using hbound δ hδ.1 hδ.2

end TauCeti

namespace IsOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {U : Set ℂ}

/-- The Looman–Menchoff theorem for functions with values in a complete space. -/
private theorem differentiableOn_complex_of_hasLineDerivAt_aux [CompleteSpace E]
    (hU : IsOpen U) (hf : ContinuousOn f U)
    (hd : ∀ z ∈ U, ∃ f', HasLineDerivAt ℝ f f' z 1 ∧ HasLineDerivAt ℝ f (I • f') z I) :
    DifferentiableOn ℂ f U := by
  by_contra hbad
  -- Localize to a rectangle on which the increments from the nonanalytic points are controlled.
  obtain ⟨n, a, b, c, d, hn, hK, hN, z, w, hre, him, hzw, hne⟩ :=
    hU.exists_rectangle_wedgeIntegral_add_ne_zero_of_not_differentiableOn (D := {1, I}) hf
      (by simp) (fun z hz _ v hv ↦ by
        obtain ⟨f', h₁, h₂⟩ := hd z hz
        rcases hv with rfl | rfl
        exacts [h₁.lineDifferentiableAt, h₂.lineDifferentiableAt]) hbad
  have hzwK : Rectangle z w ⊆ Icc a b ×ℂ Icc c d := hzw.trans fun u hu ↦
    ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩
  refine hne (TauCeti.wedgeIntegral_add_eq_zero_of_forall_norm_sub_le (N := n)
    (inv_pos.mpr (Nat.cast_pos.mpr hn)) (hf.mono (hzwK.trans hK)) hre.le him.le
    (fun u hu _ ↦ hd u (hK (hzwK hu))) fun u hu hna ↦ ?_)
  have hu' := hu
  rw [mem_rectangle_iff hre.le him.le] at hu'
  constructor
  · intro ξ hξ hle
    have hpt : u + (ξ - u.re) • (1 : ℂ) = ξ + u.im * I := by
      apply Complex.ext <;> simp
    have h := hN u (hzwK hu) hna 1 (by simp) (ξ - u.re) hle
    rw [hpt] at h
    exact h (hK (hzwK (TauCeti.add_mul_I_mem_rectangle hξ hu'.2)))
  · intro η hη hle
    have hpt : u + (η - u.im) • I = u.re + η * I := by
      apply Complex.ext <;> simp
    have h := hN u (hzwK hu) hna I (by simp) (η - u.im) hle
    rw [hpt] at h
    exact h (hK (hzwK (TauCeti.add_mul_I_mem_rectangle hu'.1 hη)))

/-- **The Looman–Menchoff theorem.** Let `f` be continuous on an open set `U` in `ℂ`, and suppose
that at every point of `U` the partial derivatives of `f` along the real and the imaginary axis
exist and satisfy the Cauchy–Riemann equation `∂f/∂y = i ∂f/∂x`. Then `f` is holomorphic on `U`. -/
theorem differentiableOn_complex_of_hasLineDerivAt (hU : IsOpen U) (hf : ContinuousOn f U)
    (hd : ∀ z ∈ U, ∃ f', HasLineDerivAt ℝ f f' z 1 ∧ HasLineDerivAt ℝ f (I • f') z I) :
    DifferentiableOn ℂ f U := by
  -- Regard `f` as a function with values in the completion of `E`. Its derivative there is the
  -- line derivative along `1`, which lies in `E`.
  let ι : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hι : IsEmbedding ι := UniformSpace.Completion.toComplₗᵢ.isEmbedding
  have hline {f' : E} {z v : ℂ} (h : HasLineDerivAt ℝ f f' z v) :
      HasLineDerivAt ℝ (ι ∘ f) (ι f') z v := (ι.restrictScalars ℝ).comp_hasLineDerivAt h
  have hdiff : DifferentiableOn ℂ (ι ∘ f) U :=
    hU.differentiableOn_complex_of_hasLineDerivAt_aux (ι.continuous.comp_continuousOn hf)
      fun z hz ↦ by
        obtain ⟨f', h₁, h₂⟩ := hd z hz
        exact ⟨ι f', hline h₁, by simpa using hline h₂⟩
  intro z hz
  obtain ⟨f', h₁, -⟩ := hd z hz
  have hz' := (hdiff.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hone : fderiv ℂ (ι ∘ f) z 1 = ι f' :=
    ((hz'.restrictScalars ℝ).hasLineDerivAt 1).unique (hline h₁)
  have heq : fderiv ℂ (ι ∘ f) z = ι.comp (ContinuousLinearMap.toSpanSingleton ℂ f') := by
    ext
    simpa using hone
  rw [heq, ι.hasFDerivAt_comp_left_iff_of_isEmbedding hι] at hz'
  exact hz'.differentiableAt.differentiableWithinAt

/-- **Holomorphy and the Cauchy–Riemann equation.** A function on an open set `U` in `ℂ` is
holomorphic if and only if it is continuous on `U` and its partial derivatives along the real and
the imaginary axis exist and satisfy `∂f/∂y = i ∂f/∂x` at every point of `U`. -/
theorem differentiableOn_complex_iff_hasLineDerivAt (hU : IsOpen U) :
    DifferentiableOn ℂ f U ↔ ContinuousOn f U ∧
      ∀ z ∈ U, ∃ f', HasLineDerivAt ℝ f f' z 1 ∧ HasLineDerivAt ℝ f (I • f') z I := by
  refine ⟨fun h ↦ ⟨h.continuousOn, fun z hz ↦ ?_⟩,
    fun h ↦ hU.differentiableOn_complex_of_hasLineDerivAt h.1 h.2⟩
  have hz' := ((h.differentiableAt (hU.mem_nhds hz)).hasFDerivAt).restrictScalars ℝ
  refine ⟨fderiv ℂ f z 1, hz'.hasLineDerivAt 1, ?_⟩
  simpa [← map_smul] using hz'.hasLineDerivAt I

end IsOpen
