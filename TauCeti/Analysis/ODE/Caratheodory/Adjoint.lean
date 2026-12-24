/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The adjoint equation of a linear equation with integrable coefficients

Let `E` and `G` be Banach spaces and let `A : ℝ → E →L[ℝ] E` and `b : ℝ → E →L[ℝ] G` be
integrable on `[a, c]`. The *adjoint equation* of the linear equation `ξ' = A(r) ξ` is the linear
equation `p' = -p ∘ A(r) - b(r)` for a curve `p : ℝ → E →L[ℝ] G` of operators, solved backwards
from a terminal value `p c = p₁`. In Carathéodory's sense it is the integral equation

`p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r)`.

With `G = ℝ` this is the equation of the costate in Pontryagin's maximum principle, where `A` is
the derivative of the dynamics and `b` the derivative of the running cost along a trajectory.

The adjoint equation is a linear equation for `p` in the Banach space `E →L[ℝ] G`, with the
integrable coefficient `q ↦ -(q ∘L A r)` and forcing term `-b`, so it has a unique continuous
solution and that solution is absolutely continuous (`TauCeti.Analysis.ODE.Caratheodory`). The
product rule along the two equations gives the duality identity: if `ξ' = A(r) ξ` with
`ξ a = ξ₀`, then `(p ξ)' = -b ξ` almost everywhere, so

`p a ξ₀ = p₁ (ξ c) + ∫ r in a..c, b r (ξ r)`.

## Main results

* `TauCeti.exists_continuousOn_forall_mem_Icc_eq_add_integral_comp_add`: the adjoint equation has
  a solution continuous on `[a, c]`.
* `TauCeti.eqOn_of_forall_mem_Icc_eq_add_integral_comp_add`: two such solutions agree on
  `[a, c]`.
* `TauCeti.absolutelyContinuousOnInterval_of_forall_mem_Icc_eq_add_integral_comp_add` and
  `TauCeti.ae_hasDerivAt_of_forall_mem_Icc_eq_add_integral_comp_add`: a solution is absolutely
  continuous on `[a, c]`, with derivative `-(p r ∘L A r) - b r` at almost every `r ∈ (a, c)`.
* `TauCeti.forall_mem_Icc_eq_add_integral_comp_add_of_absolutelyContinuousOnInterval`: conversely,
  an absolutely continuous curve with `p c = p₁` and this derivative almost everywhere is a
  solution.
* `TauCeti.apply_eq_apply_add_integral_of_forall_mem_Icc_eq_add_integral_comp_add`: the duality
  identity.

## References

* L. C. Evans, *An Introduction to Mathematical Optimal Control Theory*, Version 0.2, lecture
  notes, University of California, Berkeley, Appendix, proof of Lemma A.3.
* E. A. Coddington, N. Levinson, *Theory of Ordinary Differential Equations*, Chapter 2, §1.
-/

public section

open MeasureTheory Set intervalIntegral

namespace TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {A : ℝ → E →L[ℝ] E} {b : ℝ → E →L[ℝ] G} {a c : ℝ} {p₁ : E →L[ℝ] G}
  {p : ℝ → E →L[ℝ] G}

/-- The adjoint equation, started at the terminal time `c`, is the linear integral equation in
`E →L[ℝ] G` with coefficient `q ↦ -(q ∘L A r)` and forcing term `-b r`. -/
private theorem eq_add_integral_comp_add_iff_eq_picard (s : ℝ) :
    p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r) ↔
      p s = ODE.picard (fun r q ↦ (-(ContinuousLinearMap.compL ℝ E E G).flip (A r)) q + -b r) c
        p₁ p s := by
  have h : (fun r ↦ (-(ContinuousLinearMap.compL ℝ E E G).flip (A r)) (p r) + -b r) =
      fun r ↦ -(p r ∘L A r + b r) := by
    ext1 r
    simp only [neg_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, neg_add]
  rw [ODE.picard_apply, h, intervalIntegral.integral_neg, ← intervalIntegral.integral_symm]

/-- The coefficient `r ↦ -L (A r)` of a linear equation in a normed space `X`, obtained from an
integrable `A` through a continuous linear map `L`, is integrable. For the adjoint equation,
`X = E →L[ℝ] G` and `L` sends `A r` to `q ↦ q ∘L A r`; it is stated for a general `X` because
instance search fails to find `ContinuousENorm ((E →L[ℝ] G) →L[ℝ] E →L[ℝ] G)` directly. -/
private theorem integrableOn_neg_clm_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : (E →L[ℝ] E) →L[ℝ] X →L[ℝ] X) (hA : IntegrableOn A (Icc a c)) :
    IntegrableOn (fun r ↦ -L (A r)) (Icc a c) :=
  (L.integrable_comp hA).neg

/-- **Existence for the adjoint equation.** Let `A : ℝ → E →L[ℝ] E` and `b : ℝ → E →L[ℝ] G` be
integrable on `[a, c]`, with `G` complete. For every terminal value `p₁` there is a curve `p` of
operators, continuous on `[a, c]`, with `p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r)` for every
`s ∈ [a, c]`. -/
theorem exists_continuousOn_forall_mem_Icc_eq_add_integral_comp_add [CompleteSpace G]
    (hA : IntegrableOn A (Icc a c)) (hb : IntegrableOn b (Icc a c)) (p₁ : E →L[ℝ] G) :
    ∃ p : ℝ → E →L[ℝ] G, ContinuousOn p (Icc a c) ∧
      ∀ s ∈ Icc a c, p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r) := by
  rcases le_or_gt a c with hac | hac
  · obtain ⟨p, hpc, hp⟩ := exists_continuousOn_forall_mem_Icc_eq_picard ⟨hac, le_rfl⟩
      (integrableOn_neg_clm_comp (ContinuousLinearMap.compL ℝ E E G).flip hA) hb.neg p₁
    exact ⟨p, hpc, fun s hs ↦ (eq_add_integral_comp_add_iff_eq_picard s).2 (hp s hs)⟩
  · exact ⟨0, by simp [Icc_eq_empty_of_lt hac], by simp [Icc_eq_empty_of_lt hac]⟩

/-- **Uniqueness for the adjoint equation.** Let `A : ℝ → E →L[ℝ] E` and `b : ℝ → E →L[ℝ] G` be
integrable on `[a, c]`. Two curves of operators continuous on `[a, c]` that solve
`p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r)` on `[a, c]` agree on `[a, c]`. -/
theorem eqOn_of_forall_mem_Icc_eq_add_integral_comp_add (hA : IntegrableOn A (Icc a c))
    (hb : IntegrableOn b (Icc a c)) {p p' : ℝ → E →L[ℝ] G}
    (hpc : ContinuousOn p (Icc a c)) (hpc' : ContinuousOn p' (Icc a c))
    (hp : ∀ s ∈ Icc a c, p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r))
    (hp' : ∀ s ∈ Icc a c, p' s = p₁ + ∫ r in s..c, (p' r ∘L A r + b r)) :
    EqOn p p' (Icc a c) := by
  rcases le_or_gt a c with hac | hac
  · exact eqOn_of_forall_mem_Icc_eq_picard ⟨hac, le_rfl⟩
      (integrableOn_neg_clm_comp (ContinuousLinearMap.compL ℝ E E G).flip hA) hb.neg hpc hpc'
      (fun s hs ↦ (eq_add_integral_comp_add_iff_eq_picard s).1 (hp s hs))
      (fun s hs ↦ (eq_add_integral_comp_add_iff_eq_picard s).1 (hp' s hs))
  · simp [Icc_eq_empty_of_lt hac]

/-- A solution of the adjoint equation `p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r)` on `[a, c]`,
with `A` and `b` integrable on `[a, c]` and `a ≤ c`, is absolutely continuous on `[a, c]`. -/
theorem absolutelyContinuousOnInterval_of_forall_mem_Icc_eq_add_integral_comp_add (hac : a ≤ c)
    (hA : IntegrableOn A (Icc a c)) (hb : IntegrableOn b (Icc a c))
    (hpc : ContinuousOn p (Icc a c))
    (hp : ∀ s ∈ Icc a c, p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r)) :
    AbsolutelyContinuousOnInterval p a c :=
  absolutelyContinuousOnInterval_of_forall_mem_Icc_eq_picard ⟨hac, le_rfl⟩
    (integrableOn_neg_clm_comp (ContinuousLinearMap.compL ℝ E E G).flip hA) hb.neg hpc
    (fun s hs ↦ (eq_add_integral_comp_add_iff_eq_picard s).1 (hp s hs))

/-- A solution of the adjoint equation `p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r)` on `[a, c]`,
with `A` and `b` integrable on `[a, c]`, has derivative `-(p r ∘L A r) - b r` at almost every
`r ∈ (a, c)`. -/
theorem ae_hasDerivAt_of_forall_mem_Icc_eq_add_integral_comp_add [CompleteSpace G]
    (hA : IntegrableOn A (Icc a c)) (hb : IntegrableOn b (Icc a c))
    (hpc : ContinuousOn p (Icc a c))
    (hp : ∀ s ∈ Icc a c, p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r)) :
    ∀ᵐ r, r ∈ Ioo a c → HasDerivAt p (-(p r ∘L A r) - b r) r := by
  rcases le_or_gt a c with hac | hac
  · simpa only [neg_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, Pi.neg_apply, ← sub_eq_add_neg] using
      ae_hasDerivAt_of_forall_mem_Icc_eq_picard ⟨hac, le_rfl⟩
        (integrableOn_neg_clm_comp (ContinuousLinearMap.compL ℝ E E G).flip hA) hb.neg hpc
        (fun s hs ↦ (eq_add_integral_comp_add_iff_eq_picard s).1 (hp s hs))
  · exact ae_of_all _ fun r hr ↦ absurd (hr.1.trans hr.2) hac.not_gt

/-- **Absolutely continuous solutions of the adjoint equation.** Let `A : ℝ → E →L[ℝ] E` and
`b : ℝ → E →L[ℝ] G` be integrable on `[a, c]` with `a ≤ c`, and `G` complete. A curve `p` of
operators, absolutely continuous on `[a, c]`, with `p c = p₁` and derivative `-(p r ∘L A r) - b r`
at almost every `r ∈ (a, c)` solves `p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r)` on `[a, c]`. -/
theorem forall_mem_Icc_eq_add_integral_comp_add_of_absolutelyContinuousOnInterval
    [CompleteSpace G] (hac : a ≤ c) (hA : IntegrableOn A (Icc a c))
    (hb : IntegrableOn b (Icc a c)) (hp : AbsolutelyContinuousOnInterval p a c) (hpc₁ : p c = p₁)
    (hd : ∀ᵐ r, r ∈ Ioo a c → HasDerivAt p (-(p r ∘L A r) - b r) r) :
    ∀ s ∈ Icc a c, p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r) := fun s hs ↦
  (eq_add_integral_comp_add_iff_eq_picard s).2 <|
    forall_mem_Icc_eq_picard_of_absolutelyContinuousOnInterval ⟨hac, le_rfl⟩
      (integrableOn_neg_clm_comp (ContinuousLinearMap.compL ℝ E E G).flip hA) hb.neg hp hpc₁ (by
        simpa only [neg_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.compL_apply, Pi.neg_apply, ← sub_eq_add_neg] using hd) s hs

/-- **The duality identity for the adjoint equation.** Let `A : ℝ → E →L[ℝ] E` and
`b : ℝ → E →L[ℝ] G` be integrable on `[a, c]` with `a ≤ c`, in Banach spaces `E` and `G`. If `p`
solves the adjoint equation `p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r)` and `ξ` solves the linear
equation `ξ s = ξ₀ + ∫ r in a..s, A r (ξ r)` on `[a, c]`, both continuous on `[a, c]`, then
`p a ξ₀ = p₁ (ξ c) + ∫ r in a..c, b r (ξ r)`. -/
theorem apply_eq_apply_add_integral_of_forall_mem_Icc_eq_add_integral_comp_add [CompleteSpace E]
    [CompleteSpace G] (hac : a ≤ c) (hA : IntegrableOn A (Icc a c))
    (hb : IntegrableOn b (Icc a c)) (hpc : ContinuousOn p (Icc a c))
    (hp : ∀ s ∈ Icc a c, p s = p₁ + ∫ r in s..c, (p r ∘L A r + b r)) {ξ : ℝ → E} {ξ₀ : E}
    (hξc : ContinuousOn ξ (Icc a c)) (hξ : ∀ s ∈ Icc a c, ξ s = ξ₀ + ∫ r in a..s, A r (ξ r)) :
    p a ξ₀ = p₁ (ξ c) + ∫ r in a..c, b r (ξ r) := by
  -- `ξ` solves the linear equation with coefficient `A` and no forcing term.
  have hξ' : ∀ s ∈ Icc a c, ξ s = ODE.picard (fun r z ↦ A r z + (0 : ℝ → E) r) a ξ₀ ξ s :=
    fun s hs ↦ by simpa only [ODE.picard_apply, Pi.zero_apply, add_zero] using hξ s hs
  have h0 : IntegrableOn (0 : ℝ → E) (Icc a c) := integrableOn_zero
  have hq : AbsolutelyContinuousOnInterval (fun r ↦ p r (ξ r)) a c :=
    (absolutelyContinuousOnInterval_of_forall_mem_Icc_eq_add_integral_comp_add hac hA hb hpc
      hp).clm_apply
      (absolutelyContinuousOnInterval_of_forall_mem_Icc_eq_picard ⟨le_rfl, hac⟩ hA h0 hξc hξ')
  -- Along the two equations, the derivative of `r ↦ p r (ξ r)` is `-b r (ξ r)`.
  have hd : ∀ᵐ r, r ∈ uIoc a c → HasDerivAt (fun r ↦ p r (ξ r)) (-b r (ξ r)) r := by
    filter_upwards [ae_hasDerivAt_of_forall_mem_Icc_eq_add_integral_comp_add hA hb hpc hp,
      ae_hasDerivAt_of_forall_mem_Icc_eq_picard ⟨le_rfl, hac⟩ hA h0 hξc hξ',
      volume.ae_ne c] with r hpr hξr hrc hr
    rw [uIoc_of_le hac] at hr
    have hrI : r ∈ Ioo a c := ⟨hr.1, hr.2.lt_of_ne hrc⟩
    convert (hpr hrI).clm_apply (hξr hrI) using 1
    simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply, Pi.zero_apply, add_zero]
    abel
  have hI := hq.integral_eq_sub_of_ae_hasDerivAt hd
  have hξa : ξ a = ξ₀ := by simpa using hξ a ⟨le_rfl, hac⟩
  have hpc₁ : p c = p₁ := by simpa using hp c ⟨hac, le_rfl⟩
  rw [intervalIntegral.integral_neg, hξa, hpc₁] at hI
  rw [eq_sub_iff_add_eq, neg_add_eq_iff_eq_add] at hI
  rw [hI, add_comm]

end TauCeti
