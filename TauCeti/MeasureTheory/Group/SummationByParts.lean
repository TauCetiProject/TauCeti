/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.MeasurePreserving

/-!
# Summation by parts for translations over a set

`MeasureTheory.MeasurePreserving.integral_smul_comp_sub_eq` moves a difference along a
measure-preserving equivalence from one factor of an integral to the other. This file gives two
versions for translations over a set. If a subset of a group is invariant under a right translation,
the identity holds over this subset. For the half-space `t ≥ 0` of `ℝ × X`, where `X` is any space
with an s-finite measure, and a translation by `τ ≥ 0` in time, a boundary term at `t = 0` appears,
as in the integration by parts of a time derivative.

## Main results

* `TauCeti.setIntegral_smul_comp_add_sub_eq`: summation by parts over an invariant set.
* `TauCeti.setIntegral_Ici_prod_univ_mul_comp_add_sub`: summation by parts in time over `t ≥ 0`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- Transfer a translation by `a` from the vector factor to the scalar factor over an invariant
set `s`. Only the shifted pairing must be integrable on `s`, and `s` need not be measurable. -/
theorem setIntegral_smul_comp_add_sub_eq {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableConstVAdd Gᵃᵒᵖ G] {μ : Measure G} [μ.IsAddRightInvariant] {s : Set G} {a : G}
    (ha : (· + a) ⁻¹' s = s) {R F : Type*} [Ring R] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Module R F] {f : G → F} {φ : G → R} (h : IntegrableOn (fun y ↦ φ (y - a) • f y) s μ) :
    ∫ x in s, φ x • (f (x + a) - f x) ∂μ = ∫ y in s, (φ (y - a) - φ y) • f y ∂μ := by
  let e : G ≃ᵐ G := .vadd (AddOpposite.op a)
  have he : MeasurePreserving e (μ.restrict s) (μ.restrict s) := by
    have h := (measurePreserving_vadd (AddOpposite.op a) μ).restrict_preimage_emb
      e.measurableEmbedding s
    have hs : (AddOpposite.op a +ᵥ ·) ⁻¹' s = s := ha
    rwa [hs] at h
  simpa [e, sub_eq_add_neg] using he.integral_smul_comp_sub_eq (φ := φ) (f := f)
    (by simpa [e, sub_eq_add_neg, IntegrableOn] using h)

section Time

variable {𝕜 : Type*} [NormedCommRing 𝕜] [NormedSpace ℝ 𝕜]
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {φ A : ℝ × X → 𝕜} {τ : ℝ}

/-- The translation by `-τ` in time preserves the product measure. -/
private theorem measurePreserving_time_sub :
    MeasurePreserving (fun z : ℝ × X ↦ (z.1 - τ, z.2)) (volume.prod ν) (volume.prod ν) :=
  (measurePreserving_sub_right volume τ).prod (.id ν)

/-- A function translated in time, with the time clamped at `0`, against a function that does not
depend on time in the first time step: the first step splits off. -/
private theorem setIntegral_mul_clamp
    (hφ : IntegrableOn φ (Ici 0 ×ˢ univ) (volume.prod ν))
    (hA : MemLp A ∞ ((volume.prod ν).restrict (Ici 0 ×ˢ univ)))
    (h0 : Integrable (fun x ↦ φ (0, x) * A (0, x)) ν) (hτ : 0 ≤ τ)
    (hA0 : ∀ t ∈ Ico 0 τ, ∀ x, A (t, x) = A (0, x)) :
    IntegrableOn (fun z ↦ A z * φ (max (z.1 - τ) 0, z.2)) (Ici 0 ×ˢ univ) (volume.prod ν) ∧
      ∫ z in Ici 0 ×ˢ univ, A z * φ (max (z.1 - τ) 0, z.2) ∂(volume.prod ν) =
        τ • (∫ x, φ (0, x) * A (0, x) ∂ν) +
          ∫ z in Ici τ ×ˢ univ, φ (z.1 - τ, z.2) * A z ∂(volume.prod ν) := by
  have hsplit : (Ici 0 ×ˢ univ : Set (ℝ × X)) = Ico 0 τ ×ˢ univ ∪ Ici τ ×ˢ univ := by
    rw [← union_prod, Ico_union_Ici_eq_Ici hτ]
  have hdisj : Disjoint (Ico 0 τ ×ˢ univ : Set (ℝ × X)) (Ici τ ×ˢ univ) :=
    Disjoint.set_prod_left (disjoint_left.2 fun _ ht ht' ↦ (mem_Ico.1 ht).2.not_ge ht') _ _
  have hms : MeasurableSet (Ico 0 τ ×ˢ univ : Set (ℝ × X)) := measurableSet_Ico.prod .univ
  have hms' : MeasurableSet (Ici τ ×ˢ univ : Set (ℝ × X)) := measurableSet_Ici.prod .univ
  have hlayer : EqOn (fun z : ℝ × X ↦ A z * φ (max (z.1 - τ) 0, z.2))
      (fun z ↦ φ (0, z.2) * A (0, z.2)) (Ico 0 τ ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only [hA0 t ht x, max_eq_right (sub_nonpos.2 ht.2.le), mul_comm]
  have hrest : EqOn (fun z : ℝ × X ↦ A z * φ (max (z.1 - τ) 0, z.2))
      (fun z ↦ φ (z.1 - τ, z.2) * A z) (Ici τ ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only [max_eq_left (sub_nonneg.2 (mem_Ici.1 ht)), mul_comm]
  have hprod : (volume.prod ν).restrict (Ico 0 τ ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Ico 0 τ)).prod ν := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have i1 : IntegrableOn (fun z : ℝ × X ↦ A z * φ (max (z.1 - τ) 0, z.2)) (Ico 0 τ ×ˢ univ)
      (volume.prod ν) := by
    refine IntegrableOn.congr_fun ?_ hlayer.symm hms
    rw [IntegrableOn, hprod]
    exact h0.comp_snd _
  have hpre : (fun z : ℝ × X ↦ (z.1 - τ, z.2)) ⁻¹' (Ici 0 ×ˢ univ) = Ici τ ×ˢ univ := by ext; simp
  have i2 : IntegrableOn (fun z : ℝ × X ↦ A z * φ (max (z.1 - τ) 0, z.2)) (Ici τ ×ˢ univ)
      (volume.prod ν) := by
    refine IntegrableOn.congr_fun (Integrable.mul_of_top_left ?_ (hA.mono_measure
      (Measure.restrict_mono_set _ (prod_mono_left (Ici_subset_Ici.2 hτ))))) hrest.symm hms'
    have h := (measurePreserving_time_sub (ν := ν) (τ := τ)).restrict_preimage
      (measurableSet_Ici.prod .univ : MeasurableSet (Ici 0 ×ˢ univ : Set (ℝ × X)))
    rw [hpre] at h
    exact h.integrable_comp_of_integrable hφ
  rw [hsplit]
  refine ⟨i1.union i2, ?_⟩
  rw [setIntegral_union hdisj hms' i1 i2, setIntegral_congr_fun hms hlayer,
    setIntegral_congr_fun hms' hrest, hprod, integral_fun_snd (fun x ↦ φ (0, x) * A (0, x))]
  simp [hτ]

/-- **Summation by parts in time over `t ≥ 0`**, for one step `τ`. The factor `A` does not depend on
time in the first step, which gives the boundary term at `t = 0`; on the other factor `φ` the
difference is backward, with the time clamped at `0`. The space variable ranges over any space with
an s-finite measure. -/
theorem setIntegral_Ici_prod_univ_mul_comp_add_sub
    (hφ : IntegrableOn φ (Ici 0 ×ˢ univ) (volume.prod ν))
    (hA : MemLp A ∞ ((volume.prod ν).restrict (Ici 0 ×ˢ univ)))
    (h0 : Integrable (fun x ↦ φ (0, x) * A (0, x)) ν) (hτ : 0 ≤ τ)
    (hA0 : ∀ t ∈ Ico 0 τ, ∀ x, A (t, x) = A (0, x)) :
    ∫ z in Ici 0 ×ˢ univ, φ z * (A (z.1 + τ, z.2) - A z) ∂(volume.prod ν) =
      -(∫ z in Ici 0 ×ˢ univ, A z * (φ z - φ (max (z.1 - τ) 0, z.2)) ∂(volume.prod ν))
        - τ • ∫ x, φ (0, x) * A (0, x) ∂ν := by
  set H : Set (ℝ × X) := Ici 0 ×ˢ univ
  have hH : MeasurableSet H := measurableSet_Ici.prod .univ
  have hHτ : MeasurableSet (Ici τ ×ˢ univ : Set (ℝ × X)) := measurableSet_Ici.prod .univ
  obtain ⟨i3, h2⟩ := setIntegral_mul_clamp hφ hA h0 hτ hA0
  have i1 : IntegrableOn (fun z ↦ A z * φ z) H (volume.prod ν) := by
    simpa only [IntegrableOn, Pi.mul_def, mul_comm] using Integrable.mul_of_top_left hφ hA
  have i4 : Integrable ((Ici τ ×ˢ univ).indicator fun z : ℝ × X ↦ φ (z.1 - τ, z.2) * A z)
      (volume.prod ν) := by
    refine (integrable_indicator_iff hHτ).2 ((i3.mono_set (prod_mono_left
      (Ici_subset_Ici.2 hτ))).congr_fun ?_ hHτ)
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only [max_eq_left (sub_nonneg.2 (mem_Ici.1 ht)), mul_comm]
  -- The translation identity for the extensions by `0` to `t < 0`.
  have h : ∫ z, H.indicator A z * (H.indicator φ (z.1 - τ, z.2) - H.indicator φ z) ∂(volume.prod ν)
    = ∫ z, (H.indicator A (z.1 + τ, z.2) - H.indicator A z) * H.indicator φ z ∂(volume.prod ν) := by
    let e := (MeasurableEquiv.subRight τ).prodCongr (.refl X)
    have he : MeasurePreserving e (volume.prod ν) (volume.prod ν) := measurePreserving_time_sub
    have hA' := (memLp_indicator_iff_restrict hH.nullMeasurableSet).2 hA
    exact he.integral_smul_comp_sub_eq (φ := H.indicator A) (f := H.indicator φ)
      (((integrable_indicator_iff hH).2 hφ).mul_of_top_right
        (hA'.comp_measurePreserving (he.symm e)))
  have hr : (fun z ↦ (H.indicator A (z.1 + τ, z.2) - H.indicator A z) * H.indicator φ z) =
      H.indicator fun z ↦ φ z * (A (z.1 + τ, z.2) - A z) := by
    ext z
    by_cases hz : z ∈ H
    · have hz' : (z.1 + τ, z.2) ∈ H := ⟨add_nonneg hz.1 hτ, mem_univ _⟩
      simp only [indicator_of_mem hz, indicator_of_mem hz', mul_comm]
    · simp [hz]
  have hl : (fun z ↦ H.indicator A z * (H.indicator φ (z.1 - τ, z.2) - H.indicator φ z)) =
      fun z ↦ (Ici τ ×ˢ univ).indicator (fun z ↦ φ (z.1 - τ, z.2) * A z) z -
        H.indicator (fun z ↦ A z * φ z) z := by
    ext z
    have hmem : (z.1 - τ, z.2) ∈ H ↔ z ∈ (Ici τ ×ˢ univ : Set (ℝ × X)) := by simp [H]
    by_cases hz : z ∈ H
    · by_cases hzτ : z ∈ (Ici τ ×ˢ univ : Set (ℝ × X))
      · simp only [indicator_of_mem hz, indicator_of_mem hzτ, indicator_of_mem (hmem.2 hzτ)]
        ring
      · simp only [indicator_of_mem hz, indicator_of_notMem hzτ,
          indicator_of_notMem (mt hmem.1 hzτ)]
        ring
    · have hzτ : z ∉ (Ici τ ×ˢ univ : Set (ℝ × X)) := fun h ↦ hz ⟨hτ.trans h.1, h.2⟩
      simp [hz, hzτ]
  rw [hr, hl, integral_sub i4 ((integrable_indicator_iff hH).2 i1), integral_indicator hHτ,
    integral_indicator hH, integral_indicator hH] at h
  simp only [mul_sub (A _)]
  rw [← h, integral_sub i1 i3, h2]
  abel

end Time

end TauCeti
