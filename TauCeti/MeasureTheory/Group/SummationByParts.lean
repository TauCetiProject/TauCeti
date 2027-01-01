/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.Integral

/-!
# Summation by parts for translations over a set

`TauCeti.integral_comp_add_sub_mul_eq` moves a translation difference from one factor of an integral
over a group to the other. This file gives two versions over a subset. If the set is invariant under
the translation, the identity is the same. For the half-space `t ≥ 0` of `ℝ × G` and a translation
by `τ ≥ 0` in time, a boundary term at `t = 0` appears, as in the integration by parts of a time
derivative.

## Main results

* `TauCeti.setIntegral_comp_add_sub_mul_eq`: summation by parts over an invariant set.
* `TauCeti.setIntegral_Ici_prod_univ_mul_comp_add_sub`: summation by parts in time over `t ≥ 0`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {G 𝕜 : Type*} [AddGroup G] [MeasurableSpace G] [NormedCommRing 𝕜] [NormedSpace ℝ 𝕜]

/-- Moving a translation by `a` from one factor to the other in an integral over a set `s` that is
invariant under this translation, for `w` integrable and `φ` essentially bounded on `s`. -/
theorem setIntegral_comp_add_sub_mul_eq [MeasurableAdd G] {μ : Measure G} [μ.IsAddRightInvariant]
    {s : Set G} (hs : NullMeasurableSet s μ) {a : G} (ha : (· + a) ⁻¹' s = s) {w φ : G → 𝕜}
    (hw : IntegrableOn w s μ) (hφ : MemLp φ ∞ (μ.restrict s)) :
    ∫ x in s, (w (x + a) - w x) * φ x ∂μ = ∫ y in s, (φ (y - a) - φ y) * w y ∂μ := by
  have hadd (x : G) : x + a ∈ s ↔ x ∈ s := Set.ext_iff.1 ha x
  have hsub (x : G) : x - a ∈ s ↔ x ∈ s := by rw [← hadd, sub_add_cancel]
  have h := integral_comp_add_sub_mul_eq ((integrable_indicator_iff₀ hs).2 hw)
    ((memLp_indicator_iff_restrict hs).2 hφ) a
  rw [← integral_indicator₀ hs, ← integral_indicator₀ hs]
  convert h using 2 <;> ext x <;> by_cases hx : x ∈ s <;> simp [hx, hadd, hsub]

section Time

variable [MeasurableAdd G] {ν : Measure G} [SFinite ν] [ν.IsAddRightInvariant]
  {φ A : ℝ × G → 𝕜} {τ : ℝ}

/-- Translations of a product are measurable in each coordinate. -/
private theorem measurableAdd_prod : MeasurableAdd (ℝ × G) where
  measurable_const_add c := (measurable_fst.const_add c.1).prodMk (measurable_snd.const_add c.2)
  measurable_add_const c := (measurable_fst.add_const c.1).prodMk (measurable_snd.add_const c.2)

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
          ∫ z in Ici τ ×ˢ univ, φ (z - (τ, 0)) * A z ∂(volume.prod ν) := by
  have := measurableAdd_prod (G := G)
  have hsplit : (Ici 0 ×ˢ univ : Set (ℝ × G)) = Ico 0 τ ×ˢ univ ∪ Ici τ ×ˢ univ := by
    rw [← union_prod, Ico_union_Ici_eq_Ici hτ]
  have hdisj : Disjoint (Ico 0 τ ×ˢ univ : Set (ℝ × G)) (Ici τ ×ˢ univ) :=
    Disjoint.set_prod_left (disjoint_left.2 fun _ ht ht' ↦ (mem_Ico.1 ht).2.not_ge ht') _ _
  have hms : MeasurableSet (Ico 0 τ ×ˢ univ : Set (ℝ × G)) := measurableSet_Ico.prod .univ
  have hms' : MeasurableSet (Ici τ ×ˢ univ : Set (ℝ × G)) := measurableSet_Ici.prod .univ
  have hlayer : EqOn (fun z : ℝ × G ↦ A z * φ (max (z.1 - τ) 0, z.2))
      (fun z ↦ φ (0, z.2) * A (0, z.2)) (Ico 0 τ ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only [hA0 t ht x, max_eq_right (sub_nonpos.2 ht.2.le), mul_comm]
  have hrest : EqOn (fun z : ℝ × G ↦ A z * φ (max (z.1 - τ) 0, z.2))
      (fun z ↦ φ (z - (τ, 0)) * A z) (Ici τ ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only [max_eq_left (sub_nonneg.2 (mem_Ici.1 ht)), Prod.mk_sub_mk, sub_zero, mul_comm]
  have hprod : (volume.prod ν).restrict (Ico 0 τ ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Ico 0 τ)).prod ν := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have i1 : IntegrableOn (fun z : ℝ × G ↦ A z * φ (max (z.1 - τ) 0, z.2)) (Ico 0 τ ×ˢ univ)
      (volume.prod ν) := by
    refine IntegrableOn.congr_fun ?_ hlayer.symm hms
    rw [IntegrableOn, hprod]
    exact h0.comp_snd _
  have hshift : MeasurePreserving (· - ((τ, 0) : ℝ × G)) (volume.prod ν) (volume.prod ν) := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume.prod ν) (-(τ, (0 : G)))
  have hpre : (· - ((τ, 0) : ℝ × G)) ⁻¹' (Ici 0 ×ˢ univ) = Ici τ ×ˢ univ := by ext; simp
  have i2 : IntegrableOn (fun z : ℝ × G ↦ A z * φ (max (z.1 - τ) 0, z.2)) (Ici τ ×ˢ univ)
      (volume.prod ν) := by
    refine IntegrableOn.congr_fun (Integrable.mul_of_top_left ?_ (hA.mono_measure
      (Measure.restrict_mono_set _ (prod_mono_left (Ici_subset_Ici.2 hτ))))) hrest.symm hms'
    have h := hshift.restrict_preimage (measurableSet_Ici.prod .univ : MeasurableSet
      (Ici 0 ×ˢ univ : Set (ℝ × G)))
    rw [hpre] at h
    exact h.integrable_comp_of_integrable hφ
  rw [hsplit]
  refine ⟨i1.union i2, ?_⟩
  rw [setIntegral_union hdisj hms' i1 i2, setIntegral_congr_fun hms hlayer,
    setIntegral_congr_fun hms' hrest, hprod, integral_fun_snd (fun x ↦ φ (0, x) * A (0, x))]
  simp [hτ]

/-- **Summation by parts in time over `t ≥ 0`**, for one step `τ`. The factor `A` does not depend on
time in the first step, which gives the boundary term at `t = 0`; on the other factor `φ` the
difference is backward, with the time clamped at `0`. -/
theorem setIntegral_Ici_prod_univ_mul_comp_add_sub
    (hφ : IntegrableOn φ (Ici 0 ×ˢ univ) (volume.prod ν))
    (hA : MemLp A ∞ ((volume.prod ν).restrict (Ici 0 ×ˢ univ)))
    (h0 : Integrable (fun x ↦ φ (0, x) * A (0, x)) ν) (hτ : 0 ≤ τ)
    (hA0 : ∀ t ∈ Ico 0 τ, ∀ x, A (t, x) = A (0, x)) :
    ∫ z in Ici 0 ×ˢ univ, φ z * (A (z + (τ, 0)) - A z) ∂(volume.prod ν) =
      -(∫ z in Ici 0 ×ˢ univ, A z * (φ z - φ (max (z.1 - τ) 0, z.2)) ∂(volume.prod ν))
        - τ • ∫ x, φ (0, x) * A (0, x) ∂ν := by
  have := measurableAdd_prod (G := G)
  set H : Set (ℝ × G) := Ici 0 ×ˢ univ
  have hH : MeasurableSet H := measurableSet_Ici.prod .univ
  have hHτ : MeasurableSet (Ici τ ×ˢ univ : Set (ℝ × G)) := measurableSet_Ici.prod .univ
  obtain ⟨i3, h2⟩ := setIntegral_mul_clamp hφ hA h0 hτ hA0
  have i1 : IntegrableOn (fun z ↦ A z * φ z) H (volume.prod ν) := by
    simpa only [IntegrableOn, Pi.mul_def, mul_comm] using Integrable.mul_of_top_left hφ hA
  have i4 : Integrable ((Ici τ ×ˢ univ).indicator fun z : ℝ × G ↦ φ (z - (τ, 0)) * A z)
      (volume.prod ν) := by
    refine (integrable_indicator_iff hHτ).2 ((i3.mono_set (prod_mono_left
      (Ici_subset_Ici.2 hτ))).congr_fun ?_ hHτ)
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only [max_eq_left (sub_nonneg.2 (mem_Ici.1 ht)), Prod.mk_sub_mk, sub_zero, mul_comm]
  -- The translation identity for the extensions by `0` to `t < 0`.
  have h := integral_comp_add_sub_mul_eq ((integrable_indicator_iff hH).2 hφ)
    ((memLp_indicator_iff_restrict hH.nullMeasurableSet).2 hA) (-(τ, 0))
  have hr : (fun z ↦ (H.indicator A (z - -(τ, 0)) - H.indicator A z) * H.indicator φ z) =
      H.indicator fun z ↦ φ z * (A (z + (τ, 0)) - A z) := by
    ext z
    by_cases hz : z ∈ H
    · have hz' : z + (τ, 0) ∈ H := ⟨add_nonneg hz.1 hτ, mem_univ _⟩
      simp only [sub_neg_eq_add, indicator_of_mem hz, indicator_of_mem hz', mul_comm]
    · simp [hz]
  have hl : (fun z ↦ (H.indicator φ (z + -(τ, 0)) - H.indicator φ z) * H.indicator A z) =
      fun z ↦ (Ici τ ×ˢ univ).indicator (fun z ↦ φ (z - (τ, 0)) * A z) z -
        H.indicator (fun z ↦ A z * φ z) z := by
    ext z
    have hmem : z - (τ, 0) ∈ H ↔ z ∈ (Ici τ ×ˢ univ : Set (ℝ × G)) := by simp [H]
    by_cases hz : z ∈ H
    · by_cases hzτ : z ∈ (Ici τ ×ˢ univ : Set (ℝ × G))
      · simp only [← sub_eq_add_neg, indicator_of_mem hz, indicator_of_mem hzτ,
          indicator_of_mem (hmem.2 hzτ)]
        ring
      · simp only [← sub_eq_add_neg, indicator_of_mem hz, indicator_of_notMem hzτ,
          indicator_of_notMem (mt hmem.1 hzτ)]
        ring
    · have hzτ : z ∉ (Ici τ ×ˢ univ : Set (ℝ × G)) := fun h ↦ hz ⟨hτ.trans h.1, h.2⟩
      simp [hz, hzτ]
  rw [hr, hl, integral_sub i4 ((integrable_indicator_iff hH).2 i1), integral_indicator hHτ,
    integral_indicator hH, integral_indicator hH] at h
  simp only [mul_sub (A _)]
  rw [← h, integral_sub i1 i3, h2]
  abel

end Time

end TauCeti
