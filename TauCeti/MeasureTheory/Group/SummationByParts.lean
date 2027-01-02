/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
* `TauCeti.setIntegral_Ici_prod_univ_smul_comp_add_sub`: summation by parts in time over `t ≥ 0`.
-/

public section

open MeasureTheory Set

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

variable {R F : Type*} [Ring R] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module R F]
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
variable {φ : ℝ × X → R} {A : ℝ × X → F} {τ : ℝ}

/-- The translation by `-τ` in time preserves the product measure. -/
private theorem measurePreserving_time_sub :
    MeasurePreserving (fun z : ℝ × X ↦ (z.1 - τ, z.2)) (volume.prod ν) (volume.prod ν) :=
  (measurePreserving_sub_right volume τ).prod (.id ν)

/-- A function translated in time, with the time clamped at `0`, against a function that does not
depend on time in the first time step: the first step splits off. -/
private theorem setIntegral_smul_clamp
    (hs : IntegrableOn (fun z ↦ φ (z.1 - τ, z.2) • A z) (Ici τ ×ˢ univ) (volume.prod ν))
    (h0 : Integrable (fun x ↦ φ (0, x) • A (0, x)) ν) (hτ : 0 ≤ τ)
    (hA0 : ∀ t ∈ Ico 0 τ, ∀ x, A (t, x) = A (0, x)) :
    IntegrableOn (fun z ↦ φ (max (z.1 - τ) 0, z.2) • A z) (Ici 0 ×ˢ univ) (volume.prod ν) ∧
      ∫ z in Ici 0 ×ˢ univ, φ (max (z.1 - τ) 0, z.2) • A z ∂(volume.prod ν) =
        τ • (∫ x, φ (0, x) • A (0, x) ∂ν) +
          ∫ z in Ici τ ×ˢ univ, φ (z.1 - τ, z.2) • A z ∂(volume.prod ν) := by
  have hsplit : (Ici 0 ×ˢ univ : Set (ℝ × X)) = Ico 0 τ ×ˢ univ ∪ Ici τ ×ˢ univ := by
    rw [← union_prod, Ico_union_Ici_eq_Ici hτ]
  have hdisj : Disjoint (Ico 0 τ ×ˢ univ : Set (ℝ × X)) (Ici τ ×ˢ univ) :=
    Disjoint.set_prod_left (disjoint_left.2 fun _ ht ht' ↦ (mem_Ico.1 ht).2.not_ge ht') _ _
  have hms : MeasurableSet (Ico 0 τ ×ˢ univ : Set (ℝ × X)) := measurableSet_Ico.prod .univ
  have hms' : MeasurableSet (Ici τ ×ˢ univ : Set (ℝ × X)) := measurableSet_Ici.prod .univ
  have hlayer : EqOn (fun z : ℝ × X ↦ φ (max (z.1 - τ) 0, z.2) • A z)
      (fun z ↦ φ (0, z.2) • A (0, z.2)) (Ico 0 τ ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only [hA0 t ht x, max_eq_right (sub_nonpos.2 ht.2.le)]
  have hrest : EqOn (fun z : ℝ × X ↦ φ (max (z.1 - τ) 0, z.2) • A z)
      (fun z ↦ φ (z.1 - τ, z.2) • A z) (Ici τ ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp only [max_eq_left (sub_nonneg.2 (mem_Ici.1 ht))]
  have hprod : (volume.prod ν).restrict (Ico 0 τ ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Ico 0 τ)).prod ν := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have i1 : IntegrableOn (fun z : ℝ × X ↦ φ (max (z.1 - τ) 0, z.2) • A z) (Ico 0 τ ×ˢ univ)
      (volume.prod ν) := by
    refine IntegrableOn.congr_fun ?_ hlayer.symm hms
    rw [IntegrableOn, hprod]
    exact h0.comp_snd _
  have i2 := hs.congr_fun hrest.symm hms'
  rw [hsplit]
  refine ⟨i1.union i2, ?_⟩
  rw [setIntegral_union hdisj hms' i1 i2, setIntegral_congr_fun hms hlayer,
    setIntegral_congr_fun hms' hrest, hprod, integral_fun_snd (fun x ↦ φ (0, x) • A (0, x))]
  simp [hτ]

/-- **Summation by parts in time over `t ≥ 0`**, for one step `τ`. The vector `A` is constant in
time during the first step, giving the boundary term at `t = 0`. The scalar `φ` has a backward
difference with time clamped at `0`. The space variable ranges over any space with
an s-finite measure. -/
theorem setIntegral_Ici_prod_univ_smul_comp_add_sub
    (hi : IntegrableOn (fun z ↦ φ z • A z) (Ici 0 ×ˢ univ) (volume.prod ν))
    (hs : IntegrableOn (fun z ↦ φ (z.1 - τ, z.2) • A z) (Ici τ ×ˢ univ) (volume.prod ν))
    (h0 : Integrable (fun x ↦ φ (0, x) • A (0, x)) ν) (hτ : 0 ≤ τ)
    (hA0 : ∀ t ∈ Ico 0 τ, ∀ x, A (t, x) = A (0, x)) :
    ∫ z in Ici 0 ×ˢ univ, φ z • (A (z.1 + τ, z.2) - A z) ∂(volume.prod ν) =
      -(∫ z in Ici 0 ×ˢ univ, (φ z - φ (max (z.1 - τ) 0, z.2)) • A z ∂(volume.prod ν))
        - τ • ∫ x, φ (0, x) • A (0, x) ∂ν := by
  set H : Set (ℝ × X) := Ici 0 ×ˢ univ
  have hH : MeasurableSet H := measurableSet_Ici.prod .univ
  have hHτ : MeasurableSet (Ici τ ×ˢ univ : Set (ℝ × X)) := measurableSet_Ici.prod .univ
  obtain ⟨ic, hc⟩ := setIntegral_smul_clamp hs h0 hτ hA0
  have hshift : (fun z : ℝ × X ↦ H.indicator φ (z.1 - τ, z.2) • H.indicator A z) =
      (Ici τ ×ˢ univ).indicator (fun z ↦ φ (z.1 - τ, z.2) • A z) := by
    funext z
    have hmem : (z.1 - τ, z.2) ∈ H ↔ z ∈ (Ici τ ×ˢ univ : Set (ℝ × X)) := by simp [H]
    by_cases hz : z ∈ (Ici τ ×ˢ univ : Set (ℝ × X))
    · have hz' : z ∈ H := ⟨hτ.trans hz.1, hz.2⟩
      simp only [indicator_of_mem hz, indicator_of_mem hz', indicator_of_mem (hmem.2 hz)]
    · simp [hz, hmem]
  have is' := (integrable_indicator_iff hHτ).2 hs
  -- Apply the translation identity to the extensions by zero to negative times.
  let e := (MeasurableEquiv.subRight τ).prodCongr (.refl X)
  have he : MeasurePreserving e (volume.prod ν) (volume.prod ν) := measurePreserving_time_sub
  have h : ∫ z, H.indicator φ z • (H.indicator A (z.1 + τ, z.2) - H.indicator A z) ∂(volume.prod ν)
      = ∫ z, (H.indicator φ (z.1 - τ, z.2) - H.indicator φ z) • H.indicator A z ∂(volume.prod ν) :=
    (he.symm e).integral_smul_comp_sub_eq (φ := H.indicator φ) (f := H.indicator A)
      (show Integrable (fun z : ℝ × X ↦ H.indicator φ (z.1 - τ, z.2) • H.indicator A z)
        (volume.prod ν) by rw [hshift]; exact is')
  have hl : (fun z ↦ H.indicator φ z • (H.indicator A (z.1 + τ, z.2) - H.indicator A z)) =
      H.indicator fun z ↦ φ z • (A (z.1 + τ, z.2) - A z) := by
    funext z
    by_cases hz : z ∈ H
    · have hz' : (z.1 + τ, z.2) ∈ H := ⟨add_nonneg hz.1 hτ, mem_univ _⟩
      simp only [indicator_of_mem hz, indicator_of_mem hz']
    · simp [hz]
  have hr : (fun z ↦ H.indicator φ z • H.indicator A z) = H.indicator (fun z ↦ φ z • A z) := by
    funext z
    by_cases hz : z ∈ H <;> simp [hz]
  rw [hl, integral_indicator hH] at h
  simp only [sub_smul, congrFun hshift, congrFun hr] at h
  rw [integral_sub is' ((integrable_indicator_iff hH).2 hi), integral_indicator hHτ,
    integral_indicator hH] at h
  simp only [sub_smul]
  rw [h, integral_sub hi ic, hc]
  abel

end Time

end TauCeti
