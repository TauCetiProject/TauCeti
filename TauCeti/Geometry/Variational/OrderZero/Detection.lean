/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Variation
public import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.VectorBundle.Section.FundamentalLemma
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Detecting the Euler covector from integral values

Differentiate the equality of integrals along all compactly supported variations.
The bundle fundamental lemma recovers the vertical derivative along each
section. Realization of arbitrary fibre values then removes the section.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function Set
open scoped ContDiff Manifold
open Bundle

namespace TauCeti.OrderZero

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b s v : S → E}
variable {f g : densities b}

section

variable [MeasurableSpace S] [OpensMeasurableSpace S] {μ : Measure S}
  [IsFiniteMeasureOnCompacts μ]

/-- The first variation of a density evaluated along a line in the affine domain. -/
theorem hasDerivAt_integralMap (h : densities b)
    (hs : s ∈ sections b) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    HasDerivAt (fun t : ℝ ↦ integralMap μ b h ⟨s + t • v, add_smul_mem hs hv hk t⟩)
      (∫ x, vertical b h x (s x) (v x) ∂μ) 0 := by
  simp only [integralMap_apply, Pi.add_apply, Pi.smul_apply]
  exact hasDerivAt_integral_add_smul μ h hs.1.continuous
    (mem_sections_iff.mp hs).2 hv.continuous hk

end

variable [FiniteDimensional ℝ S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Continuous covector fields are separated by smooth compactly supported test fields. -/
theorem eq_of_integral_apply_eq {A B : S → StrongDual ℝ E} (ha : Continuous A)
    (hb : Continuous B) (h : ∀ (v : S → E), ContDiff ℝ ∞ v → HasCompactSupport v →
      (∫ x, A x (v x) ∂μ) = ∫ x, B x (v x) ∂μ) : A = B := by
  have hπ : Continuous (fun p : TotalSpace E (Trivial S E) ↦ p.proj) :=
    FiberBundle.continuous_proj E (Trivial S E)
  have hw : Continuous (fun p : TotalSpace E (Trivial S E) ↦ (p.snd : E)) :=
    (Trivial.contMDiff_snd (I := 𝓘(ℝ, S)) (B := S) (F := E) (n := ∞)).continuous
  refine funext fun x ↦ isOpen_univ.eq_of_integral_clm_apply_contMDiffSection_eq
    (I := 𝓘(ℝ, S)) (n := ∞) (μ := μ) (F := E) (V := Trivial S E)
    (η := A) (ζ := B) ((ha.comp hπ).clm_apply hw).continuousOn
    ((hb.comp hπ).clm_apply hw).continuousOn ?_ x (mem_univ _)
  intro w hc _
  rw [ContMDiffSection.tsupport_def] at hc
  exact h (fun y ↦ (w y : E)) w.contMDiff_coe_trivial.contDiff hc

/-- Testing both derivatives along an actual section identifies the covectors there. -/
theorem vertical_eq_along (h : integralMap μ b f = integralMap μ b g) (u : sections b) :
    (fun x ↦ vertical b f x (u.val x)) = fun x ↦ vertical b g x (u.val x) := by
  have hc (k : densities b) : Continuous (fun x ↦ vertical b k x (u.val x)) :=
    (contDiff_uncurry_vertical k).continuous.comp (continuous_id.prodMk u.property.1.continuous)
  refine eq_of_integral_apply_eq (μ := μ) (hc f) (hc g) fun v hv hk ↦ ?_
  have hf := hasDerivAt_integralMap (μ := μ) f u.property hv hk
  rw [h] at hf
  exact hf.unique (hasDerivAt_integralMap g u.property hv hk)

/-- Equality on the compact perturbation domain fixes the Euler covector on every
zero-jet, without any choice of a representative of the functional. -/
theorem vertical_eq_of_integralMap_eq (hne : (sections b).Nonempty)
    (h : integralMap μ b f = integralMap μ b g) : vertical b f = vertical b g := by
  obtain ⟨t, ht⟩ := hne
  funext x y
  obtain ⟨u, hu, hux, _⟩ := exists_section_eq ht (x := x) univ_mem y
  exact hux ▸ congr_fun (vertical_eq_along h ⟨u, hu⟩) x

end TauCeti.OrderZero
