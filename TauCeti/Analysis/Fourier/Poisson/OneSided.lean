/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Pontryagin.Inversion
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.Haar.Periodization
import TauCeti.MeasureTheory.Measure.Haar.Quotient

/-!
# One-sided Poisson summation

For a countable lattice of covolume one in a locally compact abelian group, absolute bounds
on the Fourier coefficients of a nonnegative integrable function bound its finite lattice
sums at points of lower semicontinuity. Absolute Fourier inversion gives an almost-everywhere
bound on the periodization; finite sums of translates then retain that bound at those points.

This is the one-sided Poisson inequality of `New.IsDualFamily.sum_le_of_fourier` in
`Lib/Adelic/Adeles/StrongApproximation.lean` of lsernau/grh-lean (`72fead1`), using absolute
inversion in place of smoothing by a bump function.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
  [Countable Γ] [IsClosed (Γ : Set G)] {μ : Measure G} [μ.IsMulRightInvariant]

variable [μ.IsHaarMeasure] [CompactSpace (G ⧸ Γ)]

private theorem ae_finset_sum_le_of_fourier {D : Set G}
    (hD : IsFundamentalDomain Γ.op D μ) (hvol : μ D = 1)
    (A : Subgroup (PontryaginDual (G ⧸ Γ)))
    (hsep : ∀ x y : G ⧸ Γ, x ≠ y → ∃ χ : A, χ.val x ≠ χ.val y)
    {f : G → ℝ} (hf : Integrable f μ) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (s : Finset Γ.op) {S : ℝ} (hS : ∀ t : Finset A, ∑ χ ∈ t,
      ‖∫ x, star (χ.val.toComplex (x : G ⧸ Γ)) * (f x : ℂ) ∂μ‖ ≤ S) :
    ∀ᵐ x ∂μ, ∑ γ ∈ s, f (γ • x) ≤ S := by
  classical
  let ν := (μ.restrict D).map (QuotientGroup.mk : G → G ⧸ Γ)
  let p := QuotientGroup.automorphize (Γ := Γ) f
  have hν : ν univ = 1 := by
    rw [Measure.map_apply QuotientGroup.measurable_coe MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, hvol]
  have : IsProbabilityMeasure ν := ⟨hν⟩
  have : ν.IsMulLeftInvariant := hD.isMulLeftInvariant_quotientMeasure
  obtain ⟨hp, hsum⟩ := QuotientGroup.integrable_automorphize_of_nonneg hD hf hm hn
  have hchar (χ : A) : (∫ q, (p q : ℂ) * star (χ.val.toComplex q) ∂ν) =
      ∫ x, star (χ.val.toComplex (x : G ⧸ Γ)) * (f x : ℂ) ∂μ := by
    let g : G ⧸ Γ → ℂ := fun q ↦ star (χ.val.toComplex q)
    have hg : Continuous g := (χ.val.toComplex.continuous).star
    have hnorm : essSup (fun x ↦ ↑‖g x‖ₑ) ν ≠ ∞ := by
      simp [g, Circle.eNorm_coe]
    have he : QuotientGroup.automorphize (Γ := Γ) (fun x ↦ (f x : ℂ)) = fun q ↦ (p q : ℂ) := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => simp only [p, QuotientGroup.automorphize_mk, Complex.ofReal_tsum]
    have hmeas : AEStronglyMeasurable
        (QuotientGroup.automorphize (Γ := Γ) (fun x ↦ (f x : ℂ))) ν :=
      he ▸ hp.ofReal.aestronglyMeasurable
    have h := QuotientGroup.integral_mul_eq_integral_automorphize_mul hD hf.ofReal
      (g := g) hg.aestronglyMeasurable hnorm hmeas
    refine Eq.trans ?_ h.symm
    exact integral_congr_ae (ae_of_all _ fun q ↦
      (mul_comm (p q : ℂ) (g q)).trans (congrArg (g q * ·) (congrFun he q).symm))
  have hs (t : Finset A) : ∑ χ ∈ t, ‖∫ q, (p q : ℂ) * star (χ.val.toComplex q) ∂ν‖ ≤ S := by
    simpa only [hchar] using hS t
  have hsa := summable_of_sum_le (fun _ ↦ norm_nonneg _) hs
  obtain ⟨P, hP, hPnorm⟩ :=
    PontryaginDual.exists_ae_eq_of_summable_fourier (μ := ν) A hsep hp.ofReal hsa
  have hPnorm' := hPnorm.trans (hsa.tsum_le_of_sum_le hs)
  have hP' := ae_of_ae_map QuotientGroup.measurable_coe.aemeasurable
    (hD.absolutelyContinuous_map.ae_le hP)
  filter_upwards [hP', hsum] with x hx hxs
  have h₁ := hxs.sum_le_tsum s (fun γ _ ↦ hn (γ • x))
  have h₂ : p (x : G ⧸ Γ) ≤ S := calc
    _ ≤ ‖(p (x : G ⧸ Γ) : ℂ)‖ := by simp [le_abs_self]
    _ = ‖P (x : G ⧸ Γ)‖ := congrArg norm hx
    _ ≤ S := (P.norm_coe_le_norm _).trans hPnorm'
  exact h₁.trans (by simpa only [p, QuotientGroup.automorphize_mk] using h₂)

/-- **One-sided Poisson summation.** For a lattice of covolume one, a bound on every finite
sum of absolute Fourier coefficients bounds every finite sum over a translate of the lattice
at points where the nonnegative integrable function is lower semicontinuous. The character
subgroup need only separate points of the compact quotient. -/
theorem sum_le_of_fourier_of_lowerSemicontinuousAt {D : Set G}
    (hD : IsFundamentalDomain Γ.op D μ) (hvol : μ D = 1)
    (A : Subgroup (PontryaginDual (G ⧸ Γ)))
    (hsep : ∀ x y : G ⧸ Γ, x ≠ y → ∃ χ : A, χ.val x ≠ χ.val y)
    {f : G → ℝ} (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) (a : G)
    (s : Finset Γ) (hsc : ∀ γ ∈ s, LowerSemicontinuousAt f (a * γ))
    {S : ℝ} (hS : ∀ t : Finset A, ∑ χ ∈ t,
      ‖∫ x, star (χ.val.toComplex (x : G ⧸ Γ)) * (f x : ℂ) ∂μ‖ ≤ S) :
    ∑ γ ∈ s, f (a * γ) ≤ S := by
  let g : G → ℝ := fun x ↦ max (hf.aestronglyMeasurable.mk f x) 0
  have hgm : Measurable g := hf.aestronglyMeasurable.measurable_mk.max measurable_const
  have hgf : g =ᵐ[μ] f := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, hn] with x hx hx₀
    simpa only [g, ← hx] using max_eq_left (show 0 ≤ f x from hx₀)
  have hSg (t : Finset A) : ∑ χ ∈ t,
      ‖∫ x, star (χ.val.toComplex (x : G ⧸ Γ)) * (g x : ℂ) ∂μ‖ ≤ S := by
    convert hS t using 1
    refine Finset.sum_congr rfl fun χ _ ↦ congrArg norm (integral_congr_ae ?_)
    filter_upwards [hgf] with x hx using by rw [hx]
  have hbound := ae_finset_sum_le_of_fourier hD hvol A hsep (hf.congr hgf.symm) hgm
    (fun x ↦ le_max_right _ _) (s.map (Subgroup.equivOp Γ).toEmbedding) hSg
  have htrans : ∀ᵐ x ∂μ, ∀ γ : Γ, g (x * γ) = f (x * γ) := by
    refine ae_all_iff.mpr fun γ ↦ ?_
    have hγ := measurePreserving_mul_right μ (γ : G)
    exact ae_of_ae_map hγ.measurable.aemeasurable (hγ.map_eq ▸ hgf)
  have hop (γ : Γ) : MulOpposite.unop (↑((Subgroup.equivOp Γ).toEmbedding γ) : Gᵐᵒᵖ) = γ := rfl
  have hae : ∀ᵐ x ∂μ, ∑ γ ∈ s, f (x * γ) ≤ S := by
    filter_upwards [hbound, htrans] with x hx he
    simpa only [Finset.sum_map, Subgroup.smul_def, MulOpposite.smul_eq_mul_unop, hop, he] using hx
  have hlc : LowerSemicontinuousAt (fun x ↦ ∑ γ ∈ s, f (x * γ)) a :=
    lowerSemicontinuousAt_sum fun γ hγ ↦
      (hsc γ hγ).comp (g := fun x : G ↦ x * (γ : G)) (x := a)
        (continuous_mul_const _).continuousAt
  by_contra! hlt
  obtain ⟨U, hU, hUo, ha⟩ := mem_nhds_iff.mp (hlc _ hlt)
  exact hUo.measure_ne_zero μ ⟨a, ha⟩
    (measure_mono_null (fun x hx ↦ not_le.mpr (hU hx)) (ae_iff.mp hae))

end TauCeti
