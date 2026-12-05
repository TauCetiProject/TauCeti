/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.GramMatrix
public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.PoincareKernel
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Analysis.SpecialFunctions.Gaussian.Accretive.Integrable
import TauCeti.MeasureTheory.Measure.Haar.Quotient

/-!
# Evaluation of the Poincaré-kernel torus mean

Let `h : TauCeti.IsHermitianAction L F B β` be a commutative Hermitian action on a
finite-dimensional complex normed space `V` with full lattice `L` (`[IsZLattice ℝ L]`), and let
`c ∈ R` have `κ = c - star c` acting injectively on `V`. Integrating the unfolded Poincaré kernel
(`TauCeti.IsHermitianAction.hasSum_poincareKernel_map`) over the compact torus `V ⧸ L` against a
probability additive Haar measure `ν` via Weil's formula separates a finite quadratic Gauss sum
over `κ⁻¹ L ⧸ L` from a strictly accretive complex Gaussian integral on `V`
(`TauCeti.IsHermitianAction.integral_poincareKernel_map_eq`).

## Provenance

Adapted from `grh/src/Lib/Shimura/GoodReduction/GaussSums.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
using `TauCeti.IsHermitianAction`, `TauCeti.IsHermitianAction.gramMatrix`, and
`TauCeti.integral_cexp_neg_star_dotProduct_mulVec`.
-/

public section

open Complex MeasureTheory Matrix Module
open scoped Real ComplexConjugate

namespace TauCeti.IsHermitianAction

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [CommRing R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

/-- Restricting the second variable of `B : V →L[ℝ] V →L[ℂ] ℂ` from `ℂ`-linear to `ℝ`-linear
exhibits `B` as a bounded `ℝ`-bilinear map, hence jointly continuous on `V × V`. -/
private theorem continuous_form : Continuous fun p : V × V ↦ B p.1 p.2 :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V ℂ ℝ ℝ).comp B).isBoundedBilinearMap.continuous

include h

private theorem integral_and_integrable_gauss {d : ℕ} [MeasurableSpace V] [BorelSpace V]
    (b : Basis (Fin d) ℂ V) (c : R) (hκ : Function.Injective (F (c - star c))) :
    let κ := c - star c
    let μ : Measure V := Measure.map b.equivFun.symm.toContinuousLinearEquiv volume
    (∫ x, exp (B x (F (κ * c) x)) ∂μ = (π : ℂ) ^ d * (-gramMatrix F B b (κ * c)).det⁻¹) ∧
      Integrable (fun x : V ↦ exp (B x (F (κ * c) x))) μ := by
  set κ := c - star c
  let e : (Fin d → ℂ) ≃L[ℂ] V := b.equivFun.symm.toContinuousLinearEquiv
  have hA := h.isStrictlyAccretive_neg_gramMatrix_sub_star_mul b c (Commute.all _ _) hκ
  have hcont : Continuous (fun x : V ↦ exp (B x (F (κ * c) x))) :=
    Complex.continuous_exp.comp
      ((continuous_form (B := B)).comp (continuous_id.prodMk (F (κ * c)).continuous))
  have heq (x : Fin d → ℂ) :
      exp (B (e x) (F (κ * c) (e x))) =
        exp (-(star x ⬝ᵥ (-gramMatrix F B b (κ * c)) *ᵥ (x - 0))) := by
    simp only [e, sub_zero, Matrix.neg_mulVec, dotProduct_neg, neg_neg,
      LinearEquiv.coe_toContinuousLinearEquiv', h.star_dotProduct_mulVec_gramMatrix]
  refine ⟨?_, ?_⟩
  · rw [integral_map e.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
    simp_rw [heq]; simpa [Fintype.card_fin] using integral_cexp_neg_star_dotProduct_mulVec hA 0
  · rw [integrable_map_measure hcont.aestronglyMeasurable e.continuous.measurable.aemeasurable]
    exact (integrable_cexp_neg_star_dotProduct_mulVec hA 0).congr (.of_forall fun x ↦ (heq x).symm)

private theorem measurable_poincareKernel_map [Countable L]
    [MeasurableSpace V] [BorelSpace V] (c : R) :
    Measurable fun x : V ↦ h.poincareKernel (F (star c) x) (F c x) := by
  have heq : (fun x : V ↦ h.poincareKernel (F (star c) x) (F c x)) =
      fun x : V ↦ ∑' l : L, (h.appellHumbertData.semichar l : ℂ)⁻¹ *
        exp (B (F (star c) x) (F c x - F (star c) x + l) - B l (F c x) - B l l / 2) :=
    funext fun x ↦ h.poincareKernel_eq_tsum _ _
  rw [heq]
  refine Measurable.tsum fun l ↦ Continuous.measurable ?_
  have h1 : Continuous fun x : V ↦ B (F (star c) x) (F c x - F (star c) x + l) :=
    (continuous_form (B := B)).comp ((F (star c)).continuous.prodMk
      (((F c).continuous.sub (F (star c)).continuous).add continuous_const))
  exact continuous_const.mul (Complex.continuous_exp.comp
    ((h1.sub ((B l).continuous.comp (F c).continuous)).sub continuous_const))

/-- **Weil-formula evaluation of the Poincaré-kernel torus mean**: integrating the descent `Φ` of
`x ↦ K (F (star c) x, F c x)` against a probability additive Haar measure `ν` on `V ⧸ L` equals
`(ZLattice.covolume L μ)⁻¹` (where `μ` is the pushforward of `volume` along `b`) times the finite
quadratic Gauss sum `∑ᶠ z : κ⁻¹ L ⧸ L, exp (B z.out (F (κ * (star β * κ - c)) z.out))` (with
`κ = c - star c`) times `π ^ d * det (-gramMatrix F B b (κ * c))⁻¹`. -/
theorem integral_poincareKernel_map_eq {d : ℕ} [DiscreteTopology L] [IsZLattice ℝ L]
    [MeasurableSpace V] [BorelSpace V] (b : Basis (Fin d) ℂ V) (c : R)
    (hκ : Function.Injective (F (c - star c)))
    (ν : Measure (V ⧸ L.toAddSubgroup)) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    {Φ : V ⧸ L.toAddSubgroup → ℂ}
    (hΦ : ∀ x : V, Φ x = h.poincareKernel (F (star c) x) (F c x)) :
    ∫ q, Φ q ∂ν =
      (ZLattice.covolume L (Measure.map b.equivFun.symm.toContinuousLinearEquiv volume))⁻¹ •
        ((∑ᶠ z : ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V) ⧸
              L.submoduleOf (ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V)),
            exp (B z.out (F ((c - star c) * (star β * (c - star c) - c)) z.out))) *
          ((π : ℂ) ^ d * (-gramMatrix F B b ((c - star c) * c)).det⁻¹)) := by
  set κ := c - star c
  set M := ZLattice.comap ℂ L (F κ : V →ₗ[ℂ] V)
  let e : (Fin d → ℂ) ≃L[ℂ] V := b.equivFun.symm.toContinuousLinearEquiv
  set μ : Measure V := Measure.map e volume
  have _ : FiniteDimensional ℂ V := Module.Finite.of_basis b
  have _ : μ.IsAddHaarMeasure :=
    e.toAddEquiv.isAddHaarMeasure_map volume e.continuous e.symm.continuous
  have _ : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have _ : Finite (M ⧸ L.submoduleOf M) := h.finite_quotient hκ
  let _ : Fintype (M ⧸ L.submoduleOf M) := Fintype.ofFinite _
  let bL := Module.Free.chooseBasis ℤ L
  have h𝓕 := ZLattice.isAddFundamentalDomain_op bL μ
  obtain ⟨hg_int, hg_intg⟩ := h.integral_and_integrable_gauss b c hκ
  let g (a : R) (x : V) : ℂ := exp (B x (F (κ * a) x))
  let f (x : V) : ℂ := ∑ z : M ⧸ L.submoduleOf M, g (star β * κ - c) z.out * g c (x + z.out)
  have hf_intg : Integrable f μ :=
    integrable_finsetSum _ fun z _ ↦ (hg_intg.comp_add_right _).const_mul _
  have hΦ_meas : Measurable Φ := measurable_from_quotient.2 (by
    convert h.measurable_poincareKernel_map c using 1
    exact funext hΦ)
  have hweil := h𝓕.integral_eq_inv_measureReal_smul_integral_of_hasSum
    (NeZero.ne μ) ν hf_intg hΦ_meas.aestronglyMeasurable fun x ↦ by
      rw [hΦ x]
      have h0 := h.hasSum_poincareKernel_map c hκ x
      simp only [finsum_eq_sum_of_fintype] at h0
      exact h0.congr_fun fun m ↦ Finset.sum_congr rfl fun z _ ↦ by rw [add_comm x (m : V)]
  have hint_f : ∫ x, f x ∂μ =
      (∑ z : M ⧸ L.submoduleOf M, g (star β * κ - c) z.out) * ∫ x, g c x ∂μ := by
    rw [integral_finsetSum _ fun z _ ↦ (hg_intg.comp_add_right _).const_mul _, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [integral_const_mul]; congr 1; exact integral_add_right_eq_self (g c) (z.out : V)
  rw [hweil, hint_f, hg_int, finsum_eq_sum_of_fintype,
    ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain bL μ)]

end TauCeti.IsHermitianAction
