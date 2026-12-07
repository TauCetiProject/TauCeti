/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.GramMatrix
public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.Poincare.Kernel
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Analysis.SpecialFunctions.Gaussian.Accretive.Integrable
import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum.QuadraticExp
import TauCeti.MeasureTheory.Measure.Haar.Quotient

/-!
# Evaluation of the Poincaré-kernel torus mean

Let `h : TauCeti.IsHermitianAction L F B β` be a commutative Hermitian action on a
finite-dimensional complex normed space `V` with full lattice `L` (`[IsZLattice ℝ L]`), and let
`c ∈ R` have `κ = c - star c` acting injectively on `V`. Integrating the unfolded Poincaré kernel
(`TauCeti.IsHermitianAction.hasSum_poincareKernel_map`) over the compact torus `V ⧸ L` against a
probability additive Haar measure `ν` via Weil's formula separates a finite quadratic Gauss sum
over `κ⁻¹ L ⧸ L` from a strictly accretive complex Gaussian integral on `V`
(`TauCeti.IsHermitianAction.integral_poincareKernel_map_eq`). Since the fourth power of both the
Gauss sum and the Gram-matrix determinant is real, the fourth power of
`(∫ q, Φ q ∂ν) · conj (LinearMap.det (F (star c) : V →ₗ[ℂ] V))` is real
(`TauCeti.IsHermitianAction.isSelfAdjoint_integral_poincareKernel_mul_conj_det_pow_four`).

On the diagonal the kernel is the Fourier series
`∑ l, χ (l)⁻¹ exp (-B (l, l) / 2) exp (2πi E (l, x))`
(`TauCeti.IsHermitianAction.poincareKernel_self_eq_tsum`). Its nontrivial characters have mean `0`
for every translation-invariant measure on `V ⧸ L`
(`TauCeti.IsHermitianAction.integral_circleExp_riemannForm_eq_zero`), so the mean of the kernel on
the diagonal is its constant coefficient `1`
(`TauCeti.IsHermitianAction.integral_poincareKernel_self`).

## Provenance

Adapted from `grh/src/Lib/Shimura/GoodReduction/GaussSums.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
using `TauCeti.IsHermitianAction`, `TauCeti.IsHermitianAction.gramMatrix`, and
`TauCeti.integral_cexp_neg_star_dotProduct_mulVec`.
The diagonal mean is adapted from `New.IsAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean`
(`grh/src/Lib/Shimura/ComplexTheta/DimensionFormula.lean`, same repository and commit), proved
here by integrating characters against a Haar measure on `V ⧸ L`.
-/

public section

open Complex MeasureTheory Matrix Module
open scoped Real ComplexConjugate

namespace TauCeti.IsHermitianAction

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [CommRing R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

private theorem integral_and_integrable_gauss {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace V] [BorelSpace V] (b : Basis ι ℂ V) (c : R)
    (hκ : Function.Injective (F (c - star c))) :
    let κ := c - star c
    let μ : Measure V := Measure.map b.equivFun.symm.toContinuousLinearEquiv volume
    (∫ x, exp (B x (F (κ * c) x)) ∂μ =
        (π : ℂ) ^ Fintype.card ι * (-gramMatrix F B b (κ * c)).det⁻¹) ∧
      Integrable (fun x : V ↦ exp (B x (F (κ * c) x))) μ := by
  set κ := c - star c
  let e : (ι → ℂ) ≃L[ℂ] V := b.equivFun.symm.toContinuousLinearEquiv
  have hA := h.isStrictlyAccretive_neg_gramMatrix_sub_star_mul b c (Commute.all _ _) hκ
  have hcont : Continuous (fun x : V ↦ exp (B x (F (κ * c) x))) := by fun_prop
  have heq (x : ι → ℂ) :
      exp (B (e x) (F (κ * c) (e x))) =
        exp (-(star x ⬝ᵥ (-gramMatrix F B b (κ * c)) *ᵥ (x - 0))) := by
    simp only [e, sub_zero, Matrix.neg_mulVec, dotProduct_neg, neg_neg,
      LinearEquiv.coe_toContinuousLinearEquiv', h.star_dotProduct_mulVec_gramMatrix]
  refine ⟨?_, ?_⟩
  · rw [integral_map e.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
    simp_rw [heq]; simpa using integral_cexp_neg_star_dotProduct_mulVec hA 0
  · rw [integrable_map_measure hcont.aestronglyMeasurable e.continuous.measurable.aemeasurable]
    exact (integrable_cexp_neg_star_dotProduct_mulVec hA 0).congr (.of_forall fun x ↦ (heq x).symm)

/-- **Weil-formula evaluation of the Poincaré-kernel torus mean**: integrating the descent `Φ` of
`x ↦ K (F (star c) x, F c x)` against a probability additive Haar measure `ν` on `V ⧸ L` equals
`(ZLattice.covolume L μ)⁻¹` (where `μ` is the pushforward of `volume` along `b`) times the finite
quadratic Gauss sum `∑ᶠ z : κ⁻¹ L ⧸ L, exp (B z.out (F (κ * (star β * κ - c)) z.out))` (with
`κ = c - star c`) times `π ^ Fintype.card ι * det (-gramMatrix F B b (κ * c))⁻¹`. -/
theorem integral_poincareKernel_map_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DiscreteTopology L] [IsZLattice ℝ L] [MeasurableSpace V] [BorelSpace V] (b : Basis ι ℂ V)
    (c : R) (hκ : Function.Injective (F (c - star c)))
    (ν : Measure (V ⧸ L.toAddSubgroup)) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    {Φ : V ⧸ L.toAddSubgroup → ℂ}
    (hΦ : ∀ x : V, Φ x = h.poincareKernel (F (star c) x) (F c x)) :
    ∫ q, Φ q ∂ν =
      (ZLattice.covolume L (Measure.map b.equivFun.symm.toContinuousLinearEquiv volume))⁻¹ •
        ((∑ᶠ z : ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V) ⧸
              L.submoduleOf (ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V)),
            exp (B z.out (F ((c - star c) * (star β * (c - star c) - c)) z.out))) *
          ((π : ℂ) ^ Fintype.card ι * (-gramMatrix F B b ((c - star c) * c)).det⁻¹)) := by
  set κ := c - star c
  set M := ZLattice.comap ℂ L (F κ : V →ₗ[ℂ] V)
  let e : (ι → ℂ) ≃L[ℂ] V := b.equivFun.symm.toContinuousLinearEquiv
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
  have hΦ_meas : Measurable Φ := measurable_from_quotient.2 <| by
    have hker : Φ ∘ Quotient.mk'' = fun x : V ↦ h.poincareKernel (F (star c) x) (F c x) :=
      funext hΦ
    rw [hker]
    simp_rw [h.poincareKernel_eq_tsum]
    exact Measurable.tsum fun l ↦ Continuous.measurable (by fun_prop)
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

private theorem sum_conj_gaussFactor_pow_four (c κ : R) (hκ : κ = c - star c)
    (M : Submodule ℤ V) (hM : M = ZLattice.comap ℂ L (F κ : V →ₗ[ℂ] V))
    [Fintype (M ⧸ L.submoduleOf M)] :
    (∑ z : M ⧸ L.submoduleOf M,
      conj (exp (B z.out (F (κ * (star β * κ - c)) z.out)))) ^ 4 =
    (∑ z : M ⧸ L.submoduleOf M,
      exp (B z.out (F (κ * (star β * κ - c)) z.out))) ^ 4 := by
  subst hκ hM
  let Badd : V →+ V →+ ℂ :=
    AddMonoidHom.mk' (fun u ↦ (B u).toAddMonoidHom) fun u₁ u₂ ↦ by ext v; simp
  have hq := finsum_pow_four_eq_finsum_conj_pow_four_of_eq_exp_form
    (L := L) (M := ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V)) (B := Badd)
    (T := (F ((c - star c) * (star β * (c - star c) - c)) : V →ₗ[ℂ] V).toAddMonoidHom)
    (q := fun z : ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V)) ↦
      exp (B z.out (F ((c - star c) * (star β * (c - star c) - c)) z.out)))
    fun x ↦ by
      set y := Quotient.out (Submodule.Quotient.mk x :
        ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V)))
      have hy : F (c - star c) (y : V) ∈ L := (ZLattice.mem_comap ℂ L _).mp y.property
      have hyx : (y : V) - x ∈ L := by
        have := (Submodule.Quotient.eq
          (L.submoduleOf (ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V)))).mp
          (Submodule.Quotient.mk_out (Submodule.Quotient.mk x))
        simpa [y, Submodule.submoduleOf] using this
      rw [h.exp_apply_map_eq_of_sub_mem c hy hyx]
      simp only [Badd, AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe,
        ContinuousLinearMap.coe_coe]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hq
  exact hq.symm

/-- **Reality of the fourth power of the Poincaré-kernel mean**: for a commutative Hermitian action
on a finite-dimensional complex torus `V ⧸ L`, an element `c ∈ R` with `F (c - star c)` injective,
any additive Haar measure `ν` on `V ⧸ L`, and the descent `Φ : V ⧸ L → ℂ` of
`x ↦ K (F (star c) x, F c x)`, the fourth power of
`(∫ q, Φ q ∂ν) * conj (LinearMap.det (F (star c) : V →ₗ[ℂ] V))` is real (`IsSelfAdjoint`). -/
theorem isSelfAdjoint_integral_poincareKernel_mul_conj_det_pow_four [FiniteDimensional ℂ V]
    [DiscreteTopology L] [IsZLattice ℝ L] [MeasurableSpace V] [BorelSpace V] (c : R)
    (hκ : Function.Injective (F (c - star c)))
    (ν : Measure (V ⧸ L.toAddSubgroup)) [ν.IsAddHaarMeasure]
    {Φ : V ⧸ L.toAddSubgroup → ℂ}
    (hΦ : ∀ x : V, Φ x = h.poincareKernel (F (star c) x) (F c x)) :
    IsSelfAdjoint
      (((∫ q, Φ q ∂ν) * conj (LinearMap.det (F (star c) : V →ₗ[ℂ] V))) ^ 4) := by
  set κ := c - star c
  set M := ZLattice.comap ℂ L (F κ : V →ₗ[ℂ] V)
  set Q := M ⧸ L.submoduleOf M
  have _ : Finite Q := h.finite_quotient hκ
  let _ : Fintype Q := Fintype.ofFinite Q
  let d := Module.finrank ℂ V
  let b : Basis (Fin d) ℂ V := Module.finBasis ℂ V
  let μ : Measure V := Measure.map b.equivFun.symm.toContinuousLinearEquiv volume
  have hν_fin : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
  have hν_pos : ν Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne ν)
  let ν₀ : Measure (V ⧸ L.toAddSubgroup) := (ν Set.univ)⁻¹ • ν
  have _ : ν₀.IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul ν (ENNReal.inv_ne_zero.mpr hν_fin) (ENNReal.inv_ne_top.mpr hν_pos)
  have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasureSMul
  have hν_eq : ν = ν Set.univ • ν₀ := by
    simp [ν₀, smul_smul, ENNReal.mul_inv_cancel hν_pos hν_fin]
  have hAdet := h.det_neg_gramMatrix_mul b κ c
  rw [Fintype.card_fin] at hAdet
  have hdet_c_ne : conj (LinearMap.det (F (star c) : V →ₗ[ℂ] V)) ≠ 0 := fun h0 ↦
    (h.isStrictlyAccretive_neg_gramMatrix_sub_star_mul b c (Commute.all _ _) hκ).det_ne_zero
      (by rw [hAdet, h0, mul_zero])
  -- The mean times `conj det` is a real scalar times the Gauss sum and `(det G)⁻¹`.
  have key : (∫ q, Φ q ∂ν) * conj (LinearMap.det (F (star c) : V →ₗ[ℂ] V)) =
      (((ν Set.univ).toReal * (ZLattice.covolume L μ)⁻¹ * π ^ d : ℝ) : ℂ) * ((-1) ^ d)⁻¹ *
        ((∑ z : Q, exp (B z.out (F (κ * (star β * κ - c)) z.out))) *
          (gramMatrix F B b κ).det⁻¹) := by
    conv_lhs => rw [hν_eq]
    rw [integral_smul_measure, h.integral_poincareKernel_map_eq b c hκ ν₀ hΦ,
      finsum_eq_sum_of_fintype, Fintype.card_fin, hAdet, Complex.real_smul, Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [key, isSelfAdjoint_iff, RCLike.star_def, map_pow]
  simp only [map_mul (starRingEnd ℂ), map_inv₀, map_pow, conj_ofReal, map_neg, map_one, map_sum,
    mul_pow, inv_pow]
  rw [h.sum_conj_gaussFactor_pow_four c κ rfl M rfl,
    h.conj_det_gramMatrix_pow_of_star_eq_neg b (by simp [κ]) ⟨2, rfl⟩]

end TauCeti.IsHermitianAction

namespace TauCeti.IsHermitianAction

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [Ring R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

/-- On the diagonal the Poincaré kernel is a Fourier series on `V ⧸ L`:
`K (x, x) = ∑' l, χ (l)⁻¹ exp (-B (l, l) / 2) exp (2πi E (l, x))`. -/
theorem poincareKernel_self_eq_tsum (x : V) :
    h.poincareKernel x x = ∑' l : L, (h.appellHumbertData.semichar l : ℂ)⁻¹ *
      exp (-(B l l / 2)) * Circle.exp (2 * π * h.appellHumbertData.riemannForm l x) := by
  rw [poincareKernel_eq_tsum]
  refine tsum_congr fun l ↦ ?_
  -- `B (x, l) - B (l, x) = 2πi E (l, x)`
  have hsub := h.apply_sub_apply_eq (l : V) x
  rw [Circle.coe_exp, sub_self, zero_add, mul_assoc, ← exp_add]
  congr 2
  push_cast
  linear_combination hsub

/-- **Nontrivial characters of `V ⧸ L` have mean `0`**: for `0 ≠ l ∈ L`, a translation-invariant
measure `ν` on `V ⧸ L` and the descent `ψ` of `x ↦ exp (2πi E (l, x))`, `∫ q, ψ q ∂ν = 0`. -/
theorem integral_circleExp_riemannForm_eq_zero [FiniteDimensional ℂ V] [DiscreteTopology L]
    [MeasurableSpace V] [BorelSpace V]
    (ν : Measure (V ⧸ L.toAddSubgroup)) [ν.IsAddLeftInvariant] {l : L} (hl : l ≠ 0)
    {ψ : V ⧸ L.toAddSubgroup → ℂ}
    (hψ : ∀ x : V, ψ x = Circle.exp (2 * π * h.appellHumbertData.riemannForm l x)) :
    ∫ q, ψ q ∂ν = 0 := by
  set E := h.appellHumbertData.riemannForm
  -- translating by `y` with `E (l, y) = 1 / 2` changes the sign of `ψ`
  obtain ⟨v, hv⟩ : ∃ v, E l v ≠ 0 := by
    by_contra! hzero
    exact hl (Subtype.ext (h.isPositive.nondegenerate.1 _ hzero))
  set y : V := (2 * E l v)⁻¹ • v
  have hshift (q : V ⧸ L.toAddSubgroup) : ψ ((y : V ⧸ L.toAddSubgroup) + q) = -ψ q := by
    induction q using QuotientAddGroup.induction_on with | H x => ?_
    rw [← QuotientAddGroup.mk_add, hψ, hψ, map_add, mul_add,
      Circle.exp_add, Circle.coe_mul, Circle.coe_exp]
    simp only [y, map_smul, smul_eq_mul]
    rw [show 2 * π * ((2 * E l v)⁻¹ * E l v) = π by field_simp, exp_pi_mul_I, neg_one_mul]
  have := integral_add_left_eq_self ψ (μ := ν) (y : V ⧸ L.toAddSubgroup)
  simp only [hshift, integral_neg] at this
  linear_combination -this / 2

/-- **The Poincaré kernel has mean `1` on the diagonal**: for a Hermitian action on a
finite-dimensional complex torus `V ⧸ L`, a translation-invariant probability measure `ν` on
`V ⧸ L` and the descent `Φ` of `x ↦ K (x, x)`, the mean `∫ q, Φ q ∂ν` is `1`. The Fourier series
`TauCeti.IsHermitianAction.poincareKernel_self_eq_tsum` is integrated term by term; its constant
coefficient is `1`, and the other characters have mean `0`. -/
theorem integral_poincareKernel_self [FiniteDimensional ℂ V] [DiscreteTopology L]
    [MeasurableSpace V] [BorelSpace V] (ν : Measure (V ⧸ L.toAddSubgroup))
    [ν.IsAddLeftInvariant] [IsProbabilityMeasure ν] {Φ : V ⧸ L.toAddSubgroup → ℂ}
    (hΦ : ∀ x : V, Φ x = h.poincareKernel x x) :
    ∫ q, Φ q ∂ν = 1 := by
  set D := h.appellHumbertData
  -- the character `x ↦ exp (2πi E (l, x))` is `L`-periodic, so it descends to `ψ l` on `V ⧸ L`
  let e (l : L) (x : V) : Circle := Circle.exp (2 * π * D.riemannForm l x)
  have he_per (l : L) (x : V) {m : V} (hm : m ∈ L) : e l (x + m) = e l x := by
    obtain ⟨n, hn⟩ := D.exists_riemannForm_eq_intCast l ⟨m, hm⟩
    simp only [e, map_add, mul_add, Circle.exp_add, mul_eq_left, hn]
    exact Circle.exp_two_pi_mul_int n
  let ψ (l : L) (q : V ⧸ L.toAddSubgroup) : Circle := Quotient.liftOn' q (e l) fun x y hxy ↦ by
    simpa using (he_per l x (QuotientAddGroup.leftRel_apply.mp hxy)).symm
  have hψ_meas (l : L) : Measurable fun q ↦ (ψ l q : ℂ) :=
    measurable_from_quotient.2 (by fun_prop : Continuous fun x : V ↦ (e l x : ℂ)).measurable
  -- `Φ` is the Fourier series with coefficients `a l = χ (l)⁻¹ exp (-B (l, l) / 2)`
  let a (l : L) : ℂ := (D.semichar l : ℂ)⁻¹ * exp (-(B l l / 2))
  have hΦ_eq (q : V ⧸ L.toAddSubgroup) : Φ q = ∑' l, a l * ψ l q := by
    induction q using QuotientAddGroup.induction_on with
    | H x => exact (hΦ x).trans (h.poincareKernel_self_eq_tsum x)
  have ha_sum : Summable fun l ↦ ‖a l‖ := by
    simpa [a, D] using h.isPositive.summable_norm_semichar_inv_mul_exp
  have hint (l : L) : Integrable (fun q ↦ a l * ψ l q) ν :=
    .of_bound ((hψ_meas l).const_mul _).aestronglyMeasurable ‖a l‖ (.of_forall fun q ↦ by simp)
  -- `L` is discrete in a second countable space, hence countable
  have : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hψ_zero (q : V ⧸ L.toAddSubgroup) : ψ 0 q = 1 := by
    induction q using QuotientAddGroup.induction_on with | H x => simp [ψ, e]
  simp_rw [hΦ_eq]
  rw [← integral_tsum_of_summable_integral_norm hint (by simpa [integral_const] using ha_sum),
    tsum_eq_single 0 fun l hl ↦ by
      rw [integral_const_mul, h.integral_circleExp_riemannForm_eq_zero ν hl fun _ ↦ rfl, mul_zero]]
  simp [a, hψ_zero]

end TauCeti.IsHermitianAction
