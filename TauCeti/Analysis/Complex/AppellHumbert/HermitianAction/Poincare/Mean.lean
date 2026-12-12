/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.AveragedPullback
public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.GramMatrix
public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.Poincare.Kernel
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.ComapIndex
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Analysis.SpecialFunctions.Gaussian.Accretive.Integrable
import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum.QuadraticExp
import TauCeti.MeasureTheory.Integral.AddChar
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
for every translation-invariant measure on `V ⧸ L`, so the mean of the kernel on the diagonal is
its constant coefficient `1` (`TauCeti.IsHermitianAction.integral_poincareKernel_self`). The same
holds on the diagonal pulled back along a surjective `F a`, whose characters are those of
`F (star a) l` (`TauCeti.IsHermitianAction.integral_poincareKernel_map_self`).

If the averaged pull-back along `c` acts on theta functions as a scalar `μ`, testing it on the
theta function `K (F (star c) x, ·)` at `F (star c) x` writes `μ K (F (star c) x, F (star c) x)` as
the sum of `K (F (star c) y, F c y)` over the translates `y = x + z`, `z ∈ (star c)⁻¹ L ⧸ L`.
Averaging over the torus gives `μ = #((star c)⁻¹ L ⧸ L) · ∫ q, Φ q ∂ν` for the descent `Φ` of
`x ↦ K (F (star c) x, F c x)`
(`TauCeti.IsHermitianAction.natCard_mul_integral_poincareKernel_map_eq`). If the averaged
pull-backs along `c` and `star c` act by the scalars `μ` and `ν`, respectively, then `ν = conj μ`
(`TauCeti.IsHermitianAction.eq_conj_of_averagedPullback_eq_smul`): both indices are `|det F c|²`,
and the integrand for `star c` is the complex conjugate of the one for `c`. Indeed, the Hermitian
symmetry of the kernel (`TauCeti.IsHermitianAction.poincareKernel_swap`) gives
`K (F c x, F (star c) x) = exp (B (F (star c) x, F (star c) x) - B (F c x, F c x)) ·
conj K (F (star c) x, F c x)`, and the adjoint relation with commutativity gives
`B (F (star c) x, F (star c) x) = B (F c x, F c x)`, so the exponential factor is `1`.

## Provenance

Adapted from `grh/src/Lib/Shimura/GoodReduction/GaussSums.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
using `TauCeti.IsHermitianAction`, `TauCeti.IsHermitianAction.gramMatrix`, and
`TauCeti.integral_cexp_neg_star_dotProduct_mulVec`.
The diagonal mean is adapted from `New.IsAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean`
(`grh/src/Lib/Shimura/ComplexTheta/DimensionFormula.lean`, same repository and commit), proved
here by integrating characters against a translation-invariant probability measure on `V ⧸ L`.
`TauCeti.IsHermitianAction.natCard_mul_integral_poincareKernel_map_eq` is adapted from part (a) of
`New.ThetaTori.IsHermitianAction.exists_sum_normShift_eq_smul`
(`grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean`, same repository and commit), with the
scalar identity as a hypothesis and the pulled-back diagonal mean computed by Fourier series instead
of `quotMean_comp`.
`TauCeti.IsHermitianAction.eq_conj_of_averagedPullback_eq_smul` is adapted from the step `ν_eq` of
`New.ThetaTori.IsHermitianAction.exists_theta_identity` (same file), stated directly as
`ν = conj μ`.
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

/-- **The Poincaré kernel has mean `1` on the pulled-back diagonal**: for a Hermitian action on a
finite-dimensional complex torus `V ⧸ L`, `a ∈ R` with `F a` surjective, a translation-invariant
probability measure `ν` on `V ⧸ L` and the descent `Φ` of `x ↦ K (F a x, F a x)`, the mean
`∫ q, Φ q ∂ν` is `1`. -/
theorem integral_poincareKernel_map_self [FiniteDimensional ℂ V] [DiscreteTopology L]
    [MeasurableSpace V] [BorelSpace V] {a : R} (ha : Function.Surjective (F a))
    (ν : Measure (V ⧸ L.toAddSubgroup)) [ν.IsAddLeftInvariant] [IsProbabilityMeasure ν]
    {Φ : V ⧸ L.toAddSubgroup → ℂ} (hΦ : ∀ x : V, Φ x = h.poincareKernel (F a x) (F a x)) :
    ∫ q, Φ q ∂ν = 1 := by
  set D := h.appellHumbertData
  have hE (l : L) (x : V) : D.riemannForm (F (star a) l) x = D.riemannForm l (F a x) := by
    rw [h.riemannForm_apply_map, star_star]
  -- `Φ` is the Fourier series with coefficients `b l = χ (l)⁻¹ exp (-B (l, l) / 2)` in the
  -- characters `ψ l = D.torusChar (F (star a) l)` of `V ⧸ L`
  let ψ (l : L) : AddChar (V ⧸ L.toAddSubgroup) Circle :=
    D.torusChar ⟨F (star a) l, h.map_mem (star a) l.property⟩
  let b (l : L) : ℂ := (D.semichar l : ℂ)⁻¹ * exp (-(B l l / 2))
  have hΦ_eq (q : V ⧸ L.toAddSubgroup) : Φ q = ∑' l, (ψ l q : ℂ) • b l := by
    induction q using QuotientAddGroup.induction_on with | H x => ?_
    rw [hΦ, h.poincareKernel_self_eq_tsum]
    exact tsum_congr fun l ↦ by
      rw [AppellHumbertData.torusChar_mk, smul_eq_mul, mul_comm, hE]
  have hmeas (l : L) : AEStronglyMeasurable (fun q ↦ (ψ l q : ℂ)) ν := by
    have hcont : Continuous fun x : V ↦
        (Circle.exp (2 * π * D.riemannForm (F (star a) l) x) : ℂ) := by fun_prop
    exact (measurable_from_quotient.2 (by simpa [ψ, Function.comp_def] using hcont.measurable))
      |>.aestronglyMeasurable
  -- `ψ l` is trivial only for `l = 0`: otherwise `E (l, F a ·)` vanishes, so `E (l, ·)` does
  have htriv (l : L) : ψ l = 1 ↔ l ∈ ({0} : Set L) := by
    rw [h.isPositive.torusChar_eq_one_iff, Set.mem_singleton_iff]
    refine ⟨fun hl ↦ Subtype.ext (h.isPositive.nondegenerate.1 _ fun v ↦ ?_), by
      rintro rfl; simp⟩
    obtain ⟨x, rfl⟩ := ha v
    have hl0 : F (star a) l = 0 := congrArg Subtype.val hl
    rw [← hE, hl0, map_zero, LinearMap.zero_apply]
  -- only the trivial character `l = 0` survives integration
  simp_rw [hΦ_eq]
  rw [← AddChar.tsum_eq_integral_tsum_smul ν hmeas
    (by simpa [b, D] using h.isPositive.summable_norm_semichar_inv_mul_exp) htriv, tsum_singleton]
  simp [b]

/-- **The Poincaré kernel has mean `1` on the diagonal**: for a Hermitian action on a
finite-dimensional complex torus `V ⧸ L`, a translation-invariant probability measure `ν` on
`V ⧸ L` and the descent `Φ` of `x ↦ K (x, x)`, the mean `∫ q, Φ q ∂ν` is `1`. -/
theorem integral_poincareKernel_self [FiniteDimensional ℂ V] [DiscreteTopology L]
    [MeasurableSpace V] [BorelSpace V] (ν : Measure (V ⧸ L.toAddSubgroup))
    [ν.IsAddLeftInvariant] [IsProbabilityMeasure ν] {Φ : V ⧸ L.toAddSubgroup → ℂ}
    (hΦ : ∀ x : V, Φ x = h.poincareKernel x x) :
    ∫ q, Φ q ∂ν = 1 :=
  h.integral_poincareKernel_map_self (a := 1) (fun y ↦ ⟨y, by simp⟩) ν fun x ↦ by simp [hΦ]

end TauCeti.IsHermitianAction

namespace TauCeti.IsHermitianAction

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [CommRing R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

/-- **The scalar of an averaged pull-back is a Poincaré-kernel mean**: for a commutative Hermitian
action on a finite-dimensional complex torus `V ⧸ L`, if the averaged pull-back along `c` and `e`
(representing `F (star c)`) acts on `h.appellHumbertData.thetaSpace` as the scalar `μ`, then
`μ = #((star c)⁻¹ L ⧸ L) · ∫ q, Φ q ∂ν` for every translation-invariant probability measure `ν` on
`V ⧸ L`, where `Φ` is the descent of `x ↦ K (F (star c) x, F c x)`. -/
theorem natCard_mul_integral_poincareKernel_map_eq [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] [MeasurableSpace V] [BorelSpace V] {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x) (ν : Measure (V ⧸ L.toAddSubgroup)) [ν.IsAddLeftInvariant]
    [IsProbabilityMeasure ν] {Φ : V ⧸ L.toAddSubgroup → ℂ}
    (hΦ : ∀ x : V, Φ x = h.poincareKernel (F (star c) x) (F c x)) {μ : ℂ}
    (hμ : ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback c e t = μ • t) :
    (Nat.card (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))) : ℂ) * ∫ q, Φ q ∂ν = μ := by
  set M := ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)
  have he_symm (x : V) : e.symm (F (star c) x) = x := by rw [← he, e.symm_apply_apply]
  have _ : Finite (M ⧸ L.submoduleOf M) :=
    h.finite_quotient fun x y hxy ↦ e.injective (by rw [he, he, hxy])
  let _ : Fintype (M ⧸ L.submoduleOf M) := Fintype.ofFinite _
  -- `Ψ q = ∑ z, Φ (z + q)` is `μ` times the pulled-back diagonal `K (F (star c) x, F (star c) x)`:
  -- test the scalar identity on the theta function `K (F (star c) x, ·)` at `F (star c) x`
  set Ψ : V ⧸ L.toAddSubgroup → ℂ := fun q ↦ ∑ z : M ⧸ L.submoduleOf M, Φ (z.out + q) with hΨ_def
  have hΨ (x : V) : Ψ x = μ * h.poincareKernel (F (star c) x) (F (star c) x) := by
    have hval := congrFun (hμ _ (h.poincareKernel_mem_thetaSpace (F (star c) x))) (F (star c) x)
    rw [averagedPullback_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    simp only [hΨ_def, ← hval]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [h.normalizedTranslate_map_star_comp_symm he, Function.comp_apply, Function.comp_apply,
      he_symm, h.normalizedTranslate_poincareKernel_apply_map z.out.property, ← hΦ, add_comm x,
      QuotientAddGroup.mk_add]
  -- `Φ` is continuous on the compact torus, so its translates are integrable
  have hΦ_cont : Continuous Φ := by
    refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
    simpa only [Function.comp_def, hΦ] using
      h.continuous_poincareKernel.comp ((F (star c)).continuous.prodMk (F c).continuous)
  have hint (z : V) : Integrable (fun q ↦ Φ (z + q)) ν :=
    (hΦ_cont.comp (continuous_const_add _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ q, Ψ q ∂ν = Fintype.card (M ⧸ L.submoduleOf M) * ∫ q, Φ q ∂ν := by
    simp only [hΨ_def]
    rw [integral_finsetSum _ fun z _ ↦ hint _]
    simp only [integral_add_left_eq_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the pulled-back diagonal has mean `1`
  have hdiag : ∫ q, Ψ q ∂ν = μ := by
    rcases eq_or_ne μ 0 with rfl | hμ0
    · have hΨ0 : Ψ = 0 := funext fun q ↦ by
        induction q using QuotientAddGroup.induction_on with | H x => simpa using hΨ x
      simp [hΨ0]
    · have h1 := h.integral_poincareKernel_map_self (a := star c)
        (fun y ↦ ⟨e.symm y, by rw [← he, e.apply_symm_apply]⟩) ν (Φ := fun q ↦ μ⁻¹ * Ψ q)
        fun x ↦ by rw [hΨ, inv_mul_cancel_left₀ hμ0]
      rw [integral_const_mul] at h1
      exact ((inv_mul_eq_one₀ hμ0).mp h1).symm
  rw [Nat.card_eq_fintype_card, ← hmean, hdiag]

/-- **The averaged pull-backs along `c` and `star c` have conjugate scalars**: for a commutative
Hermitian action on a finite-dimensional complex torus `V ⧸ L`, if the averaged pull-back along `c`
and `e` (representing `F (star c)`) acts on `h.appellHumbertData.thetaSpace` as the scalar `μ`, and
the averaged pull-back along `star c` and `e'` (representing `F c`) acts as the scalar `ν`, then
`ν = conj μ`. Both scalars are the index `#(c⁻¹ L ⧸ L) = |det F c|² = #((star c)⁻¹ L ⧸ L)` times a
torus mean (`TauCeti.IsHermitianAction.natCard_mul_integral_poincareKernel_map_eq`), and the two
integrands are complex conjugate: the Hermitian symmetry of the Poincaré kernel
(`TauCeti.IsHermitianAction.poincareKernel_swap`) swaps them up to the factor
`exp (B (F (star c) x, F (star c) x) - B (F c x, F c x))`, which is `1` because the adjoint
relation and commutativity give `B (F (star c) x, F (star c) x) = B (F c x, F c x)`. -/
theorem eq_conj_of_averagedPullback_eq_smul [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {c : R} {e e' : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x)
    (he' : ∀ x, e' x = F c x) {μ ν : ℂ}
    (hμ : ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback c e t = μ • t)
    (hν : ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback (star c) e' t = ν • t) :
    ν = conj μ := by
  -- a translation-invariant probability measure on the compact torus `V ⧸ L`
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts (V ⧸ L.toAddSubgroup) := ⊤
  have _ : IsProbabilityMeasure (Measure.addHaarMeasure K₀) :=
    ⟨by simpa [K₀] using Measure.addHaarMeasure_self (K₀ := K₀)⟩
  -- Hermitian symmetry of the kernel: the integrand for `star c` is conjugate to the one for `c`
  have hconj (q : V ⧸ L.toAddSubgroup) :
      h.poincareKernelMapDescent (star c) q = conj (h.poincareKernelMapDescent c q) := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      rw [poincareKernelMapDescent_mk, poincareKernelMapDescent_mk, star_star,
        h.poincareKernel_swap, h.apply_map_star_apply_map_star (Commute.all c (star c)), sub_self,
        exp_zero, one_mul]
  -- the indices `#(c⁻¹ L ⧸ L)` and `#((star c)⁻¹ L ⧸ L)` are both `|det F c|²`
  have hcard : Nat.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) =
      Nat.card (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))) := by
    refine Nat.cast_injective (R := ℝ) ?_
    rw [ZLattice.natCard_quotient_comap_eq_normSq_det L fun _ ↦ h.map_mem c,
      ZLattice.natCard_quotient_comap_eq_normSq_det L fun _ ↦ h.map_mem (star c),
      ← h.conj_det_star_eq_det, normSq_conj]
  have h1 := h.natCard_mul_integral_poincareKernel_map_eq he (Measure.addHaarMeasure K₀)
    (h.poincareKernelMapDescent_mk c) hμ
  have h2 := h.natCard_mul_integral_poincareKernel_map_eq (fun x ↦ by rw [he', star_star])
    (Measure.addHaarMeasure K₀) (h.poincareKernelMapDescent_mk (star c)) hν
  rw [star_star, hcard] at h2
  rw [← h1, ← h2, map_mul, map_natCast, ← integral_conj]
  simp only [hconj]

end TauCeti.IsHermitianAction
