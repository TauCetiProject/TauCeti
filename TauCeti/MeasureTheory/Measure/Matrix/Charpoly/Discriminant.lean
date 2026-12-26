/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Almost everywhere nonzero matrix discriminant

Consider a real-affine family of matrices over a commutative real algebra, parametrized by a
finite-dimensional real normed space, and suppose the discriminant `Matrix.discr` takes a nonzero
value `c` at one parameter. Some real-linear functional `f` does not vanish at `c`, and
`f` of the discriminant is a real polynomial in linear coordinates
(`Matrix.exists_eval_eq_linearMap_discr`). So the polynomial is nonzero and its zero locus is
null for additive Haar measure. Hence the discriminant is nonzero almost everywhere for every law
absolutely continuous with respect to an additive Haar measure on the parameters. In particular
almost every complex square matrix has nonzero discriminant
(`MeasureTheory.Measure.ae_discr_ne_zero`).

The discriminant argument is the one used in Anderson, Guionnet and Zeitouni,
*An Introduction to Random Matrices* (2010), proof of Theorem 2.5.2.
-/

public section

noncomputable section

namespace MeasureTheory.Measure

variable {ι S E : Type*} [Fintype ι] [DecidableEq ι] [CommRing S] [Algebra ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If the discriminant along a real-affine family of matrices is nonzero at one parameter, then
it is nonzero almost everywhere for every law absolutely continuous with respect to an additive
Haar measure on the parameters. -/
theorem ae_discr_affineMap_apply_ne_zero {ν : Measure E} [ν.IsAddHaarMeasure]
    (μ : Measure E) (hμ : μ ≪ ν) (F : E →ᵃ[ℝ] Matrix ι ι S) {x₀ : E}
    (hx₀ : (F x₀).discr ≠ 0) :
    ∀ᵐ x ∂μ, (F x).discr ≠ 0 := by
  let b := Module.finBasis ℝ E
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ hx₀
  obtain ⟨q, hq⟩ :=
    Matrix.exists_eval_eq_linearMap_discr (F 0) (F.linear ∘ₗ b.equivFun.symm.toLinearMap) f
  have hqL (x : E) : MvPolynomial.eval (b.equivFun x) q = f (F x).discr := by
    rw [hq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        add_comm]
    exact congrArg (fun A ↦ f A.discr) (congrFun F.decomp x).symm
  have hq₀ : q ≠ 0 := by
    rintro rfl
    exact hf <| by rw [← hqL, map_zero]
  have hnonzero : ∀ᵐ y : _ ∂volume, MvPolynomial.eval y q ≠ 0 :=
    compl_mem_ae_iff.mpr (q.volume_setOfPred_eval_eq_zero hq₀)
  have hp := (ae_comp_linearMap_mem_iff (μ := ν) (ν := volume)
    (L := b.equivFun.toLinearMap) b.equivFun.surjective
    (s := {y | MvPolynomial.eval y q = 0}ᶜ)
    q.measurableSet_setOfPred_eval_eq_zero.compl).mpr hnonzero
  filter_upwards [hμ.ae_le hp] with x hx h
  refine hx ?_
  simp only [Set.mem_ofPred_eq, LinearEquiv.coe_toLinearMap]
  rw [hqL, h, map_zero]

/-- Almost every complex square matrix has nonzero discriminant, for every law absolutely
continuous with respect to an additive Haar measure on the matrices. -/
theorem ae_discr_ne_zero {ν : Measure (Matrix ι ι ℂ)} [ν.IsAddHaarMeasure]
    (μ : Measure (Matrix ι ι ℂ)) (hμ : μ ≪ ν) : ∀ᵐ A ∂μ, A.discr ≠ 0 := by
  -- Apply `ae_discr_affineMap_apply_ne_zero` to the entry arrays, which carry a norm, then pass to
  -- matrices.
  let F : (ι → ι → ℂ) →ᵃ[ℝ] Matrix ι ι ℂ := (Matrix.ofLinearEquiv ℝ).toLinearMap.toAffineMap
  have hF (x : ι → ι → ℂ) : F x = Matrix.of x := by
    simp only [F, LinearMap.coe_toAffineMap, LinearEquiv.coe_toLinearMap, Matrix.coe_ofLinearEquiv]
  have h₀ : (F (Matrix.of.symm (Matrix.diagonal fun i ↦ ((Fintype.equivFin ι i : ℕ) : ℂ)))).discr ≠
      0 := by
    rw [hF, Equiv.apply_symm_apply, Matrix.discr_diagonal_ne_zero_iff]
    exact Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  have : (volume : Measure (ι → ℂ)).IsAddHaarMeasure := pi.isAddHaarMeasure _
  have : (volume : Measure (ι → ι → ℂ)).IsAddHaarMeasure := pi.isAddHaarMeasure _
  have hof := Matrix.volume_preserving_ofMeasurableEquiv ι ι ℂ
  have hvol : ∀ᵐ A : Matrix ι ι ℂ, A.discr ≠ 0 := by
    filter_upwards [(hof.symm _).quasiMeasurePreserving.ae
      (ae_discr_affineMap_apply_ne_zero volume .rfl F h₀)] with A hA
    rwa [hF, Matrix.coe_ofMeasurableEquiv_symm, Equiv.apply_symm_apply] at hA
  exact (hμ.trans (absolutelyContinuous_isAddHaarMeasure ν volume)).ae_le hvol

end MeasureTheory.Measure
