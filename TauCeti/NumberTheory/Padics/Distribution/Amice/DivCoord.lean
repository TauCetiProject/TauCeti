/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.MulCoord
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Topology
public import TauCeti.NumberTheory.Padics.Distribution.Residue
public import TauCeti.NumberTheory.Padics.Measure.InverseWeight
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Primitive

/-!
# Dividing locally analytic distributions by the coordinate

Multiplication by the coordinate on locally analytic distributions on `ℤ_p`,
`TauCeti.LocallyAnalyticDistribution.mulCoord`, `(x μ)(f) = μ(x f)`, acts on Amice transforms as
the Mahler derivation `∂ = (1 + T) d/dT`. This file shows that division by `x` is possible on all
distributions, but only up to a multiple of `δ₀`, and is canonical on the distributions supported on
`ℤ_pˣ`.

On all of `ℤ_p`: `x ν = μ` exactly when `A_ν` is a primitive of `(1 + T)⁻¹ A_μ`
(`mulCoord_eq_iff`). Over a complete ultrametric normed `ℚ_p`-algebra `K` which is a field, the
primitive of a series on the open unit disc stays on the open unit disc
(`PowerSeries.OnOpenDisc.primitive`), so by Amice's theorem every distribution is `x ν` for some
distribution `ν` (`mulCoord_surjective`). In characteristic zero, the kernel of multiplication by
`x` is the line `K δ₀` (`ker_mulCoord`): a series killed by `∂` is constant, and the constant
series are the Amice transforms of the multiples of `δ₀`. Thus `x⁻¹ μ` is defined only up to
`K δ₀`.

On `ℤ_pˣ`: multiplication by `x` commutes with the restrictions to residue classes
(`mulCoord_restrictResidue`), and `δ₀` lies in `pℤ_p`. Hence restricting any quotient `ν` of `μ` by
`x` to `ℤ_pˣ`, that is, taking `ν - Res_{pℤ_p} ν`, gives a distribution
`divCoord μ` supported on `ℤ_pˣ` which does not depend on the choice of `ν`, with

`x · divCoord μ = divCoord (x μ) = μ - Res_{pℤ_p} μ`,

the restriction of `μ` to `ℤ_pˣ` (`mulCoord_divCoord`, `divCoord_mulCoord`). So a distribution
supported on `ℤ_pˣ` is `x ν` for exactly one distribution `ν` supported on `ℤ_pˣ`
(`existsUnique_restrictResidue_eq_zero_mulCoord_eq`), no global function `x⁻¹` on `ℤ_p` being
used. The operator `divCoord` is built from the Amice transform, multiplication by
`(1 + T)⁻¹ = ∑ (-1)ⁿ Tⁿ`, the primitive and the restriction, all continuous, so it is continuous for
the projective-limit topology (`continuous_divCoord`): multiplication by `x` is continuously
invertible on the distributions supported on `ℤ_pˣ` (`mulCoordUnitsEquiv`). On the distribution
of a measure, `divCoord` is the division `AbstractMeasure.inverseWeight` of measures
(`divCoord_ofMeasure`).

## Main definitions

* `TauCeti.LocallyAnalyticDistribution.divCoord`: division by the coordinate on `ℤ_pˣ`.
* `TauCeti.LocallyAnalyticDistribution.mulCoordUnitsEquiv`: multiplication by the coordinate as a
  topological isomorphism of the distributions supported on `ℤ_pˣ`, with inverse `divCoord`.

## Main results

* `TauCeti.LocallyAnalyticDistribution.mulCoord_restrictResidue`: multiplication by `x` commutes
  with restriction to residue classes.
* `TauCeti.LocallyAnalyticDistribution.mulCoord_eq_iff`: `x ν = μ` exactly when `A_ν` is a
  primitive of `(1 + T)⁻¹ A_μ`.
* `TauCeti.LocallyAnalyticDistribution.mulCoord_surjective`: every distribution is divisible by
  `x`.
* `TauCeti.LocallyAnalyticDistribution.ker_mulCoord`: the kernel of multiplication by `x` is
  `K δ₀`.
* `TauCeti.LocallyAnalyticDistribution.mulCoord_divCoord`,
  `TauCeti.LocallyAnalyticDistribution.divCoord_mulCoord`,
  `TauCeti.LocallyAnalyticDistribution.restrictResidue_divCoord`: `divCoord` inverts `x` on
  `ℤ_pˣ`, and takes values supported on `ℤ_pˣ`.
* `TauCeti.LocallyAnalyticDistribution.existsUnique_restrictResidue_eq_zero_mulCoord_eq`: unique
  division of a distribution supported on `ℤ_pˣ` by `x` among the distributions supported on
  `ℤ_pˣ`.
* `TauCeti.LocallyAnalyticDistribution.continuous_divCoord`: `divCoord` is continuous.
* `TauCeti.LocallyAnalyticDistribution.divCoord_ofMeasure`: compatibility with the division of
  measures.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.4.2,
  Proposition II.4.1.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, equation (4-3).
-/

public section

open ZeroAtInftyContinuousMap

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

namespace AnalyticStage

variable {h : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- Multiplication by the coordinate acts disc by disc, so it commutes with the projection onto
the discs of any set of classes modulo `pʰ`. -/
theorem mulCoord_indicatorCLM (s : Set (ZMod (p ^ h))) (c : AnalyticStage p h E) :
    mulCoord S (indicatorCLM S (Prod.fst ⁻¹' s) c) =
      indicatorCLM S (Prod.fst ⁻¹' s) (mulCoord S c) := by
  ext ⟨a, _ | n⟩ <;> by_cases ha : a ∈ s <;> simp [ha]

end AnalyticStage

namespace LocallyAnalytic

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- Multiplication by the coordinate commutes with restriction to a residue class. -/
theorem mulCoord_restrictResidue (n : ℕ) (a : ZMod (p ^ n)) (f : LocallyAnalytic p S E) :
    mulCoord S (restrictResidue S n a f) = restrictResidue S n a (mulCoord S f) := by
  obtain ⟨h, hnh, c, rfl⟩ := exists_ofStage_ge S n f
  rw [restrictResidue_ofStage_of_le S n a hnh, mulCoord_ofStage, mulCoord_ofStage,
    restrictResidue_ofStage_of_le S n a hnh, AnalyticStage.mulCoord_indicatorCLM]

end LocallyAnalytic

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic _root_.PowerSeries

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- Multiplication by the coordinate commutes with restriction to a residue class. -/
theorem mulCoord_restrictResidue (n : ℕ) (a : ZMod (p ^ n)) (μ : LocallyAnalyticDistribution p K) :
    mulCoord (restrictResidue n a μ) = restrictResidue n a (mulCoord μ) :=
  Subtype.ext <| LinearMap.ext fun f ↦ by
    simp [LocallyAnalytic.mulCoord_restrictResidue]

/-- **Division by `x` and primitives.** `x ν = μ` exactly when the Amice transform of `ν` is a
primitive of `(1 + T)⁻¹ A_μ`. -/
theorem mulCoord_eq_iff {μ ν : LocallyAnalyticDistribution p K} :
    mulCoord ν = μ ↔ d⁄dX (amiceTransform ν) = (1 + X)⁻¹ * amiceTransform μ := by
  have h₀ : constantCoeff (1 + X : K⟦X⟧) ≠ 0 := by simp
  rw [← amiceTransform_injective.eq_iff, amiceTransform_mulCoord, mahlerDerivation_apply]
  constructor
  · rintro hμ
    rw [← hμ, ← mul_assoc, PowerSeries.inv_mul_cancel _ h₀, one_mul]
  · rintro hν
    rw [hν, ← mul_assoc, PowerSeries.mul_inv_cancel _ h₀, one_mul]

/-- In characteristic zero, the kernel of multiplication by the coordinate is the line spanned by
`δ₀`: an Amice transform killed by `∂ = (1 + T) d/dT` is constant. -/
theorem ker_mulCoord [CharZero K] :
    LinearMap.ker (mulCoord (p := p) (K := K)) = K ∙ dirac 0 := by
  ext μ
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hμ
    have hD : d⁄dX (amiceTransform μ) = 0 := by
      simpa using (mulCoord_eq_iff (μ := 0) (ν := μ)).mp hμ
    refine ⟨constantCoeff (amiceTransform μ), amiceTransform_injective ?_⟩
    rw [map_smul, dirac_zero, amiceTransform_one, smul_eq_C_mul, mul_one]
    exact derivative.ext (by simp [hD]) (by simp)
  · rintro ⟨c, rfl⟩
    refine amiceTransform_injective ?_
    simp

variable [NormedAlgebra ℚ_[p] K]

/-- The series `(1 + T)⁻¹ = ∑ (-1)ⁿ Tⁿ` on the open unit disc. -/
private noncomputable def invOneAddX : OnOpenDisc.subring K 1 :=
  ⟨mk fun n ↦ (-1) ^ n, OnOpenDisc.mem_subring.mpr (by simpa using onOpenDisc_mk_pow (-1 : K))⟩

/-- A quotient of `μ` by the coordinate on all of `ℤ_p`: the distribution whose Amice transform
is the primitive, with constant coefficient zero, of `(1 + T)⁻¹ A_μ`. -/
private noncomputable def divCoordAux :
    LocallyAnalyticDistribution p K →ₗ[K] LocallyAnalyticDistribution p K :=
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  amiceTransformEquiv.symm.toLinearMap ∘ₗ TauCeti.PowerSeries.OnOpenDisc.primitive ∘ₗ
    LinearMap.mulLeft K invOneAddX ∘ₗ amiceTransformEquiv.toLinearMap

private theorem mulCoord_divCoordAux (μ : LocallyAnalyticDistribution p K) :
    mulCoord (divCoordAux μ) = μ := by
  refine amiceTransform_injective ?_
  rw [amiceTransform_mulCoord, mahlerDerivation_apply, ← coe_amiceTransformEquiv]
  simp only [divCoordAux, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.apply_symm_apply, TauCeti.PowerSeries.OnOpenDisc.coe_primitive,
    LinearMap.mulLeft_apply, Subring.coe_mul, invOneAddX, PowerSeries.derivative_primitive,
    coe_amiceTransformEquiv]
  rw [← mul_assoc, mul_comm (1 + X), mk_neg_one_pow_mul_one_add_eq_one, one_mul]

/-- Every locally analytic distribution is divisible by the coordinate: `μ = x ν` for some `ν`.
By `ker_mulCoord`, `ν` is unique up to a multiple of `δ₀`. -/
theorem mulCoord_surjective : Function.Surjective (mulCoord (p := p) (K := K)) :=
  fun μ ↦ ⟨divCoordAux μ, mulCoord_divCoordAux μ⟩

/-- A distribution supported on `ℤ_pˣ` and killed by `x` vanishes. -/
private theorem eq_zero_of_restrictResidue_eq_zero_of_mulCoord_eq_zero
    {ν : LocallyAnalyticDistribution p K} (hν : restrictResidue 1 0 ν = 0) (hx : mulCoord ν = 0) :
    ν = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    (ker_mulCoord (p := p) (K := K) ▸ LinearMap.mem_ker.mpr hx)
  rwa [map_smul, restrictResidue_dirac, ite_eq_left (by simp)] at hν

/-- **Division by the coordinate on `ℤ_pˣ`.** The restriction to `ℤ_pˣ` of any quotient of `μ` by
`x`; it is the unique distribution supported on `ℤ_pˣ` whose product with `x` is the restriction of
`μ` to `ℤ_pˣ`. -/
noncomputable def divCoord :
    LocallyAnalyticDistribution p K →ₗ[K] LocallyAnalyticDistribution p K :=
  (LinearMap.id - restrictResidue 1 0) ∘ₗ divCoordAux

/-- `divCoord μ` is supported on `ℤ_pˣ`. -/
@[simp]
theorem restrictResidue_divCoord (μ : LocallyAnalyticDistribution p K) :
    restrictResidue 1 0 (divCoord μ) = 0 := by
  simp [divCoord]

/-- `x · divCoord μ` is the restriction of `μ` to `ℤ_pˣ`. -/
@[simp]
theorem mulCoord_divCoord (μ : LocallyAnalyticDistribution p K) :
    mulCoord (divCoord μ) = μ - restrictResidue 1 0 μ := by
  simp [divCoord, mulCoord_restrictResidue, mulCoord_divCoordAux]

/-- `divCoord (x μ)` is the restriction of `μ` to `ℤ_pˣ`. -/
@[simp]
theorem divCoord_mulCoord (μ : LocallyAnalyticDistribution p K) :
    divCoord (mulCoord μ) = μ - restrictResidue 1 0 μ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_restrictResidue_eq_zero_of_mulCoord_eq_zero (by simp) ?_
  simp [mulCoord_divCoord, mulCoord_restrictResidue]

/-- `divCoord` vanishes on the distributions supported on `pℤ_p`. -/
@[simp]
theorem divCoord_restrictResidue (μ : LocallyAnalyticDistribution p K) :
    divCoord (restrictResidue 1 0 μ) = 0 :=
  eq_zero_of_restrictResidue_eq_zero_of_mulCoord_eq_zero (by simp) (by simp [mulCoord_divCoord])

/-- **Unique division by `x` on `ℤ_pˣ`.** A distribution supported on `ℤ_pˣ` is `x ν` for exactly
one distribution `ν` supported on `ℤ_pˣ`, namely `divCoord μ`. -/
theorem existsUnique_restrictResidue_eq_zero_mulCoord_eq (μ : LocallyAnalyticDistribution p K)
    (hμ : restrictResidue 1 0 μ = 0) :
    ∃! ν : LocallyAnalyticDistribution p K, restrictResidue 1 0 ν = 0 ∧ mulCoord ν = μ := by
  refine ⟨divCoord μ, ⟨restrictResidue_divCoord μ, by rw [mulCoord_divCoord, hμ, sub_zero]⟩,
    fun ν ⟨hν, hνμ⟩ ↦ ?_⟩
  rw [← hνμ, divCoord_mulCoord, hν, sub_zero]

/-- **Division by the coordinate on `ℤ_pˣ` is continuous** for the projective-limit topology. -/
theorem continuous_divCoord : Continuous (divCoord (p := p) (K := K)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have haux : Continuous (divCoordAux (p := p) (K := K)) :=
    continuous_amiceTransformEquiv_symm.comp <|
      TauCeti.PowerSeries.OnOpenDisc.continuous_primitive.comp <|
        (continuous_const.mul continuous_id).comp continuous_amiceTransformEquiv
  exact (continuous_id.sub (continuous_restrictResidue 1 0)).comp haux

/-- **Multiplication by the coordinate is a topological isomorphism** of the distributions
supported on `ℤ_pˣ`, the kernel of the restriction to `pℤ_p`, with inverse `divCoord`. -/
noncomputable def mulCoordUnitsEquiv :
    LinearMap.ker (restrictResidue (p := p) (K := K) 1 0) ≃L[K]
      LinearMap.ker (restrictResidue (p := p) (K := K) 1 0) where
  toLinearMap := mulCoord.restrict fun μ hμ ↦ LinearMap.mem_ker.mpr <| by
    rw [← mulCoord_restrictResidue, LinearMap.mem_ker.mp hμ, map_zero]
  invFun μ := ⟨divCoord μ, LinearMap.mem_ker.mpr (restrictResidue_divCoord _)⟩
  -- The fields are stated with the raw projections `toFun` and `invFun`; `change` restates them
  -- through `mulCoord` and `divCoord`, where `divCoord_mulCoord` and `mulCoord_divCoord` apply.
  left_inv μ := Subtype.ext <| by
    change divCoord (mulCoord (μ : LocallyAnalyticDistribution p K)) = μ
    rw [divCoord_mulCoord, LinearMap.mem_ker.mp μ.property, sub_zero]
  right_inv μ := Subtype.ext <| by
    change mulCoord (divCoord (μ : LocallyAnalyticDistribution p K)) = μ
    rw [mulCoord_divCoord, LinearMap.mem_ker.mp μ.property, sub_zero]
  continuous_toFun := (continuous_mulCoord.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_divCoord.comp continuous_subtypeVal).subtype_mk _

/-- `mulCoordUnitsEquiv` multiplies by the coordinate. -/
@[simp]
theorem coe_mulCoordUnitsEquiv_apply (μ : LinearMap.ker (restrictResidue (p := p) (K := K) 1 0)) :
    (mulCoordUnitsEquiv (p := p) (K := K) μ : LocallyAnalyticDistribution p K) = mulCoord μ := (rfl)

/-- The inverse of `mulCoordUnitsEquiv` is `divCoord`. -/
@[simp]
theorem coe_mulCoordUnitsEquiv_symm_apply
    (μ : LinearMap.ker (restrictResidue (p := p) (K := K) 1 0)) :
    (mulCoordUnitsEquiv (p := p) (K := K)).symm μ =
      divCoord (μ : LocallyAnalyticDistribution p K) :=
  (rfl)

/-- On the distribution of a measure, `divCoord` is the division of measures by the coordinate on
`ℤ_pˣ`, `AbstractMeasure.inverseWeight`. -/
theorem divCoord_ofMeasure (μ : AbstractMeasure ℤ_[p] K K) :
    divCoord (ofMeasure μ) = ofMeasure (AbstractMeasure.inverseWeight μ) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_restrictResidue_eq_zero_of_mulCoord_eq_zero ?_ ?_
  · rw [map_sub, restrictResidue_divCoord, restrictResidue_ofMeasure,
      AbstractMeasure.restrictResidue_one_zero, AbstractMeasure.restrictMultiples_inverseWeight,
      map_zero, sub_zero]
  · rw [map_sub, mulCoord_divCoord, mulCoord_ofMeasure,
      AbstractMeasure.weight_id_smul_one_inverseWeight, AbstractMeasure.unitRestriction_eq_sub,
      LinearMap.sub_apply, LinearMap.id_apply, map_sub, ← AbstractMeasure.restrictResidue_one_zero,
      ← restrictResidue_ofMeasure, sub_self]

end LocallyAnalyticDistribution

end TauCeti
