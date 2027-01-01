/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.ZeroLocus
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Almost everywhere nonzero matrix discriminant

Let `K` be a nondiscrete, locally compact, second countable field, for example `ℝ` or a local
field. Consider a `K`-affine family of matrices over a commutative `K`-algebra, parametrized by a
finite-dimensional vector space over `K`, and suppose the discriminant `Matrix.discr` takes a
nonzero value `c` at one parameter. Some `K`-linear functional `f` does not vanish at `c`, and
`f` of the discriminant is a polynomial over `K` in linear coordinates
(`Matrix.exists_eval_eq_linearMap_discr`). So the polynomial is nonzero and its zero locus is
null for additive Haar measure (`MvPolynomial.measure_setOf_eval_eq_zero`). Hence the discriminant
is nonzero almost everywhere for every law absolutely continuous with respect to an additive Haar
measure on the parameters. In particular almost every complex square matrix has nonzero
discriminant (`MeasureTheory.Measure.ae_discr_ne_zero`).

The discriminant argument is the one used in Anderson, Guionnet and Zeitouni,
*An Introduction to Random Matrices* (2010), proof of Theorem 2.5.2.
-/

public section

noncomputable section

open scoped Topology

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Let `K` be a nondiscrete, locally compact, second countable field. If the discriminant along a
`K`-affine family of matrices is nonzero at one parameter, then it is nonzero almost everywhere for
every law absolutely continuous with respect to an additive Haar measure on the parameters. -/
theorem ae_discr_affineMap_apply_ne_zero {K S E : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [SecondCountableTopology K] [T1Space K]
    [(𝓝[≠] (0 : K)).NeBot] [CommRing S] [Algebra K S] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [TopologicalSpace E] [IsModuleTopology K E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] (μ : Measure E) (hμ : μ ≪ ν)
    (F : E →ᵃ[K] Matrix ι ι S) {x₀ : E} (hx₀ : (F x₀).discr ≠ 0) :
    ∀ᵐ x ∂μ, (F x).discr ≠ 0 := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup K E
  let b := Module.finBasis K E
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hx₀
  obtain ⟨q, hq⟩ :=
    Matrix.exists_eval_eq_linearMap_discr (F 0) (F.linear ∘ₗ b.equivFun.symm.toLinearMap) f
  have hqL (x : E) : MvPolynomial.eval (b.equivFun x) q = f (F x).discr := by
    rw [hq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        add_comm]
    exact congrArg (fun A ↦ f A.discr) (congrFun F.decomp x).symm
  have hq₀ : q ≠ 0 := by
    rintro rfl
    exact hf <| by rw [← hqL, map_zero]
  -- Transport the zero locus of `q` from the coordinate space to `E`.
  let L : E ≃L[K] (_ → K) := b.equivFun.toContinuousLinearEquivOfIsModuleTopology
  have hL (x : E) : L x = b.equivFun x := by simp [L]
  have : (ν.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map ν
  have hnull := MvPolynomial.measure_setOf_eval_eq_zero (ν.map L) q hq₀
  rw [Measure.map_apply L.continuous.measurable
    (isClosed_eq (MvPolynomial.continuous_eval q) continuous_const).measurableSet] at hnull
  filter_upwards [hμ.ae_le (measure_eq_zero_iff_ae_notMem.1 hnull)] with x hx h
  refine hx ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, hL, hqL, h, map_zero]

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
  have : IsModuleTopology ℝ (ι → ι → ℂ) := isModuleTopologyOfFiniteDimensional
  have hof := Matrix.volume_preserving_ofMeasurableEquiv ι ι ℂ
  have hvol : ∀ᵐ A : Matrix ι ι ℂ, A.discr ≠ 0 := by
    filter_upwards [(hof.symm _).quasiMeasurePreserving.ae
      (ae_discr_affineMap_apply_ne_zero volume .rfl F h₀)] with A hA
    rwa [hF, Matrix.coe_ofMeasurableEquiv_symm, Equiv.apply_symm_apply] at hA
  exact (hμ.trans (absolutelyContinuous_isAddHaarMeasure ν volume)).ae_le hvol

end MeasureTheory.Measure
