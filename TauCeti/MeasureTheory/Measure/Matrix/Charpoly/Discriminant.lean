/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import Mathlib.LinearAlgebra.Dual.Lemmas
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
measure on the parameters. In particular almost every square matrix over `K` has nonzero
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
  exact hx (by simp only [Set.mem_preimage, Set.mem_ofPred_eq, hL, hqL, h, map_zero])

/-- Let `K` be a nondiscrete, locally compact, second countable field. Almost every square matrix
over `K` has nonzero discriminant, for every law absolutely continuous with respect to an additive
Haar measure on the matrices. -/
theorem ae_discr_ne_zero {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [LocallyCompactSpace K] [SecondCountableTopology K] [T1Space K] [(𝓝[≠] (0 : K)).NeBot]
    [MeasurableSpace (Matrix ι ι K)] [BorelSpace (Matrix ι ι K)] {ν : Measure (Matrix ι ι K)}
    [ν.IsAddHaarMeasure] (μ : Measure (Matrix ι ι K)) (hμ : μ ≪ ν) : ∀ᵐ A ∂μ, A.discr ≠ 0 := by
  have : Infinite K := Set.infinite_univ_iff.1 (infinite_of_mem_nhds (0 : K) Filter.univ_mem)
  -- A diagonal matrix with distinct entries has nonzero discriminant.
  let d : ι ↪ K := (Fintype.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding K))
  exact ae_discr_affineMap_apply_ne_zero μ hμ (.id K (Matrix ι ι K)) (x₀ := .diagonal d)
    (Matrix.discr_diagonal_ne_zero_iff.2 d.injective)

end MeasureTheory.Measure
