/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Group.Subgroup.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.PropertyT
public import TauCeti.GroupTheory.PropertyT.Basic
import TauCeti.Algebra.Star.Subalgebra
import TauCeti.Analysis.VonNeumannAlgebra.Group.FourierMultiplier
import TauCeti.GroupTheory.PropertyT.Int
import TauCeti.GroupTheory.PropertyT.PositiveDefinite

/-!
# Relative property (T) of a subgroup from rigidity of its von Neumann subalgebra

Let `Λ` be a subgroup of a discrete group `Γ`. If the von Neumann subalgebra `L(Λ)` is relatively
rigid in the group von Neumann algebra `L(Γ)` for the canonical trace, then `Λ` has relative
property (T) in `Γ` (`Subgroup.relativePropertyT_of_relativePropertyT_range_vonNeumannInclusion`).
In particular property (T) of `L(Γ)` gives property (T) of `Γ`, so `L(ℤ)` does not have property
(T). No normality or countability hypothesis is needed.

A normalized positive-definite function `φ` on `Γ` gives the Fourier multiplier `u_g ↦ φ(g) u_g`,
a normal unital trace-preserving completely positive map on `L(Γ)`. If the functions `φᵢ` of a net
converge pointwise to `1`, their multipliers converge to the identity on `L²(L(Γ), τ)`, so rigidity
makes the convergence uniform on the unit ball of `L(Λ)`. On the unitaries `u_h` with `h ∈ Λ` the
`L²` distance to the identity is `‖φᵢ(h) - 1‖`, hence `φᵢ → 1` uniformly on `Λ`. This is the
positive-definite criterion `Subgroup.relativePropertyT_of_forall_tendstoUniformlyOn` for relative
property (T).

The converse, rigidity of `L(Λ) ⊆ L(Γ)` for a subgroup with relative property (T), needs the
correspondence of a completely positive map and is not proved here.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, Proposition 14.2.7.
-/

public section

open Filter Topology MeasureTheory TauCeti
open scoped ComplexOrder

namespace Subgroup

universe u v

variable {Γ : Type v} [Group Γ] [MeasurableSpace Γ] [MeasurableMul Γ] [MeasurableSingletonClass Γ]
  {Λ : Subgroup Γ}

/-- **Relative property (T) from a rigid subalgebra of `L(Γ)`.** If a star subalgebra `B` of the
group von Neumann algebra `L(Γ)` contains the left regular unitaries `u_h` with `h ∈ Λ` and is
relatively rigid in `L(Γ)` for the canonical trace, then `Λ` has relative property (T), in every
universe of representations. -/
theorem relativePropertyT_of_relativePropertyT_groupVonNeumannAlgebra
    {B : StarSubalgebra ℂ (groupVonNeumannAlgebra Γ).toStarSubalgebra}
    (hΛB : ∀ h ∈ Λ,
      (⟨_, VonNeumannAlgebra.mem_carrier.mpr (leftRegular_mem_groupVonNeumannAlgebra h)⟩ :
        (groupVonNeumannAlgebra Γ).toStarSubalgebra) ∈ B)
    (hB : (groupVonNeumannAlgebra Γ).RelativePropertyT
      (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap B) :
    Λ.RelativePropertyT.{u} := by
  refine relativePropertyT_of_forall_tendstoUniformlyOn fun ι l φ hφ hφ1 hlim ↦ ?_
  -- The Fourier multipliers of the `φ i` converge to the identity uniformly on the unit ball
  -- of `B`.
  have hu := hB.tendstoUniformlyOn (fun i ↦ groupVonNeumannFourierMultiplier (hφ i))
    (fun i _ hω ↦ isNormalFunctional_comp_groupVonNeumannFourierMultiplier (hφ i) hω)
    (fun i ↦ groupVonNeumannFourierMultiplier_one_le (hφ1 i).le)
    (fun i _ ha ↦ by
      simpa only [PositiveTracialFunctional.toPositiveLinearMap_apply,
        groupVonNeumannPositiveTracialFunctional_apply] using
        groupVonNeumannTrace_groupVonNeumannFourierMultiplier_le (hφ := hφ i) (hφ1 i).le ha)
    (tendsto_toGNS_groupVonNeumannFourierMultiplier hφ hlim)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi h hh
  -- The multiplier moves the unit vector `[u_h]` by `‖φ i h - 1‖`.
  set u : (groupVonNeumannAlgebra Γ).toStarSubalgebra :=
    ⟨_, VonNeumannAlgebra.mem_carrier.mpr (leftRegular_mem_groupVonNeumannAlgebra h)⟩
  have hnorm : ‖u‖ ≤ 1 := by
    rw [AddSubgroupClass.coe_norm]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      simp [u, Measure.norm_leftRegular_apply]
  have hunit := (groupVonNeumannGNSHilbertBasis Γ).orthonormal.1 h
  rw [groupVonNeumannGNSHilbertBasis_apply] at hunit
  have hdist := hi u ⟨hΛB h hh, hnorm⟩
  rw [groupVonNeumannFourierMultiplier_leftRegular, map_smul, dist_eq_norm] at hdist
  calc dist 1 (φ i h)
      = ‖(1 - φ i h) •
          (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS u‖ := by
        rw [norm_smul, PositiveLinearMap.toGNS_apply, hunit, mul_one, dist_eq_norm]
    _ < ε := by rwa [sub_smul, one_smul]

/-- **Relative property (T) from rigidity of `L(Λ) ⊆ L(Γ)`.** If the von Neumann subalgebra `L(Λ)`
of a subgroup `Λ` is relatively rigid in `L(Γ)` for the canonical trace, then `Λ` has relative
property (T) in `Γ`, in every universe of representations (one direction of Anantharaman–Popa,
Proposition 14.2.7). -/
theorem relativePropertyT_of_relativePropertyT_range_vonNeumannInclusion
    (hΛ : (groupVonNeumannAlgebra Γ).RelativePropertyT
      (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap
      Λ.vonNeumannInclusion.range) :
    Λ.RelativePropertyT.{u} :=
  relativePropertyT_of_relativePropertyT_groupVonNeumannAlgebra (fun h hh ↦ by
    rw [← SetLike.mem_coe, StarAlgHom.coe_range]
    exact ⟨⟨_, VonNeumannAlgebra.mem_carrier.mpr (leftRegular_mem_vonNeumannSubalgebra hh)⟩,
      Subtype.ext (Λ.coe_vonNeumannInclusion _)⟩) hΛ

/-- **Property (T) of `Γ` from property (T) of `L(Γ)`.** If the group von Neumann algebra `L(Γ)`
has property (T) for the canonical trace, then `Γ` has property (T), in every universe of
representations. -/
theorem relativePropertyT_top_of_relativePropertyT_top_groupVonNeumannAlgebra
    (hΓ : (groupVonNeumannAlgebra Γ).RelativePropertyT
      (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap ⊤) :
    (⊤ : Subgroup Γ).RelativePropertyT.{u} :=
  relativePropertyT_of_relativePropertyT_groupVonNeumannAlgebra
    (fun _ _ ↦ StarSubalgebra.mem_top) hΓ

end Subgroup

namespace TauCeti

/-- The von Neumann algebra `L(ℤ)` of the integers does not have property (T) for its canonical
trace. -/
theorem not_relativePropertyT_top_groupVonNeumannAlgebra_multiplicative_int :
    ¬ (groupVonNeumannAlgebra (Multiplicative ℤ)).RelativePropertyT
      (groupVonNeumannPositiveTracialFunctional (Multiplicative ℤ)).toPositiveLinearMap ⊤ :=
  fun h ↦ Subgroup.not_relativePropertyT_top_multiplicative_int.{0}
    (Subgroup.relativePropertyT_top_of_relativePropertyT_top_groupVonNeumannAlgebra h)

end TauCeti
