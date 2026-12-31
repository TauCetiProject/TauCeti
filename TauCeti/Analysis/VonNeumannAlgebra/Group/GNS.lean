/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Group.Basic

/-!
# The canonical Hilbert basis of `L²(L(Γ), τ)`

The GNS Hilbert space `L²(L(Γ), τ)` of the canonical trace `τ` on the group von Neumann algebra has
the classes `[u_g]` of the left regular unitaries as a Hilbert basis
(`TauCeti.groupVonNeumannGNSHilbertBasis`). The coordinates of the class `[x]` of `x ∈ L(Γ)` in
this basis are the Fourier coefficients of `x`
(`TauCeti.groupVonNeumannGNSHilbertBasis_repr_toGNS`): the GNS space is identified with `ℓ²(Γ)`
through `[x] ↦ x δ₁`. Operators on `L²(L(Γ), τ)` that act diagonally in this basis, such as the
`L²` implementers of Fourier multipliers, are thereby diagonal operators.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §1.3 and §7.1.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace TauCeti

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableMul Γ] [MeasurableSingletonClass Γ]

/-- The norm of the GNS class of `x ∈ L(Γ)` for the canonical trace is the norm of `x δ₁`. -/
theorem norm_toGNS_groupVonNeumannPositiveTracialFunctional
    (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) :
    ‖(groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS x‖ =
      ‖(x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ))
        (L2.countHilbertBasis ℂ Γ 1)‖ := by
  have h := (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.norm_toGNS_sq x
  rw [PositiveTracialFunctional.toPositiveLinearMap_apply,
    groupVonNeumannPositiveTracialFunctional_apply, groupVonNeumannTrace_star_mul,
    inner_self_eq_norm_sq_to_K] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (Complex.ofReal_injective (by simpa using h))

/-- The GNS class of `x ∈ L(Γ)` is the unconditional sum of its Fourier coefficients times the
classes of the left regular unitaries. -/
theorem hasSum_groupVonNeumannCoeff_smul_toGNS (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) :
    HasSum (fun g : Γ ↦ groupVonNeumannCoeff
        (x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) g •
        (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS
          ⟨_, leftRegular_mem_groupVonNeumannAlgebra g⟩)
      ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS x) := by
  set τ := (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap
  set u : Γ → (groupVonNeumannAlgebra Γ).toStarSubalgebra := fun g ↦
    ⟨_, leftRegular_mem_groupVonNeumannAlgebra g⟩
  set c := groupVonNeumannCoeff
    (x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ))
  -- The distance from a partial sum is the `ℓ²` distance of the corresponding vectors at `δ₁`.
  have hdist (s : Finset Γ) :
      ‖τ.toGNS x - ∑ g ∈ s, c g • τ.toGNS (u g)‖ =
        ‖(x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ))
          (L2.countHilbertBasis ℂ Γ 1) - ∑ g ∈ s, c g • L2.countHilbertBasis ℂ Γ g‖ := by
    have h := norm_toGNS_groupVonNeumannPositiveTracialFunctional (x - ∑ g ∈ s, c g • u g)
    simp only [map_sub, map_sum, map_smul] at h
    rw [h]
    push_cast
    simp [u, Measure.leftRegular_countHilbertBasis]
  have h := (hasSum_groupVonNeumannCoeff
    (x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)))
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine h.congr fun s ↦ ?_
  rw [norm_sub_rev, ← hdist, norm_sub_rev]

variable (Γ) in
/-- The **canonical Hilbert basis of `L²(L(Γ), τ)`**: the GNS classes of the left regular
unitaries `u_g` for the canonical trace `τ`. -/
def groupVonNeumannGNSHilbertBasis :
    HilbertBasis Γ ℂ (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.GNS :=
  HilbertBasis.mk (v := fun g ↦
      (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS
        ⟨_, leftRegular_mem_groupVonNeumannAlgebra g⟩) (by
    classical
    rw [orthonormal_iff_ite]
    intro g h
    rw [PositiveLinearMap.inner_toGNS, PositiveTracialFunctional.toPositiveLinearMap_apply,
      groupVonNeumannPositiveTracialFunctional_apply, groupVonNeumannTrace_star_mul]
    simp only [Measure.leftRegular_countHilbertBasis, mul_one]
    exact orthonormal_iff_ite.mp (L2.countHilbertBasis ℂ Γ).orthonormal g h) (by
    set S := Submodule.span ℂ (Set.range fun g ↦
      (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS
        ⟨_, leftRegular_mem_groupVonNeumannAlgebra g⟩)
    -- Every GNS class is a limit of finite sums in the span, and the GNS classes are dense.
    have hmem (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) :
        (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS x ∈
          S.topologicalClosure :=
      S.isClosed_topologicalClosure.mem_of_tendsto (hasSum_groupVonNeumannCoeff_smul_toGNS x)
        (Eventually.of_forall fun s ↦ S.le_topologicalClosure
          (Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)))
    intro v _
    rw [← SetLike.mem_coe, ← (S.isClosed_topologicalClosure.closure_eq)]
    exact closure_mono (Set.range_subset_iff.2 hmem)
      ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.denseRange_toGNS v))

/-- The canonical Hilbert basis of `L²(L(Γ), τ)` consists of the classes of the left regular
unitaries. -/
@[simp]
theorem groupVonNeumannGNSHilbertBasis_apply (g : Γ) :
    groupVonNeumannGNSHilbertBasis Γ g =
      (groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS
        ⟨_, leftRegular_mem_groupVonNeumannAlgebra g⟩ := by
  simp only [groupVonNeumannGNSHilbertBasis, HilbertBasis.coe_mk]

/-- The coordinates of the GNS class of `x ∈ L(Γ)` in the canonical Hilbert basis are the Fourier
coefficients of `x`. -/
-- Not a simp lemma: `toGNS_apply` already rewrites algebra classes to completion embeddings.
theorem groupVonNeumannGNSHilbertBasis_repr_toGNS
    (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) (g : Γ) :
    (groupVonNeumannGNSHilbertBasis Γ).repr
        ((groupVonNeumannPositiveTracialFunctional Γ).toPositiveLinearMap.toGNS x) g =
      groupVonNeumannCoeff
        (x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) g := by
  rw [HilbertBasis.repr_apply_apply, groupVonNeumannGNSHilbertBasis_apply,
    PositiveLinearMap.inner_toGNS, PositiveTracialFunctional.toPositiveLinearMap_apply,
    groupVonNeumannPositiveTracialFunctional_apply, groupVonNeumannTrace_star_mul,
    groupVonNeumannCoeff_def]
  simp [Measure.leftRegular_countHilbertBasis]

end TauCeti
