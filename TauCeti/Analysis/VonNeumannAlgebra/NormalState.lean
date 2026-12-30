/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.VonNeumannAlgebra.Lattice
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional
import TauCeti.Analysis.InnerProductSpace.Positive.VectorFunctional

/-!
# Normal states on bounded operators

A *normal state* on the bounded operators `B(H)` of a complex Hilbert space `H` is a positive,
normalized, normal complex-linear functional on `(⊤ : VonNeumannAlgebra H).toStarSubalgebra`,
bundled as `TauCeti.NormalState H`. It stores a `PositiveLinearMap` together with normalization
at `1` and `VonNeumannAlgebra.IsNormalFunctional`.

This module also provides:

* `TauCeti.NormalState.ofUnitVector`: the vector state `x ↦ ⟪ξ, x ξ⟫_ℂ` for a unit vector `ξ`,
  reusing `ContinuousLinearMap.innerPositiveLinearMap`;
* `TauCeti.NormalState.maximallyMixed`: the maximally mixed state
  `(Fintype.card ι)⁻¹ ∑ i, ⟪eᵢ, · eᵢ⟫_ℂ` on `EuclideanSpace ℂ ι`.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras I*,
  Academic Press, 1983.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 2002.
-/

public section

open Filter Topology
open scoped InnerProductSpace ComplexOrder

universe u

namespace TauCeti

/-- A normal state on the bounded operators `B(H)`: a positive, normalized, normal complex-linear
functional on `(⊤ : VonNeumannAlgebra H).toStarSubalgebra`. -/
structure NormalState (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The underlying positive linear functional on `B(H)`. -/
  toPositiveLinearMap : (⊤ : VonNeumannAlgebra H).toStarSubalgebra →ₚ[ℂ] ℂ
  /-- Normalization: the identity operator has expectation `1`. -/
  map_one' : toPositiveLinearMap 1 = 1
  /-- Normality: preserves limits of strongly convergent monotone nets. -/
  isNormal : (⊤ : VonNeumannAlgebra H).IsNormalFunctional toPositiveLinearMap.toLinearMap

namespace NormalState

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance : FunLike (NormalState H) (⊤ : VonNeumannAlgebra H).toStarSubalgebra ℂ where
  coe ω := ω.toPositiveLinearMap
  coe_injective ω₁ ω₂ h := by
    cases ω₁
    cases ω₂
    congr
    exact PositiveLinearMap.ext (congrFun h)

instance : LinearMapClass (NormalState H) ℂ (⊤ : VonNeumannAlgebra H).toStarSubalgebra ℂ where
  map_add ω := map_add ω.toPositiveLinearMap
  map_smulₛₗ ω := ω.toPositiveLinearMap.toLinearMap.map_smul'

instance : OrderHomClass (NormalState H) (⊤ : VonNeumannAlgebra H).toStarSubalgebra ℂ where
  map_rel ω _ _ h := OrderHomClass.mono ω.toPositiveLinearMap h

/-- The underlying complex-linear functional of a normal state. -/
def toLinearMap (ω : NormalState H) : (⊤ : VonNeumannAlgebra H).toStarSubalgebra →ₗ[ℂ] ℂ :=
  ω.toPositiveLinearMap.toLinearMap

@[simp]
theorem toPositiveLinearMap_apply (ω : NormalState H)
    (x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra) :
    ω.toPositiveLinearMap x = ω x :=
  (rfl)

@[simp]
theorem toLinearMap_apply (ω : NormalState H)
    (x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra) :
    ω.toLinearMap x = ω x :=
  (rfl)

@[ext]
theorem ext {ω₁ ω₂ : NormalState H}
    (h : ∀ x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra, ω₁ x = ω₂ x) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

@[simp]
theorem map_one (ω : NormalState H) : ω 1 = 1 :=
  ω.map_one'

theorem map_re_nonneg (ω : NormalState H) {x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra}
    (hx : 0 ≤ x) : 0 ≤ (ω x).re :=
  (Complex.nonneg_iff.1 (ω.toPositiveLinearMap.map_nonneg hx)).1

theorem map_im_eq_zero (ω : NormalState H) {x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra}
    (hx : 0 ≤ x) : (ω x).im = 0 :=
  (Complex.nonneg_iff.1 (ω.toPositiveLinearMap.map_nonneg hx)).2.symm

private theorem innerLinearMap_nonneg (ξ : H) {x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra}
    (hx : 0 ≤ x) :
    0 ≤ (⊤ : VonNeumannAlgebra H).innerLinearMap ξ ξ x := by
  rw [VonNeumannAlgebra.innerLinearMap_apply, ← ContinuousLinearMap.innerPositiveLinearMap_apply]
  exact PositiveLinearMap.map_nonneg _ hx

/-- The vector normal state `x ↦ ⟪ξ, x ξ⟫_ℂ` associated with a unit vector `ξ`. -/
noncomputable def ofUnitVector (ξ : H) (hξ : ‖ξ‖ = 1) : NormalState H where
  toPositiveLinearMap := PositiveLinearMap.mk₀ ((⊤ : VonNeumannAlgebra H).innerLinearMap ξ ξ)
    fun _ hx ↦ innerLinearMap_nonneg ξ hx
  map_one' := by
    rw [show (PositiveLinearMap.mk₀ ((⊤ : VonNeumannAlgebra H).innerLinearMap ξ ξ) _) 1 =
      (⊤ : VonNeumannAlgebra H).innerLinearMap ξ ξ 1 from rfl,
      VonNeumannAlgebra.innerLinearMap_apply,
      show ((1 : (⊤ : VonNeumannAlgebra H).toStarSubalgebra) : H →L[ℂ] H) = 1 from rfl,
      ← ContinuousLinearMap.innerPositiveLinearMap_apply,
      ContinuousLinearMap.innerPositiveLinearMap_one, hξ]
    norm_num
  isNormal := VonNeumannAlgebra.isNormalFunctional_innerLinearMap ⊤ ξ ξ

@[simp]
theorem ofUnitVector_apply (ξ : H) (hξ : ‖ξ‖ = 1)
    (x : (⊤ : VonNeumannAlgebra H).toStarSubalgebra) :
    ofUnitVector ξ hξ x = ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ :=
  VonNeumannAlgebra.innerLinearMap_apply ⊤ ξ ξ x

private noncomputable def maximallyMixedLinearMap {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ ι)).toStarSubalgebra →ₗ[ℂ] ℂ :=
  (Fintype.card ι : ℂ)⁻¹ •
    ∑ i : ι, (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ ι)).innerLinearMap
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

private theorem maximallyMixedLinearMap_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ ι)).toStarSubalgebra) :
    maximallyMixedLinearMap x =
      (Fintype.card ι : ℂ)⁻¹ *
        ∑ i : ι, ⟪EuclideanSpace.single i (1 : ℂ),
          (x : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
            (EuclideanSpace.single i 1)⟫_ℂ := by
  simp only [maximallyMixedLinearMap, LinearMap.smul_apply, LinearMap.sum_apply,
    VonNeumannAlgebra.innerLinearMap_apply, smul_eq_mul]

/-- The maximally mixed normal state `(card ι)⁻¹ ∑ i, ⟪eᵢ, · eᵢ⟫_ℂ` on `EuclideanSpace ℂ ι`. -/
noncomputable def maximallyMixed {ι : Type*} [Fintype ι] [Nonempty ι] :
    NormalState (EuclideanSpace ℂ ι) where
  toPositiveLinearMap :=
    letI := Classical.decEq ι
    PositiveLinearMap.mk₀ maximallyMixedLinearMap fun x hx ↦ by
      rw [maximallyMixedLinearMap_apply]
      exact mul_nonneg (by simp) (Finset.sum_nonneg fun i _ ↦ by
        simpa [VonNeumannAlgebra.innerLinearMap_apply] using innerLinearMap_nonneg _ hx)
  map_one' := by
    let := Classical.decEq ι
    refine (rfl : _ = maximallyMixedLinearMap (ι := ι) 1).trans ?_
    rw [maximallyMixedLinearMap_apply]
    have hsum :
        (∑ i : ι, ⟪EuclideanSpace.single i (1 : ℂ),
          ((1 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ ι)).toStarSubalgebra) :
            EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
            (EuclideanSpace.single i 1)⟫_ℂ) = (Fintype.card ι : ℂ) := by
      simp
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  isNormal := by
    let := Classical.decEq ι
    rw [VonNeumannAlgebra.isNormalFunctional_def]
    intro κ _ _ _ x y hmono hlim
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦
      (VonNeumannAlgebra.isNormalFunctional_innerLinearMap
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ ι))
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)).tendsto hmono hlim
    simpa only [PositiveLinearMap.mk₀, maximallyMixedLinearMap, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul] using hsum.const_mul (Fintype.card ι : ℂ)⁻¹

@[simp]
theorem maximallyMixed_apply {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ ι)).toStarSubalgebra) :
    maximallyMixed x =
      (Fintype.card ι : ℂ)⁻¹ *
        ∑ i : ι, ⟪EuclideanSpace.single i (1 : ℂ),
          (x : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
            (EuclideanSpace.single i 1)⟫_ℂ := by
  have hsingle (i : ι) :
      @EuclideanSpace.single ι ℂ _ (Classical.decEq ι) i 1 = EuclideanSpace.single i 1 :=
    congrArg (fun d ↦ @EuclideanSpace.single ι ℂ _ d i 1) (Subsingleton.elim _ _)
  let := Classical.decEq ι
  have hdef : maximallyMixed x = maximallyMixedLinearMap x := rfl
  rw [hdef, maximallyMixedLinearMap_apply]
  simp_rw [hsingle]

end NormalState

end TauCeti
