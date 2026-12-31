/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional
import TauCeti.Algebra.Order.Module.PositiveLinearMap
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Matrix
import TauCeti.Analysis.InnerProductSpace.Positive.VectorFunctional
import TauCeti.Analysis.VonNeumannAlgebra.Basic

/-!
# Normal states on concrete von Neumann algebras

A *normal state* on a concrete von Neumann algebra `M : VonNeumannAlgebra H` is a positive,
normalized, normal complex-linear functional on `M.toStarSubalgebra`, bundled as
`VonNeumannAlgebra.NormalState M`. It stores a `PositiveLinearMap` together with normalization
at `1` and `VonNeumannAlgebra.IsNormalFunctional` (also exposed for the public linear-map
accessor via `VonNeumannAlgebra.NormalState.isNormal_toLinearMap`).

This module also provides:

* `VonNeumannAlgebra.NormalState.ofUnitVector`: the vector state `x ↦ ⟪ξ, x ξ⟫_ℂ` for a unit
  vector `ξ`, reusing `ContinuousLinearMap.innerPositiveLinearMap`;
* `VonNeumannAlgebra.NormalState.maximallyMixed`: the maximally mixed state
  `(Fintype.card ι)⁻¹ ∑ i, ⟪eᵢ, · eᵢ⟫_ℂ` on a von Neumann algebra acting on `EuclideanSpace ℂ ι`,
  built as the normalized trace of `CompletelyPositiveMap.compression`.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras I*,
  Academic Press, 1983.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 2002.
-/

public section

open Filter Topology
open scoped InnerProductSpace ComplexOrder

universe u

namespace VonNeumannAlgebra

/-- A normal state on a concrete von Neumann algebra `M`: a positive, normalized, normal
complex-linear functional on `M.toStarSubalgebra`. -/
structure NormalState {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) where
  /-- The underlying positive linear functional on `M`. -/
  toPositiveLinearMap : M.toStarSubalgebra →ₚ[ℂ] ℂ
  /-- Normalization: the identity operator has expectation `1`. -/
  map_one' : toPositiveLinearMap 1 = 1
  /-- Normality: preserves limits of strongly convergent monotone nets. -/
  isNormal : M.IsNormalFunctional toPositiveLinearMap.toLinearMap

namespace NormalState

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

instance : FunLike M.NormalState M.toStarSubalgebra ℂ where
  coe ω := ω.toPositiveLinearMap
  coe_injective ω₁ ω₂ h := by
    cases ω₁
    cases ω₂
    congr
    exact PositiveLinearMap.ext (congrFun h)

instance : LinearMapClass M.NormalState ℂ M.toStarSubalgebra ℂ where
  map_add ω := map_add ω.toPositiveLinearMap
  map_smulₛₗ ω := ω.toPositiveLinearMap.toLinearMap.map_smul'

instance : OrderHomClass M.NormalState M.toStarSubalgebra ℂ where
  map_rel ω _ _ h := OrderHomClass.mono ω.toPositiveLinearMap h

/-- The underlying complex-linear functional of a normal state. -/
def toLinearMap (ω : M.NormalState) : M.toStarSubalgebra →ₗ[ℂ] ℂ :=
  ω.toPositiveLinearMap.toLinearMap

@[simp]
theorem toPositiveLinearMap_apply (ω : M.NormalState) (x : M.toStarSubalgebra) :
    ω.toPositiveLinearMap x = ω x :=
  (rfl)

@[simp]
theorem toLinearMap_apply (ω : M.NormalState) (x : M.toStarSubalgebra) :
    ω.toLinearMap x = ω x :=
  (rfl)

/-- The underlying complex-linear functional `ω.toLinearMap` is normal. -/
theorem isNormal_toLinearMap (ω : M.NormalState) : M.IsNormalFunctional ω.toLinearMap :=
  ω.isNormal

@[ext]
theorem ext {ω₁ ω₂ : M.NormalState} (h : ∀ x : M.toStarSubalgebra, ω₁ x = ω₂ x) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

@[simp]
theorem map_one (ω : M.NormalState) : ω 1 = 1 :=
  ω.map_one'

theorem map_re_nonneg (ω : M.NormalState) {x : M.toStarSubalgebra} (hx : 0 ≤ x) :
    0 ≤ (ω x).re :=
  (Complex.nonneg_iff.1 (ω.toPositiveLinearMap.map_nonneg hx)).1

theorem map_im_eq_zero (ω : M.NormalState) {x : M.toStarSubalgebra} (hx : 0 ≤ x) :
    (ω x).im = 0 :=
  (Complex.nonneg_iff.1 (ω.toPositiveLinearMap.map_nonneg hx)).2.symm

/-- The vector normal state `x ↦ ⟪ξ, x ξ⟫_ℂ` associated with a unit vector `ξ`. -/
noncomputable def ofUnitVector (M : VonNeumannAlgebra H) (ξ : H) (hξ : ‖ξ‖ = 1) :
    M.NormalState where
  toPositiveLinearMap :=
    (ContinuousLinearMap.innerPositiveLinearMap ℂ ξ).comp
      (PositiveLinearMap.ofClass (R := ℂ) M.toStarSubalgebra.subtype)
  map_one' := by
    rw [PositiveLinearMap.comp_apply, PositiveLinearMap.coe_toLinearMap,
      PositiveLinearMap.coe_toLinearMap, PositiveLinearMap.coe_ofClass,
      StarSubalgebra.subtype_apply, OneMemClass.coe_one,
      ContinuousLinearMap.innerPositiveLinearMap_one, hξ]
    norm_num
  isNormal := by
    have hlin :
        ((ContinuousLinearMap.innerPositiveLinearMap ℂ ξ).comp
          (PositiveLinearMap.ofClass (R := ℂ) M.toStarSubalgebra.subtype)).toLinearMap =
          M.innerLinearMap ξ ξ := by
      ext x
      rw [PositiveLinearMap.coe_toLinearMap, PositiveLinearMap.comp_apply,
        PositiveLinearMap.coe_toLinearMap, PositiveLinearMap.coe_toLinearMap,
        PositiveLinearMap.coe_ofClass, StarSubalgebra.subtype_apply,
        ContinuousLinearMap.innerPositiveLinearMap_apply, innerLinearMap_apply]
    rw [hlin]
    exact M.isNormalFunctional_innerLinearMap ξ ξ

@[simp]
theorem ofUnitVector_apply (M : VonNeumannAlgebra H) (ξ : H) (hξ : ‖ξ‖ = 1)
    (x : M.toStarSubalgebra) :
    ofUnitVector M ξ hξ x = ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ := by
  rw [← toPositiveLinearMap_apply]
  dsimp only [ofUnitVector]
  rw [PositiveLinearMap.comp_apply, PositiveLinearMap.coe_toLinearMap,
    PositiveLinearMap.coe_toLinearMap, PositiveLinearMap.coe_ofClass,
    StarSubalgebra.subtype_apply, ContinuousLinearMap.innerPositiveLinearMap_apply]

private noncomputable def maximallyMixedMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : VonNeumannAlgebra (EuclideanSpace ℂ ι)) :
    M.toStarSubalgebra →ₚ[ℂ] ℂ :=
  (CStarMatrix.normalizedTrace.toPositiveLinearMap.comp
    (CompletelyPositiveMap.compression
      (fun i : ι ↦ EuclideanSpace.single i (1 : ℂ))).toPositiveLinearMap).comp
    (PositiveLinearMap.ofClass (R := ℂ) M.toStarSubalgebra.subtype)

private theorem maximallyMixedMap_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : VonNeumannAlgebra (EuclideanSpace ℂ ι))
    (x : M.toStarSubalgebra) :
    maximallyMixedMap M x =
      CStarMatrix.normalizedTrace
        (CompletelyPositiveMap.compression
          (fun i : ι ↦ EuclideanSpace.single i (1 : ℂ)) (x : _)) := by
  simp only [maximallyMixedMap, PositiveLinearMap.comp_apply, PositiveLinearMap.coe_ofClass,
    PositiveLinearMap.coe_toLinearMap, CompletelyPositiveMap.coe_toPositiveLinearMap,
    PositiveContinuousLinearMap.coe_toPositiveLinearMap, StarSubalgebra.subtype_apply]

/-- The maximally mixed normal state `(card ι)⁻¹ ∑ i, ⟪eᵢ, · eᵢ⟫_ℂ` on a concrete von Neumann
algebra acting on `EuclideanSpace ℂ ι`, realized as the normalized trace of the compression to
the coordinate basis. -/
noncomputable def maximallyMixed {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : VonNeumannAlgebra (EuclideanSpace ℂ ι)) : M.NormalState where
  toPositiveLinearMap :=
    letI := Classical.decEq ι
    maximallyMixedMap M
  map_one' := by
    let := Classical.decEq ι
    rw [maximallyMixedMap_apply, OneMemClass.coe_one,
      CompletelyPositiveMap.compression_map_one EuclideanSpace.orthonormal_single,
      CStarMatrix.normalizedTrace_one]
  isNormal := by
    let := Classical.decEq ι
    rw [isNormalFunctional_def]
    intro κ _ _ _ x y hmono hlim
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦
      (M.isNormalFunctional_innerLinearMap
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)).tendsto hmono hlim
    simpa only [PositiveLinearMap.coe_toLinearMap, maximallyMixedMap_apply,
      CompletelyPositiveMap.normalizedTrace_compression, innerLinearMap_apply] using
      hsum.const_mul (Fintype.card ι : ℂ)⁻¹

@[simp]
theorem maximallyMixed_apply {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (M : VonNeumannAlgebra (EuclideanSpace ℂ ι)) (x : M.toStarSubalgebra) :
    maximallyMixed M x =
      (Fintype.card ι : ℂ)⁻¹ *
        ∑ i : ι, ⟪EuclideanSpace.single i (1 : ℂ),
          (x : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
            (EuclideanSpace.single i 1)⟫_ℂ := by
  have hsingle (i : ι) :
      @EuclideanSpace.single ι ℂ _ (Classical.decEq ι) i 1 = EuclideanSpace.single i 1 :=
    congrArg (fun d ↦ @EuclideanSpace.single ι ℂ _ d i 1) (Subsingleton.elim _ _)
  let := Classical.decEq ι
  rw [← toPositiveLinearMap_apply]
  dsimp only [maximallyMixed]
  rw [maximallyMixedMap_apply, CompletelyPositiveMap.normalizedTrace_compression]
  simp_rw [hsingle]

end NormalState

end VonNeumannAlgebra
