/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.WithConv
public import TauCeti.RepresentationTheory.Compact.Convolution
public import TauCeti.RepresentationTheory.Continuous.Representative
import TauCeti.MeasureTheory.Group.Convolution.Basic
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# The convolution algebra of representative functions on a compact group

Let `G` be a compact group with probability Haar measure. The representative functions `𝓡(G)`, the
span of the matrix coefficients of the finite-dimensional continuous representations of `G`, are
closed under convolution

`(a * b) x = ∫ z, a z * b (z⁻¹ * x)`.

This file makes them into a nonunital algebra `TauCeti.CompactHeckeAlgebra 𝕜 G`. Multiplying by Haar
measure turns its elements into the distributions on `G` that are finite under both translations,
and for a maximal compact subgroup `K` of a real reductive group `R(K)` is the compact factor of the
archimedean Hecke algebra; neither of these is formalized here.

It is a type of its own, through Mathlib's `WithConv`, because `𝓡(G)` already carries the pointwise
product (`TauCeti.representativeStarSubalgebra`).

## Main definitions

* `TauCeti.CompactHeckeAlgebra 𝕜 G`: the representative functions, with convolution as product.
* `TauCeti.CompactHeckeAlgebra.toContinuousMap`: the underlying continuous function, linearly.

## Main statements

* `TauCeti.convolutionCLM_toLp_mem_representativeSubmodule`: `k * f` lies in `𝓡(G)` for every
  continuous `k` and every `f` in `𝓡(G)`.
* `TauCeti.CompactHeckeAlgebra.mul_apply`: the product is convolution.
* `TauCeti.CompactHeckeAlgebra.commute_of_forall_conj`: class functions are central.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33.1
  (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

open MeasureTheory

namespace TauCeti

variable (𝕜 G : Type*) [RCLike 𝕜] [Group G] [TopologicalSpace G]

/-- The **Hecke algebra `R(G)` of a compact group**: the representative functions on `G`, with
convolution for probability Haar measure as multiplication
(`TauCeti.CompactHeckeAlgebra.mul_apply`). It is a nonunital `𝕜`-algebra. The vector space
structure is that of `𝓡(G)`, through `WithConv.linearEquiv`. -/
abbrev CompactHeckeAlgebra := WithConv (representativeSubmodule 𝕜 G)

namespace CompactHeckeAlgebra

open WithConv

variable {𝕜 G}

/-- A shortcut to the additive group structure of `WithConv`. For a group `G` that is not compact,
unification does not find it through `C(G, 𝕜)`. -/
instance : AddCommGroup (CompactHeckeAlgebra 𝕜 G) := inferInstance

variable (𝕜 G) in
/-- The underlying continuous function of an element of the Hecke algebra, as a linear map. -/
def toContinuousMap : CompactHeckeAlgebra 𝕜 G →ₗ[𝕜] C(G, 𝕜) :=
  (representativeSubmodule 𝕜 G).subtype ∘ₗ (WithConv.linearEquiv 𝕜 _).toLinearMap

@[simp]
theorem coe_ofConv (a : CompactHeckeAlgebra 𝕜 G) :
    (a.ofConv : C(G, 𝕜)) = toContinuousMap 𝕜 G a :=
  (rfl)

@[simp]
theorem toContinuousMap_toConv (f : representativeSubmodule 𝕜 G) :
    toContinuousMap 𝕜 G (toConv f) = f :=
  (rfl)

theorem toContinuousMap_injective : Function.Injective (toContinuousMap 𝕜 G) :=
  (representativeSubmodule 𝕜 G).injective_subtype.comp ofConv_injective

theorem toContinuousMap_mem (a : CompactHeckeAlgebra 𝕜 G) :
    toContinuousMap 𝕜 G a ∈ representativeSubmodule 𝕜 G := by
  rw [← coe_ofConv]
  exact a.ofConv.property

instance : FunLike (CompactHeckeAlgebra 𝕜 G) G 𝕜 where
  coe a := toContinuousMap 𝕜 G a
  coe_injective := DFunLike.coe_injective.comp toContinuousMap_injective

-- `simp↓`, so that `toContinuousMap 𝕜 G (a * b) x` simplifies to `(a * b) x` before
-- `toContinuousMap_mul` can rewrite the inner term.
@[simp↓]
theorem coe_toContinuousMap (a : CompactHeckeAlgebra 𝕜 G) : ⇑(toContinuousMap 𝕜 G a) = a :=
  (rfl)

/-- Elements of the Hecke algebra with the same values are equal. -/
@[ext]
theorem ext {a b : CompactHeckeAlgebra 𝕜 G} (h : ∀ x, a x = b x) : a = b :=
  DFunLike.ext _ _ h

@[simp]
theorem toConv_apply (f : representativeSubmodule 𝕜 G) (x : G) :
    toConv f x = (f : C(G, 𝕜)) x :=
  (rfl)

/-! The operations are pointwise. Mathlib's generic `FunLike` lemmas, such as `add_apply` and
`FunLike.coe_sum`, then evaluate them. -/

instance : IsZeroApply (CompactHeckeAlgebra 𝕜 G) where
instance : IsAddApply (CompactHeckeAlgebra 𝕜 G) where
instance : IsNegApply (CompactHeckeAlgebra 𝕜 G) where
instance : IsSubApply (CompactHeckeAlgebra 𝕜 G) where
instance : IsSMulApply ℕ (CompactHeckeAlgebra 𝕜 G) where
instance : IsSMulApply ℤ (CompactHeckeAlgebra 𝕜 G) where
instance : IsSMulApply 𝕜 (CompactHeckeAlgebra 𝕜 G) where

/-! ### Convolution -/

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **The representative ring absorbs convolution on the left**: `k * f` lies in `𝓡(G)` for every
continuous `k` and every `f` in `𝓡(G)`. -/
theorem _root_.TauCeti.convolutionCLM_toLp_mem_representativeSubmodule (k : C(G, 𝕜)) {f : C(G, 𝕜)}
    (hf : f ∈ representativeSubmodule 𝕜 G) :
    convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) 𝕜 f) ∈ representativeSubmodule 𝕜 G := by
  obtain ⟨n, π, hπ, hu, v, w, rfl⟩ :=
    isRepresentative_iff_exists_isUnitary.1 (mem_representativeSubmodule_iff.1 hf)
  rw [ContRepresentation.convolutionCLM_toLp_matrixCoeff hπ hu]
  exact matrixCoeff_mem_representativeSubmodule π hπ _ _

/-- The product of the Hecke algebra is convolution for probability Haar measure. -/
noncomputable instance : Mul (CompactHeckeAlgebra 𝕜 G) where
  mul a b := toConv ⟨convolutionCLM (toContinuousMap 𝕜 G a)
    (ContinuousMap.toLp 2 (haarProb G) 𝕜 (toContinuousMap 𝕜 G b)),
    convolutionCLM_toLp_mem_representativeSubmodule _ b.toContinuousMap_mem⟩

/-- The product of the Hecke algebra as an instance of the convolution operators on `L²(G)`. -/
@[simp]
theorem toContinuousMap_mul (a b : CompactHeckeAlgebra 𝕜 G) :
    toContinuousMap 𝕜 G (a * b) = convolutionCLM (toContinuousMap 𝕜 G a)
      (ContinuousMap.toLp 2 (haarProb G) 𝕜 (toContinuousMap 𝕜 G b)) :=
  (rfl)

/-- **The product is convolution**: `(a * b) x = ∫ z, a z * b (z⁻¹ * x)`. -/
theorem mul_apply (a b : CompactHeckeAlgebra 𝕜 G) (x : G) :
    (a * b) x = ∫ z, a z * b (z⁻¹ * x) ∂haarProb G := by
  rw [← coe_toContinuousMap, toContinuousMap_mul, convolutionCLM_toLp_apply]
  simp

noncomputable instance : NonUnitalRing (CompactHeckeAlgebra 𝕜 G) where
  left_distrib _ _ _ := toContinuousMap_injective <| by simp
  right_distrib _ _ _ := toContinuousMap_injective <| by simp
  zero_mul _ := toContinuousMap_injective <| by simp
  mul_zero _ := toContinuousMap_injective <| by simp
  mul_assoc a b c := by
    ext x
    simpa only [mul_apply, mconvolution_def, ContinuousLinearMap.mul_apply', coe_toContinuousMap]
      using mconvolution_assoc_apply_of_hasCompactSupport (μ := haarProb G) (ν := haarProb G)
        (toContinuousMap 𝕜 G a).continuous (.of_compactSpace _)
        (toContinuousMap 𝕜 G b).continuous (.of_compactSpace _)
        (toContinuousMap 𝕜 G c).continuous x

instance : IsScalarTower 𝕜 (CompactHeckeAlgebra 𝕜 G) (CompactHeckeAlgebra 𝕜 G) where
  smul_assoc _ _ _ := toContinuousMap_injective <| by simp

instance : SMulCommClass 𝕜 (CompactHeckeAlgebra 𝕜 G) (CompactHeckeAlgebra 𝕜 G) where
  smul_comm _ _ _ := toContinuousMap_injective <| by simp

/-- **Class functions are central** in the Hecke algebra. -/
theorem commute_of_forall_conj {a : CompactHeckeAlgebra 𝕜 G}
    (ha : ∀ g h : G, a (h * g * h⁻¹) = a g) (b : CompactHeckeAlgebra 𝕜 G) : Commute a b := by
  have ha' (g h : G) : toContinuousMap 𝕜 G a (h * g * h⁻¹) = toContinuousMap 𝕜 G a g := by
    simpa only [coe_toContinuousMap] using ha g h
  refine toContinuousMap_injective ?_
  rw [toContinuousMap_mul, toContinuousMap_mul, convolutionCLM_toLp_comm_of_forall_conj ha']

end CompactHeckeAlgebra

end TauCeti
