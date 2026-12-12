/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable
import TauCeti.Analysis.CStarAlgebra.Module.Synonym

/-!
# Coordinate inclusions of finite direct sums of Hilbert C⋆-modules

The finite direct sum of a family `E` of Hilbert C⋆-modules over `A` is Mathlib's
`C⋆ᵐᵒᵈ(A, Π i, E i)`, with inner product `⟪x, y⟫_A = ∑ i, ⟪x i, y i⟫_A`. The inclusion
`TauCeti.AdjointableMap.single A E i` of the `i`-th summand, `x ↦ Pi.single i x`, is adjointable,
and its adjoint is the `i`-th coordinate projection `y ↦ y i`, because
`⟪Pi.single i x, y⟫_A = ⟪x, y i⟫_A` (`WithCStarModule.inner_single_left`).

The inclusions are isometries with mutually orthogonal ranges, and the range projections
`single i ∘ (single i)*` sum to the identity. These are the relations exhibiting
`C⋆ᵐᵒᵈ(A, Π i, E i)` as an orthogonal sum in the C*-category of Hilbert C⋆-modules; see
`TauCeti.Analysis.CStarAlgebra.Module.Category.Biproduct`.

## Main declarations

* `TauCeti.AdjointableMap.single`: the inclusion of a summand as an adjointable map.
* `TauCeti.AdjointableMap.adjoint_single_apply`: its adjoint is the coordinate projection.
* `TauCeti.AdjointableMap.adjoint_single_comp_single` and
  `TauCeti.AdjointableMap.adjoint_single_comp_single_of_ne`: the inclusions are isometries with
  mutually orthogonal ranges.
* `TauCeti.AdjointableMap.sum_single_comp_adjoint_single`: the range projections of the
  inclusions sum to the identity.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

open WithCStarModule
open scoped WithCStarModule

namespace TauCeti.AdjointableMap

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

/-- The inclusion `x ↦ Pi.single i x` of the `i`-th summand into the finite direct sum
`C⋆ᵐᵒᵈ(A, Π i, E i)`, as an adjointable map. Its adjoint is the `i`-th coordinate projection
(`TauCeti.AdjointableMap.adjoint_single_apply`). -/
noncomputable def single (i : ι) : AdjointableMap A (E i) C⋆ᵐᵒᵈ(A, Π i, E i) where
  toContinuousLinearMap :=
    (equivL ℂ (A := A)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.single ℂ E i
  adjoint' := ContinuousLinearMap.proj i ∘L (equivL ℂ (A := A)).toContinuousLinearMap
  inner_map_eq' x y := inner_single_left y x

variable {A E}

/-- The inclusion of a summand sends `x` to `Pi.single i x`. -/
@[simp] theorem single_apply (i : ι) (x : E i) :
    single A E i x = (equiv A (Π i, E i)).symm (Pi.single i x) := (rfl)

/-- The coordinates of the inclusion of `x` in the `i`-th summand. -/
theorem single_apply_apply (i j : ι) (x : E i) : single A E i x j = Pi.single i x j := (rfl)

/-- The adjoint of the inclusion of the `i`-th summand is the `i`-th coordinate projection. -/
@[simp] theorem adjoint_single_apply (i : ι) (y : C⋆ᵐᵒᵈ(A, Π i, E i)) :
    (single A E i).adjoint y = y i :=
  adjoint_mk_apply ..

/-- The inclusion of a summand is an isometry: its adjoint is a left inverse. -/
@[simp] theorem adjoint_single_comp_single (i : ι) :
    (single A E i).adjoint.comp (single A E i) = AdjointableMap.id A (E i) := by
  ext x
  simp

/-- The inclusions of distinct summands have orthogonal ranges. -/
theorem adjoint_single_comp_single_of_ne {i j : ι} (h : i ≠ j) :
    (single A E j).adjoint.comp (single A E i) = 0 := by
  ext x
  simp [Pi.single_eq_of_ne' h]

/-- The range projections of the inclusions of the summands sum to the identity. -/
theorem sum_single_comp_adjoint_single :
    ∑ i, (single A E i).comp (single A E i).adjoint = AdjointableMap.id A C⋆ᵐᵒᵈ(A, Π i, E i) := by
  ext y j
  simpa [WithCStarModule.sum_apply] using Fintype.sum_pi_single j (equiv A (Π i, E i) y)

end TauCeti.AdjointableMap
