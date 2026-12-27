/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable
import TauCeti.Analysis.CStarAlgebra.Module.Unitary

/-!
# Coordinate inclusions of the direct sum of two Hilbert C⋆-modules

The direct sum of two Hilbert C⋆-modules `E` and `F` over `A` is Mathlib's `C⋆ᵐᵒᵈ(A, E × F)`, with
inner product `⟪x, y⟫_A = ⟪x.1, y.1⟫_A + ⟪x.2, y.2⟫_A`. The inclusions
`TauCeti.AdjointableMap.inl A E F` and `TauCeti.AdjointableMap.inr A E F` of the two summands are
adjointable, with adjoints the coordinate projections. They are isometries with orthogonal ranges,
and their range projections sum to the identity.

This is the two-factor companion of `TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Pi`.

## Main declarations

* `TauCeti.AdjointableMap.inl`, `TauCeti.AdjointableMap.inr`: the inclusions of the summands.
* `TauCeti.AdjointableMap.adjoint_inl_apply`, `TauCeti.AdjointableMap.adjoint_inr_apply`: their
  adjoints are the coordinate projections.
* `TauCeti.AdjointableMap.norm_inl`, `TauCeti.AdjointableMap.norm_inr`: they preserve norms.
* `TauCeti.AdjointableMap.inl_comp_adjoint_add_inr_comp_adjoint`: the range projections of the
  inclusions sum to the identity.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

open WithCStarModule
open scoped WithCStarModule

namespace TauCeti.AdjointableMap

variable (A E F : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- The inclusion `x ↦ (x, 0)` of the first summand into `C⋆ᵐᵒᵈ(A, E × F)`, as an adjointable
map. Its adjoint is the first projection (`TauCeti.AdjointableMap.adjoint_inl_apply`). -/
noncomputable def inl : AdjointableMap A E C⋆ᵐᵒᵈ(A, E × F) where
  toContinuousLinearMap :=
    (equivL ℂ (A := A)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℂ E F
  adjoint' := ContinuousLinearMap.fst ℂ E F ∘L (equivL ℂ (A := A)).toContinuousLinearMap
  inner_map_eq' x y := by simp [prod_inner]

/-- The inclusion `y ↦ (0, y)` of the second summand into `C⋆ᵐᵒᵈ(A, E × F)`, as an adjointable
map. Its adjoint is the second projection (`TauCeti.AdjointableMap.adjoint_inr_apply`). -/
noncomputable def inr : AdjointableMap A F C⋆ᵐᵒᵈ(A, E × F) where
  toContinuousLinearMap :=
    (equivL ℂ (A := A)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℂ E F
  adjoint' := ContinuousLinearMap.snd ℂ E F ∘L (equivL ℂ (A := A)).toContinuousLinearMap
  inner_map_eq' x y := by simp [prod_inner]

variable {A E F}

@[simp] theorem inl_apply (x : E) : inl A E F x = (equiv A (E × F)).symm (x, 0) := (rfl)

@[simp] theorem inr_apply (y : F) : inr A E F y = (equiv A (E × F)).symm (0, y) := (rfl)

/-- The adjoint of the inclusion of the first summand is the first projection. -/
@[simp] theorem adjoint_inl_apply (z : C⋆ᵐᵒᵈ(A, E × F)) : (inl A E F).adjoint z = z.1 :=
  adjoint_mk_apply ..

/-- The adjoint of the inclusion of the second summand is the second projection. -/
@[simp] theorem adjoint_inr_apply (z : C⋆ᵐᵒᵈ(A, E × F)) : (inr A E F).adjoint z = z.2 :=
  adjoint_mk_apply ..

/-- The inclusion of the first summand is an isometry: its adjoint is a left inverse. -/
@[simp] theorem adjoint_inl_comp_inl : (inl A E F).adjoint.comp (inl A E F) = .id A E := by
  ext x
  simp

/-- The inclusion of the second summand is an isometry: its adjoint is a left inverse. -/
@[simp] theorem adjoint_inr_comp_inr : (inr A E F).adjoint.comp (inr A E F) = .id A F := by
  ext y
  simp

/-- The two summands are orthogonal. -/
@[simp] theorem adjoint_inr_comp_inl : (inr A E F).adjoint.comp (inl A E F) = 0 := by
  ext x
  simp

/-- The two summands are orthogonal. -/
@[simp] theorem adjoint_inl_comp_inr : (inl A E F).adjoint.comp (inr A E F) = 0 := by
  ext y
  simp

/-- The inclusion of the first summand preserves norms. -/
theorem norm_inl (x : E) : ‖inl A E F x‖ = ‖x‖ :=
  norm_map_of_adjoint_comp_self_eq_id adjoint_inl_comp_inl x

/-- The inclusion of the second summand preserves norms. -/
theorem norm_inr (y : F) : ‖inr A E F y‖ = ‖y‖ :=
  norm_map_of_adjoint_comp_self_eq_id adjoint_inr_comp_inr y

/-- Every vector of the direct sum is the sum of its included coordinates. -/
theorem inl_fst_add_inr_snd (z : C⋆ᵐᵒᵈ(A, E × F)) : inl A E F z.1 + inr A E F z.2 = z :=
  (equiv A (E × F)).injective <| Prod.ext (by simp) (by simp)

/-- The range projections of the two inclusions sum to the identity. -/
theorem inl_comp_adjoint_add_inr_comp_adjoint :
    (inl A E F).comp (inl A E F).adjoint + (inr A E F).comp (inr A E F).adjoint =
      .id A C⋆ᵐᵒᵈ(A, E × F) :=
  ext fun z ↦ by simpa using inl_fst_add_inr_snd z

end TauCeti.AdjointableMap
