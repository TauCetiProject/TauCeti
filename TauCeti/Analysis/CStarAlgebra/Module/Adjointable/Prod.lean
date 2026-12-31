/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Pi
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary

/-!
# Coordinate inclusions of the direct sum of two Hilbert C⋆-modules

The direct sum of two Hilbert C⋆-modules `E` and `F` over `A` is Mathlib's `C⋆ᵐᵒᵈ(A, E × F)`, with
inner product `⟪x, y⟫_A = ⟪x.1, y.1⟫_A + ⟪x.2, y.2⟫_A`. The inclusions
`TauCeti.AdjointableMap.inl A E F` and `TauCeti.AdjointableMap.inr A E F` of the two summands are
adjointable, with adjoints the coordinate projections. They are isometries with orthogonal ranges,
and their range projections sum to the identity.

The unitary `TauCeti.CStarModuleUnitary.prodPiFinTwo` identifies the two-factor sum with the
finite direct sum indexed by `Fin 2`. It takes the two coordinate inclusions to the inclusions
at `0` and `1`.

## Main declarations

* `TauCeti.AdjointableMap.inl`, `TauCeti.AdjointableMap.inr`: the inclusions of the summands.
* `TauCeti.AdjointableMap.adjoint_inl_apply`, `TauCeti.AdjointableMap.adjoint_inr_apply`: their
  adjoints are the coordinate projections.
* `TauCeti.AdjointableMap.norm_inl`, `TauCeti.AdjointableMap.norm_inr`: they preserve norms.
* `TauCeti.AdjointableMap.inl_comp_adjoint_add_inr_comp_adjoint`: the range projections of the
  inclusions sum to the identity.
* `TauCeti.CStarModuleUnitary.prodPiFinTwo`: the module unitary between the two-factor direct sum
  and the finite direct sum over `Fin 2`.
* `TauCeti.CStarModuleUnitary.prodPiFinTwo_apply_zero`,
  `TauCeti.CStarModuleUnitary.prodPiFinTwo_apply_one`: it is the identity on coordinates.
* `TauCeti.CStarModuleUnitary.toAdjointableMap_prodPiFinTwo_comp_inl`,
  `TauCeti.CStarModuleUnitary.toAdjointableMap_prodPiFinTwo_comp_inr`: it carries the inclusions of
  the two summands to the inclusions of the summands at `0` and `1`.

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

namespace TauCeti.CStarModuleUnitary

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (E : Fin 2 → Type*) [∀ i, NormedAddCommGroup (E i)]

section Module

variable [∀ i, Module ℂ (E i)] [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

/-- The two-factor direct sum `C⋆ᵐᵒᵈ(A, E 0 × E 1)` is unitarily equivalent to the finite direct
sum `C⋆ᵐᵒᵈ(A, Π i, E i)` over `Fin 2`, by the identity on coordinates. -/
noncomputable def prodPiFinTwo :
    CStarModuleUnitary A C⋆ᵐᵒᵈ(A, E 0 × E 1) C⋆ᵐᵒᵈ(A, Π i, E i) :=
  ofSurjective
    (fun z ↦ (equiv A (Π i, E i)).symm ((piFinTwoEquiv E).symm (equiv A (E 0 × E 1) z)))
    ((equiv A (Π i, E i)).symm.surjective.comp <|
      (piFinTwoEquiv E).symm.surjective.comp (equiv A (E 0 × E 1)).surjective)
    fun x y ↦ by simp [pi_inner, prod_inner, Fin.sum_univ_two]

variable {A E}

@[simp] theorem prodPiFinTwo_apply_zero (z : C⋆ᵐᵒᵈ(A, E 0 × E 1)) :
    prodPiFinTwo A E z 0 = z.1 := by
  simp [prodPiFinTwo]

@[simp] theorem prodPiFinTwo_apply_one (z : C⋆ᵐᵒᵈ(A, E 0 × E 1)) :
    prodPiFinTwo A E z 1 = z.2 := by
  simp [prodPiFinTwo]

@[simp] theorem prodPiFinTwo_symm_apply (w : C⋆ᵐᵒᵈ(A, Π i, E i)) :
    (prodPiFinTwo A E).symm w = (equiv A (E 0 × E 1)).symm (w 0, w 1) := by
  rw [symm_apply_eq]
  ext i
  fin_cases i <;> simp

end Module

section NormedSpace

variable {A E} [∀ i, NormedSpace ℂ (E i)] [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

/-- The unitary `prodPiFinTwo` carries the inclusion of the first summand to the inclusion of the
summand at `0`. -/
@[simp] theorem toAdjointableMap_prodPiFinTwo_comp_inl :
    (prodPiFinTwo A E).toAdjointableMap.comp (AdjointableMap.inl A (E 0) (E 1)) =
      AdjointableMap.single A E 0 := by
  ext x i
  fin_cases i <;> simp [AdjointableMap.single_apply_apply]

/-- The unitary `prodPiFinTwo` carries the inclusion of the second summand to the inclusion of the
summand at `1`. -/
@[simp] theorem toAdjointableMap_prodPiFinTwo_comp_inr :
    (prodPiFinTwo A E).toAdjointableMap.comp (AdjointableMap.inr A (E 0) (E 1)) =
      AdjointableMap.single A E 1 := by
  ext x i
  fin_cases i <;> simp [AdjointableMap.single_apply_apply]

end NormedSpace

end TauCeti.CStarModuleUnitary
