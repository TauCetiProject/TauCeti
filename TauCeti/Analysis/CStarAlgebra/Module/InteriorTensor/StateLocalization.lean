/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.InducedRepresentation
public import TauCeti.Analysis.CStarAlgebra.Module.StateLocalization
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# State localization as an induced Hilbert space

For a positive functional `ω` of a C⋆-algebra `A` and a right Hilbert `A`-module `E`, the
localization `TauCeti.StateLocalization ω E` of `E` at `ω` is the Hilbert space induced from the
GNS representation of `ω`: the map `x ↦ x ⊗ ξ_ω`, with `ξ_ω` the cyclic vector
`PositiveContinuousLinearMap.gnsNonUnitalVector`, extends to a unitary onto `E ⊗_A H_ω`. No unit
and no normalization of `ω` are needed; for a unital `A`, `ξ_ω` is the class of the unit
(`PositiveContinuousLinearMap.gnsNonUnitalVector_eq_gnsVector`).

## Main declarations

* `PositiveContinuousLinearMap.inner_tmul_gnsNonUnitalVector`,
  `PositiveContinuousLinearMap.denseRange_tmulRight_gnsNonUnitalVector`: the vectors `x ⊗ ξ_ω`
  have inner products `ω ⟨x, y⟩` and are dense in `E ⊗_A H_ω`.
* `TauCeti.StateLocalization.equivInteriorTensorProduct ω E`: the unitary
  `StateLocalization ω E ≅ E ⊗_A H_ω`, `[x] ↦ x ⊗ ξ_ω`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 9.
* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 3.
-/

public section

open MulOpposite TauCeti
open scoped ComplexOrder InnerProductSpace WithCStarModule

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] (ω : A →P[ℂ] ℂ)

/-- The GNS representation of `ω` as a left action on the GNS space by adjointable operators. -/
local notation "π_ω" =>
  NonUnitalStarAlgHom.toAdjointableAction
    (PositiveLinearMap.gnsNonUnitalStarAlgHom (PositiveContinuousLinearMap.toPositiveLinearMap ω))

namespace PositiveContinuousLinearMap

/-- `⟨x ⊗ ξ_ω, y ⊗ ξ_ω⟩ = ω ⟨x, y⟩`. -/
theorem inner_tmul_gnsNonUnitalVector (x y : E) :
    ⟪InteriorTensorProduct.tmul E π_ω x ω.gnsNonUnitalVector,
        InteriorTensorProduct.tmul E π_ω y ω.gnsNonUnitalVector⟫_ℂ =
      ω (unop (inner Aᵐᵒᵖ x y)) := by
  refine (InteriorTensorProduct.inner_tmul_tmul _ _ _ _).trans ?_
  rw [NonUnitalStarAlgHom.toAdjointableAction_apply_apply,
    ω.gnsNonUnitalStarAlgHom_apply_gnsNonUnitalVector]
  exact ω.inner_gnsNonUnitalVector_coe _

/-- `x a ⊗ ξ_ω = x ⊗ [a]`. -/
theorem tmul_toGNS (x : E) (a : A) :
    InteriorTensorProduct.tmul E π_ω x (ω.toPositiveLinearMap.toGNS a) =
      InteriorTensorProduct.tmul E π_ω (op a • x) ω.gnsNonUnitalVector := by
  rw [InteriorTensorProduct.op_smul_tmul,
    NonUnitalStarAlgHom.toAdjointableAction_apply_apply,
    ω.gnsNonUnitalStarAlgHom_apply_gnsNonUnitalVector, PositiveLinearMap.toGNS_apply]

variable (E) in
/-- The vectors `x ⊗ ξ_ω` are dense in `E ⊗_A H_ω`. -/
theorem denseRange_tmulRight_gnsNonUnitalVector :
    DenseRange (InteriorTensorProduct.tmulRight E π_ω ω.gnsNonUnitalVector) := by
  set T := InteriorTensorProduct.tmulRight E π_ω ω.gnsNonUnitalVector
  set R := LinearMap.range (T : E →ₗ[ℂ] InteriorTensorProduct E π_ω)
  have htop : R.topologicalClosure = ⊤ := by
    refine InteriorTensorProduct.eq_top_of_tmul_mem R.isClosed_topologicalClosure fun x v ↦ ?_
    refine ω.toPositiveLinearMap.denseRange_toGNS.induction_on v
      (R.isClosed_topologicalClosure.preimage (by fun_prop)) fun a ↦ ?_
    exact R.le_topologicalClosure
      ⟨op a • x, (InteriorTensorProduct.tmulRight_apply _ _).trans (tmul_toGNS ω x a).symm⟩
  have h := Submodule.dense_iff_topologicalClosure_eq_top.2 htop
  rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at h

end PositiveContinuousLinearMap

namespace TauCeti.StateLocalization

/-- `‖x ⊗ ξ_ω‖ = ‖[x]‖`. -/
theorem norm_tmul_gnsNonUnitalVector (x : E) :
    ‖InteriorTensorProduct.tmul E π_ω x ω.gnsNonUnitalVector‖ = ‖mk ω x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (mk ω x),
    ω.inner_tmul_gnsNonUnitalVector, inner_mk_mk]

variable (E) in
/-- **State localization is induction from the GNS representation**: the unitary
`StateLocalization ω E ≅ E ⊗_A H_ω`, `[x] ↦ x ⊗ ξ_ω`. -/
noncomputable def equivInteriorTensorProduct :
    StateLocalization ω E ≃ₗᵢ[ℂ] InteriorTensorProduct E π_ω :=
  (LinearEquiv.refl ℂ E).extendOfIsometry (mk ω).toLinearMap
    (InteriorTensorProduct.tmulRight E π_ω ω.gnsNonUnitalVector).toLinearMap (denseRange_mk ω)
    (ω.denseRange_tmulRight_gnsNonUnitalVector E) fun x ↦
      (congrArg norm (InteriorTensorProduct.tmulRight_apply x _)).trans
        (norm_tmul_gnsNonUnitalVector ω x)

@[simp] theorem equivInteriorTensorProduct_mk (x : E) :
    equivInteriorTensorProduct E ω (mk ω x) =
      InteriorTensorProduct.tmul E π_ω x ω.gnsNonUnitalVector := by
  rw [← InteriorTensorProduct.tmulRight_apply]
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ x

@[simp] theorem equivInteriorTensorProduct_symm_tmul (x : E) :
    (equivInteriorTensorProduct E ω).symm
        (InteriorTensorProduct.tmul E π_ω x ω.gnsNonUnitalVector) = mk ω x :=
  (equivInteriorTensorProduct E ω).symm_apply_eq.2 (equivInteriorTensorProduct_mk ω x).symm

end TauCeti.StateLocalization
