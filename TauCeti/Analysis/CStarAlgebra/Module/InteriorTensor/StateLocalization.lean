/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.InducedRepresentation
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# Localization of a Hilbert C⋆-module at a positive functional

For a positive functional `ω` of a C⋆-algebra `A` and a right Hilbert `A`-module `E`, the
localization of `E` at `ω` is the completion of `E` modulo `{x | ω ⟨x, x⟩ = 0}` for the inner
product `ω ⟨x, y⟩`. It is the Hilbert space induced from the GNS representation of `ω`: the map
`x ↦ x ⊗ ξ_ω`, with `ξ_ω` the cyclic vector
`PositiveContinuousLinearMap.gnsNonUnitalVector`, extends to a unitary onto `E ⊗_A H_ω`. No unit
and no normalization of `ω` are needed; for a unital `A`, `ξ_ω` is the class of the unit
(`PositiveContinuousLinearMap.gnsNonUnitalVector_eq_gnsVector`).

## Main declarations

* `TauCeti.StateLocalization ω E`: the localization of `E` at `ω`, a Hilbert space.
* `TauCeti.StateLocalization.mk ω`: the localization map `E →L[ℂ] StateLocalization ω E`, with
  `inner_mk_mk`, `mk_eq_zero_iff` and `denseRange_mk`.
* `TauCeti.StateLocalization.equivInteriorTensorProduct ω E`: the unitary
  `StateLocalization ω E ≅ E ⊗_A H_ω`, `[x] ↦ x ⊗ ξ_ω`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 9.
* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 3.
-/

public section

open MulOpposite UniformSpace
open scoped ComplexOrder InnerProductSpace WithCStarModule

namespace TauCeti

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

namespace StateLocalization

/-- A copy of the Hilbert `A`-module `E`, to carry the semi-inner product `ω ⟨x, y⟩`. -/
@[expose] def Pre (_ω : A →P[ℂ] ℂ) (E : Type*) : Type _ := E

variable (ω : A →P[ℂ] ℂ)

instance : AddCommGroup (Pre ω E) := inferInstanceAs (AddCommGroup E)

instance : Module ℂ (Pre ω E) := inferInstanceAs (Module ℂ E)

variable (E) in
/-- The linear equivalence from `E` to its copy `Pre ω E`. -/
def toPre : E ≃ₗ[ℂ] Pre ω E := LinearEquiv.refl ℂ E

/-- The semi-inner product `ω ⟨x, y⟩` on `Pre ω E`. -/
@[instance_reducible]
noncomputable def preCore : PreInnerProductSpace.Core ℂ (Pre ω E) where
  inner x y := ω (unop (inner Aᵐᵒᵖ ((toPre E ω).symm x) ((toPre E ω).symm y)))
  conj_inner_symm x y := by
    rw [starRingEnd_apply, ← map_star, ← unop_star, CStarModule.star_inner]
  re_inner_nonneg x :=
    (RCLike.nonneg_iff.mp (map_nonneg ω (unop_nonneg.mpr CStarModule.inner_self_nonneg))).1
  add_left x y z := by simp [CStarModule.inner_add_left]
  smul_left x y r := by simp [CStarModule.inner_smul_left_complex]

noncomputable instance : SeminormedAddCommGroup (Pre ω E) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preCore ω)

noncomputable instance : InnerProductSpace ℂ (Pre ω E) := InnerProductSpace.ofCore (preCore ω)

@[simp] theorem inner_toPre (x y : E) :
    ⟪toPre E ω x, toPre E ω y⟫_ℂ = ω (unop (inner Aᵐᵒᵖ x y)) :=
  (rfl)

theorem norm_toPre_le (x : E) : ‖toPre E ω x‖ ≤ Real.sqrt ‖(ω : A →L[ℂ] ℂ)‖ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_toPre, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  calc RCLike.re (ω (unop (inner Aᵐᵒᵖ x x)))
      ≤ ‖ω (unop (inner Aᵐᵒᵖ x x))‖ := RCLike.re_le_norm _
    _ ≤ ‖(ω : A →L[ℂ] ℂ)‖ * ‖unop (inner Aᵐᵒᵖ x x)‖ := (ω : A →L[ℂ] ℂ).le_opNorm _
    _ = ‖(ω : A →L[ℂ] ℂ)‖ * ‖x‖ ^ 2 := by rw [norm_unop, ← CStarModule.norm_sq_eq Aᵐᵒᵖ]

end StateLocalization

/-- **The localization of a right Hilbert `A`-module at a positive functional** `ω`: the
completion of `E` modulo the vectors with `ω ⟨x, x⟩ = 0` for the inner product `ω ⟨x, y⟩`. -/
abbrev StateLocalization (ω : A →P[ℂ] ℂ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] : Type _ :=
  Completion (StateLocalization.Pre ω E)

namespace StateLocalization

variable (ω : A →P[ℂ] ℂ)

/-- The localization map `x ↦ [x]`. -/
noncomputable def mk : E →L[ℂ] StateLocalization ω E :=
  Completion.toComplL.comp <| (toPre E ω).toLinearMap.mkContinuous
    (Real.sqrt ‖(ω : A →L[ℂ] ℂ)‖) (norm_toPre_le ω)

theorem mk_apply (x : E) : mk ω x = (toPre E ω x : StateLocalization ω E) := by
  simp [mk]

/-- `⟨[x], [y]⟩ = ω ⟨x, y⟩`. -/
@[simp] theorem inner_mk_mk (x y : E) :
    ⟪mk ω x, mk ω y⟫_ℂ = ω (unop (inner Aᵐᵒᵖ x y)) := by
  rw [mk_apply, mk_apply, Completion.inner_coe, inner_toPre]

/-- The class of `x` vanishes exactly when `ω ⟨x, x⟩ = 0`. -/
theorem mk_eq_zero_iff (x : E) : mk ω x = 0 ↔ ω (unop (inner Aᵐᵒᵖ x x)) = 0 :=
  (inner_self_eq_zero (𝕜 := ℂ)).symm.trans (by rw [inner_mk_mk])

/-- The classes of the elements of `E` are dense in the localization. -/
theorem denseRange_mk : DenseRange (mk ω (E := E)) := by
  rw [show ⇑(mk ω (E := E)) = ((↑) : Pre ω E → StateLocalization ω E) ∘ toPre E ω from
    funext (mk_apply ω)]
  exact Completion.denseRange_coe.comp (toPre E ω).surjective.denseRange
    (Completion.continuous_coe _)

/-- The GNS representation of `ω` as a left action on the GNS space by adjointable operators. -/
local notation "π_ω" =>
  NonUnitalStarAlgHom.toAdjointableAction
    (PositiveLinearMap.gnsNonUnitalStarAlgHom (PositiveContinuousLinearMap.toPositiveLinearMap ω))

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
/-- `x ↦ x ⊗ ξ_ω` on `Pre ω E`, an isometry. -/
private noncomputable def preTensor :
    Pre ω E →ₗᵢ[ℂ] InteriorTensorProduct E π_ω :=
  LinearMap.isometryOfInner
    { toFun := fun x ↦ InteriorTensorProduct.tmul E π_ω ((toPre E ω).symm x) ω.gnsNonUnitalVector
      map_add' := fun x y ↦ by rw [map_add, InteriorTensorProduct.add_tmul]
      map_smul' := fun c x ↦ by
        rw [map_smul, RingHom.id_apply, InteriorTensorProduct.smul_tmul'] }
    fun x y ↦ inner_tmul_gnsNonUnitalVector ω _ _

private theorem preTensor_toPre (x : E) :
    preTensor E ω (toPre E ω x) = InteriorTensorProduct.tmul E π_ω x ω.gnsNonUnitalVector :=
  (rfl)

variable (E) in
private theorem surjective_fromCompletion_preTensor :
    Function.Surjective (preTensor E ω).fromCompletion := by
  set i := (preTensor E ω).fromCompletion with hi
  have hcoe (x : E) : i (mk ω x) =
      InteriorTensorProduct.tmul E π_ω x ω.gnsNonUnitalVector := by
    rw [hi, mk_apply, LinearIsometry.fromCompletion_apply_coe, preTensor_toPre]
  have hclosed : IsClosed (Set.range i) := i.isometry.isClosedEmbedding.isClosed_range
  have htmul (x : E) (v : ω.toPositiveLinearMap.GNS) :
      InteriorTensorProduct.tmul E π_ω x v ∈ LinearMap.range i.toLinearMap := by
    refine ω.toPositiveLinearMap.denseRange_toGNS.induction_on v
      (hclosed.preimage (by fun_prop)) fun a ↦ ?_
    exact ⟨mk ω (op a • x), (hcoe _).trans (tmul_toGNS ω x a).symm⟩
  have htop : LinearMap.range i.toLinearMap = ⊤ := by
    refine eq_top_iff.2 ((InteriorTensorProduct.topologicalClosure_span_range_tmul E _).ge.trans
      (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hclosed))
    rintro _ ⟨⟨x, v⟩, rfl⟩
    exact htmul x v
  exact LinearMap.range_eq_top.1 htop

variable (E) in
/-- **State localization is induction from the GNS representation**: the unitary
`StateLocalization ω E ≅ E ⊗_A H_ω`, `[x] ↦ x ⊗ ξ_ω`. -/
noncomputable def equivInteriorTensorProduct :
    StateLocalization ω E ≃ₗᵢ[ℂ] InteriorTensorProduct E π_ω :=
  LinearIsometryEquiv.ofSurjective (preTensor E ω).fromCompletion
    (surjective_fromCompletion_preTensor E ω)

@[simp] theorem equivInteriorTensorProduct_mk (x : E) :
    equivInteriorTensorProduct E ω (mk ω x) =
      InteriorTensorProduct.tmul E π_ω x ω.gnsNonUnitalVector := by
  rw [equivInteriorTensorProduct, LinearIsometryEquiv.coe_ofSurjective, mk_apply,
    LinearIsometry.fromCompletion_apply_coe, preTensor_toPre]

@[simp] theorem equivInteriorTensorProduct_symm_tmul (x : E) :
    (equivInteriorTensorProduct E ω).symm
        (InteriorTensorProduct.tmul E π_ω x ω.gnsNonUnitalVector) = mk ω x :=
  (equivInteriorTensorProduct E ω).symm_apply_eq.2 (equivInteriorTensorProduct_mk ω x).symm

end StateLocalization

end TauCeti
