/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product
public import TauCeti.Analysis.CStarAlgebra.Module.Action
public import TauCeti.Analysis.CStarAlgebra.Module.Completion
public import TauCeti.Analysis.CStarAlgebra.Module.Gram
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Analysis.CStarAlgebra.Module.TensorInner
import TauCeti.Analysis.CStarAlgebra.TensorProduct.Order
import TauCeti.Topology.Algebra.Module.Span
import TauCeti.Topology.DenseRange

/-!
# The external tensor product of Hilbert C⋆-modules

Let `E` be a right Hilbert `B`-module and `E'` a right Hilbert `B'`-module. The external tensor
product `E ⊗ E'` is the completion of the algebraic tensor product `E ⊗[ℂ] E'` for
`⟨x ⊗ x', y ⊗ y'⟩ = ⟨x, y⟩ ⊗ ⟨x', y'⟩`, a right Hilbert module over the minimal tensor product
`B ⊗min B'` (Lance, Chapter 4).

## Main declarations

* `TauCeti.ExternalTensorProduct B B' E E'`: the external tensor product, a right Hilbert
  `B ⊗min B'`-module.
* `TauCeti.ExternalTensorProduct.ofTensor`, `tmul`: the algebraic and elementary tensors, with
  `inner_tmul_tmul`, `op_smul_tmul_tmul`, `norm_ofTensor` and `norm_tmul`.
* `TauCeti.ExternalTensorProduct.liftCLM`: the unique extension of a continuous semilinear
  map on `Pre`, preserving its operator norm by `norm_liftCLM`.
* `TauCeti.ExternalTensorProduct.topologicalClosure_span_image2_tmul`, `induction_on`, `ext`:
  density of the elementary tensors.
* `TauCeti.ExternalTensorProduct.unitaryOfInner`: an inner-product-preserving linear map with
  dense range from `E ⊗[ℂ] E'` extends to a module unitary.

The algebraic wrapper `Pre`, the completion and the density and extensionality arguments adapt
`InteriorTensor.Pre` and `InteriorTensorProduct` from
`TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, II.7.4.
-/

public section

open MulOpposite UniformSpace
open scoped TensorProduct ComplexOrder

namespace TauCeti

namespace ExternalTensor

open CStarTensorProduct (opInclusion opInclusion_apply opInclusion_op_equiv denseRange_opInclusion)
open CStarModule (rightAction rightInner)

section Algebraic

variable (B B' E E' : Type*) [NonUnitalRing B] [StarRing B] [Module ℂ B] [PartialOrder B]
  [Norm Bᵐᵒᵖ] [NonUnitalRing B'] [StarRing B'] [Module ℂ B'] [PartialOrder B'] [Norm B'ᵐᵒᵖ]
  [AddCommGroup E] [Module ℂ E] [SMul Bᵐᵒᵖ E] [Norm E]
  [AddCommGroup E'] [Module ℂ E'] [SMul B'ᵐᵒᵖ E'] [Norm E']

section Action

variable [CStarModule Bᵐᵒᵖ E] [CStarModule B'ᵐᵒᵖ E'] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']

/-- The right action of `B ⊗[ℂ] B'` on `E ⊗[ℂ] E'`, `(x ⊗ x') (b ⊗ b') = x b ⊗ x' b'`. -/
noncomputable def tensorAction : B ⊗[ℂ] B' →ₗ[ℂ] E ⊗[ℂ] E' →ₗ[ℂ] E ⊗[ℂ] E' :=
  TensorProduct.map₂ (rightAction B E) (rightAction B' E')

@[simp]
theorem tensorAction_tmul_tmul (b : B) (b' : B') (x : E) (x' : E') :
    tensorAction B B' E E' (b ⊗ₜ b') (x ⊗ₜ x') = (op b • x) ⊗ₜ (op b' • x') := by
  simp [tensorAction]

end Action

section Inner

variable [StarModule ℂ B] [StarModule ℂ B']

section Semidef

variable [PosSemidefCStarModule Bᵐᵒᵖ E] [PosSemidefCStarModule B'ᵐᵒᵖ E']

/-- The `B ⊗[ℂ] B'`-valued form `⟨x ⊗ x', y ⊗ y'⟩ = ⟨x, y⟩ ⊗ ⟨x', y'⟩` on `E ⊗[ℂ] E'`. -/
noncomputable def innerTensor : E ⊗[ℂ] E' →ₗ⋆[ℂ] E ⊗[ℂ] E' →ₗ[ℂ] B ⊗[ℂ] B' :=
  TensorProduct.map₂ (rightInner B E) (rightInner B' E')

@[simp]
theorem innerTensor_tmul_tmul (x y : E) (x' y' : E') :
    innerTensor B B' E E' (x ⊗ₜ x') (y ⊗ₜ y') =
      unop (inner Bᵐᵒᵖ x y) ⊗ₜ unop (inner B'ᵐᵒᵖ x' y') := by
  simp [innerTensor]

@[simp]
theorem star_innerTensor (t t' : E ⊗[ℂ] E') :
    star (innerTensor B B' E E' t t') = innerTensor B B' E E' t' t := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, star_add, h₁, h₂]
  | tmul x x' =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, star_add, h₁, h₂]
    | tmul y y' => simp [← unop_star]

/-- The form `⟨t, t⟩` of `t = ∑ i, x i ⊗ y i` pairs the entries of the Gram matrices of `x` and
`y`. -/
theorem innerTensor_sum_tmul {n : Type*} [Fintype n] (x : n → E) (y : n → E') :
    innerTensor B B' E E' (∑ i, x i ⊗ₜ y i) (∑ i, x i ⊗ₜ y i) =
      ∑ i, ∑ j, CStarMatrix.gram B x i j ⊗ₜ CStarMatrix.gram B' y i j := by
  simp only [map_sum, LinearMap.sum_apply, innerTensor_tmul_tmul, CStarMatrix.gram_apply]
  exact Finset.sum_comm

end Semidef

variable [CStarModule Bᵐᵒᵖ E] [CStarModule B'ᵐᵒᵖ E'] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B'] in
theorem innerTensor_tensorAction_right (u : B ⊗[ℂ] B') (t t' : E ⊗[ℂ] E') :
    innerTensor B B' E E' t (tensorAction B B' E E' u t') = innerTensor B B' E E' t t' * u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add]
  | tmul b b' =>
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_mul]
    | tmul x x' =>
      induction t' using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_mul]
      | tmul y y' => simp [CStarModule.inner_smul_right]

end Inner

end Algebraic

/-- The algebraic external tensor product: `E ⊗[ℂ] E'`, wrapped so that it can carry the seminorm
and the coefficient action of the external tensor product. -/
structure Pre (B B' E E' : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup E']
    [Module ℂ E'] where
  /-- An element of `E ⊗[ℂ] E'` as an element of the algebraic external tensor product. -/
  ofTensor ::
  /-- The underlying element of `E ⊗[ℂ] E'`. -/
  toTensor : E ⊗[ℂ] E'

namespace Pre

section Module

variable (B B' E E' : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']

/-- `Pre B B' E E'` is a copy of `E ⊗[ℂ] E'`. -/
def equivTensor : Pre B B' E E' ≃ E ⊗[ℂ] E' where
  toFun := toTensor
  invFun := ofTensor
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instAddCommGroup : AddCommGroup (Pre B B' E E') :=
  (equivTensor B B' E E').addCommGroup

noncomputable instance instModule : Module ℂ (Pre B B' E E') :=
  (equivTensor B B' E E').addEquiv.module ℂ

/-- `Pre B B' E E'` is linearly equivalent to `E ⊗[ℂ] E'`. -/
noncomputable def linearEquivTensor : Pre B B' E E' ≃ₗ[ℂ] E ⊗[ℂ] E' :=
  (equivTensor B B' E E').addEquiv.linearEquiv ℂ

variable {B B' E E'}

@[ext] theorem ext {s t : Pre B B' E E'} (h : s.toTensor = t.toTensor) : s = t :=
  (equivTensor B B' E E').injective h

@[simp] theorem equivTensor_apply (t : Pre B B' E E') :
    equivTensor B B' E E' t = t.toTensor := (rfl)

@[simp] theorem equivTensor_symm_apply (t : E ⊗[ℂ] E') :
    (equivTensor B B' E E').symm t = ofTensor t := (rfl)

@[simp] theorem toTensor_ofTensor (t : E ⊗[ℂ] E') :
    (ofTensor t : Pre B B' E E').toTensor = t := (rfl)

@[simp] theorem ofTensor_toTensor (t : Pre B B' E E') : ofTensor t.toTensor = t := (rfl)

@[simp] theorem toTensor_zero : (0 : Pre B B' E E').toTensor = 0 := (rfl)

@[simp] theorem toTensor_neg (t : Pre B B' E E') : (-t).toTensor = -t.toTensor := (rfl)

@[simp] theorem toTensor_sub (s t : Pre B B' E E') :
    (s - t).toTensor = s.toTensor - t.toTensor := (rfl)

@[simp] theorem ofTensor_zero : (ofTensor 0 : Pre B B' E E') = 0 := (rfl)

@[simp] theorem ofTensor_add (s t : E ⊗[ℂ] E') :
    (ofTensor (s + t) : Pre B B' E E') = ofTensor s + ofTensor t := (rfl)

@[simp] theorem ofTensor_neg (t : E ⊗[ℂ] E') :
    (ofTensor (-t) : Pre B B' E E') = -ofTensor t := (rfl)

@[simp] theorem ofTensor_sub (s t : E ⊗[ℂ] E') :
    (ofTensor (s - t) : Pre B B' E E') = ofTensor s - ofTensor t := (rfl)

@[simp] theorem ofTensor_smul (c : ℂ) (t : E ⊗[ℂ] E') :
    (ofTensor (c • t) : Pre B B' E E') = c • ofTensor t := (rfl)

@[simp] theorem linearEquivTensor_apply (t : Pre B B' E E') :
    linearEquivTensor B B' E E' t = t.toTensor :=
  (rfl)

@[simp] theorem linearEquivTensor_symm_apply (t : E ⊗[ℂ] E') :
    (linearEquivTensor B B' E E').symm t = ofTensor t :=
  (rfl)

@[simp] theorem toTensor_add (t t' : Pre B B' E E') :
    (t + t').toTensor = t.toTensor + t'.toTensor :=
  (rfl)

@[simp] theorem toTensor_smul (c : ℂ) (t : Pre B B' E E') : (c • t).toTensor = c • t.toTensor :=
  (rfl)

end Module

variable {B B' E E' : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']

noncomputable instance instSMul :
    SMul (CStarTensorAlgebra (minCStarTensorNorm B B'))ᵐᵒᵖ (Pre B B' E E') :=
  ⟨fun u t => ofTensor (tensorAction B B' E E'
    ((CStarTensorAlgebra.equiv (minCStarTensorNorm B B')).symm (unop u)) t.toTensor)⟩

omit [StarOrderedRing B] [StarOrderedRing B'] in
@[simp] theorem toTensor_coeff_smul (u : (CStarTensorAlgebra (minCStarTensorNorm B B'))ᵐᵒᵖ)
    (t : Pre B B' E E') :
    (u • t).toTensor = tensorAction B B' E E'
      ((CStarTensorAlgebra.equiv (minCStarTensorNorm B B')).symm (unop u)) t.toTensor :=
  (rfl)

variable [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')]

variable (B B' E E') in
/-- The positive semidefinite `B ⊗min B'`-valued inner product on the algebraic external tensor
product. -/
noncomputable def core :
    PosSemidefCStarModule.CoreAlong (opInclusion (minCStarTensorNorm B B')) (Pre B B' E E') where
  inner t t' := op (CStarTensorProduct.of (minCStarTensorNorm B B')
    (innerTensor B B' E E' t.toTensor t'.toTensor))
  inner_add_right {x y z} := by
    simp only [toTensor_add, map_add, op_add]
  inner_self_nonneg {x} := by
    obtain ⟨n, u, v, hx⟩ := TensorProduct.exists_sum_tmul_eq x.toTensor
    rw [← unop_nonneg, unop_op, hx, innerTensor_sum_tmul]
    exact CStarTensorProduct.of_sum_tmul_nonneg _ (CStarMatrix.gram_nonneg u)
      (CStarMatrix.gram_nonneg v)
  inner_smul_right {u x y} := by
    rw [toTensor_coeff_smul, innerTensor_tensorAction_right, map_mul, op_mul, opInclusion_apply]
  inner_smul_right_complex {c x y} := by
    simp only [toTensor_smul, map_smul, op_smul]
  star_inner x y := by rw [← op_star, ← map_star, star_innerTensor]

noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (Pre B B' E E') :=
  (core B B' E E').toSeminormedAddCommGroup (denseRange_opInclusion (minCStarTensorNorm B B'))

noncomputable instance instNormedSpace : NormedSpace ℂ (Pre B B' E E') :=
  (core B B' E E').toNormedSpace (denseRange_opInclusion (minCStarTensorNorm B B'))

noncomputable instance instInner : Inner (MinTensorProduct B B')ᵐᵒᵖ (Pre B B' E E') :=
  (core B B' E E').toInner

instance instIsPosSemidefCStarModuleAlong :
    IsPosSemidefCStarModuleAlong (opInclusion (minCStarTensorNorm B B')) (Pre B B' E E') :=
  (core B B' E E').toIsPosSemidefCStarModuleAlong

@[simp] theorem inner_def (t t' : Pre B B' E E') :
    inner (MinTensorProduct B B')ᵐᵒᵖ t t' =
      op (CStarTensorProduct.of (minCStarTensorNorm B B')
        (innerTensor B B' E E' t.toTensor t'.toTensor)) :=
  (rfl)

noncomputable instance instSMulCompletion :
    SMul (MinTensorProduct B B')ᵐᵒᵖ (Completion (Pre B B' E E')) :=
  IsPosSemidefCStarModuleAlong.extSMul (Pre B B' E E')
    (denseRange_opInclusion (minCStarTensorNorm B B'))

noncomputable instance instCStarModuleCompletion :
    CStarModule (MinTensorProduct B B')ᵐᵒᵖ (Completion (Pre B B' E E')) :=
  IsPosSemidefCStarModuleAlong.cstarModuleOfDense (Pre B B' E E')
    (denseRange_opInclusion (minCStarTensorNorm B B'))

omit [StarOrderedRing B] [StarOrderedRing B'] [PartialOrder (MinTensorProduct B B')]
  [StarOrderedRing (MinTensorProduct B B')] in
/-- An algebraic tensor of coefficients acts on `ofTensor t` through `tensorAction`. -/
@[simp] theorem op_smul_ofTensor (u : B ⊗[ℂ] B') (t : E ⊗[ℂ] E') :
    op (CStarTensorAlgebra.equiv (minCStarTensorNorm B B') u) • (ofTensor t : Pre B B' E E') =
      ofTensor (tensorAction B B' E E' u t) := by
  apply Pre.ext
  rw [toTensor_coeff_smul, unop_op, StarAlgEquiv.symm_apply_apply, toTensor_ofTensor,
    toTensor_ofTensor]

private theorem op_smul_coe (u : B ⊗[ℂ] B') (t : Pre B B' E E') :
    op (CStarTensorProduct.of (minCStarTensorNorm B B') u) • (t : Completion (Pre B B' E E')) =
      ((op (CStarTensorAlgebra.equiv (minCStarTensorNorm B B') u) • t : Pre B B' E E') :
        Completion (Pre B B' E E')) := by
  rw [← opInclusion_op_equiv]
  exact IsPosSemidefCStarModuleAlong.extAction_iota_coe (ι := opInclusion (minCStarTensorNorm B B'))
    (denseRange_opInclusion (minCStarTensorNorm B B')) _ t

/-- The extension to the completion of an inner-product-preserving linear map with dense range
out of the algebraic external tensor product. -/
private noncomputable def unitaryCompletion {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [SMul (MinTensorProduct B B')ᵐᵒᵖ G] [CStarModule (MinTensorProduct B B')ᵐᵒᵖ G]
    [CompleteSpace G] (f : Pre B B' E E' →ₗ[ℂ] G)
    (hf : ∀ t t', inner (MinTensorProduct B B')ᵐᵒᵖ (f t) (f t') =
      inner (MinTensorProduct B B')ᵐᵒᵖ t t')
    (hd : DenseRange f) :
    CStarModuleUnitary (MinTensorProduct B B')ᵐᵒᵖ (Completion (Pre B B' E E')) G where
  toLinearIsometryEquiv :=
    IsPosSemidefCStarModuleAlong.equivOfInner (opInclusion (minCStarTensorNorm B B')) f hf hd
  inner_map_map' := IsPosSemidefCStarModuleAlong.inner_equivOfInner
    (denseRange_opInclusion (minCStarTensorNorm B B'))
    f hf hd

private theorem unitaryCompletion_coe {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [SMul (MinTensorProduct B B')ᵐᵒᵖ G] [CStarModule (MinTensorProduct B B')ᵐᵒᵖ G]
    [CompleteSpace G] (f : Pre B B' E E' →ₗ[ℂ] G)
    (hf : ∀ t t', inner (MinTensorProduct B B')ᵐᵒᵖ (f t) (f t') =
      inner (MinTensorProduct B B')ᵐᵒᵖ t t')
    (hd : DenseRange f) (t : Pre B B' E E') : unitaryCompletion f hf hd t = f t :=
  IsPosSemidefCStarModuleAlong.equivOfInner_coe (opInclusion (minCStarTensorNorm B B')) f hf hd t

private theorem inner_coe (t t' : Pre B B' E E') :
    inner (MinTensorProduct B B')ᵐᵒᵖ (t : Completion (Pre B B' E E')) t' =
      inner (MinTensorProduct B B')ᵐᵒᵖ t t' :=
  IsPosSemidefCStarModuleAlong.inner_coe (ι := opInclusion (minCStarTensorNorm B B'))
    (denseRange_opInclusion (minCStarTensorNorm B B')) t t'

end Pre

end ExternalTensor

open ExternalTensor

variable (B B' E E' : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
  [PartialOrder (MinTensorProduct B B')] [StarOrderedRing (MinTensorProduct B B')]

/-- The external tensor product `E ⊗ E'` of a right Hilbert `B`-module `E` and a right Hilbert
`B'`-module `E'`: the completion of `E ⊗[ℂ] E'` for
`⟨x ⊗ x', y ⊗ y'⟩ = ⟨x, y⟩ ⊗ ⟨x', y'⟩`, a right Hilbert `B ⊗min B'`-module. -/
def ExternalTensorProduct : Type _ := Completion (Pre B B' E E')

namespace ExternalTensorProduct

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (ExternalTensorProduct B B' E E') :=
  inferInstanceAs (NormedAddCommGroup (Completion (Pre B B' E E')))

noncomputable instance instNormedSpace : NormedSpace ℂ (ExternalTensorProduct B B' E E') :=
  inferInstanceAs (NormedSpace ℂ (Completion (Pre B B' E E')))

instance instCompleteSpace : CompleteSpace (ExternalTensorProduct B B' E E') :=
  inferInstanceAs (CompleteSpace (Completion (Pre B B' E E')))

noncomputable instance instSMul :
    SMul (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E') :=
  inferInstanceAs (SMul (MinTensorProduct B B')ᵐᵒᵖ (Completion (Pre B B' E E')))

noncomputable instance instCStarModule :
    CStarModule (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E') :=
  inferInstanceAs (CStarModule (MinTensorProduct B B')ᵐᵒᵖ (Completion (Pre B B' E E')))

/-- The algebraic tensor product `E ⊗[ℂ] E'` mapped into the external tensor product. -/
noncomputable def ofTensor : E ⊗[ℂ] E' →ₗ[ℂ] ExternalTensorProduct B B' E E' :=
  (Completion.toComplₗᵢ (𝕜 := ℂ) (E := Pre B B' E E')).toLinearMap ∘ₗ
    (Pre.linearEquivTensor B B' E E').symm.toLinearMap

variable {B B' E E'}

private theorem ofTensor_apply (t : E ⊗[ℂ] E') :
    ofTensor B B' E E' t = ((Pre.ofTensor t : Pre B B' E E') : Completion (Pre B B' E E')) :=
  (rfl)

/-- The norm of an algebraic tensor in the external tensor product is the seminorm on
`TauCeti.ExternalTensor.Pre`. -/
theorem norm_ofTensor (t : E ⊗[ℂ] E') :
    ‖ofTensor B B' E E' t‖ = ‖(Pre.ofTensor t : Pre B B' E E')‖ := by
  rw [ofTensor_apply]
  exact Completion.norm_coe _

/-- The inner product of the external tensor product on the algebraic tensor product. -/
@[simp] theorem inner_ofTensor_ofTensor (t t' : E ⊗[ℂ] E') :
    inner (MinTensorProduct B B')ᵐᵒᵖ (ofTensor B B' E E' t) (ofTensor B B' E E' t') =
      op (CStarTensorProduct.of (minCStarTensorNorm B B') (innerTensor B B' E E' t t')) := by
  rw [ofTensor_apply, ofTensor_apply]
  -- The external tensor product inherits the inner product of `Completion (Pre B B' E E')`.
  exact (Pre.inner_coe _ _).trans (Pre.inner_def _ _)

/-- An algebraic tensor vanishes precisely when its inner tensor with itself vanishes. -/
theorem ofTensor_eq_zero_iff {t : E ⊗[ℂ] E'} :
    ofTensor B B' E E' t = 0 ↔ innerTensor B B' E E' t t = 0 := by
  rw [← CStarModule.inner_self (A := (MinTensorProduct B B')ᵐᵒᵖ), inner_ofTensor_ofTensor,
    op_eq_zero_iff, map_eq_zero_iff _ CStarTensorProduct.of_injective]

/-- Equality in the completed tensor product is detected on the algebraic difference. -/
theorem ofTensor_eq_ofTensor_iff {s t : E ⊗[ℂ] E'} :
    ofTensor B B' E E' s = ofTensor B B' E E' t ↔ innerTensor B B' E E' (s - t) (s - t) = 0 := by
  rw [← sub_eq_zero, ← map_sub, ofTensor_eq_zero_iff]

/-- The right action of `B ⊗[ℂ] B'` on the algebraic tensor product. -/
@[simp] theorem op_smul_ofTensor (u : B ⊗[ℂ] B') (t : E ⊗[ℂ] E') :
    op (CStarTensorProduct.of (minCStarTensorNorm B B') u) • ofTensor B B' E E' t =
      ofTensor B B' E E' (tensorAction B B' E E' u t) := by
  rw [ofTensor_apply, ofTensor_apply]
  -- The external product carries the scalar action of the completion of the pre-module.
  exact (Pre.op_smul_coe u (Pre.ofTensor t : Pre B B' E E')).trans
    (congrArg (fun x : Pre B B' E E' => (x : Completion (Pre B B' E E')))
      (Pre.op_smul_ofTensor u t))

variable (B B') in
/-- The elementary tensor `x ⊗ x'` in the external tensor product. -/
noncomputable def tmul (x : E) (x' : E') : ExternalTensorProduct B B' E E' :=
  ofTensor B B' E E' (x ⊗ₜ x')

@[simp] theorem ofTensor_tmul (x : E) (x' : E') :
    ofTensor B B' E E' (x ⊗ₜ x') = tmul B B' x x' :=
  (rfl)

@[simp] theorem zero_tmul (x' : E') : tmul B B' (0 : E) x' = 0 := by
  rw [← ofTensor_tmul, TensorProduct.zero_tmul, map_zero]

@[simp] theorem tmul_zero (x : E) : tmul B B' x (0 : E') = 0 := by
  rw [← ofTensor_tmul, TensorProduct.tmul_zero, map_zero]

/-- The inner product of elementary tensors is the tensor of the two inner products. -/
@[simp] theorem inner_tmul_tmul (x y : E) (x' y' : E') :
    inner (MinTensorProduct B B')ᵐᵒᵖ (tmul B B' x x') (tmul B B' y y') =
      op (CStarTensorProduct.of (minCStarTensorNorm B B')
        (unop (inner Bᵐᵒᵖ x y) ⊗ₜ unop (inner B'ᵐᵒᵖ x' y'))) := by
  simp [← ofTensor_tmul]

/-- `(x ⊗ x') (b ⊗ b') = x b ⊗ x' b'`. -/
@[simp] theorem op_smul_tmul_tmul (b : B) (b' : B') (x : E) (x' : E') :
    op (CStarTensorProduct.of (minCStarTensorNorm B B') (b ⊗ₜ b')) • tmul B B' x x' =
      tmul B B' (op b • x) (op b' • x') := by
  rw [← ofTensor_tmul, op_smul_ofTensor, tensorAction_tmul_tmul, ofTensor_tmul]

theorem add_tmul (x y : E) (x' : E') : tmul B B' (x + y) x' = tmul B B' x x' + tmul B B' y x' := by
  simp [← ofTensor_tmul, TensorProduct.add_tmul]

theorem tmul_add (x : E) (x' y' : E') :
    tmul B B' x (x' + y') = tmul B B' x x' + tmul B B' x y' := by
  simp [← ofTensor_tmul, TensorProduct.tmul_add]

@[simp] theorem neg_tmul (x : E) (x' : E') : tmul B B' (-x) x' = -tmul B B' x x' := by
  simp [← ofTensor_tmul, TensorProduct.neg_tmul]

@[simp] theorem tmul_neg (x : E) (x' : E') : tmul B B' x (-x') = -tmul B B' x x' := by
  simp [← ofTensor_tmul, TensorProduct.tmul_neg]

theorem sub_tmul (x y : E) (x' : E') :
    tmul B B' (x - y) x' = tmul B B' x x' - tmul B B' y x' := by
  simp [← ofTensor_tmul, TensorProduct.sub_tmul]

theorem tmul_sub (x : E) (x' y' : E') :
    tmul B B' x (x' - y') = tmul B B' x x' - tmul B B' x y' := by
  simp [← ofTensor_tmul, TensorProduct.tmul_sub]

theorem smul_tmul' (c : ℂ) (x : E) (x' : E') : c • tmul B B' x x' = tmul B B' (c • x) x' := by
  rw [← ofTensor_tmul, ← ofTensor_tmul, ← map_smul, TensorProduct.smul_tmul']

@[simp] theorem tmul_smul (c : ℂ) (x : E) (x' : E') :
    tmul B B' x (c • x') = c • tmul B B' x x' := by
  simp [← ofTensor_tmul, TensorProduct.tmul_smul]

/-- The norm of an elementary tensor is the product of the norms. -/
@[simp] theorem norm_tmul (x : E) (x' : E') : ‖tmul B B' x x'‖ = ‖x‖ * ‖x'‖ := by
  rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := (MinTensorProduct B B')ᵐᵒᵖ),
    inner_tmul_tmul, norm_op, MinTensorProduct.norm_of_tmul, norm_unop, norm_unop,
    ← CStarModule.norm_sq_eq Bᵐᵒᵖ, ← CStarModule.norm_sq_eq B'ᵐᵒᵖ, ← mul_pow,
    Real.sqrt_sq (by positivity)]

variable (B B' E E') in
/-- The elementary tensors as a continuous bilinear map. -/
noncomputable def tmulCLM : E →L[ℂ] E' →L[ℂ] ExternalTensorProduct B B' E E' :=
  LinearMap.mkContinuous₂ (TensorProduct.curry (ofTensor B B' E E')) 1 fun x x' => by simp

@[simp] theorem tmulCLM_apply (x : E) (x' : E') : tmulCLM B B' E E' x x' = tmul B B' x x' := (rfl)

variable (B B' E E') in
/-- The algebraic tensor product is dense in the external tensor product. -/
theorem denseRange_ofTensor : DenseRange (ofTensor B B' E E') := by
  have h : ⇑(ofTensor B B' E E') =
      ((↑) : Pre B B' E E' → Completion (Pre B B' E E')) ∘ Pre.ofTensor :=
    funext ofTensor_apply
  rw [h]
  exact Completion.denseRange_coe.comp (Pre.equivTensor B B' E E').symm.surjective.denseRange
    (Completion.continuous_coe _)

/-- Induction principle for closed predicates: a closed property holding on the image of the
algebraic tensor product holds everywhere. -/
@[elab_as_elim]
theorem induction_on {p : ExternalTensorProduct B B' E E' → Prop}
    (z : ExternalTensorProduct B B' E E') (hp : IsClosed {z | p z})
    (h : ∀ t, p (ofTensor B B' E E' t)) : p z :=
  (denseRange_ofTensor B B' E E').induction_on z hp h

/-- Elementary tensors of vectors from two sets with dense spans have dense span. -/
theorem topologicalClosure_span_image2_tmul {s : Set E} {s' : Set E'}
    (hs : (Submodule.span ℂ s).topologicalClosure = ⊤)
    (hs' : (Submodule.span ℂ s').topologicalClosure = ⊤) :
    (Submodule.span ℂ (Set.image2 (tmul B B') s s')).topologicalClosure = ⊤ := by
  set M := (Submodule.span ℂ (Set.image2 (tmul B B') s s')).topologicalClosure
  have hMc : IsClosed (M : Set (ExternalTensorProduct B B' E E')) :=
    Submodule.isClosed_topologicalClosure _
  have h₂ (x : E) (x' : E') : tmul B B' x x' ∈ M := by
    have :=
      (TensorProduct.curry (ofTensor B B' E E')).apply_apply_mem_of_mem_topologicalClosure_span
        (fun x ↦ (tmulCLM B B' E E' x).continuous.congr fun x' ↦ by simp)
        (fun x' ↦ ((tmulCLM B B' E E').flip x').continuous.congr fun x ↦ by simp) hMc
        (fun x hx x' hx' ↦ by
          simpa only [TensorProduct.curry_apply, ofTensor_tmul] using
            Submodule.le_topologicalClosure _
              (Submodule.subset_span (Set.mem_image2_of_mem hx hx')))
        (hs ▸ Submodule.mem_top (x := x)) (hs' ▸ Submodule.mem_top (x := x'))
    simpa only [TensorProduct.curry_apply, ofTensor_tmul] using this
  refine eq_top_iff.mpr fun z _ => ?_
  refine induction_on z hMc fun t => ?_
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h h' => rw [map_add]; exact M.add_mem h h'
  | tmul x x' => exact h₂ x x'

variable (B B' E E') in
/-- The span of the elementary tensors is dense in the external tensor product. -/
theorem topologicalClosure_span_range_tmul :
    (Submodule.span ℂ (Set.range fun p : E × E' ↦ tmul B B' p.1 p.2)).topologicalClosure =
      ⊤ := by
  rw [← Set.image_univ, ← Set.univ_prod_univ, Set.image_prod]
  exact topologicalClosure_span_image2_tmul
    (eq_top_iff.mpr (by rw [Submodule.span_univ]; exact Submodule.le_topologicalClosure _))
    (eq_top_iff.mpr (by rw [Submodule.span_univ]; exact Submodule.le_topologicalClosure _))

/-- Two continuous (semi)linear maps out of the external tensor product agree once they agree on
the elementary tensors. -/
@[ext]
theorem ext {R G : Type*} [Semiring R] {σ : ℂ →+* R} [TopologicalSpace G] [AddCommMonoid G]
    [Module R G] [T2Space G] {f g : ExternalTensorProduct B B' E E' →SL[σ] G}
    (h : ∀ x x', f (tmul B B' x x') = g (tmul B B' x x')) : f = g :=
  ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2
      (topologicalClosure_span_range_tmul B B' E E'))
    (by rintro _ ⟨⟨x, x'⟩, rfl⟩; exact h x x')

section Lift

variable {R G : Type*} [Semiring R] {σ : ℂ →+* R} [AddCommGroup G] [UniformSpace G]
  [IsUniformAddGroup G] [T0Space G] [CompleteSpace G] [Module R G]
  [UniformContinuousConstSMul R G]

/-- The universal property of the completion: a continuous (semi)linear map out of the algebraic
external tensor product `Pre B B' E E'`, continuous for the seminorm of
`TauCeti.ExternalTensor.innerTensor`, extends uniquely to `ExternalTensorProduct B B' E E'`. -/
noncomputable def liftCLM (f : Pre B B' E E' →SL[σ] G) : ExternalTensorProduct B B' E E' →SL[σ] G :=
  -- `ExternalTensorProduct B B' E E'` is `Completion (Pre B B' E E')`, with its instances.
  f.fromCompletion

/-- `TauCeti.ExternalTensorProduct.liftCLM f` extends `f`. -/
@[simp] theorem liftCLM_ofTensor (f : Pre B B' E E' →SL[σ] G) (t : E ⊗[ℂ] E') :
    liftCLM f (ofTensor B B' E E' t) = f (Pre.ofTensor t) := by
  rw [ofTensor_apply]
  exact f.fromCompletion_apply_coe _

/-- `TauCeti.ExternalTensorProduct.liftCLM f` on elementary tensors. -/
@[simp] theorem liftCLM_tmul (f : Pre B B' E E' →SL[σ] G) (x : E) (y : E') :
    liftCLM f (tmul B B' x y) = f (Pre.ofTensor (x ⊗ₜ y)) :=
  liftCLM_ofTensor f _

/-- `TauCeti.ExternalTensorProduct.liftCLM f` is the only continuous extension of `f`. -/
theorem liftCLM_unique (f : Pre B B' E E' →SL[σ] G) (g : ExternalTensorProduct B B' E E' →SL[σ] G)
    (h : ∀ t, g (ofTensor B B' E E' t) = f (Pre.ofTensor t)) : liftCLM f = g :=
  -- `ofTensor B B' E E' t` is the coercion `↑(Pre.ofTensor t)` (`ofTensor_apply`).
  f.fromCompletion_unique g fun t ↦ (h t.toTensor).symm

end Lift

/-- Extending to the external tensor product preserves the operator norm. -/
@[simp] theorem norm_liftCLM {𝕜 G : Type*} [NontriviallyNormedField 𝕜] {σ : ℂ →+* 𝕜}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    (f : Pre B B' E E' →SL[σ] G) : ‖liftCLM f‖ = ‖f‖ :=
  f.norm_fromCompletion

section Unitary

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul (MinTensorProduct B B')ᵐᵒᵖ G]
  [CStarModule (MinTensorProduct B B')ᵐᵒᵖ G] [CompleteSpace G]

omit [CompleteSpace G] in
private theorem inner_comp_linearEquivTensor {f : E ⊗[ℂ] E' →ₗ[ℂ] G}
    (hf : ∀ (x y : E) (x' y' : E'),
      inner (MinTensorProduct B B')ᵐᵒᵖ (f (x ⊗ₜ x')) (f (y ⊗ₜ y')) =
        inner (MinTensorProduct B B')ᵐᵒᵖ (tmul B B' x x') (tmul B B' y y'))
    (t t' : Pre B B' E E') :
    inner (MinTensorProduct B B')ᵐᵒᵖ (f t.toTensor) (f t'.toTensor) =
      inner (MinTensorProduct B B')ᵐᵒᵖ t t' := by
  rw [Pre.inner_def, ← inner_ofTensor_ofTensor]
  refine CStarModule.inner_map_of_tmul (NonUnitalStarAlgHom.id ℂ (MinTensorProduct B B')ᵐᵒᵖ)
    (ι := ofTensor B B' E E') (Q := f) ?_ _ _
  intro x x' y y'
  simp [hf x y x' y']

/-- A `ℂ`-linear map `f` from `E ⊗[ℂ] E'` to a complete Hilbert `B ⊗min B'`-module `G` that
preserves the inner products of elementary tensors and has dense range extends to a module unitary
`E ⊗ E' ≅ G`. -/
noncomputable def unitaryOfInner (f : E ⊗[ℂ] E' →ₗ[ℂ] G)
    (hf : ∀ (x y : E) (x' y' : E'),
      inner (MinTensorProduct B B')ᵐᵒᵖ (f (x ⊗ₜ x')) (f (y ⊗ₜ y')) =
        inner (MinTensorProduct B B')ᵐᵒᵖ (tmul B B' x x') (tmul B B' y y'))
    (hd : DenseRange f) :
    CStarModuleUnitary (MinTensorProduct B B')ᵐᵒᵖ (ExternalTensorProduct B B' E E') G :=
  -- The module structure on `ExternalTensorProduct` is that of `Completion (Pre B B' E E')`.
  Pre.unitaryCompletion (f ∘ₗ (Pre.linearEquivTensor B B' E E').toLinearMap)
    (inner_comp_linearEquivTensor hf)
    (((Pre.linearEquivTensor B B' E E').surjective.denseRange_comp_iff f).mpr hd)

@[simp] theorem unitaryOfInner_ofTensor (f : E ⊗[ℂ] E' →ₗ[ℂ] G)
    (hf : ∀ (x y : E) (x' y' : E'),
      inner (MinTensorProduct B B')ᵐᵒᵖ (f (x ⊗ₜ x')) (f (y ⊗ₜ y')) =
        inner (MinTensorProduct B B')ᵐᵒᵖ (tmul B B' x x') (tmul B B' y y'))
    (hd : DenseRange f) (t : E ⊗[ℂ] E') :
    unitaryOfInner f hf hd (ofTensor B B' E E' t) = f t := by
  rw [ofTensor_apply]
  -- The unitary on the completed module is the extension from the pre-module.
  exact Pre.unitaryCompletion_coe _ (inner_comp_linearEquivTensor hf)
    (((Pre.linearEquivTensor B B' E E').surjective.denseRange_comp_iff f).mpr hd) (Pre.ofTensor t)

@[simp] theorem unitaryOfInner_symm_apply (f : E ⊗[ℂ] E' →ₗ[ℂ] G)
    (hf : ∀ (x y : E) (x' y' : E'),
      inner (MinTensorProduct B B')ᵐᵒᵖ (f (x ⊗ₜ x')) (f (y ⊗ₜ y')) =
        inner (MinTensorProduct B B')ᵐᵒᵖ (tmul B B' x x') (tmul B B' y y'))
    (hd : DenseRange f) (t : E ⊗[ℂ] E') :
    (unitaryOfInner f hf hd).symm (f t) = ofTensor B B' E E' t :=
  (unitaryOfInner f hf hd).symm_apply_eq.2 (unitaryOfInner_ofTensor f hf hd t).symm

@[simp] theorem unitaryOfInner_tmul (f : E ⊗[ℂ] E' →ₗ[ℂ] G)
    (hf : ∀ (x y : E) (x' y' : E'),
      inner (MinTensorProduct B B')ᵐᵒᵖ (f (x ⊗ₜ x')) (f (y ⊗ₜ y')) =
        inner (MinTensorProduct B B')ᵐᵒᵖ (tmul B B' x x') (tmul B B' y y'))
    (hd : DenseRange f) (x : E) (x' : E') :
    unitaryOfInner f hf hd (tmul B B' x x') = f (x ⊗ₜ x') :=
  unitaryOfInner_ofTensor f hf hd _

end Unitary

end ExternalTensorProduct

end TauCeti
