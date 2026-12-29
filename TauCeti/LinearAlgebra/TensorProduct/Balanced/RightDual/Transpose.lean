/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.DualHom
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Uncurry
import TauCeti.LinearAlgebra.Dual.Opposite.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basis

/-!
# Transposition along the right dual of a bimodule

For an `(E,D)`-bimodule `M`, let `Mᴿ = Hom_{Dᵐᵒᵖ}(M,D)`. If `M` is finite projective
on the right then `M ⊗[D] X ≃ Hom_D(Mᴿ,X)` as left `E`-modules. Thus a map
`Z → M ⊗[D] X` transposes to a map `Mᴿ ⊗[E] Z → X`. This ground-linear equivalence
preserves commuting squares in both directions. In particular, the inclusion of a kernel
at a sink gives an arrow in the reverse direction. The forward transpose needs
no projectivity, and projectivity alone suffices to detect equality of tensors.

The graded tensor action uses `rightDualHomEquivBase` directly. Here `rightDualHomEquiv`
upgrades that comparison to respect the outer action. Taking `k = ℤ` works for unrelated rings.

The two rings can differ, so the precomposition action generalizes
`TauCeti.BimoduleRightDual.rightModule` to unrelated endpoints. Open `TauCeti.OppositeDual` and use
`rightDualModule` and `rightDualModule_smulCommClass` locally for the reversed tensor
product and `homModule` for its Hom space. For the outer tensor action, use
`leftModule` with `smulCommClass_of_isScalarTower` for the ground action.
These actions can compete with actions on the codomain, so they are not global instances.

## References

* S. Oppermann, *Auslander-Reiten Theory of Representation-Directed Artinian Rings*,
  Construction 5.6, p. 26.
* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, §1, p. 233, translated to left modules.
-/

public section

noncomputable section

namespace TauCeti.BalancedTensorProduct

open MulOpposite OppositeDual

attribute [local instance 100] rightDualModule rightDualModule_smulCommClass
  rightDualModule_isScalarTower
attribute [local instance 100] homModule homModule_smulCommClass
attribute [local instance 100] leftModule leftSMulCommClass

variable (k E D M X : Type*) [CommRing k] [Semiring E] [Ring D] [Algebra k D]
  [AddCommGroup M] [Module k M] [Module E M] [Module Dᵐᵒᵖ M] [SMulCommClass E Dᵐᵒᵖ M]
  [IsScalarTower k Dᵐᵒᵖ M]
  [AddCommGroup X] [Module k X] [Module D X] [IsScalarTower k D X]

local notation "F" => (M →ₗ[Dᵐᵒᵖ] D)
local notation "T" => BalancedTensorProduct k D M X

private def contract : T →ₗ[k] (F →ₗ[D] X) :=
  balancedDualTensorHom k D F X ∘ₗ
    rTensor k X (LinearMap.flip (LinearMap.id : F →ₗ[D] F))

private theorem contract_tmul (m : M) (x : X) (p : F) :
    contract k D M X (tmul k D m x) p = p m • x := by
  simp [contract]

/-- A tensor acts on right-linear functionals by evaluation in the first factor. -/
def rightDualHom :
    let _ : SMulCommClass E k M := smulCommClass_of_isScalarTower Dᵐᵒᵖ
    T →ₗ[E] (F →ₗ[D] X) := by
  intro hcomm
  refine { __ := (contract k D M X).toAddHom, map_smul' := fun e t ↦ ?_ }
  · simp only [LinearMap.toFun_eq_coe, RingHom.id_apply]
    apply LinearMap.ext
    intro p
    rw [homModule_smul_apply]
    induction t using induction_on with
    | ht m x => simp [contract_tmul]
    | ha a b ha hb => simp [smul_add, ha, hb]

@[simp]
theorem rightDualHom_tmul (m : M) (x : X) (p : F) :
    rightDualHom k E D M X (tmul k D m x) p = p m • x :=
  contract_tmul k D M X m x p

/-- Right-linear forms detect tensors whenever the right module is projective,
even if it is infinitely generated. Each tensor uses only finitely many coordinates
of a splitting into a free module. -/
theorem rightDualHom_injective [Module.Projective Dᵐᵒᵖ M] :
    Function.Injective (rightDualHom k E D M X) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective Dᵐᵒᵖ M›
  have hi : Function.Injective (rTensor k X s) := by
    apply LinearMap.injective_of_comp_eq_id _ (rTensor k X (Finsupp.linearCombination Dᵐᵒᵖ id))
    rw [← rTensor_comp, hs, rTensor_id]
  let b := Finsupp.basisSingleOne (R := Dᵐᵒᵖ) (ι := M)
  have hc (t : T) (i : M) : b.balancedTensorProductEquiv (rTensor k X s t) i =
      rightDualHom k E D M X t ((opDualCodomainEquiv D M).symm ((b.coord i).comp s)) := by
    induction t using induction_on with
    | ht m x => simp
    | ha u v hu hv => simp [hu, hv]
  intro t u h
  apply hi
  apply b.balancedTensorProductEquiv.injective
  ext i
  rw [hc, hc, h]

section FiniteProjective

variable [Module.Finite Dᵐᵒᵖ M] [Module.Projective Dᵐᵒᵖ M]

/-- The ground-linear tensor–Hom comparison for a finite projective right module,
without any outer action. First identify the module with its bidual, then evaluate. -/
def rightDualHomEquivBase : T ≃ₗ[k] (F →ₗ[D] X) :=
  (congr ((unopDualEvalEquiv D M).restrictScalars k) (LinearEquiv.refl k X)
    (fun a m ↦ (unopDualEvalEquiv D M).map_smul (op a) m) (fun _ _ ↦ rfl)).trans
    (balancedDualTensorHomEquiv k D F X)

@[simp]
theorem rightDualHomEquivBase_tmul (m : M) (x : X) (p : F) :
    rightDualHomEquivBase k D M X (tmul k D m x) p = p m • x := by
  rw [rightDualHomEquivBase, LinearEquiv.trans_apply,
    congr_tmul _ _ (fun a m ↦ (unopDualEvalEquiv D M).map_smul (op a) m) (fun _ _ ↦ rfl)]
  simp

/-- The ground-linear tensor–Hom comparison is natural in the left module. -/
theorem rightDualHomEquivBase_naturality {X' : Type*} [AddCommGroup X'] [Module k X'] [Module D X']
    [IsScalarTower k D X'] (a : X →ₗ[D] X') :
    a.compRight k ∘ₗ (rightDualHomEquivBase k D M X).toLinearMap =
      (rightDualHomEquivBase k D M X').toLinearMap ∘ₗ lTensor k M a := by
  refine hom_ext fun m x ↦ LinearMap.ext fun p ↦ ?_
  simp

/-- For finite projective right modules, evaluation identifies the tensor product
with maps out of the right dual. The equivalence respects the outer left action. -/
def rightDualHomEquiv :
    let _ : SMulCommClass E k M := smulCommClass_of_isScalarTower Dᵐᵒᵖ
    T ≃ₗ[E] (F →ₗ[D] X) := by
  intro hcomm
  let e := rightDualHomEquivBase k D M X
  have h (t : T) : rightDualHom k E D M X t = e t := by
    induction t using induction_on with
    | ht m x => ext p; simp [e]
    | ha u v hu hv => rw [map_add, map_add, hu, hv]
  exact
    { __ := rightDualHom k E D M X
      invFun := e.symm
      left_inv := fun t ↦ (congrArg e.symm (h t)).trans (e.symm_apply_apply t)
      right_inv := fun g ↦ (h _).trans (e.apply_symm_apply g) }

@[simp]
theorem rightDualHomEquiv_apply (t : T) :
    rightDualHomEquiv k E D M X t = rightDualHom k E D M X t := (rfl)

/-- Evaluation undoes the inverse identification. -/
@[simp]
theorem rightDualHom_rightDualHomEquiv_symm_apply (g : F →ₗ[D] X) :
    rightDualHom k E D M X ((rightDualHomEquiv k E D M X).symm g) = g :=
  (rightDualHomEquiv k E D M X).apply_symm_apply g

@[simp]
theorem rightDualHomEquiv_symm_rightDualHom (t : T) :
    (rightDualHomEquiv k E D M X).symm (rightDualHom k E D M X t) = t :=
  (rightDualHomEquiv k E D M X).symm_apply_apply t

end FiniteProjective

variable {X} {X' : Type*} [AddCommGroup X'] [Module k X'] [Module D X'] [IsScalarTower k D X']

/-- Evaluation commutes with maps of left modules. -/
@[simp]
theorem rightDualHom_lTensor (a : X →ₗ[D] X') (t : T) (p : F) :
    rightDualHom k E D M X' (lTensor k M a t) p = a (rightDualHom k E D M X t p) := by
  induction t using induction_on with
  | ht m x => simp
  | ha u v hu hv => simp [hu, hv]

variable [SMul k E] [IsScalarTower k E M]
  {Z : Type*} [AddCommGroup Z] [Module k Z] [Module E Z] [IsScalarTower k E Z]

local notation "U" => BalancedTensorProduct k E F Z
variable (f : letI : SMulCommClass E k M := smulCommClass_of_isScalarTower Dᵐᵒᵖ
              Z →ₗ[E] BalancedTensorProduct k D M X)

/-- Transpose a map into a tensor product by contracting with a right-linear form.
This direction requires no finiteness assumption. -/
def rightDualTranspose :
    let _ : SMulCommClass E k M := smulCommClass_of_isScalarTower Dᵐᵒᵖ
    (Z →ₗ[E] T) →ₗ[k] (U →ₗ[D] X) := by
  intro hcomm
  have : IsScalarTower k E T := leftIsScalarTower E
  have : IsScalarTower k E (F →ₗ[D] X) := homModule_isScalarTower E D F X k
  exact (uncurryEquiv k E D F Z X).toLinearMap ∘ₗ (rightDualHom k E D M X).compRight k

@[simp]
theorem rightDualTranspose_tmul (p : F) (z : Z) :
    rightDualTranspose k E D M f (tmul k E p z) = rightDualHom k E D M X (f z) p :=
  uncurryEquiv_tmul k E D F Z X ((rightDualHom k E D M X).comp f) p z

section TransposeEquiv

variable [Module.Finite Dᵐᵒᵖ M] [Module.Projective Dᵐᵒᵖ M] (X Z)

/-- Ground-linear transposition along a right dual, from maps into the original tensor
product to maps out of the reversed tensor product. -/
def rightDualTransposeEquiv :
    let _ : SMulCommClass E k M := smulCommClass_of_isScalarTower Dᵐᵒᵖ
    (Z →ₗ[E] T) ≃ₗ[k] (U →ₗ[D] X) := by
  intro _hcomm
  exact LinearEquiv.ofBijective (rightDualTranspose k E D M)
    ((uncurryEquiv k E D F Z X).bijective.comp
      (LinearEquiv.arrowCongrAddEquiv (LinearEquiv.refl E Z)
        (rightDualHomEquiv k E D M X)).bijective)

variable {X Z}

/-- Forgetting the inverse gives the transpose available without finiteness. -/
theorem rightDualTransposeEquiv_apply :
    rightDualTransposeEquiv k E D M X Z f = rightDualTranspose k E D M f := (rfl)

/-- The transpose contracts a right-linear form against the image of a vector. -/
@[simp]
theorem rightDualTransposeEquiv_tmul (p : F) (z : Z) :
    rightDualTransposeEquiv k E D M X Z f (tmul k E p z) = rightDualHom k E D M X (f z) p :=
  rightDualTranspose_tmul k E D M f p z

/-- Evaluate the inverse transpose at a form without choosing a dual basis. -/
@[simp]
theorem rightDualHom_rightDualTransposeEquiv_symm (g : U →ₗ[D] X) (z : Z) (p : F) :
    rightDualHom k E D M X ((rightDualTransposeEquiv k E D M X Z).symm g z) p =
      g (tmul k E p z) := by
  rw [← rightDualTransposeEquiv_tmul, LinearEquiv.apply_symm_apply]

end TransposeEquiv

section Detection

variable [Module.Projective Dᵐᵒᵖ M]

/-- A vector lies in the kernel exactly when every form kills it under the transpose. -/
theorem mem_ker_iff_rightDualTranspose_eq_zero (z : Z) :
    let _ : SMulCommClass E k M := smulCommClass_of_isScalarTower Dᵐᵒᵖ
    z ∈ LinearMap.ker f ↔ ∀ p : F, rightDualTranspose k E D M f (tmul k E p z) = 0 := by
  intro _hcomm
  rw [LinearMap.mem_ker, ← (injective_iff_map_eq_zero' _).mp (rightDualHom_injective k E D M X)]
  simp [LinearMap.ext_iff]

/-- A map into the tensor product is injective exactly when the transposed arrow
has zero common annihilator in the source space. -/
theorem injective_iff_rightDualTranspose :
    Function.Injective f ↔
      ∀ z : Z, (∀ p : F, rightDualTranspose k E D M f (tmul k E p z) = 0) → z = 0 := by
  have : SMulCommClass E k M := smulCommClass_of_isScalarTower Dᵐᵒᵖ
  simp only [← mem_ker_iff_rightDualTranspose_eq_zero, LinearMap.mem_ker,
    injective_iff_map_eq_zero]

end Detection

variable {Z' : Type*} [AddCommGroup Z'] [Module k Z'] [Module E Z'] [IsScalarTower k E Z']

variable (g : letI : SMulCommClass E k M := smulCommClass_of_isScalarTower Dᵐᵒᵖ
              Z' →ₗ[E] BalancedTensorProduct k D M X')

/-- A commuting square of maps into tensor products transposes to a commuting square.
The vertex maps `a` and `b` stay fixed. -/
theorem rightDualTranspose_comm {f g}
    (a : X →ₗ[D] X') (b : Z →ₗ[E] Z') (h : ∀ z, lTensor k M a (f z) = g (b z)) (t : U) :
    a (rightDualTranspose k E D M f t) = rightDualTranspose k E D M g (lTensor k F b t) := by
  induction t using induction_on with
  | ht p z => simp [← h]
  | ha u v hu hv => simp [hu, hv]

/-- For a projective right module transposition also reflects commutativity. -/
theorem rightDualTranspose_comm_iff [Module.Projective Dᵐᵒᵖ M]
    (a : X →ₗ[D] X') (b : Z →ₗ[E] Z') :
    (∀ z, lTensor k M a (f z) = g (b z)) ↔
      ∀ t, a (rightDualTranspose k E D M f t) = rightDualTranspose k E D M g (lTensor k F b t) := by
  refine ⟨rightDualTranspose_comm k E D M a b, fun h z ↦ ?_⟩
  apply rightDualHom_injective k E D M X'
  ext p
  simpa only [rightDualHom_lTensor, lTensor_tmul, rightDualTranspose_tmul] using h (tmul k E p z)

end TauCeti.BalancedTensorProduct
