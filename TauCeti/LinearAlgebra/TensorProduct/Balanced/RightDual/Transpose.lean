/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.ScalarTower
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.DualHom
import TauCeti.LinearAlgebra.Dual.Opposite.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basis

/-!
# Transposition along the right dual of a bimodule

For an `(E,D)`-bimodule `M`, let `Mᴿ = Hom_{Dᵐᵒᵖ}(M,D)`. If `M` is finite projective
on the right then `M ⊗[D] X ≃ Hom_D(Mᴿ,X)` as left `E`-modules. Thus a map
`Z → M ⊗[D] X` transposes to a map `Mᴿ ⊗[E] Z → X`. Transposition preserves
commuting squares in both directions. In particular, the inclusion of a kernel
at a sink gives an arrow in the reverse direction. The forward transpose needs
no projectivity, and projectivity alone suffices to detect equality of tensors.

The underlying comparison uses the same mixed bidual and evaluation as
`TauCeti.GradedModuleCat.bimoduleModuleTensorHomEquiv`. Here we keep the outer action
and work with arbitrary modules. Taking `k = ℤ` works for unrelated rings.

The two rings can differ, so the precomposition action generalizes
`TauCeti.BimoduleRightDual.rightModule` to unrelated endpoints. Use
`rightDualModule` and `rightDualModule_comm` locally for the reversed tensor
product, `rightDualHomModule` for its Hom space and `leftModule` for outer
actions on tensors. These actions can compete with actions on the codomain,
so they are not global instances.

## References

* S. Oppermann, *Auslander-Reiten Theory of Representation-Directed Artinian Rings*,
  Construction 5.6, p. 26.
* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, §1, p. 233, translated to left modules.
-/

public section

noncomputable section

namespace TauCeti.BalancedTensorProduct

open MulOpposite

section Actions

variable (E D M : Type*) [Semiring E] [Semiring D] [AddCommMonoid M]
  [Module E M] [Module Dᵐᵒᵖ M] [SMulCommClass E Dᵐᵒᵖ M]

local notation "F" => (M →ₗ[Dᵐᵒᵖ] D)

/-- The right `E`-action on the `D`-valued right dual of an `(E,D)`-bimodule. -/
@[instance_reducible]
def rightDualModule : Module Eᵐᵒᵖ F := by
  letI : SMulCommClass Dᵐᵒᵖ E M := SMulCommClass.symm ..
  exact inferInstanceAs (Module (DomMulAct E) F)

attribute [local instance] rightDualModule

@[simp]
theorem rightDualModule_smul_apply (e : E) (p : F) (m : M) : (op e • p) m = p (e • m) := (rfl)

/-- Multiplication on values commutes with precomposition on the right dual. -/
theorem rightDualModule_comm : SMulCommClass D Eᵐᵒᵖ F := ⟨fun _ _ _ ↦ rfl⟩

attribute [local instance] rightDualModule_comm

variable (X : Type*) [AddCommMonoid X] [Module D X]

/-- The left `E`-action on maps out of the right dual, by precomposition. -/
@[instance_reducible]
def rightDualHomModule : Module E (F →ₗ[D] X) := by
  letI : Module Eᵐᵒᵖᵐᵒᵖ (F →ₗ[D] X) :=
    inferInstanceAs (Module (DomMulAct Eᵐᵒᵖ) (F →ₗ[D] X))
  exact Module.compHom _ (RingEquiv.opOp E).toRingHom

attribute [local instance] rightDualHomModule

@[simp]
theorem rightDualHomModule_smul_apply (e : E) (g : F →ₗ[D] X) (p : F) :
    (e • g) p = g (op e • p) := (rfl)

end Actions

attribute [local instance 100] rightDualModule rightDualModule_comm rightDualHomModule
attribute [local instance 100] leftModule leftIsScalarTower

/-- The right scalar tower supplies the compatibility required by `leftModule`. -/
local instance (priority := 90) leftModuleOfTower {k E D M X : Type*}
    [CommRing k] [Semiring E] [Semiring D] [SMul k Dᵐᵒᵖ]
    [AddCommGroup M] [Module k M] [Module E M] [Module Dᵐᵒᵖ M]
    [SMulCommClass E Dᵐᵒᵖ M] [IsScalarTower k Dᵐᵒᵖ M]
    [AddCommGroup X] [Module k X] [Module D X] : Module E (BalancedTensorProduct k D M X) := by
  letI : SMulCommClass E k M := smulCommClass_of_isScalarTower Dᵐᵒᵖ
  exact leftModule E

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
def rightDualHom : T →ₗ[E] (F →ₗ[D] X) where
  __ := (contract k D M X).toAddHom
  map_smul' e t := by
    have : SMulCommClass E k M := smulCommClass_of_isScalarTower Dᵐᵒᵖ
    simp only [LinearMap.toFun_eq_coe, RingHom.id_apply]
    apply LinearMap.ext
    intro p
    rw [rightDualHomModule_smul_apply]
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

/-- For finite projective right modules, evaluation identifies the tensor product
with maps out of the right dual. The equivalence respects the outer left action. -/
def rightDualHomEquiv : T ≃ₗ[E] (F →ₗ[D] X) := by
  refine LinearEquiv.ofBijective _ ⟨rightDualHom_injective k E D M X, fun g ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (balancedDualTensorHomEquiv k D F X).surjective g
  refine ⟨rTensor k X (unopDualEvalEquiv D M).symm.toLinearMap t, ?_⟩
  induction t using induction_on with
  | ht f x =>
    ext p
    simp [apply_unopDualEvalEquiv_symm]
  | ha t u ht hu => simp only [map_add, ht, hu]

@[simp]
theorem rightDualHomEquiv_apply (t : T) :
    rightDualHomEquiv k E D M X t = rightDualHom k E D M X t := (rfl)

/-- Evaluation undoes the inverse identification. -/
@[simp]
theorem rightDualHom_symm_apply (g : F →ₗ[D] X) :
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

section Transposition

variable [SMul k E] [IsScalarTower k E M]
  {Z : Type*} [AddCommGroup Z] [Module k Z] [Module E Z] [IsScalarTower k E Z]

local notation "U" => BalancedTensorProduct k E F Z

/-- Transpose a map into a tensor product by contracting with a right-linear form.
This direction requires no finiteness assumption. -/
def rightDualTranspose (f : Z →ₗ[E] T) : U →ₗ[D] X := by
  letI : SMulCommClass E k M := smulCommClass_of_isScalarTower Dᵐᵒᵖ
  let B := ((contract k D M X).comp (f.restrictScalars k)).flip.restrictScalars k
  -- Moving the left action from the dual's argument to the source uses E-linearity.
  have hB (e : E) (p : F) (z : Z) : B (op e • p) z = B p (e • z) := by
    exact (LinearMap.congr_fun (((rightDualHom k E D M X).comp f).map_smul e z) p).symm
  exact
    { __ := (lift B hB).toAddHom
      map_smul' := fun d t ↦ lift_smul_left D B hB
        (fun c p z ↦ (contract k D M X (f z)).map_smul c p) d t }

@[simp]
theorem rightDualTranspose_tmul (f : Z →ₗ[E] T) (p : F) (z : Z) :
    rightDualTranspose k E D M f (tmul k E p z) = rightDualHom k E D M X (f z) p := by
  unfold rightDualTranspose
  exact lift_tmul ..

section TransposeEquiv

variable [Module.Finite Dᵐᵒᵖ M] [Module.Projective Dᵐᵒᵖ M]

private def slice (g : U →ₗ[D] X) : Z →ₗ[E] (F →ₗ[D] X) where
  toFun z :=
    { toFun := fun p ↦ g (tmul k E p z)
      map_add' := fun p q ↦ by simp [add_tmul]
      map_smul' := fun d p ↦ by rw [← smul_tmul_left, map_smul, RingHom.id_apply] }
  map_add' z w := LinearMap.ext fun p ↦ by simp [tmul_add]
  map_smul' e z := LinearMap.ext fun p ↦ by simp [balance]

variable (X Z)

/-- Transposition along a right dual, from maps into the original tensor product
to maps out of the reversed tensor product. -/
def rightDualTransposeEquiv : (Z →ₗ[E] T) ≃+ (U →ₗ[D] X) where
  toFun := rightDualTranspose k E D M
  invFun g := (rightDualHomEquiv k E D M X).symm.toLinearMap.comp (slice k E D M g)
  left_inv f := by
    ext z
    apply (rightDualHomEquiv k E D M X).injective
    ext p
    simp [slice]
  right_inv g := by
    apply LinearMap.restrictScalars_injective k
    apply hom_ext
    intro p z
    simp [slice]
  map_add' f g := by
    apply LinearMap.restrictScalars_injective k
    apply hom_ext
    intro p z
    simp

variable {X Z}

/-- Forgetting the inverse gives the transpose available without finiteness. -/
theorem rightDualTransposeEquiv_apply (f : Z →ₗ[E] T) :
    rightDualTransposeEquiv k E D M X Z f = rightDualTranspose k E D M f := (rfl)

/-- The transpose contracts a right-linear form against the image of a vector. -/
@[simp]
theorem rightDualTransposeEquiv_tmul (f : Z →ₗ[E] T) (p : F) (z : Z) :
    rightDualTransposeEquiv k E D M X Z f (tmul k E p z) = rightDualHom k E D M X (f z) p :=
  rightDualTranspose_tmul k E D M f p z

/-- Evaluate the inverse transpose at a form without choosing a dual basis. -/
@[simp]
theorem rightDualHom_rightDualTransposeEquiv_symm (g : U →ₗ[D] X) (z : Z) (p : F) :
    rightDualHom k E D M X ((rightDualTransposeEquiv k E D M X Z).symm g z) p =
      g (tmul k E p z) := by
  rw [← rightDualTransposeEquiv_tmul, AddEquiv.apply_symm_apply]

end TransposeEquiv

variable [Module.Projective Dᵐᵒᵖ M]

/-- A vector lies in the kernel exactly when every form kills it under the transpose. -/
theorem mem_ker_iff_rightDualTranspose_eq_zero (f : Z →ₗ[E] T) (z : Z) :
    z ∈ LinearMap.ker f ↔ ∀ p : F, rightDualTranspose k E D M f (tmul k E p z) = 0 := by
  rw [LinearMap.mem_ker, ← (injective_iff_map_eq_zero' _).mp (rightDualHom_injective k E D M X)]
  simp [LinearMap.ext_iff]

/-- A map into the tensor product is injective exactly when the transposed arrow
has zero common annihilator in the source space. -/
theorem injective_iff_rightDualTranspose (f : Z →ₗ[E] T) :
    Function.Injective f ↔
      ∀ z : Z, (∀ p : F, rightDualTranspose k E D M f (tmul k E p z) = 0) → z = 0 := by
  simp only [← mem_ker_iff_rightDualTranspose_eq_zero, LinearMap.mem_ker,
    injective_iff_map_eq_zero]

end Transposition

variable [Module k E] [IsScalarTower k E M]
  {Z : Type*} [AddCommGroup Z] [Module k Z] [Module E Z] [IsScalarTower k E Z]
  {Z' : Type*} [AddCommGroup Z'] [Module k Z'] [Module E Z'] [IsScalarTower k E Z']

local notation "U" => BalancedTensorProduct k E F Z

/-- A square of maps into tensor products transposes to a commuting square.
The vertex maps `a` and `b` stay fixed. -/
theorem rightDualTranspose_comm {f : Z →ₗ[E] T} {g : Z' →ₗ[E] BalancedTensorProduct k D M X'}
    (a : X →ₗ[D] X') (b : Z →ₗ[E] Z') (h : ∀ z, lTensor k M a (f z) = g (b z)) (t : U) :
    a (rightDualTranspose k E D M f t) = rightDualTranspose k E D M g (lTensor k F b t) := by
  induction t using induction_on with
  | ht p z => simp [← h]
  | ha u v hu hv => simp [hu, hv]

/-- For a projective right module transposition also reflects commutativity. -/
theorem rightDualTranspose_comm_iff [Module.Projective Dᵐᵒᵖ M]
    (f : Z →ₗ[E] T) (g : Z' →ₗ[E] BalancedTensorProduct k D M X')
    (a : X →ₗ[D] X') (b : Z →ₗ[E] Z') :
    (∀ z, lTensor k M a (f z) = g (b z)) ↔
      ∀ t, a (rightDualTranspose k E D M f t) = rightDualTranspose k E D M g (lTensor k F b t) := by
  refine ⟨rightDualTranspose_comm k E D M a b, fun h z ↦ ?_⟩
  apply rightDualHom_injective k E D M X'
  ext p
  simpa only [rightDualHom_lTensor, lTensor_tmul, rightDualTranspose_tmul] using h (tmul k E p z)

end TauCeti.BalancedTensorProduct
