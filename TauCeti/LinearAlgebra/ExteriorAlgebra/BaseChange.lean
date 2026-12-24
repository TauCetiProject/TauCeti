/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
-- Private: `Module.Basis.exteriorAlgebra_eq_prod_map_sort` is used only inside a proof.
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Scalar extension of exterior algebras

Mathlib's `ExteriorAlgebra.baseChangeEquiv` identifies `A ⊗[R] ⋀ M` with `⋀ (A ⊗[R] M)` over
arbitrary commutative rings, including in characteristic two, and records its values on
`a ⊗ ι m` and on `ι (a ⊗ m)`. This file extends that API: on the inverse comparison, its value on
an arbitrary generator, on wedges of pure tensors, and its naturality in the module; on the
forward comparison, its value on scalars (`ExteriorAlgebra.baseChangeEquiv_one_tmul_algebraMap`),
its naturality in the module (`ExteriorAlgebra.map_baseChange_baseChangeEquiv`),
its intertwining of scalar-extended interior contraction with contraction by
the scalar-extended functional (`ExteriorAlgebra.baseChangeEquiv_baseChange_contractLeft`) and its
action on exterior basis vectors (`ExteriorAlgebra.baseChangeEquiv_tmul_basis`). It is also
compatible with base change along a tower (`ExteriorAlgebra.map_baseChangeEquiv_trans`) and along
the identity (`ExteriorAlgebra.map_baseChangeEquiv_self`). Finally, the file packages
`x ↦ baseChangeEquiv R M A (1 ⊗ₜ[R] x)` as the `R`-algebra map `ExteriorAlgebra.baseChangeHom`,
recording its values on scalars and generators, its commutation with `CliffordAlgebra.involute`,
and that it preserves the exterior degree.
No flatness or freeness assumption is needed for the basis-free comparisons.
-/

public section

open scoped TensorProduct

namespace ExteriorAlgebra

variable {R : Type*} (A : Type*) {M : Type*}
variable [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- The inverse base-change comparison carries an exterior generator to the scalar extension of
that generator. -/
@[simp]
theorem baseChangeEquiv_symm_ι (x : A ⊗[R] M) :
    (baseChangeEquiv R M A).symm (ι A x) = (ι R).baseChange A x := by
  induction x using TensorProduct.inductionOn with
  | tmul a m => exact baseChangeEquiv_symm_apply R M A a m
  | add x y hx hy => simp only [map_add, hx, hy]

-- Mathlib's `ExteriorAlgebra.baseChangeEquiv_symm_ιMulti_tmul` is not a simp lemma; TauCeti's
-- copy was.
attribute [simp] baseChangeEquiv_symm_ιMulti_tmul

/-- The inverse base-change comparison is natural in the module. -/
@[simp]
theorem baseChangeEquiv_symm_map {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x : ExteriorAlgebra A (A ⊗[R] M)) :
    (baseChangeEquiv R N A).symm (map (f.baseChange A) x) =
      Algebra.TensorProduct.map (AlgHom.id A A) (map f) ((baseChangeEquiv R M A).symm x) := by
  have h : (baseChangeEquiv R N A).symm.toAlgHom.comp (map (f.baseChange A)) =
      (Algebra.TensorProduct.map (AlgHom.id A A) (map f)).comp
        (baseChangeEquiv R M A).symm.toAlgHom := by
    apply hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro a m
    simp
  exact AlgHom.congr_fun h x

/-- The base-change comparison is natural in the module: it intertwines the scalar extension of
`map f` with the exterior-algebra map of the scalar-extended linear map. -/
@[simp]
theorem map_baseChange_baseChangeEquiv {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x : A ⊗[R] ExteriorAlgebra R M) :
    map (f.baseChange A) (baseChangeEquiv R M A x) =
      baseChangeEquiv R N A (Algebra.TensorProduct.map (AlgHom.id A A) (map f) x) := by
  rw [← AlgEquiv.symm_apply_eq, baseChangeEquiv_symm_map, AlgEquiv.symm_apply_apply]

/-- The base-change comparison sends `1 ⊗ r`, for a scalar `r`, to the scalar `r`. -/
@[simp]
theorem baseChangeEquiv_one_tmul_algebraMap (r : R) :
    baseChangeEquiv R M A (1 ⊗ₜ algebraMap R _ r) = algebraMap A _ (algebraMap R A r) := by
  rw [← Algebra.TensorProduct.algebraMap_apply', IsScalarTower.algebraMap_apply R A,
    AlgEquiv.commutes]

section Tower

variable {A} {B N P : Type*} [AddCommGroup N] [Module A N] [CommRing B] [Algebra R B] [Algebra A B]
  [IsScalarTower R A B] [AddCommGroup P] [Module B P]

/-- **Base change of exterior algebras along a tower** `R → A → B`: if `f : A ⊗[R] M → N`,
`g : B ⊗[A] N → P` and `k : B ⊗[R] M → P` satisfy `g (1 ⊗ f (1 ⊗ m)) = k (1 ⊗ m)`, the same holds
for the maps of exterior algebras they induce. -/
theorem map_baseChangeEquiv_trans (f : A ⊗[R] M →ₗ[A] N) (g : B ⊗[A] N →ₗ[B] P)
    (k : B ⊗[R] M →ₗ[B] P) (h : ∀ m, g (1 ⊗ₜ f (1 ⊗ₜ m)) = k (1 ⊗ₜ m)) (x : ExteriorAlgebra R M) :
    map g (baseChangeEquiv A N B (1 ⊗ₜ map f (baseChangeEquiv R M A (1 ⊗ₜ x)))) =
      map k (baseChangeEquiv R M B (1 ⊗ₜ x)) := by
  -- Every map is compatible with products, so it suffices to compare scalars and generators.
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp only [baseChangeEquiv_one_tmul_algebraMap, AlgHom.commutes]
    rw [← IsScalarTower.algebraMap_apply R A B]
  | ι m => simp [baseChangeEquiv_apply, h]
  | mul x y hx hy =>
    simp only [← Algebra.TensorProduct.includeRight_apply, map_mul] at hx hy ⊢
    rw [hx, hy]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

end Tower

/-- **Base change of exterior algebras along the identity**: if `f : R ⊗[R] M → N` sends `1 ⊗ m` to
`g m`, the same holds for the maps of exterior algebras they induce. -/
theorem map_baseChangeEquiv_self {N : Type*} [AddCommGroup N] [Module R N]
    (f : R ⊗[R] M →ₗ[R] N) (g : M →ₗ[R] N) (h : ∀ m, f (1 ⊗ₜ m) = g m) (x : ExteriorAlgebra R M) :
    map f (baseChangeEquiv R M R (1 ⊗ₜ x)) = map g x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp only [baseChangeEquiv_one_tmul_algebraMap, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
  | ι m => simp [baseChangeEquiv_apply, h]
  | mul x y hx hy =>
    simp only [← Algebra.TensorProduct.includeRight_apply, map_mul] at hx hy ⊢
    rw [hx, hy]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- `ExteriorAlgebra.baseChangeEquiv` intertwines the scalar-extended interior contraction by `d`
with interior contraction by `Module.Dual.baseChange A d`. -/
@[simp]
theorem baseChangeEquiv_baseChange_contractLeft (d : Module.Dual R M)
    (x : A ⊗[R] ExteriorAlgebra R M) :
    baseChangeEquiv R M A
        ((CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d).baseChange A x) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (A ⊗[R] M))) (d.baseChange A)
        (baseChangeEquiv R M A x) := by
  let φ : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra A (A ⊗[R] M) :=
    ((baseChangeEquiv R M A).toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  have hφ (y : ExteriorAlgebra R M) : φ y = baseChangeEquiv R M A (1 ⊗ₜ[R] y) := rfl
  let P (y : ExteriorAlgebra R M) : Prop :=
    φ (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d y) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (A ⊗[R] M))) (d.baseChange A) (φ y)
  have h1 : P 1 := by
    simp [P]
  have hmul (a : ExteriorAlgebra R M) : ∀ u, P u → P (a * u) := by
    induction a using ExteriorAlgebra.induction with
    | algebraMap r =>
      intro u hu
      dsimp only [P]
      rw [← Algebra.smul_def, map_smul, map_smul, map_smul, hu, ← algebraMap_smul A r (φ u),
        map_smul, algebraMap_smul]
    | ι m =>
      intro u hu
      have hφm : φ (ι R m) = ι A (1 ⊗ₜ[R] m) := baseChangeEquiv_apply R M A 1 m
      dsimp only [P] at hu ⊢
      rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, hu, map_mul, hφm,
        CliffordAlgebra.contractLeft_ι_mul, Module.Dual.baseChange_apply_tmul, smul_one_smul]
    | mul a b ha hb =>
      intro u hu
      rw [mul_assoc]
      exact ha (b * u) (hb u hu)
    | add a b ha hb =>
      intro u hu
      dsimp only [P]
      rw [add_mul, map_add, map_add, map_add, map_add, ha u hu, hb u hu]
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  | tmul a y =>
    have hy : P y := by simpa only [mul_one] using hmul y 1 h1
    rw [LinearMap.baseChange_tmul, TensorProduct.tmul_eq_smul_one_tmul a,
      TensorProduct.tmul_eq_smul_one_tmul a y, map_smul, map_smul, map_smul, ← hφ, ← hφ]
    exact congrArg (a • ·) hy

/-- `ExteriorAlgebra.baseChangeEquiv` sends a scalar multiple of an exterior basis vector to the
corresponding exterior basis vector of the base-changed basis. -/
@[simp]
theorem baseChangeEquiv_tmul_basis {I : Type*} [LinearOrder I] (b : Module.Basis I R M)
    (a : A) (s : Finset I) :
    baseChangeEquiv R M A (a ⊗ₜ[R] b.ExteriorAlgebra s) =
      a • (b.baseChange A).ExteriorAlgebra s := by
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, b.exteriorAlgebra_eq_prod_map_sort,
    (b.baseChange A).exteriorAlgebra_eq_prod_map_sort,
    ← Algebra.TensorProduct.includeRight_apply (R := R) (A := A), map_list_prod, map_list_prod]
  simp only [List.map_map, Function.comp_def, Algebra.TensorProduct.includeRight_apply,
    baseChangeEquiv_apply, Module.Basis.baseChange_apply]

/-- The canonical `R`-algebra homomorphism `ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra A (A ⊗[R] M)`
sending `x` to `baseChangeEquiv R M A (1 ⊗ₜ[R] x)`. -/
noncomputable def baseChangeHom (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] :
    ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra A (A ⊗[R] M) :=
  ((baseChangeEquiv R M A).toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight

/-- Evaluation of `baseChangeHom` via `baseChangeEquiv`. -/
theorem baseChangeHom_apply (x : ExteriorAlgebra R M) :
    baseChangeHom R A M x = baseChangeEquiv R M A ((1 : A) ⊗ₜ[R] x) :=
  (rfl)

/-- `baseChangeHom` maps scalars along `algebraMap R A`. -/
theorem baseChangeHom_algebraMap (r : R) :
    baseChangeHom R A M (algebraMap R (ExteriorAlgebra R M) r) =
      algebraMap A (ExteriorAlgebra A (A ⊗[R] M)) (algebraMap R A r) := by
  rw [baseChangeHom_apply, baseChangeEquiv_one_tmul_algebraMap]

/-- `baseChangeHom` sends a degree-one generator `ι R m` to `ι A (1 ⊗ₜ[R] m)`. -/
@[simp]
theorem baseChangeHom_ι (m : M) :
    baseChangeHom R A M (ι R m) = ι A ((1 : A) ⊗ₜ[R] m) := by
  rw [baseChangeHom_apply, baseChangeEquiv_apply]

/-- `baseChangeHom` commutes with `CliffordAlgebra.involute`. -/
@[simp]
theorem baseChangeHom_involute (x : ExteriorAlgebra R M) :
    baseChangeHom R A M (CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) x) =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm A (A ⊗[R] M))) (baseChangeHom R A M x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [CliffordAlgebra.involute.commutes]
  | ι m => simp
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

/-- `baseChangeHom` preserves the exterior degree: it carries `⋀[R]^n M` into
`⋀[A]^n (A ⊗[R] M)`. -/
theorem baseChangeHom_mem_exteriorPower {n : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M) :
    baseChangeHom R A M x ∈ ⋀[A]^n (A ⊗[R] M) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [baseChangeHom_algebraMap, exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem _
  | add x y i _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mem_mul m hm i x _ hx =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, baseChangeHom_ι, exteriorPower, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hx

end ExteriorAlgebra
