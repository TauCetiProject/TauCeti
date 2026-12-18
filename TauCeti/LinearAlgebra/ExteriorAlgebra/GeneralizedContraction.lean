/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Generalized interior product on exterior algebras

For a commutative ring `R`, `R`-modules `M` and `N`, and an `R`-linear map `φ : M →ₗ[R] N`,
Katz ([Kat72, (1.2.2.1)–(1.2.2.2)]) defines the **generalized interior product**
`I(φ) : ⋀^v M → N ⊗[R] ⋀^{v-1} M` by
`I(φ)(m₁ ∧ … ∧ m_v) = ∑_{j=1}^v (-1)^{j-1} φ(m_j) ⊗ (m₁ ∧ … ∧ m̂_j ∧ … ∧ m_v)`.

This file constructs `ExteriorAlgebra.generalizedContractLeft φ` as an `R`-linear map
`ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M` via the universal property of
`ExteriorAlgebra R M` acting on `ExteriorAlgebra R M × (N ⊗[R] ExteriorAlgebra R M)`.

## Main definitions

* `ExteriorAlgebra.generalizedContractLeft`: for `φ : M →ₗ[R] N`, the degree-`-1`
  twisted derivation `ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M`.

## Main results

* `ExteriorAlgebra.generalizedContractLeft_algebraMap`: vanishes on scalars (`0`-forms).
* `ExteriorAlgebra.generalizedContractLeft_ι`: sends `ι R m` to `φ m ⊗ₜ 1`.
* `ExteriorAlgebra.generalizedContractLeft_mul`: twisted Leibniz rule
  `I(φ)(x * y) = (id ⊗ (· * y))(I(φ) x) + (id ⊗ (involute x * ·))(I(φ) y)`.
* `ExteriorAlgebra.generalizedContractLeft_add`, `generalizedContractLeft_smul`,
  `generalizedContractLeft_zero`: `R`-linearity in `φ`.
* `ExteriorAlgebra.rTensor_generalizedContractLeft`: naturality in `N` along
  `ψ : N →ₗ[R] P`.
* `ExteriorAlgebra.lid_generalizedContractLeft`: specialization `N = R` recovers
  `CliffordAlgebra.contractLeft`.
-/

public section

open CliffordAlgebra TensorProduct

namespace ExteriorAlgebra

section Basic

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

private theorem lTensor_mulLeft_add (x y : ExteriorAlgebra R M)
    (z : N ⊗[R] ExteriorAlgebra R M) :
    LinearMap.lTensor N (LinearMap.mulLeft R (x + y)) z =
      LinearMap.lTensor N (LinearMap.mulLeft R x) z +
        LinearMap.lTensor N (LinearMap.mulLeft R y) z := by
  induction z using TensorProduct.inductionOn with
  | tmul n w => simp [LinearMap.lTensor_tmul, add_mul, tmul_add]
  | add u v ihu ihv => rw [map_add, map_add, map_add, ihu, ihv]; abel

private theorem lTensor_mulLeft_smul (r : R) (x : ExteriorAlgebra R M)
    (z : N ⊗[R] ExteriorAlgebra R M) :
    LinearMap.lTensor N (LinearMap.mulLeft R (r • x)) z =
      r • LinearMap.lTensor N (LinearMap.mulLeft R x) z := by
  induction z using TensorProduct.inductionOn with
  | tmul n w => simp [LinearMap.lTensor_tmul, tmul_smul]
  | add u v ihu ihv => rw [map_add, map_add, smul_add, ihu, ihv]

private def stepEnd (φ : M →ₗ[R] N) :
    M →ₗ[R] Module.End R (ExteriorAlgebra R M × (N ⊗[R] ExteriorAlgebra R M)) where
  toFun m :=
    { toFun := fun p ↦
        (ExteriorAlgebra.ι R m * p.1,
          φ m ⊗ₜ[R] p.1 - LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) p.2)
      map_add' := fun p q ↦ by
        ext <;> simp [mul_add, tmul_add, map_add, sub_add_sub_comm]
      map_smul' := fun r p ↦ by
        ext <;> simp [tmul_smul, map_smul, smul_sub] }
  map_add' m₁ m₂ := by
    refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_
    · change ExteriorAlgebra.ι R (m₁ + m₂) * p.1 =
        ExteriorAlgebra.ι R m₁ * p.1 + ExteriorAlgebra.ι R m₂ * p.1
      rw [map_add, add_mul]
    · change φ (m₁ + m₂) ⊗ₜ[R] p.1 -
          LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R (m₁ + m₂))) p.2 =
        (φ m₁ ⊗ₜ[R] p.1 - LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m₁)) p.2) +
          (φ m₂ ⊗ₜ[R] p.1 - LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m₂)) p.2)
      rw [map_add, add_tmul, map_add, lTensor_mulLeft_add]
      abel
  map_smul' r m := by
    refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_
    · change ExteriorAlgebra.ι R (r • m) * p.1 = r • (ExteriorAlgebra.ι R m * p.1)
      rw [map_smul, smul_mul_assoc]
    · change φ (r • m) ⊗ₜ[R] p.1 -
          LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R (r • m))) p.2 =
        r • (φ m ⊗ₜ[R] p.1 - LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) p.2)
      rw [map_smul, ← smul_tmul', map_smul, lTensor_mulLeft_smul, smul_sub]

private theorem stepEnd_sq_zero (φ : M →ₗ[R] N) (m : M) :
    stepEnd φ m * stepEnd φ m = 0 := by
  refine LinearMap.ext fun ⟨x, z⟩ ↦ Prod.ext ?_ ?_
  · change ExteriorAlgebra.ι R m * (ExteriorAlgebra.ι R m * x) = 0
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  · change φ m ⊗ₜ[R] (ExteriorAlgebra.ι R m * x) -
      LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m))
        (φ m ⊗ₜ[R] x - LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) z) = 0
    rw [map_sub, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, sub_sub_cancel]
    have hcomp :
        LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) ∘ₗ
          LinearMap.lTensor N (LinearMap.mulLeft R (ExteriorAlgebra.ι R m)) = 0 := by
      rw [← LinearMap.lTensor_comp]
      have hmul :
          LinearMap.mulLeft R (ExteriorAlgebra.ι R m) ∘ₗ
            LinearMap.mulLeft R (ExteriorAlgebra.ι R m) = 0 := by
        refine LinearMap.ext fun y ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply,
          ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      rw [hmul, LinearMap.lTensor_zero]
    exact LinearMap.congr_fun hcomp z

private noncomputable def actionAlgHom (φ : M →ₗ[R] N) :
    ExteriorAlgebra R M →ₐ[R]
      Module.End R (ExteriorAlgebra R M × (N ⊗[R] ExteriorAlgebra R M)) :=
  ExteriorAlgebra.lift R ⟨stepEnd φ, stepEnd_sq_zero φ⟩

/-- The **generalized interior product**
`I(φ) : ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M`
associated to an `R`-linear map `φ : M →ₗ[R] N` ([Kat72, (1.2.2.1)–(1.2.2.2)]). -/
noncomputable def generalizedContractLeft (φ : M →ₗ[R] N) :
    ExteriorAlgebra R M →ₗ[R] N ⊗[R] ExteriorAlgebra R M where
  toFun x := (actionAlgHom φ x (1, 0)).2
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

/-- `generalizedContractLeft` vanishes on scalars (`0`-forms). -/
@[simp]
theorem generalizedContractLeft_algebraMap (φ : M →ₗ[R] N) (r : R) :
    generalizedContractLeft φ (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  simp [generalizedContractLeft, actionAlgHom, Module.algebraMap_end_apply]

/-- `generalizedContractLeft` sends a degree-one generator `ι R m` to `φ m ⊗ₜ 1`. -/
@[simp]
theorem generalizedContractLeft_ι (φ : M →ₗ[R] N) (m : M) :
    generalizedContractLeft φ (ExteriorAlgebra.ι R m) = φ m ⊗ₜ[R] 1 := by
  simp [generalizedContractLeft, actionAlgHom, stepEnd]

private theorem actionAlgHom_apply (φ : M →ₗ[R] N) (x y : ExteriorAlgebra R M)
    (z : N ⊗[R] ExteriorAlgebra R M) :
    actionAlgHom φ x (y, z) =
      (x * y,
        LinearMap.lTensor N (LinearMap.mulRight R y) (generalizedContractLeft φ x) +
          LinearMap.lTensor N
            (LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) x)) z) := by
  induction x using ExteriorAlgebra.induction generalizing y z with
  | algebraMap r =>
    have hinv : involute (Q := (0 : QuadraticForm R M)) (algebraMap R (ExteriorAlgebra R M) r) =
        algebraMap R (ExteriorAlgebra R M) r := involute.commutes r
    rw [AlgHom.commutes]
    refine Prod.ext ?_ ?_
    · rw [Module.algebraMap_end_apply, Prod.smul_fst, Algebra.smul_def]
    · rw [Module.algebraMap_end_apply, Prod.smul_snd, generalizedContractLeft_algebraMap, map_zero,
        zero_add, hinv]
      induction z using TensorProduct.inductionOn with
      | tmul n w =>
        simp [LinearMap.lTensor_tmul, ← Algebra.smul_def, tmul_smul]
      | add z₁ z₂ ih₁ ih₂ =>
        rw [smul_add, map_add, ih₁, ih₂]
  | ι m =>
    refine Prod.ext ?_ ?_
    · simp [actionAlgHom, stepEnd]
    · simp only [actionAlgHom, ExteriorAlgebra.lift_ι_apply, stepEnd, LinearMap.coe_mk,
        AddHom.coe_mk, generalizedContractLeft_ι, LinearMap.lTensor_tmul, LinearMap.mulRight_apply,
        one_mul, involute_ι, sub_eq_add_neg]
      congr 1
      have hneg := lTensor_mulLeft_smul (N := N) (-1 : R) (ExteriorAlgebra.ι R m) z
      simpa only [neg_one_smul] using hneg.symm
  | mul a b iha ihb =>
    have hmul : ∀ p, actionAlgHom φ (a * b) p = actionAlgHom φ a (actionAlgHom φ b p) :=
      fun p ↦ by rw [map_mul]; rfl
    have hI : generalizedContractLeft φ (a * b) =
        LinearMap.lTensor N (LinearMap.mulRight R b) (generalizedContractLeft φ a) +
          LinearMap.lTensor N
            (LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) a))
            (generalizedContractLeft φ b) := by
      change (actionAlgHom φ (a * b) (1, 0)).2 = _
      rw [hmul (1, 0), ihb 1 0, iha (b * 1) _]
      simp [map_zero, add_zero, mul_one]
    rw [hmul (y, z), ihb y z, iha (b * y) _, hI]
    clear hmul
    refine Prod.ext ?_ ?_
    · simp [mul_assoc]
    · simp only [map_add, add_assoc]
      congr 1
      · induction generalizedContractLeft φ a using TensorProduct.inductionOn with
        | tmul n w => simp [LinearMap.lTensor_tmul, mul_assoc]
        | add u v ihu ihv => simp only [map_add, ihu, ihv]
      · congr 1
        · induction generalizedContractLeft φ b using TensorProduct.inductionOn with
          | tmul n w => simp [LinearMap.lTensor_tmul, mul_assoc]
          | add u v ihu ihv => simp only [map_add, ihu, ihv]
        · induction z using TensorProduct.inductionOn with
          | tmul n w => simp [LinearMap.lTensor_tmul, map_mul]
          | add u v ihu ihv => simp only [map_add, ihu, ihv]
  | add a b iha ihb =>
    have hadd : actionAlgHom φ (a + b) (y, z) =
        actionAlgHom φ a (y, z) + actionAlgHom φ b (y, z) := by
      rw [map_add]
      rfl
    rw [hadd, iha y z, ihb y z]
    refine Prod.ext ?_ ?_
    · simp [add_mul]
    · simp only [Prod.snd_add, map_add, lTensor_mulLeft_add]
      abel

/-- **Twisted Leibniz rule for `generalizedContractLeft`**:
`I(φ)(x * y) = (id ⊗ (· * y))(I(φ) x) + (id ⊗ (involute x * ·))(I(φ) y)`. -/
theorem generalizedContractLeft_mul (φ : M →ₗ[R] N) (x y : ExteriorAlgebra R M) :
    generalizedContractLeft φ (x * y) =
      LinearMap.lTensor N (LinearMap.mulRight R y) (generalizedContractLeft φ x) +
        LinearMap.lTensor N
          (LinearMap.mulLeft R (involute (Q := (0 : QuadraticForm R M)) x))
          (generalizedContractLeft φ y) := by
  have h : generalizedContractLeft φ (x * y) = (actionAlgHom φ (x * y) (1, 0)).2 := rfl
  rw [h, map_mul]
  change (actionAlgHom φ x (actionAlgHom φ y (1, 0))).2 = _
  rw [actionAlgHom_apply φ y 1 0, actionAlgHom_apply φ x (y * 1) _]
  simp

/-- `generalizedContractLeft` vanishes on the zero map. -/
@[simp]
theorem generalizedContractLeft_zero :
    generalizedContractLeft (0 : M →ₗ[R] N) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b iha ihb => simp [generalizedContractLeft_mul, iha, ihb]
  | add a b iha ihb => simp [map_add, iha, ihb]

/-- `generalizedContractLeft` is additive in `φ`. -/
@[simp]
theorem generalizedContractLeft_add (φ₁ φ₂ : M →ₗ[R] N) :
    generalizedContractLeft (φ₁ + φ₂) =
      generalizedContractLeft φ₁ + generalizedContractLeft φ₂ := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [add_tmul]
  | mul a b iha ihb =>
    simp only [LinearMap.add_apply] at iha ihb ⊢
    rw [generalizedContractLeft_mul, generalizedContractLeft_mul, generalizedContractLeft_mul,
      iha, ihb, map_add, map_add]
    abel
  | add a b iha ihb =>
    simp only [LinearMap.add_apply, map_add] at iha ihb ⊢
    rw [iha, ihb]

/-- `generalizedContractLeft` is `R`-homogeneous in `φ`. -/
@[simp]
theorem generalizedContractLeft_smul (r : R) (φ : M →ₗ[R] N) :
    generalizedContractLeft (r • φ) = r • generalizedContractLeft φ := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap c => simp
  | ι m => simp [smul_tmul']
  | mul a b iha ihb =>
    simp only [LinearMap.smul_apply] at iha ihb ⊢
    rw [generalizedContractLeft_mul, generalizedContractLeft_mul, iha, ihb,
      map_smul, map_smul, smul_add]
  | add a b iha ihb =>
    simp only [LinearMap.smul_apply, map_add] at iha ihb ⊢
    rw [iha, ihb]

/-- Naturality of `generalizedContractLeft` in the target module `N`. -/
theorem rTensor_generalizedContractLeft (ψ : N →ₗ[R] P) (φ : M →ₗ[R] N)
    (x : ExteriorAlgebra R M) :
    LinearMap.rTensor (ExteriorAlgebra R M) ψ (generalizedContractLeft φ x) =
      generalizedContractLeft (ψ ∘ₗ φ) x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b iha ihb =>
    rw [generalizedContractLeft_mul, generalizedContractLeft_mul, map_add, ← iha, ← ihb]
    congr 1
    · induction generalizedContractLeft φ a using TensorProduct.inductionOn with
      | tmul n w => simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      | add u v ihu ihv => simp [map_add, ihu, ihv]
    · induction generalizedContractLeft φ b using TensorProduct.inductionOn with
      | tmul n w => simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      | add u v ihu ihv => simp [map_add, ihu, ihv]
  | add a b iha ihb => simp [map_add, iha, ihb]

/-- Specializing `N = R` recovers the ordinary left contraction `CliffordAlgebra.contractLeft`. -/
theorem lid_generalizedContractLeft (φ : Module.Dual R M) (x : ExteriorAlgebra R M) :
    TensorProduct.lid R (ExteriorAlgebra R M) (generalizedContractLeft φ x) =
      contractLeft (Q := (0 : QuadraticForm R M)) φ x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [Algebra.algebraMap_eq_smul_one]
  | mul a b iha ihb =>
    rw [generalizedContractLeft_mul, contractLeft_mul, map_add, ← iha, ← ihb]
    congr 1
    · induction generalizedContractLeft φ a using TensorProduct.inductionOn with
      | tmul r w => simp [LinearMap.lTensor_tmul]
      | add u v ihu ihv => simp [map_add, ihu, ihv, add_mul]
    · induction generalizedContractLeft φ b using TensorProduct.inductionOn with
      | tmul r w => simp [LinearMap.lTensor_tmul]
      | add u v ihu ihv => simp [map_add, ihu, ihv, mul_add]
  | add a b iha ihb => simp [map_add, iha, ihb]

end Basic

end ExteriorAlgebra
