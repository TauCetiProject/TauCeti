/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.Algebra.Category.LatticePair.Monoidal
public import TauCeti.LinearAlgebra.Coevaluation
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.Dual.Lattice

/-!
# Duals of lattice pairs

Let `(T, Ξ)` be a lattice pair over `R` and `A ⊆ B`, where `B` is the total fraction ring of `A`.
Its dual is the `R`-linear dual `T^∨ = Dual R T` with the dual lattice

`Ξ^∨ = {y ∈ B ⊗[R] T^∨ | ⟨y, x⟩ ∈ A for all x ∈ Ξ}`,

where `⟨-, -⟩ : (B ⊗[R] T^∨) × (B ⊗[R] T) → B` is the scalar extension of evaluation. Under
`B ⊗[R] T^∨ ≃ Dual B (B ⊗[R] T)` it consists of the `B`-linear functionals taking `Ξ` into `A`,
and restriction to `Ξ` identifies it with the `A`-linear dual of `Ξ`.

The evaluation `T^∨ ⊗ T → R` and the coevaluation `R → T ⊗ T^∨` are morphisms of lattice pairs, so
`(T, Ξ)^∨` is a dual object and lattice pairs form a rigid category. The dual of `(R, u A)` has the
lattice `u⁻¹ A`, and the dual of a standard pair is the standard pair of the dual module.

## Main definitions

* `TauCeti.LatticePair.dual`: the dual lattice pair.
* `TauCeti.LatticePair.dualMap`: the transpose of a morphism.
* `TauCeti.LatticePair.latticeDualEquiv`: the dual lattice is the `A`-linear dual of the lattice.
* The `ExactPairing X (dual X)` and `RigidCategory` instances.

## Main results

* `TauCeti.LatticePair.mem_lattice_dual_iff`: `y` lies in the dual lattice exactly when
  `⟨y, x⟩ ∈ A` for every `x` in the lattice.
* `TauCeti.LatticePair.algebraMap_latticeDualEquiv_apply`: the functional on `Ξ` attached to
  `y ∈ Ξ^∨` is `x ↦ ⟨y, x⟩`.
* `TauCeti.LatticePair.lattice_dual_line`, `TauCeti.LatticePair.lattice_dual_standard`: the duals
  of the rank-one and of the standard pairs.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Theorem 4.28, <https://arxiv.org/abs/1602.03148>.
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207 (2020), Theorem 14.1.1.
-/

public section

open CategoryTheory Module TensorProduct Submodule
open TensorProduct.AlgebraTensorModule (distribBaseChange tmulBaseChange)
open TauCeti.Module.Dual (baseChangeEvaluation baseChangeEvaluationEquiv
  baseChangeEvaluationEquiv_apply)
open scoped MonoidalCategory

universe u r v w

namespace TauCeti

namespace LatticePair

/-! ### The dual object -/

section Dual

variable {R : Type r} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [CommRing B]
  [Algebra A B] [Algebra R B] [IsFractionRing A B]

/-- The integral dual of the lattice is carried isomorphically onto its image in
`B ⊗[R] Dual R X`. -/
private noncomputable def dualLatticeEquiv (X : LatticePair.{u} R A B) :
    X.lattice.dualLattice B ≃ₗ[A] (X.lattice.dualLattice B).map
      ((baseChangeEvaluationEquiv (R := R) (A := B) (M := X)).symm.toLinearMap.restrictScalars A) :=
  Submodule.equivMapOfInjective
    ((baseChangeEvaluationEquiv (R := R) (A := B) (M := X)).symm.toLinearMap.restrictScalars A)
    (baseChangeEvaluationEquiv (R := R) (A := B) (M := X)).symm.injective _

omit [IsFractionRing A B] in
/-- `dualLatticeEquiv` is the inverse of `B ⊗[R] Dual R X ≃ Dual B (B ⊗[R] X)`. -/
private theorem coe_dualLatticeEquiv_apply (X : LatticePair.{u} R A B)
    (φ : X.lattice.dualLattice B) :
    (dualLatticeEquiv X φ : B ⊗[R] Module.Dual R X) =
      (baseChangeEvaluationEquiv (R := R) (A := B) (M := X)).symm φ :=
  Submodule.coe_equivMapOfInjective_apply ..

/-- The image of the integral dual of the lattice in `B ⊗[R] Dual R X` is free: it is the
`A`-linear dual of the lattice. -/
theorem free_map_dualLattice (X : LatticePair.{u} R A B) :
    Module.Free A ((X.lattice.dualLattice B).map
      ((baseChangeEvaluationEquiv (R := R) (A := B)
        (M := X)).symm.toLinearMap.restrictScalars A)) :=
  .of_equiv ((X.lattice.dualLatticePairing B).toPerfPair.symm.trans (dualLatticeEquiv X))

/-- The **dual** of a lattice pair: the module `Dual R X` with the dual lattice, the vectors `y` of
`B ⊗[R] Dual R X` with `⟨y, x⟩ ∈ A` for every `x` in the lattice of `X`
(`TauCeti.LatticePair.mem_lattice_dual_iff`). -/
noncomputable abbrev dual (X : LatticePair.{u} R A B) : LatticePair.{max u r} R A B :=
  haveI := free_map_dualLattice X
  of (Module.Dual R X) ((X.lattice.dualLattice B).map
    ((baseChangeEvaluationEquiv (R := R) (A := B) (M := X)).symm.toLinearMap.restrictScalars A))

variable (X : LatticePair.{u} R A B)

/-- The lattice of the dual is the integral dual of the lattice, transported along
`Dual B (B ⊗[R] X) ≃ B ⊗[R] Dual R X`. -/
theorem lattice_dual : (dual X).lattice = (X.lattice.dualLattice B).map
    ((baseChangeEvaluationEquiv (R := R) (A := B) (M := X)).symm.toLinearMap.restrictScalars A) :=
  (rfl)

/-- **The dual lattice.** A vector `y` of `B ⊗[R] Dual R X` lies in the lattice of the dual exactly
when, as a functional on `B ⊗[R] X`, it takes the lattice of `X` into `A`. -/
theorem mem_lattice_dual_iff (y : B ⊗[R] Module.Dual R X) :
    y ∈ (dual X).lattice ↔ ∀ x ∈ X.lattice, baseChangeEvaluation y x ∈ (1 : Submodule A B) := by
  rw [lattice_dual, ← mem_dualLattice]
  refine ⟨fun ⟨φ, hφ, hy⟩ ↦ ?_, fun h ↦ ⟨_, h, ?_⟩⟩
  · rw [← hy]
    simpa [← baseChangeEvaluationEquiv_apply] using hφ
  · simp [← baseChangeEvaluationEquiv_apply]

/-- The lattice of the dual is the `A`-linear dual of the lattice: `y` is sent to the functional
`x ↦ ⟨y, x⟩` (`TauCeti.LatticePair.algebraMap_latticeDualEquiv_apply`). -/
noncomputable def latticeDualEquiv : (dual X).lattice ≃ₗ[A] Module.Dual A X.lattice :=
  (dualLatticeEquiv X).symm.trans (X.lattice.dualLatticePairing B).toPerfPair

/-- The functional attached to a vector `y` of the dual lattice is the pairing `x ↦ ⟨y, x⟩`. -/
@[simp]
theorem algebraMap_latticeDualEquiv_apply (y : (dual X).lattice) (x : X.lattice) :
    algebraMap A B (latticeDualEquiv X y x) =
      baseChangeEvaluation (y : B ⊗[R] Module.Dual R X) x := by
  obtain ⟨φ, rfl⟩ := (dualLatticeEquiv X).surjective y
  rw [latticeDualEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearMap.toPerfPair_apply, algebraMap_dualLatticePairing, coe_dualLatticeEquiv_apply,
    ← baseChangeEvaluationEquiv_apply]
  simp

variable {X} {Y Z : LatticePair.{u} R A B}

/-- The transpose of a morphism, as a morphism of the duals. -/
noncomputable def dualMap (f : X ⟶ Y) : dual Y ⟶ dual X :=
  ofHom f.hom.dualMap fun y hy ↦ (mem_lattice_dual_iff X _).2 fun x hx ↦ by
    have h : baseChangeEvaluation (f.hom.dualMap.baseChange B y) x =
        baseChangeEvaluation y (f.hom.baseChange B x) :=
      LinearMap.congr_fun (LinearMap.congr_fun
        (f.hom.baseChangeEvaluation_comp_baseChange_dualMap (A := B)) y) x
    rw [h]
    exact (mem_lattice_dual_iff Y y).1 hy _ (f.baseChange_mem_lattice hx)

@[simp]
theorem hom_dualMap (f : X ⟶ Y) : (dualMap f).hom = f.hom.dualMap := (rfl)

@[simp]
theorem dualMap_id (X : LatticePair.{u} R A B) : dualMap (𝟙 X) = 𝟙 (dual X) :=
  hom_ext LinearMap.dualMap_id

@[simp]
theorem dualMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) : dualMap (f ≫ g) = dualMap g ≫ dualMap f :=
  hom_ext (LinearMap.dualMap_comp_dualMap f.hom g.hom).symm

/-- The dual of the standard pair on `T` is the standard pair on `Dual R T`. -/
theorem lattice_dual_standard [Algebra R A] [IsScalarTower R A B] (T : Type u) [AddCommGroup T]
    [Module R T] [Module.Free R T] [Module.Finite R T] :
    (dual (standard R A B T)).lattice = standardLattice R A B (Module.Dual R T) := by
  classical
  let b := Module.Free.chooseBasis R T
  let e := baseChangeEvaluationEquiv (R := R) (A := B) (M := T)
  have he (i) : e.symm ((b.baseChange B).dualBasis i) = b.dualBasis.baseChange B i := by
    rw [LinearEquiv.symm_apply_eq]
    refine (b.baseChange B).ext fun j ↦ ?_
    simp [e, baseChangeEvaluationEquiv_apply, Module.Dual.baseChangeEvaluation_tmul,
      Finsupp.single_apply, apply_ite (algebraMap R B)]
  rw [lattice_dual, lattice_standard, standardLattice_eq_span_baseChange A B b,
    standardLattice_eq_span_baseChange A B b.dualBasis, Basis.dualLattice_span,
    Submodule.map_span, ← Set.range_comp]
  exact congrArg (fun f ↦ span A (Set.range f)) (funext he)

end Dual

/-! ### Evaluation, coevaluation and rigidity -/

section Rigid

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [CommRing B]
  [Algebra A B] [Algebra R B] [IsFractionRing A B] (X : LatticePair.{u} R A B)

/-- The scalar extension of the evaluation `ℓ ⊗ x ↦ ℓ x` carries the lattice of `X^∨ ⊗ X` into the
unit lattice `A (1 ⊗ 1)`. -/
theorem baseChange_contractLeft_mem_lattice_tensorUnit {z : B ⊗[R] (Module.Dual R X ⊗[R] X)}
    (hz : z ∈ (dual X ⊗ X).lattice) :
    (contractLeft R X).baseChange B z ∈ (𝟙_ (LatticePair.{u} R A B)).lattice := by
  rw [lattice_tensorObj_eq_map₂] at hz
  refine mem_comap.1 ((map₂_le (r := comap
    (((contractLeft R X).baseChange B).restrictScalars A) _)).2 (fun y hy x hx ↦ ?_) hz)
  obtain ⟨a, ha⟩ := mem_one.mp ((mem_lattice_dual_iff X y).1 hy x hx)
  rw [mem_comap, lattice_tensorUnit, mem_span_singleton]
  refine ⟨a, ?_⟩
  simp only [LinearMap.restrictScalars₁₂_apply_apply, LinearMap.restrictScalars_apply,
    TauCeti.Module.Dual.baseChange_contractLeft_tmulBaseChange, ← ha, smul_tmul',
    Algebra.smul_def, mul_one]

/-- The scalar extension of the canonical element `∑ eᵢ ⊗ eᵢ^∨` lies in the lattice of `X ⊗ X^∨`:
for an `A`-basis `fᵢ` of the lattice of `X`, it is `∑ fᵢ fᵢ^∨`. -/
theorem one_tmul_coevaluationTensor_mem_lattice_tensorObj :
    (1 : B) ⊗ₜ[R] coevaluationTensor R X ∈ (X ⊗ dual X).lattice := by
  classical
  let b := Module.Free.chooseBasis A X.lattice
  let f := b.extendOfIsFullLattice B
  rw [← TauCeti.Module.Dual.distribBaseChange_symm_lTensor_coevaluationTensor (A := B),
    f.coevaluationTensor_eq_sum, map_sum, map_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul]
  refine distribBaseChange_symm_tmul_mem_lattice_tensorObj ?_ (mem_map_of_mem ?_)
  · rw [Module.Basis.extendOfIsFullLattice_apply]
    exact (b i).property
  · rw [← Module.Basis.coe_dualBasis, b.dualLattice_eq_span_range_dualBasis]
    exact subset_span ⟨i, rfl⟩

/-- The scalar extension of the coevaluation `1 ↦ ∑ eᵢ ⊗ eᵢ^∨` carries the unit lattice `A (1 ⊗ 1)`
into the lattice of `X ⊗ X^∨`. -/
theorem baseChange_coevaluation_mem_lattice_tensorObj {z : B ⊗[R] R}
    (hz : z ∈ (𝟙_ (LatticePair.{u} R A B)).lattice) :
    (LinearMap.toSpanSingleton R (X ⊗[R] Module.Dual R X)
      (coevaluationTensor R X)).baseChange B z ∈ (X ⊗ dual X).lattice := by
  rw [lattice_tensorUnit] at hz
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
  rw [LinearMap.map_smul_of_tower, LinearMap.baseChange_tmul, LinearMap.toSpanSingleton_apply_one]
  exact smul_mem _ a (one_tmul_coevaluationTensor_mem_lattice_tensorObj X)

/-- The dual `X^∨` is a right dual of `X`: the evaluation `X^∨ ⊗ X ⟶ 𝟙`, `ℓ ⊗ x ↦ ℓ x`, and the
coevaluation `𝟙 ⟶ X ⊗ X^∨`, `1 ↦ ∑ eᵢ ⊗ eᵢ^∨`, satisfy the triangle identities. -/
noncomputable instance exactPairing : ExactPairing X (dual X) where
  coevaluation' := ofHom
    (LinearMap.toSpanSingleton R (X ⊗[R] Module.Dual R X) (coevaluationTensor R X))
    fun _ hz ↦ baseChange_coevaluation_mem_lattice_tensorObj X hz
  evaluation' := ofHom (contractLeft R X) fun _ hz ↦
    baseChange_contractLeft_mem_lattice_tensorUnit X hz
  coevaluation_evaluation' := by
    ext1
    simp only [hom_comp, hom_whiskerLeft, hom_whiskerRight, hom_inv_associator,
      hom_hom_rightUnitor, hom_inv_leftUnitor, LinearMap.comp_assoc]
    exact contractLeft_assoc_coevaluationTensor R X
  evaluation_coevaluation' := by
    ext1
    simp only [hom_comp, hom_whiskerLeft, hom_whiskerRight, hom_hom_associator,
      hom_hom_leftUnitor, hom_inv_rightUnitor, LinearMap.comp_assoc]
    exact contractLeft_assoc_coevaluationTensor' R X

/-- The underlying linear map of the evaluation `ε_ X X^∨` is `ℓ ⊗ x ↦ ℓ x`. -/
@[simp]
theorem hom_exactPairing_evaluation : (ε_ X (dual X)).hom = contractLeft R X := (rfl)

/-- The underlying linear map of the coevaluation `η_ X X^∨` sends `1` to `∑ eᵢ ⊗ eᵢ^∨`. -/
@[simp]
theorem hom_exactPairing_coevaluation :
    (η_ X (dual X)).hom =
      LinearMap.toSpanSingleton R (X ⊗[R] Module.Dual R X) (coevaluationTensor R X) := (rfl)

noncomputable instance : HasRightDual X := ⟨dual X⟩

/-- The right dual `Xᘁ` of a lattice pair is its dual `X^∨`. -/
@[simp]
theorem rightDual_eq_dual : Xᘁ = dual X := (rfl)

noncomputable instance : RightRigidCategory (LatticePair.{u} R A B) where

/-- Lattice pairs form a rigid category: since the category is symmetric monoidal, the right dual
`X^∨` is also a left dual. -/
noncomputable instance : RigidCategory (LatticePair.{u} R A B) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-! ### The dual of a rank-one pair -/

/-- The dual of the lattice `u A` is `u⁻¹ A`: the lattice of the dual of `(R, u A)` is the `A`-span
of `u⁻¹ ⊗ id`. -/
theorem lattice_dual_line (u : Bˣ) :
    (dual (line R A u)).lattice =
      span A {((u⁻¹ : Bˣ) : B) ⊗ₜ[R] (LinearMap.id : Module.Dual R R)} := by
  -- Every vector `y` of `B ⊗[R] Dual R R` is `⟨y, 1 ⊗ 1⟩ ⊗ id`.
  have hy (y : B ⊗[R] Module.Dual R R) :
      baseChangeEvaluation y ((1 : B) ⊗ₜ[R] (1 : R)) ⊗ₜ[R] LinearMap.id = y := by
    induction y using TensorProduct.inductionOn with
    | tmul b ℓ =>
      have hℓ : ℓ 1 • LinearMap.id = ℓ := by ext; simp
      simp [TauCeti.Module.Dual.baseChangeEvaluation_tmul, mul_comm b, ← Algebra.smul_def,
        smul_tmul, hℓ]
    | add y y' hy hy' => rw [map_add, LinearMap.add_apply, add_tmul, hy, hy']
  ext y
  rw [mem_lattice_dual_iff, lattice_line, mem_span_singleton]
  have hu : ((u : B) ⊗ₜ[R] (1 : R) : B ⊗[R] R) = (u : B) • ((1 : B) ⊗ₜ[R] (1 : R)) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := mem_one.mp (h _ (subset_span rfl))
    refine ⟨a, ?_⟩
    rw [hu, map_smul, smul_eq_mul] at ha
    conv_rhs => rw [← hy y]
    simp [smul_tmul', Algebra.smul_def, ha, mul_right_comm (u : B)]
  · rintro ⟨a, rfl⟩ x hx
    obtain ⟨b, rfl⟩ := mem_span_singleton.mp hx
    refine mem_one.mpr ⟨b * a, ?_⟩
    simp [Algebra.smul_def, mul_comm]

end Rigid

end LatticePair

end TauCeti
