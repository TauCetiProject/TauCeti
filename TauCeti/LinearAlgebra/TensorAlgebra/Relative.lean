/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Bimodule.AlgebraMonoid
public import TauCeti.Algebra.Homology.DG.Bimodule.Monoid
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Coproducts
public import TauCeti.CategoryTheory.Monoidal.TensorAlgebra.Lift
public import TauCeti.RingTheory.GradedAlgebra.Trivial

/-!
# The relative tensor algebra of an ordinary bimodule

For a commutative ground ring `k`, a possibly noncommutative `k`-algebra `S`, and an
`S`-bimodule `V` with compatible ground-ring actions, take the coproduct of balanced tensor
powers in the existing bimodule monoidal category. Placing the inputs in cohomological degree
zero leaves every tensor power and the coproduct in degree zero. Tensor length is independent
of this cohomological grading.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MulOpposite

namespace TauCeti

universe v u

variable (k : Type v) (S V : Type u) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

local notation "hS" => isDGAlgebra_zero (trivialGrading k S)

namespace DGBimoduleCat

/-- Place an ordinary bimodule, with its given left and right actions, in degree zero. -/
abbrev ofBimodule : DGBimoduleCat.{v, u, u, u} hS hS := by
  letI : SetLike.GradedSMul (trivialGrading k S) (trivialGrading k V) :=
    { smul_mem := fun {i j a x} ha hx ↦ by
        rw [mem_trivialGrading_iff] at ha hx ⊢
        rcases ha with rfl | rfl
        · rcases hx with rfl | rfl <;> simp
        · simp }
  exact of (ℳ := trivialGrading k V) (dM := 0)
    { toIsDGLeftModule := isDGLeftModule_zero _ _
      leibniz_right := fun _ _ ↦ by simp }

end DGBimoduleCat

open DGBimoduleCat

/-- The ordinary relative tensor algebra over `S`, realized as a ring and a `k`-algebra. -/
abbrev RelativeTensorAlgebra : Type u := (tensorAlgebraObj (ofBimodule k S V)).carrier

namespace RelativeTensorAlgebra

local notation "X" => ofBimodule k S V
local notation "T" => tensorAlgebraObj X

instance : Ring (RelativeTensorAlgebra k S V) := monObjRing T
instance : Algebra k (RelativeTensorAlgebra k S V) := monObjAlgebra T

/-- The structural algebra map from the base into tensor length zero. -/
def base : S →ₐ[k] RelativeTensorAlgebra k S V := (monObjBaseHom T).toGradedAlgHom.toAlgHom

/-- The inclusion of the generating bimodule into tensor length one. -/
def ι : V →ₗ[k] RelativeTensorAlgebra k S V := (tensorAlgebraι X).val.toLinearMap.restrictScalars k

@[simp]
theorem ι_smul (a : S) (x : V) : ι k S V (a • x) = base k S V a * ι k S V x := by
  exact (map_smul_left (tensorAlgebraι X) a x).trans (monObjBaseHom_mul_eq_smul T a _).symm

@[simp]
theorem ι_op_smul (a : S) (x : V) : ι k S V (op a • x) = ι k S V x * base k S V a := by
  exact (map_smul (tensorAlgebraι X) (op a) x).trans (mul_monObjBaseHom_eq_op_smul T _ a).symm

private theorem concentrated_of_mem_zero (P : DGBimoduleCat.{v, u, u, u} hS hS)
    (h : ∀ x : P, x ∈ P.grading 0) : P.toDGRightModuleCat.IsConcentratedInDegreeZero := by
  apply DGRightModuleCat.isConcentratedInDegreeZero_iff.2
  intro p hp
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact (DirectSum.decompose_of_mem_same P.grading hx).symm.trans
    (DirectSum.decompose_of_mem_ne P.grading (h x) hp.symm)

private theorem tensorPow_mem_zero (n : ℕ) (x : (tensorPow X n).carrier) :
    x ∈ (tensorPow X n).grading 0 := by
  induction n with
  | zero => exact (mem_tensorUnit_grading_iff hS 0 x).2 (by simp)
  | succ n ih =>
    change x ∈ (DGBimoduleCat.tensorObj X (tensorPow X n)).grading 0
    induction x using BalancedTensorProduct.induction_on with
    | ht v w =>
      exact tmul_mem_tensorObj_grading (M := X) (N := tensorPow X n)
        (p := 0) (q := 0) (by change v ∈ trivialGrading k V 0; simp) (ih w)
    | ha x y hx hy => exact add_mem hx hy

/-- The auxiliary cohomological grading of the relative tensor algebra is concentrated in degree
zero, so its differential vanishes. -/
theorem isConcentratedInDegreeZero : (T).toDGRightModuleCat.IsConcentratedInDegreeZero := by
  let F : ℕ → DGBimoduleCat.{v, u, u, u} hS hS := tensorPow X
  have hc : HasCoproduct F := ⟨⟨directSumCofan F, directSumCofanIsColimit F⟩⟩
  let e : directSumObj F ≅ T :=
    (directSumCofanIsColimit F).coconePointUniqueUpToIso (@colimit.isColimit _ _ _ _ _ hc)
  apply DGRightModuleCat.IsConcentratedInDegreeZero.of_iso (forgetToRightModuleCat.mapIso e)
  rw [forgetToRightModuleCat_obj]
  apply isConcentratedInDegreeZero_directSumObj
  exact fun n ↦ concentrated_of_mem_zero k S (F n) (tensorPow_mem_zero k S V n)

variable {k S V} {A : Type u} [Ring A] [Algebra k A] (j : S →ₐ[k] A)

private def targetMap : DGAlgHom hS (isDGAlgebra_zero (trivialGrading k A)) where
  toAlgHom := j
  map_mem := by
    intro p s hs
    rcases (mem_trivialGrading_iff k S).1 hs with rfl | rfl <;> simp
  map_d' _ := (map_zero j).symm

open DGRightModule
open scoped DGAlgHom
local notation "Y" => DGAlgHom.algebraBimodule (targetMap j)

private def toTarget {P : DGBimoduleCat.{v, u, u, u} hS hS}
    (hP : P.toDGRightModuleCat.IsConcentratedInDegreeZero) (f : P →ₗ[k] A)
    (hl : ∀ (s : S) x, f (s • x) = j s * f x)
    (hr : ∀ (s : S) x, f (op s • x) = f x * j s) : P ⟶ Y := by
  let l : P →ₗ[Sᵐᵒᵖ] Y :=
    { toFun := fun x ↦ ⟨f x⟩
      map_add' := fun x y ↦ RestrictScalars.ext (f.map_add x y)
      map_smul' := fun s x ↦ RestrictScalars.ext (hr s.unop x) }
  refine ⟨{ toLinearMap := l, map_mem' := ?_, map_d' := ?_ }, ?_⟩
  · intro p x hx
    apply (IsDGRightModule.mem_restrictScalarsGrading_iff (targetMap j)).2
    rcases hP.mem_grading_iff.1 hx with rfl | rfl
    · simp
    · simp
  · intro x
    apply RestrictScalars.ext
    rw [IsDGRightModule.val_restrictScalarsDifferential, hP.differential_eq_zero]
    simp
  · exact (mem_dgBimoduleHomSubmodule _ _ _).2 fun s x ↦ RestrictScalars.ext (hl s x)

private theorem generatorsConcentrated :
    (X).toDGRightModuleCat.IsConcentratedInDegreeZero :=
  DGRightModuleCat.isConcentratedInDegreeZero_iff.2 fun _ hp ↦ trivialGrading_eq_bot k V hp

variable (f : V →ₗ[k] A)
  (hl : ∀ (s : S) x, f (s • x) = j s * f x)
  (hr : ∀ (s : S) x, f (op s • x) = f x * j s)

private def liftedMonHom : Mon.mk T ⟶ Mon.mk Y :=
  tensorAlgebraLift (toTarget j (generatorsConcentrated (k := k) (S := S) (V := V)) f hl hr)

private local instance : Ring (Y).carrier := monObjRing Y
private local instance : Algebra k (Y).carrier := monObjAlgebra Y

private local instance : GradedAlgebra (Y).grading := monObjGradedAlgebra Y
private local instance : GradedAlgebra (T).grading := monObjGradedAlgebra T

private def targetVal : (Y) →ₐ[k] A :=
  AlgHom.ofLinearMap (A := Y) (RestrictScalars.linearEquiv (targetMap j) A).toLinearMap
    (by
      rw [LinearEquiv.coe_coe, RestrictScalars.linearEquiv_apply, monObj_one_def,
        (targetMap j).algebraBimodule_one_apply, tensorUnitEquiv_apply]
      exact map_one j)
    (fun x y ↦ by
      simp only [LinearEquiv.coe_coe, RestrictScalars.linearEquiv_apply]
      rw [monObj_mul_def Y x y]
      exact (targetMap j).algebraBimodule_mul_tmul x y)

/-- Extend a bimodule map to an ordinary algebra map over the specified base map `j`. -/
def lift : RelativeTensorAlgebra k S V →ₐ[k] A :=
  (targetVal j).comp
    (monObjMap (M := T) (N := Y) (liftedMonHom j f hl hr).hom).toGradedAlgHom.toAlgHom

private theorem lift_apply_val (x : RelativeTensorAlgebra k S V) :
    lift j f hl hr x = ((liftedMonHom j f hl hr).hom x).val := by
  change (RestrictScalars.linearEquiv (targetMap j) A)
    (monObjMap (liftedMonHom j f hl hr).hom x) = _
  rw [RestrictScalars.linearEquiv_apply, monObjMap_apply]

@[simp]
theorem lift_ι (x : V) : lift j f hl hr (ι k S V x) = f x := by
  have h := tensorAlgebraι_lift (A := Mon.mk Y)
    (toTarget j (generatorsConcentrated (k := k) (S := S) (V := V)) f hl hr)
  have he := congrArg (fun (g : X ⟶ Y) ↦ (g x).val) h
  rw [DGBimoduleCat.comp_apply] at he
  rw [lift_apply_val]
  exact he

@[simp]
theorem lift_base (s : S) : lift j f hl hr (base k S V s) = j s := by
  rw [lift_apply_val]
  change ((liftedMonHom j f hl hr).hom (monObjBaseHom T s)).val = j s
  rw [apply_monObjBaseHom, monObjBaseHom_apply, DGAlgHom.algebraBimodule_one_apply,
    tensorUnitEquiv_apply]
  rfl

private def ofAlgHom (g : RelativeTensorAlgebra k S V →ₐ[k] A)
    (hb : ∀ s, g (base k S V s) = j s) : Mon.mk T ⟶ Mon.mk Y := by
  let h := isConcentratedInDegreeZero k S V
  let l : T ⟶ Y := toTarget j h g.toLinearMap
    (fun s x ↦ by
      change g (s • x) = j s * g x
      rw [← monObjBaseHom_mul_eq_smul T, map_mul, ← hb]
      rfl)
    (fun s x ↦ by
      change g (op s • x) = g x * j s
      rw [← mul_monObjBaseHom_eq_op_smul T, map_mul, ← hb]
      rfl)
  have hl (x : (T).carrier) : (l x).val = g x := rfl
  refine { hom := l, isMonHom_hom := { one_hom := ?_, mul_hom := ?_ } }
  · apply DGBimoduleCat.hom_ext
    intro x
    apply RestrictScalars.ext
    rw [DGBimoduleCat.comp_apply, hl, DGAlgHom.algebraBimodule_one_apply]
    have hx : tensorUnitEquiv hS x.down = x := by
      rw [tensorUnitEquiv_apply]
      rfl
    have hbase := hb x.down
    change g (monObjBaseHom T x.down) = _ at hbase
    rwa [monObjBaseHom_apply, hx] at hbase
  · apply tensorObj_hom_ext
    intro x y
    apply RestrictScalars.ext
    rw [DGBimoduleCat.comp_apply, hl, DGBimoduleCat.comp_apply, tensorHom_tmul,
      DGAlgHom.algebraBimodule_mul_tmul, hl, hl]
    exact g.map_mul x y

/-- A map out of the relative tensor algebra is determined by its values on the base and
on the generating bimodule. -/
theorem hom_ext {g g' : RelativeTensorAlgebra k S V →ₐ[k] A}
    (hb : ∀ s, g (base k S V s) = g' (base k S V s))
    (hv : ∀ x, g (ι k S V x) = g' (ι k S V x)) : g = g' := by
  let j' := g'.comp (base k S V)
  let a := ofAlgHom j' g hb
  let b := ofAlgHom j' g' (fun _ ↦ rfl)
  have h : a = b := by
    apply tensorAlgebra_hom_ext_generator
    apply DGBimoduleCat.hom_ext
    intro x
    rw [DGBimoduleCat.comp_apply, DGBimoduleCat.comp_apply]
    exact RestrictScalars.ext (hv x)
  exact AlgHom.ext fun x ↦ congrArg (fun m : Mon.mk T ⟶ Mon.mk (targetMap j').algebraBimodule ↦
    (m.hom x).val) h

include hl hr in
/-- Each bimodule map has a unique algebra extension commuting with the base map. -/
theorem existsUnique_lift :
    ∃! g : RelativeTensorAlgebra k S V →ₐ[k] A,
      (∀ s, g (base k S V s) = j s) ∧ ∀ x, g (ι k S V x) = f x :=
  ⟨lift j f hl hr, ⟨lift_base j f hl hr, lift_ι j f hl hr⟩,
    fun _ hg ↦ hom_ext (fun s ↦ (hg.1 s).trans (lift_base j f hl hr s).symm)
      (fun x ↦ (hg.2 x).trans (lift_ι j f hl hr x).symm)⟩

end RelativeTensorAlgebra

end TauCeti
