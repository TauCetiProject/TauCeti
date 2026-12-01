/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Bimodule.AlgebraMonoid
public import TauCeti.Algebra.Homology.DG.Bimodule.DegreeZero
public import TauCeti.Algebra.Homology.DG.Bimodule.Monoid
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Coproducts
public import TauCeti.CategoryTheory.Monoidal.TensorAlgebra.Lift
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.RingTheory.FreeRing

/-!
# The relative tensor algebra of an ordinary bimodule

For a commutative ground ring `k`, a possibly noncommutative `k`-algebra `S`, and an
`S`-bimodule `V` with compatible ground-ring actions, take the coproduct of balanced tensor
powers in the existing bimodule monoidal category. Placing the inputs in cohomological degree
zero leaves every tensor power and the coproduct in degree zero. Tensor length is independent
of this cohomological grading.

The inclusions `base` and `ι` determine algebra maps out of the relative tensor algebra
(`hom_ext`). Given `j : S →ₐ[k] A`, a `k`-linear map `f : V →ₗ[k] A` equivariant for both
base actions over `j` extends uniquely to a `k`-algebra homomorphism (`lift`, `existsUnique_lift`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MulOpposite

namespace TauCeti

universe v u w

variable (k : Type v) (S V : Type u) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

local notation "hS" => isDGAlgebra_zero (trivialGrading k S)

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

/-- On elements the structural map is the base map of the DG monoid realization. -/
theorem base_apply (s : S) : base k S V s = monObjBaseHom T s := (rfl)

/-- The inclusion of the generating bimodule into tensor length one. -/
def ι : V →ₗ[k] RelativeTensorAlgebra k S V := (tensorAlgebraι X).val.toLinearMap.restrictScalars k

@[simp]
theorem ι_smul (a : S) (x : V) : ι k S V (a • x) = base k S V a * ι k S V x := by
  exact (map_smul_left (tensorAlgebraι X) a x).trans (monObjBaseHom_mul_eq_smul T a _).symm

@[simp]
theorem ι_op_smul (a : S) (x : V) : ι k S V (op a • x) = ι k S V x * base k S V a := by
  exact (map_smul (tensorAlgebraι X) (op a) x).trans (mul_monObjBaseHom_eq_op_smul T _ a).symm

private theorem tensorPow_mem_zero (n : ℕ) (x : (tensorPow X n).carrier) :
    x ∈ (tensorPow X n).grading 0 := by
  induction n with
  | zero => exact (mem_tensorUnit_grading_iff hS 0 x).2 (by simp)
  | succ n ih =>
    -- The successor tensor power is the balanced tensor of the generator with the previous power.
    change x ∈ (DGBimoduleCat.tensorObj X (tensorPow X n)).grading 0
    induction x using BalancedTensorProduct.induction_on with
    | ht v w =>
      exact tmul_mem_tensorObj_grading (M := X) (N := tensorPow X n)
        (p := 0) (q := 0) ((isConcentratedInDegreeZero_ofBimodule k S V).mem_grading_zero v) (ih w)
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
  exact fun n ↦ .of_forall_mem_grading_zero (tensorPow_mem_zero k S V n)

section FixedUniverse

variable {k S V} {A : Type u} [Ring A] [Algebra k A] (j : S →ₐ[k] A)

open DGRightModule
open scoped DGAlgHom
local notation "Y" => DGAlgHom.algebraBimodule (DGAlgHom.ofTrivialGrading j)

private def toTarget {P : DGBimoduleCat.{v, u, u, u} hS hS}
    (hP : P.toDGRightModuleCat.IsConcentratedInDegreeZero) (f : P →ₗ[k] A)
    (hl : ∀ (s : S) x, f (s • x) = j s * f x)
    (hr : ∀ (s : S) x, f (op s • x) = f x * j s) : P ⟶ Y := by
  let l : P →ₗ[Sᵐᵒᵖ] Y :=
    { toFun := fun x ↦ ⟨f x⟩
      map_add' := fun x y ↦ RestrictScalars.ext (f.map_add x y)
      map_smul' := fun s x ↦ RestrictScalars.ext <| by
        rw [RingHom.id_apply, RestrictScalars.val_smul_eq, DGAlgHom.ofTrivialGrading_toAlgHom]
        exact hr s.unop x }
  refine ⟨{ toLinearMap := l, map_mem' := ?_, map_d' := ?_ }, ?_⟩
  · intro p x hx
    apply (IsDGRightModule.mem_restrictScalarsGrading_iff (DGAlgHom.ofTrivialGrading j)).2
    rcases hP.mem_grading_iff.1 hx with rfl | rfl
    · simp
    · simp
  · intro x
    apply RestrictScalars.ext
    rw [IsDGRightModule.val_restrictScalarsDifferential, hP.differential_eq_zero]
    simp
  · apply (mem_dgBimoduleHomSubmodule _ _ _).2
    intro s x
    apply RestrictScalars.ext
    rw [DGAlgHom.algebraBimodule_val_smul, DGAlgHom.ofTrivialGrading_apply]
    exact hl s x

variable (f : V →ₗ[k] A)
  (hl : ∀ (s : S) x, f (s • x) = j s * f x)
  (hr : ∀ (s : S) x, f (op s • x) = f x * j s)

private theorem toTarget_apply_val {P : DGBimoduleCat.{v, u, u, u} hS hS}
    (hP : P.toDGRightModuleCat.IsConcentratedInDegreeZero) (g : P →ₗ[k] A)
    (gl : ∀ (s : S) x, g (s • x) = j s * g x)
    (gr : ∀ (s : S) x, g (op s • x) = g x * j s) (x : P) :
    (toTarget j hP g gl gr x).val = g x := rfl

private def liftedMonHom : Mon.mk T ⟶ Mon.mk Y :=
  tensorAlgebraLift (toTarget j (isConcentratedInDegreeZero_ofBimodule k S V) f hl hr)

private local instance : Ring (Y).carrier := monObjRing Y
private local instance : Algebra k (Y).carrier := monObjAlgebra Y

private local instance : GradedAlgebra (Y).grading := monObjGradedAlgebra Y
private local instance : GradedAlgebra (T).grading := monObjGradedAlgebra T

private def targetVal : (Y) →ₐ[k] A :=
  AlgHom.ofLinearMap (A := Y)
    (RestrictScalars.linearEquiv (DGAlgHom.ofTrivialGrading j) A).toLinearMap
    (by
      rw [LinearEquiv.coe_coe, RestrictScalars.linearEquiv_apply, monObj_one_def,
        (DGAlgHom.ofTrivialGrading j).algebraBimodule_one_apply, tensorUnitEquiv_apply]
      exact (DGAlgHom.ofTrivialGrading_apply j 1).trans (map_one j))
    (fun x y ↦ by
      simp only [LinearEquiv.coe_coe, RestrictScalars.linearEquiv_apply]
      rw [monObj_mul_def Y x y]
      exact (DGAlgHom.ofTrivialGrading j).algebraBimodule_mul_tmul x y)

@[simp] private theorem targetVal_apply (x : Y) : targetVal j x = x.val := by
  exact RestrictScalars.linearEquiv_apply ..

private def liftSmall : RelativeTensorAlgebra k S V →ₐ[k] A :=
  (targetVal j).comp
    (monObjMap (M := T) (N := Y) (liftedMonHom j f hl hr).hom).toGradedAlgHom.toAlgHom

private theorem liftSmall_apply_val (x : RelativeTensorAlgebra k S V) :
    liftSmall j f hl hr x = ((liftedMonHom j f hl hr).hom x).val := by
  rw [liftSmall, AlgHom.comp_apply, targetVal_apply]
  exact congrArg RestrictScalars.val (monObjMap_apply _ x)

private theorem liftSmall_ι_apply (x : V) : liftSmall j f hl hr (ι k S V x) = f x := by
  have h := tensorAlgebraι_tensorAlgebraLift_hom (A := Mon.mk Y)
    (toTarget j (isConcentratedInDegreeZero_ofBimodule k S V) f hl hr)
  have he := congrArg (fun (g : X ⟶ Y) ↦ (g x).val) h
  rw [DGBimoduleCat.comp_apply] at he
  rw [liftSmall_apply_val]
  exact he

private theorem liftSmall_base (s : S) : liftSmall j f hl hr (base k S V s) = j s := by
  rw [liftSmall_apply_val, base_apply, apply_monObjBaseHom, monObjBaseHom_apply,
    DGAlgHom.algebraBimodule_one_apply, tensorUnitEquiv_apply]
  exact DGAlgHom.ofTrivialGrading_apply j s

private def ofAlgHom (g : RelativeTensorAlgebra k S V →ₐ[k] A)
    (hb : ∀ s, g (base k S V s) = j s) : Mon.mk T ⟶ Mon.mk Y := by
  let h := isConcentratedInDegreeZero k S V
  let l : T ⟶ Y := toTarget j h g.toLinearMap
    (fun s x ↦ by
      simp only [AlgHom.toLinearMap_apply, ← monObjBaseHom_mul_eq_smul T, map_mul, ← hb,
        base_apply])
    (fun s x ↦ by
      simp only [AlgHom.toLinearMap_apply, ← mul_monObjBaseHom_eq_op_smul T, map_mul, ← hb,
        base_apply])
  have hl (x : (T).carrier) : (l x).val = g x := toTarget_apply_val ..
  refine { hom := l, isMonHom_hom := { one_hom := ?_, mul_hom := ?_ } }
  · apply DGBimoduleCat.hom_ext
    intro x
    apply RestrictScalars.ext
    rw [DGBimoduleCat.comp_apply, hl, DGAlgHom.algebraBimodule_one_apply]
    have hx : tensorUnitEquiv hS x.down = x :=
      (tensorUnitEquiv_apply hS x.down).trans (ULift.up_down x)
    simpa only [base_apply, monObjBaseHom_apply, hx, DGAlgHom.ofTrivialGrading_apply] using
      hb x.down
  · apply tensorObj_hom_ext
    intro x y
    apply RestrictScalars.ext
    rw [DGBimoduleCat.comp_apply, hl, DGBimoduleCat.comp_apply, tensorHom_tmul,
      DGAlgHom.algebraBimodule_mul_tmul, hl, hl]
    exact g.map_mul x y

private theorem hom_ext_small {g g' : RelativeTensorAlgebra k S V →ₐ[k] A}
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
  exact AlgHom.ext fun x ↦ congrArg
    (fun m : Mon.mk T ⟶ Mon.mk (DGAlgHom.ofTrivialGrading j').algebraBimodule ↦ (m.hom x).val) h

end FixedUniverse

/-- The structural base and the generating bimodule generate the whole algebra over `k`. -/
theorem adjoin_range_base_union_range_ι :
    Algebra.adjoin k (Set.range (base k S V) ∪ Set.range (ι k S V)) = ⊤ := by
  let B := Algebra.adjoin k (Set.range (base k S V) ∪ Set.range (ι k S V))
  let j := (base k S V).codRestrict B fun s ↦ Algebra.subset_adjoin (Or.inl ⟨s, rfl⟩)
  let f := (ι k S V).codRestrict B.toSubmodule fun x ↦ Algebra.subset_adjoin (Or.inr ⟨x, rfl⟩)
  let g := liftSmall j f (fun s x ↦ Subtype.ext (ι_smul k S V s x))
    (fun s x ↦ Subtype.ext (ι_op_smul k S V s x))
  have h : B.val.comp g = AlgHom.id k _ := hom_ext_small
    (fun s ↦ congrArg Subtype.val (liftSmall_base _ _ _ _ s))
    (fun x ↦ congrArg Subtype.val (liftSmall_ι_apply _ _ _ _ x))
  apply top_unique
  intro x _
  have hx : (g x : RelativeTensorAlgebra k S V) = x := DFunLike.congr_fun h x
  exact hx ▸ (g x).property

variable {k S V} {A : Type w} [Ring A] [Algebra k A]

/-- Algebra maps out of the relative tensor algebra are determined by their restrictions to the
base and the generating bimodule. -/
@[ext]
theorem hom_ext {g g' : RelativeTensorAlgebra k S V →ₐ[k] A}
    (hb : g.comp (base k S V) = g'.comp (base k S V))
    (hv : g.toLinearMap ∘ₗ ι k S V = g'.toLinearMap ∘ₗ ι k S V) : g = g' := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_range_base_union_range_ι k S V)
  rintro _ (⟨s, rfl⟩ | ⟨x, rfl⟩)
  · exact DFunLike.congr_fun hb s
  · exact DFunLike.congr_fun hv x

variable (j : S →ₐ[k] A) (f : V →ₗ[k] A)
  (hl : ∀ (s : S) x, f (s • x) = j s * f x)
  (hr : ∀ (s : S) x, f (op s • x) = f x * j s)

include hl hr in
private theorem exists_lift :
    ∃ g : RelativeTensorAlgebra k S V →ₐ[k] A,
      (∀ s, g (base k S V s) = j s) ∧ ∀ x, g (ι k S V x) = f x := by
  -- Ring words in the two images give a small cover regardless of the universe of k.
  -- The k-scalars already factor through the image of S.
  let words := FreeRing.lift (Sum.elim j f)
  have hj (s : S) : j s ∈ words.range :=
    ⟨FreeRing.of (Sum.inl s), FreeRing.lift_of _ _⟩
  have hf (x : V) : f x ∈ words.range :=
    ⟨FreeRing.of (Sum.inr x), FreeRing.lift_of _ _⟩
  let B : Subalgebra k A :=
    { words.range.toSubsemiring with
      algebraMap_mem' := fun r ↦ j.commutes r ▸ hj (algebraMap k S r) }
  let _ : Small.{u} B := small_of_surjective words.rangeRestrict_surjective
  let e := Shrink.algEquiv.{u} k B
  let j' := e.symm.toAlgHom.comp (j.codRestrict B hj)
  let fB : V →ₗ[k] B := f.codRestrict B.toSubmodule hf
  have hval (x : V) : (fB x : A) = f x := LinearMap.codRestrict_apply B.toSubmodule f x
  let f' := e.symm.toLinearMap.comp fB
  have hl' (s : S) (x : V) : f' (s • x) = j' s * f' x := by
    apply e.injective
    apply Subtype.ext
    simpa [f', j', hval] using hl s x
  have hr' (s : S) (x : V) : f' (op s • x) = f' x * j' s := by
    apply e.injective
    apply Subtype.ext
    simpa [f', j', hval] using hr s x
  let g := liftSmall j' f' hl' hr'
  refine ⟨B.val.comp (e.toAlgHom.comp g), ?_, ?_⟩
  · intro s
    simp [g, liftSmall_base, j']
  · intro x
    simp [g, liftSmall_ι_apply, f', hval]

/-- Extend a bimodule map to an algebra map over the specified base map in any target universe. -/
def lift : RelativeTensorAlgebra k S V →ₐ[k] A := (exists_lift j f hl hr).choose

@[simp]
theorem lift_base (s : S) : lift j f hl hr (base k S V s) = j s :=
  (exists_lift j f hl hr).choose_spec.1 s

@[simp]
theorem lift_ι_apply (x : V) : lift j f hl hr (ι k S V x) = f x :=
  (exists_lift j f hl hr).choose_spec.2 x

include hl hr in
/-- Each bimodule map has a unique algebra extension commuting with the base map. -/
theorem existsUnique_lift :
    ∃! g : RelativeTensorAlgebra k S V →ₐ[k] A,
      (∀ s, g (base k S V s) = j s) ∧ ∀ x, g (ι k S V x) = f x := by
  refine ⟨lift j f hl hr, ⟨lift_base j f hl hr, lift_ι_apply j f hl hr⟩, ?_⟩
  intro g hg
  exact hom_ext (AlgHom.ext fun s ↦ (hg.1 s).trans (lift_base j f hl hr s).symm)
    (LinearMap.ext fun x ↦ (hg.2 x).trans (lift_ι_apply j f hl hr x).symm)

end RelativeTensorAlgebra

end TauCeti
