/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.RegularFunctionAlgebra.Fibre
public import TauCeti.CategoryTheory.Monoidal.Mod.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import all TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.RegularFunctionAlgebra.Algebra
import all TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.RegularFunctionAlgebra.Fibre
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The identity fibre is symmetric monoidal

The identity-fibre equivalence between internal modules over regular functions and
finite-dimensional vector spaces is symmetric monoidal for the native balanced tensor product.
Evaluation at the identity computes the fibre of a free module, compatibly with the tensor and
unit comparisons of free modules.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BraidedCategory
open scoped TensorProduct MonObj Obj MonoidalLeftAction

namespace TauCeti.EquivariantObject

universe u

attribute [local instance] regularGroupTrivialAction

variable {k : Type u} [Field k]

section InternalAlgebra

variable {H : Type u} [Group H] [Finite H]

local notation "𝓐" => regularFunctions (k := k) (G := H)

local notation "E" => RegularEquivariant H k
local notation "AMod" => Mod E 𝓐

private def forgetTensorLeftIso (X : E) :
    tensorLeft X ⋙ forget H (FGModuleCat.{u} k) ≅
      forget H (FGModuleCat.{u} k) ⋙ tensorLeft X.obj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp; rfl)

private def forgetTensorRightIso (X : E) :
    MonoidalCategory.tensorRight X ⋙ forget H (FGModuleCat.{u} k) ≅
      forget H (FGModuleCat.{u} k) ⋙ MonoidalCategory.tensorRight X.obj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp; rfl)

scoped instance regularTrivialActionPreservesColimits (c : Discrete H) :
    PreservesColimitsOfSize.{0, 0} (actionLeft (FGModuleCat.{u} k) c) :=
  inferInstanceAs (PreservesColimitsOfSize.{0, 0} (𝟭 (FGModuleCat.{u} k)))

scoped instance regularTensorLeftPreservesColimits
    (X : EquivariantObject H (FGModuleCat.{u} k)) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) where
  preservesColimitsOfShape := by
    intro J _
    let F := forget H (FGModuleCat.{u} k)
    let _ : F.IsLeftAdjoint := (cofreeRegularAdjunction (H := H) (k := k)).isLeftAdjoint
    have := preservesColimitsOfShape_of_natIso (J := J) (forgetTensorLeftIso X).symm
    exact preservesColimitsOfShape_of_reflects_of_preserves (tensorLeft X) F

scoped instance regularTensorRightPreservesColimits
    (X : EquivariantObject H (FGModuleCat.{u} k)) :
    PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X) where
  preservesColimitsOfShape := by
    intro J _
    let F := forget H (FGModuleCat.{u} k)
    let _ : F.IsLeftAdjoint := (cofreeRegularAdjunction (H := H) (k := k)).isLeftAdjoint
    have := preservesColimitsOfShape_of_natIso (J := J) (forgetTensorRightIso X).symm
    exact preservesColimitsOfShape_of_reflects_of_preserves (MonoidalCategory.tensorRight X) F

private def fibreTensorProjection (M N : AMod) :
    M.X ⊗ N.X ⟶ (M ⊗ N).X :=
  Mod.tensorπ M N

private abbrev FibreTensor (M N : AMod) :=
  (fibreSubmodule M) ⊗[k] (fibreSubmodule N)

private abbrev tensorFibreSpace (M N : AMod) : FGModuleCat.{u} k :=
  FGModuleCat.of k (FibreTensor M N)

private def tensorSeedLinear (M N : AMod) :
    M.X.obj ⊗[k] N.X.obj →ₗ[k] (H → FibreTensor M N) :=
  LinearMap.pi fun g ↦ TensorProduct.map (transportToFibre M g) (transportToFibre N g)

private theorem tensorSeedLinear_tmul (M N : AMod) (x : M.X.obj) (y : N.X.obj) (g : H) :
    tensorSeedLinear M N (x ⊗ₜ[k] y) g =
      transportToFibre M g x ⊗ₜ[k] transportToFibre N g y :=
  TensorProduct.map_tmul _ _ _ _

private def tensorSeed (M N : AMod) :
    M.X ⊗ N.X ⟶ productObject (H := H) (tensorFibreSpace M N) where
  hom := ⟨ModuleCat.ofHom (tensorSeedLinear M N)⟩
  comm c := by
    simp only [tensorObj_iso, Iso.trans_hom, TrivialAction.actionTensorObjIso_hom,
      tensorIso_hom, Category.assoc]
    apply fgTensor_hom_ext
    intro x y
    funext g
    change ((productObject (H := H) (tensorFibreSpace M N)).iso c).hom.hom.hom
      (tensorSeedLinear M N (x ⊗ₜ[k] y)) g =
        tensorSeedLinear M N
          (actionLinear M.X c.as x ⊗ₜ[k] actionLinear N.X c.as y) g
    rw [productObject_iso_hom_apply, tensorSeedLinear_tmul, tensorSeedLinear_tmul,
      transportToFibre_equivariant, transportToFibre_equivariant]

private theorem tensorSeed_balanced (M N : AMod) :
    ((β_ 𝓐 M.X).inv ≫ γ[𝓐, M.X]) ▷ N.X ≫ tensorSeed M N =
      (α_ M.X 𝓐 N.X).hom ≫ M.X ◁ γ[𝓐, N.X] ≫ tensorSeed M N := by
  apply hom_ext
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro z y
  induction z using TensorProduct.inductionOn with
  | tmul x f =>
    funext g
    let a : H → k := f
    change tensorSeedLinear M N (moduleAct M a x ⊗ₜ[k] y) g =
      tensorSeedLinear M N (x ⊗ₜ[k] moduleAct N a y) g
    rw [tensorSeedLinear_tmul, tensorSeedLinear_tmul, transportToFibre_smul,
      transportToFibre_smul]
    exact (TensorProduct.smul_tmul' (a g) (transportToFibre M g x) (transportToFibre N g y)).trans
      (TensorProduct.tmul_smul (a g) (transportToFibre M g x) (transportToFibre N g y)).symm
  | add z z' hz hz' =>
    simp only [TensorProduct.add_tmul, map_add, hz, hz']

private def tensorQuotientCoordinates (M N : AMod) :
    (M ⊗ N).X ⟶ productObject (H := H) (tensorFibreSpace M N) :=
  Mod.tensorDesc (tensorSeed M N) (tensorSeed_balanced M N)

private theorem tensorQuotientCoordinates_tmul (M N : AMod)
    (x : M.X.obj) (y : N.X.obj) (g : H) :
    (tensorQuotientCoordinates M N).hom.hom.hom
      ((fibreTensorProjection M N).hom.hom.hom (x ⊗ₜ[k] y)) g =
        transportToFibre M g x ⊗ₜ[k] transportToFibre N g y := by
  have h := Mod.tensorπ_tensorDesc (tensorSeed M N) (tensorSeed_balanced M N)
  exact (congrArg (fun z ↦ z.hom.hom.hom (x ⊗ₜ[k] y) g) h).trans
    (tensorSeedLinear_tmul M N x y g)

private def tensorπLinear (M N : AMod) :
    M.X.obj ⊗[k] N.X.obj →ₗ[k] (M ⊗ N).X.obj :=
  (fibreTensorProjection M N).hom.hom.hom

private theorem moduleAct_tensorπ_tmul (M N : AMod) (a : H → k)
    (x : M.X.obj) (y : N.X.obj) :
    moduleAct (M ⊗ N) a (tensorπLinear M N (x ⊗ₜ[k] y)) =
      tensorπLinear M N (moduleAct M a x ⊗ₜ[k] y) := by
  have h := Mod.whiskerLeft_tensorπ_smul M N
  exact congrArg (fun z ↦ z.hom.hom.hom (a ⊗ₜ[k] (x ⊗ₜ[k] y))) h

private theorem tensorπ_balanced_tmul (M N : AMod) (a : H → k)
    (x : M.X.obj) (y : N.X.obj) :
    tensorπLinear M N (moduleAct M a x ⊗ₜ[k] y) =
      tensorπLinear M N (x ⊗ₜ[k] moduleAct N a y) := by
  have h := Mod.tensorπ_condition M N
  exact congrArg (fun z ↦ z.hom.hom.hom ((x ⊗ₜ[k] a) ⊗ₜ[k] y)) h

private theorem transportToFibre_one_val (M : AMod) (x : M.X.obj) :
    (by classical exact (transportToFibre M 1 x).val = moduleAct M (regularDelta 1) x) := by
  classical
  change actionLinear M.X ((1 : H)⁻¹) (moduleAct M (regularDelta 1) x) = _
  rw [inv_one, actionLinear_one]
  rfl

private theorem transportToFibre_one_of_mem (M : AMod) (x : fibreSubmodule M) :
    transportToFibre M 1 x.val = x := by
  classical
  apply Subtype.ext
  exact (transportToFibre_one_val M x.val).trans ((mem_fibreSubmodule M _).mp x.property)

private def tensorFibreForwardUnderlying (M N : AMod) :
    (M ⊗ N).X.obj →ₗ[k] FibreTensor M N :=
  (LinearMap.proj (1 : H)).comp (tensorQuotientCoordinates M N).hom.hom.hom

private def tensorFibreForward (M N : AMod) :
    fibreSubmodule (M ⊗ N) →ₗ[k] FibreTensor M N :=
  (tensorFibreForwardUnderlying M N).comp (fibreSubmodule (M ⊗ N)).subtype

private def tensorFibreInverseUnderlying (M N : AMod) :
    FibreTensor M N →ₗ[k] (M ⊗ N).X.obj :=
  (tensorπLinear M N).comp
    (TensorProduct.map (fibreSubmodule M).subtype (fibreSubmodule N).subtype)

private theorem tensorFibreInverseUnderlying_tmul (M N : AMod)
    (x : fibreSubmodule M) (y : fibreSubmodule N) :
    tensorFibreInverseUnderlying M N (x ⊗ₜ[k] y) =
      tensorπLinear M N (x.val ⊗ₜ[k] y.val) := by
  exact congrArg (fun z ↦ tensorπLinear M N z)
    (TensorProduct.map_tmul (fibreSubmodule M).subtype (fibreSubmodule N).subtype x y)

private def tensorFibreInverse (M N : AMod) :
    FibreTensor M N →ₗ[k] fibreSubmodule (M ⊗ N) := by
  classical
  have hp : (moduleAct (M ⊗ N) (regularDelta 1)).comp (tensorFibreInverseUnderlying M N) =
      tensorFibreInverseUnderlying M N := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply, tensorFibreInverseUnderlying_tmul, moduleAct_tensorπ_tmul,
      (mem_fibreSubmodule M _).mp x.property]
  exact (tensorFibreInverseUnderlying M N).codRestrict _ fun z ↦
    (mem_fibreSubmodule (M ⊗ N) _).mpr (congrArg (fun f ↦ f z) hp)

private theorem tensorπLinear_surjective (M N : AMod) :
    Function.Surjective (tensorπLinear M N) := by
  let F := forget H (FGModuleCat.{u} k)
  let _ : F.IsLeftAdjoint := (cofreeRegularAdjunction (H := H) (k := k)).isLeftAdjoint
  have : Epi (fibreTensorProjection M N) := by
    unfold fibreTensorProjection
    infer_instance
  have h : Epi (F.map (fibreTensorProjection M N)) := F.map_epi _
  exact (FGModuleCat.epi_iff_surjective _).mp h

private theorem tensorFibreForwardInverse (M N : AMod) :
    (tensorFibreForward M N).comp (tensorFibreInverse M N) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x y
  change tensorFibreForwardUnderlying M N (tensorFibreInverseUnderlying M N (x ⊗ₜ[k] y)) =
    x ⊗ₜ[k] y
  rw [tensorFibreInverseUnderlying_tmul]
  have h : tensorFibreForwardUnderlying M N (tensorπLinear M N (x.val ⊗ₜ[k] y.val)) =
      transportToFibre M 1 x.val ⊗ₜ[k] transportToFibre N 1 y.val :=
    tensorQuotientCoordinates_tmul M N x.val y.val 1
  rw [transportToFibre_one_of_mem, transportToFibre_one_of_mem] at h
  exact h

private theorem tensorFibreInverseForwardUnderlying (M N : AMod) :
    (tensorFibreInverseUnderlying M N).comp (tensorFibreForwardUnderlying M N) =
      (by classical exact moduleAct (M ⊗ N) (regularDelta 1)) := by
  classical
  have he : ((tensorFibreInverseUnderlying M N).comp (tensorFibreForwardUnderlying M N)).comp
      (tensorπLinear M N) = (moduleAct (M ⊗ N) (regularDelta 1)).comp (tensorπLinear M N) := by
    apply TensorProduct.ext'
    intro x y
    change tensorFibreInverseUnderlying M N
      (tensorFibreForwardUnderlying M N (tensorπLinear M N (x ⊗ₜ[k] y))) =
        moduleAct (M ⊗ N) (regularDelta 1) (tensorπLinear M N (x ⊗ₜ[k] y))
    have h : tensorFibreForwardUnderlying M N (tensorπLinear M N (x ⊗ₜ[k] y)) =
        transportToFibre M 1 x ⊗ₜ[k] transportToFibre N 1 y :=
      tensorQuotientCoordinates_tmul M N x y 1
    rw [h, tensorFibreInverseUnderlying_tmul, transportToFibre_one_val, transportToFibre_one_val,
      moduleAct_tensorπ_tmul]
    have hproj : moduleAct M (regularDelta 1) (moduleAct M (regularDelta 1) x) =
        moduleAct M (regularDelta 1) x := by
      simpa using moduleAct_delta_delta M 1 1 x
    exact (tensorπ_balanced_tmul M N (regularDelta 1) (moduleAct M (regularDelta 1) x) y).symm.trans
      (congrArg (fun z : M.X.obj ↦ tensorπLinear M N (z ⊗ₜ[k] y)) hproj)
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := tensorπLinear_surjective M N z
  exact congrArg (fun f ↦ f w) he

private theorem tensorFibreInverseForward (M N : AMod) :
    (tensorFibreInverse M N).comp (tensorFibreForward M N) = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((tensorFibreInverseUnderlying M N).comp (tensorFibreForwardUnderlying M N)) x.val =
    x.val
  rw [tensorFibreInverseForwardUnderlying]
  exact (mem_fibreSubmodule (M ⊗ N) _).mp x.property

private def tensorFibreLinearEquiv (M N : AMod) :
    fibreSubmodule (M ⊗ N) ≃ₗ[k] FibreTensor M N :=
  LinearEquiv.ofLinearMap (tensorFibreForward M N) (tensorFibreInverse M N)
    (tensorFibreForwardInverse M N) (tensorFibreInverseForward M N)

private def fibreTensorUnitEquiv :
    k ≃ₗ[k]
      fibreSubmodule (𝟙_ (Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)))) := by
  classical
  let U : AMod := 𝟙_ (Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)))
  let j : k →ₗ[k] (H → k) := LinearMap.toSpanSingleton k (H → k) (regularDelta 1)
  let q : (H → k) →ₗ[k] k := LinearMap.proj 1
  have hj (a : k) : j a ∈ fibreSubmodule U := by
    apply (mem_fibreSubmodule U _).mpr
    change moduleAct (Mod.regular 𝓐) (regularDelta 1) (j a) = j a
    rw [regularModule_act]
    funext g
    by_cases e : g = 1 <;> simp [j, regularDelta, e]
  refine LinearEquiv.ofLinearMap (j.codRestrict _ hj) (q.comp (fibreSubmodule U).subtype) ?_ ?_
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change j (x.val (1 : H)) = x.val
    have hx := (mem_fibreSubmodule U _).mp x.property
    let z : H → k := x.val
    have hδ : (regularDelta (1 : H)) * z = z :=
      (regularModule_act (regularDelta 1) z).symm.trans hx
    funext g
    have hg := congrFun hδ g
    change (regularDelta (1 : H)) g * z g = z g at hg
    change j (z 1) g = z g
    by_cases e : g = 1
    · subst g
      simp [j, regularDelta]
    · simpa [j, regularDelta, e] using hg
  · apply LinearMap.ext
    intro a
    change j a (1 : H) = a
    simp [j, regularDelta]

private theorem tensorFibreInverse_val_tmul (M N : AMod)
    (x : fibreSubmodule M) (y : fibreSubmodule N) :
    (tensorFibreInverse M N (x ⊗ₜ[k] y)).val = tensorπLinear M N (x.val ⊗ₜ[k] y.val) :=
  tensorFibreInverseUnderlying_tmul M N x y

private theorem tensorFibreInverse_natural_tmul {M M' N N' : AMod}
    (f : M ⟶ M') (g : N ⟶ N') (x : fibreSubmodule M) (y : fibreSubmodule N) :
    fibreMap (f ⊗ₘ g) (tensorFibreInverse M N (x ⊗ₜ[k] y)) =
      tensorFibreInverse M' N' (fibreMap f x ⊗ₜ[k] fibreMap g y) := by
  apply Subtype.ext
  have h := Mod.tensorπ_tensorHom_hom f g
  have he := congrArg (fun z ↦ z.hom.hom.hom (x.val ⊗ₜ[k] y.val)) h
  change (f ⊗ₘ g).hom.hom.hom.hom (tensorFibreInverse M N (x ⊗ₜ[k] y)).val =
    (tensorFibreInverse M' N' (fibreMap f x ⊗ₜ[k] fibreMap g y)).val
  rw [tensorFibreInverse_val_tmul, tensorFibreInverse_val_tmul]
  exact he

private def fibreTensorIso (M N : AMod) :
    fibreFunctor.obj M ⊗ fibreFunctor.obj N ≅ fibreFunctor.obj (M ⊗ N) :=
  (tensorFibreLinearEquiv M N).symm.toFGModuleCatIso

private def fibreUnitIso :
    𝟙_ (FGModuleCat.{u} k) ≅
      (fibreFunctor (H := H)).obj (𝟙_ (Mod (RegularEquivariant H k)
        (regularFunctions (k := k) (G := H)))) :=
  (fibreTensorUnitEquiv (H := H)).toFGModuleCatIso

private theorem tensorTriple_ext {U V W T : Type u}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup T] [Module k T]
    {f g : (U ⊗[k] V) ⊗[k] W →ₗ[k] T}
    (h : ∀ x y z, f ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = g ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) : f = g := by
  apply TensorProduct.ext'
  intro w z
  induction w using TensorProduct.inductionOn with
  | tmul x y => exact h x y z
  | add w w' hw hw' => simp only [TensorProduct.add_tmul, map_add, hw, hw']

open Classical in
private theorem fibreAct_smul_delta (M : AMod) (a : k) (x : fibreSubmodule M) :
    moduleAct M (a • regularDelta 1) x.val = a • x.val := by
  have h := (moduleActLinear M x.val).map_smul a (regularDelta 1)
  change _ = a • moduleAct M (regularDelta 1) x.val at h
  rw [(mem_fibreSubmodule M _).mp x.property] at h
  exact h

private theorem fibreTensor_assoc_val (M N P : AMod)
    (x : fibreSubmodule M) (y : fibreSubmodule N) (z : fibreSubmodule P) :
    (α_ M N P).hom.hom.hom.hom.hom
        (tensorFibreInverse (M ⊗ N) P (tensorFibreInverse M N (x ⊗ₜ[k] y) ⊗ₜ[k] z)).val =
      (tensorFibreInverse M (N ⊗ P) (x ⊗ₜ[k] tensorFibreInverse N P (y ⊗ₜ[k] z))).val := by
  rw [tensorFibreInverse_val_tmul, tensorFibreInverse_val_tmul,
    tensorFibreInverse_val_tmul, tensorFibreInverse_val_tmul]
  exact congrArg (fun f ↦ f.hom.hom.hom ((x.val ⊗ₜ[k] y.val) ⊗ₜ[k] z.val))
    (Mod.tensorπ_associator_hom_hom M N P)

/-- The tensor and unit isomorphisms for the identity-fibre functor. -/
def regularFibreMonoidalData :
    (regularFibreEquivalence (H := H) (k := k)).functor.CoreMonoidal where
  εIso := fibreUnitIso
  μIso := fibreTensorIso
  μIso_hom_natural_left f N := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    have h := tensorFibreInverse_natural_tmul f (𝟙 N) x y
    rw [tensorHom_id] at h
    exact h.symm
  μIso_hom_natural_right M g := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    have h := tensorFibreInverse_natural_tmul (𝟙 M) g x y
    rw [id_tensorHom] at h
    exact h.symm
  associativity M N P := by
    apply FGModuleCat.hom_ext
    apply tensorTriple_ext
    intro (x : fibreSubmodule M) (y : fibreSubmodule N) (z : fibreSubmodule P)
    exact Subtype.ext (fibreTensor_assoc_val M N P x y z)
  left_unitality M := by
    classical
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro (a : k) (x : fibreSubmodule M)
    apply Subtype.ext
    let U : AMod := 𝟙_ (Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)))
    change a • x.val = (λ_ M).hom.hom.hom.hom.hom
      (tensorFibreInverse U M ((fibreTensorUnitEquiv (H := H)) a ⊗ₜ[k] x)).val
    rw [tensorFibreInverse_val_tmul]
    let d : H → k := a • regularDelta 1
    have h := congrArg (fun f ↦ f.hom.hom.hom (d ⊗ₜ[k] x.val))
      (Mod.tensorπ_leftUnitor_hom_hom M)
    change _ = moduleAct M d x.val at h
    exact (h.trans (fibreAct_smul_delta M a x)).symm
  right_unitality M := by
    classical
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro (x : fibreSubmodule M) (a : k)
    apply Subtype.ext
    let U : AMod := 𝟙_ (Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)))
    change a • x.val = (ρ_ M).hom.hom.hom.hom.hom
      (tensorFibreInverse M U (x ⊗ₜ[k] (fibreTensorUnitEquiv (H := H)) a)).val
    rw [tensorFibreInverse_val_tmul]
    let d : H → k := a • regularDelta 1
    have h := congrArg (fun f ↦ f.hom.hom.hom (x.val ⊗ₜ[k] d))
      (Mod.tensorπ_rightUnitor_hom_hom M)
    change _ = moduleAct M d x.val at h
    exact (h.trans (fibreAct_smul_delta M a x)).symm

/-- The identity fibre is strong monoidal for the native balanced tensor product. -/
noncomputable instance regularFibreEquivalenceMonoidal :
    (regularFibreEquivalence (H := H) (k := k)).functor.Monoidal := by
  exact (regularFibreMonoidalData (H := H) (k := k)).toMonoidal

/-- The strong monoidal comparison for the identity fibre preserves the symmetry. -/
noncomputable instance regularFibreEquivalenceBraided :
    (regularFibreEquivalence (H := H) (k := k)).functor.Braided where
  braided M N := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro (x : fibreSubmodule M) (y : fibreSubmodule N)
    apply Subtype.ext
    change (β_ M N).hom.hom.hom.hom.hom
        (tensorFibreInverse M N (x ⊗ₜ[k] y)).val =
      (tensorFibreInverse N M (y ⊗ₜ[k] x)).val
    rw [tensorFibreInverse_val_tmul, tensorFibreInverse_val_tmul]
    exact congrArg (fun f ↦ f.hom.hom.hom (x.val ⊗ₜ[k] y.val))
      (Mod.tensorπ_braiding_hom_hom M N)

private abbrev regularFreeModule (X : E) : AMod := (freeMod 𝓐).obj X

private theorem regularFree_act_tmul (X : E) (a f : H → k) (x : X.obj) :
    moduleAct (regularFreeModule X) a (f ⊗ₜ[k] x) = (a * f) ⊗ₜ[k] x := by
  have h := congrArg (fun m : 𝓐 ⊗ (𝓐 ⊗ X) ⟶ 𝓐 ⊗ X ↦
    m.hom.hom.hom (a ⊗ₜ[k] (f ⊗ₜ[k] x))) (freeMod_smul 𝓐 X)
  exact h.trans (congrArg (fun g : H → k ↦ g ⊗ₜ[k] x) (regularMulHom_tmul a f))

private def freeFibreEvalUnderlying (X : E) : (H → k) ⊗[k] X.obj →ₗ[k] X.obj :=
  (TensorProduct.lid k X.obj).toLinearMap.comp
    (TensorProduct.map (LinearMap.proj (1 : H)) LinearMap.id)

omit [Finite H] in
private theorem freeFibreEvalUnderlying_tmul (X : E) (a : H → k) (x : X.obj) :
    freeFibreEvalUnderlying X (a ⊗ₜ[k] x) = a 1 • x := by
  unfold freeFibreEvalUnderlying
  rw [LinearMap.comp_apply, TensorProduct.map_tmul]
  exact TensorProduct.lid_tmul _ _

private def freeFibreEval (X : E) : fibreSubmodule (regularFreeModule X) ≃ₗ[k] X.obj := by
  classical
  let j : X.obj →ₗ[k] (H → k) ⊗[k] X.obj := TensorProduct.mk k (H → k) X.obj (regularDelta 1)
  have hj (x : X.obj) : j x ∈ fibreSubmodule (regularFreeModule X) := by
    apply (mem_fibreSubmodule _ _).mpr
    change moduleAct (regularFreeModule X) (regularDelta 1) (regularDelta 1 ⊗ₜ[k] x) = _
    rw [regularFree_act_tmul, delta_mul_fun]
    simp [j, regularDelta]
    rfl
  refine LinearEquiv.ofLinearMap ((freeFibreEvalUnderlying X).comp (fibreSubmodule _).subtype)
    (j.codRestrict _ hj) ?_ ?_
  · apply LinearMap.ext
    intro x
    change freeFibreEvalUnderlying X (regularDelta 1 ⊗ₜ[k] x) = x
    rw [freeFibreEvalUnderlying_tmul]
    simp [regularDelta]
  · have h : j.comp (freeFibreEvalUnderlying X) =
        moduleAct (regularFreeModule X) (regularDelta 1) := by
      apply TensorProduct.ext'
      intro f x
      change j (freeFibreEvalUnderlying X (f ⊗ₜ[k] x)) =
        moduleAct (regularFreeModule X) (regularDelta 1) (f ⊗ₜ[k] x)
      rw [freeFibreEvalUnderlying_tmul, regularFree_act_tmul, delta_mul_fun]
      change (regularDelta (1 : H)) ⊗ₜ[k] (f 1 • x) = (f 1 • regularDelta 1) ⊗ₜ[k] x
      exact (TensorProduct.tmul_smul (f 1) (regularDelta 1) x).trans
        (TensorProduct.smul_tmul' (f 1) (regularDelta 1) x).symm
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have hw := (mem_fibreSubmodule _ _).mp w.property
    exact (congrArg (fun p ↦ p w.val) h).trans hw

/-- Evaluation at the identity on the first factor identifies the identity fibre of the native
free module with its space of generators. -/
def regularFreeFibreIso :
    freeMod (regularFunctions (k := k) (G := H)) ⋙
      (regularFibreEquivalence (k := k) (H := H)).functor ≅ forget H (FGModuleCat.{u} k) :=
  NatIso.ofComponents (fun X ↦ (freeFibreEval X).toFGModuleCatIso) (by
    intro X Y f
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have he : (freeFibreEvalUnderlying Y).comp
        (TensorProduct.map LinearMap.id f.hom.hom.hom) =
        f.hom.hom.hom.comp (freeFibreEvalUnderlying X) := by
      apply TensorProduct.ext'
      intro a y
      change freeFibreEvalUnderlying Y
          ((TensorProduct.map LinearMap.id f.hom.hom.hom) (a ⊗ₜ[k] y)) =
        f.hom.hom.hom (freeFibreEvalUnderlying X (a ⊗ₜ[k] y))
      rw [TensorProduct.map_tmul, LinearMap.id_apply, freeFibreEvalUnderlying_tmul,
        freeFibreEvalUnderlying_tmul, map_smul]
    exact congrArg (fun p ↦ p x.val) he)

private theorem freeFibreEval_symm_val (X : E) (x : X.obj) :
    (by classical exact
      ((freeFibreEval X).symm x).val = (regularDelta (1 : H) : H → k) ⊗ₜ[k] x) := by
  classical
  rfl

private theorem freeModι_apply (X : E) (x : X.obj) :
    (freeModι 𝓐 X).hom.hom.hom x = (1 : H → k) ⊗ₜ[k] x := by
  rw [freeModι_def]
  change ((1 : k) • (1 : H → k)) ⊗ₜ[k] x = _
  rw [one_smul]

private theorem freeModDesc_apply_tmul {X : E} (M : AMod) (f : X ⟶ M.X)
    (a : H → k) (x : X.obj) :
    (freeModDesc 𝓐 M f).hom.hom.hom.hom (a ⊗ₜ[k] x) =
      moduleAct M a (f.hom.hom.hom x) := by
  have h := congrArg (fun g ↦ g.hom.hom.hom (a ⊗ₜ[k] x)) (freeModDesc_hom 𝓐 M f)
  exact h

/-- Tensor the free generators and extend to a map of native free modules in the direction
from the free module of a tensor product to the balanced tensor of free modules. -/
def regularFreeTensorComparison (X Y : EquivariantObject H (FGModuleCat.{u} k)) :
    (freeMod 𝓐).obj (X ⊗ Y) ⟶ (freeMod 𝓐).obj X ⊗ (freeMod 𝓐).obj Y :=
  freeModDesc 𝓐 _ ((freeModι 𝓐 X ⊗ₘ freeModι 𝓐 Y) ≫ Mod.tensorπ _ _)

/-- The native comparison from the free module on the tensor unit to the regular module. -/
def regularFreeUnitComparison :
    (freeMod 𝓐).obj (𝟙_ (EquivariantObject H (FGModuleCat.{u} k))) ⟶
      𝟙_ (Mod (EquivariantObject H (FGModuleCat.{u} k)) (regularFunctions (k := k) (G := H))) :=
  freeModDesc 𝓐 _ η[𝓐]

/-- The free-module evaluation and the balanced tensor comparison agree on tensors of
generators. In this orientation the free comparison is defined by the native free adjunction. -/
theorem regularFreeFibre_tensorSquare (X Y : EquivariantObject H (FGModuleCat.{u} k)) :
    (regularFreeFibreIso (H := H) (k := k)).inv.app (X ⊗ Y) ≫
      (regularFibreEquivalence (H := H) (k := k)).functor.map (regularFreeTensorComparison X Y) =
    ((regularFreeFibreIso (H := H) (k := k)).inv.app X ⊗ₘ
      (regularFreeFibreIso (H := H) (k := k)).inv.app Y) ≫
      ((regularFibreMonoidalData (H := H) (k := k)).μIso
        ((freeMod 𝓐).obj X) ((freeMod 𝓐).obj Y)).hom := by
  classical
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro (x : X.obj) (y : Y.obj)
  apply Subtype.ext
  let M := regularFreeModule X
  let N := regularFreeModule Y
  let f : X ⊗ Y ⟶ (M ⊗ N).X :=
    (freeModι 𝓐 X ⊗ₘ freeModι 𝓐 Y) ≫ Mod.tensorπ M N
  change (freeModDesc 𝓐 (M ⊗ N) f).hom.hom.hom.hom
      ((freeFibreEval (X ⊗ Y)).symm (x ⊗ₜ[k] y)).val =
    (tensorFibreInverse M N ((freeFibreEval X).symm x ⊗ₜ[k] (freeFibreEval Y).symm y)).val
  rw [tensorFibreInverse_val_tmul, freeFibreEval_symm_val, freeFibreEval_symm_val,
    freeFibreEval_symm_val]
  refine (freeModDesc_apply_tmul (X := X ⊗ Y) (M ⊗ N) f
      (regularDelta (1 : H)) (x ⊗ₜ[k] y)).trans ?_
  have hf : f.hom.hom.hom (x ⊗ₜ[k] y) =
      tensorπLinear M N (((1 : H → k) ⊗ₜ[k] x) ⊗ₜ[k] ((1 : H → k) ⊗ₜ[k] y)) := by
    change tensorπLinear M N
      ((freeModι 𝓐 X).hom.hom.hom x ⊗ₜ[k] (freeModι 𝓐 Y).hom.hom.hom y) = _
    rw [freeModι_apply, freeModι_apply]
    rfl
  rw [hf, moduleAct_tensorπ_tmul, regularFree_act_tmul, mul_one]
  have balanced := tensorπ_balanced_tmul M N (regularDelta 1)
    ((regularDelta 1 : H → k) ⊗ₜ[k] x) ((1 : H → k) ⊗ₜ[k] y)
  rw [regularFree_act_tmul, regularFree_act_tmul, mul_one, delta_mul_fun] at balanced
  have hd : (regularDelta (1 : H) : H → k) 1 = 1 := by simp [regularDelta]
  rw [hd, one_smul] at balanced
  exact balanced

/-- Free-module evaluation sends the native unit comparison to the identity on the ground field. -/
theorem regularFreeFibre_unitSquare :
    (regularFreeFibreIso (H := H) (k := k)).inv.app
        (𝟙_ (EquivariantObject H (FGModuleCat.{u} k))) ≫
      (regularFibreEquivalence (H := H) (k := k)).functor.map
        (regularFreeUnitComparison (H := H) (k := k)) =
    (regularFibreMonoidalData (H := H) (k := k)).εIso.hom := by
  classical
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro (a : k)
  apply Subtype.ext
  let I : E := 𝟙_ (EquivariantObject H (FGModuleCat.{u} k))
  let U : AMod := 𝟙_ (Mod (RegularEquivariant H k) (regularFunctions (k := k) (G := H)))
  change (freeModDesc 𝓐 U η[𝓐]).hom.hom.hom.hom
      ((freeFibreEval I).symm a).val = a • regularDelta 1
  rw [freeFibreEval_symm_val]
  let e : I ⟶ U.X := η[𝓐]
  exact (freeModDesc_apply_tmul U e (regularDelta (1 : H)) a).trans (by
    change moduleAct (Mod.regular 𝓐) (regularDelta 1) (a • (1 : H → k)) = _
    rw [regularModule_act, delta_mul_fun]
    simp
    rfl)

/-- In the balanced tensor product of two regular modules, a pure tensor vanishes precisely
when the pointwise product of its factors vanishes. -/
theorem regularTensorProjection_tmul_eq_zero_iff (f g : H → k) :
    (Mod.tensorπ (Mod.regular (regularFunctions (k := k) (G := H)))
      (Mod.regular (regularFunctions (k := k) (G := H)))).hom.hom.hom (f ⊗ₜ[k] g) = 0 ↔
      f * g = 0 := by
  let M : AMod := Mod.regular 𝓐
  let F := Mod.forget (D := E) 𝓐 ⋙ forget H (FGModuleCat.{u} k)
  let l := F.mapIso (λ_ M)
  let L : (M ⊗ M).X.obj →ₗ[k] M.X.obj := l.hom.hom.hom
  let z := tensorπLinear M M (f ⊗ₜ[k] g)
  have h : L z = f * g :=
    (congrArg (fun p ↦ p.hom.hom.hom (f ⊗ₜ[k] g)) (Mod.tensorπ_leftUnitor_hom_hom M)).trans
      (regularModule_act f g)
  have hinj : Function.Injective L := (FGModuleCat.isoToLinearEquiv l).injective
  change z = 0 ↔ f * g = 0
  constructor
  · intro e
    exact h.symm.trans ((congrArg (fun x ↦ L x) e).trans (map_zero L))
  · intro e
    apply hinj
    exact h.trans (e.trans (map_zero L).symm)

/-- The fibre equivalence in the presentation by equivariant modules over the underlying
algebra, using the native comparison for internal modules. -/
def regularEquivariantModuleFibreEquivalence :
    EquivariantObject H
      (CategoryTheory.Mod (FGModuleCat.{u} k) (regularFunctions (k := k) (G := H)).obj) ≌
      FGModuleCat.{u} k :=
  (modEquivalence (regularFunctions (k := k) (G := H))).symm.trans
    (regularFibreEquivalence (H := H) (k := k))

end InternalAlgebra

end TauCeti.EquivariantObject
