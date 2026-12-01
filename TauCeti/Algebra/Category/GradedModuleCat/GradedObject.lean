/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Monoidal
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.GradedObject
public import TauCeti.RingTheory.GradedAlgebra.Trivial
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Internally graded modules and graded objects

For an algebra concentrated in degree zero, its action preserves every homogeneous piece.
The equivalence with Mathlib's graded objects takes those pieces as modules over the algebra
in one direction and forms their external direct sum in the other. The morphism formulas
identify degree-preserving linear maps with families of linear maps on the homogeneous pieces.
The functor taking pieces over the base ring also compares reindexing, degreewise coproducts
and graded tensors.

The functors are definitionally equal on objects to the homogeneous pieces and external
direct sums, so component maps accept elements of these modules directly. The equivalence's
functor projections give its unit and counit components the same types as the corresponding
decomposition and recomposition isomorphisms.
-/

public section

open CategoryTheory Limits
open scoped DirectSum TensorProduct

namespace TauCeti.GradedModuleCat

universe u v w

variable {R : Type u} [CommRing R]

section Pieces

variable {A : Type*} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}

/-- The functor taking the homogeneous pieces of a graded module as modules over the base ring. -/
@[expose, implicit_reducible]
def toGradedObjectFunctor :
    GradedModuleCat.{v} 𝒜 ⥤ GradedObject ℤ (ModuleCat.{v} R) where
  obj M := M.grading.toGradedObject
  map {M N} f p := ModuleCat.ofHom <|
    ((f.hom.restrictScalars R).comp (M.grading.piece p).subtype).codRestrict
      (N.grading.piece p) fun x ↦ map_mem f x.property

/-- On a homogeneous piece, the forward functor restricts the underlying linear map. -/
@[simp]
theorem toGradedObjectFunctor_map_apply {M N : GradedModuleCat.{v} 𝒜}
    (f : M ⟶ N) (p : ℤ) (x : M.grading.piece p) :
    Subtype.val (toGradedObjectFunctor.map f p x) = f.hom x :=
  (rfl)

end Pieces

section Trivial

variable {A : Type w} [Ring A] [Algebra R A]

/-- Over a trivially graded algebra, the homogeneous pieces are submodules over the algebra. -/
@[expose, implicit_reducible]
def gradingOverAlgebra (M : GradedModuleCat.{v} (trivialGrading R A)) :
    InternalGrading A M ℤ where
  piece p :=
    { toAddSubmonoid := (M.grading.piece p).toAddSubmonoid
      smul_mem' a _ hx := by
        have ha : a ∈ trivialGrading R A 0 := by simp
        exact zero_vadd ℤ p ▸ M.gradedSMul.smul_mem ha hx }
  isInternal := M.grading.isInternal

/-- Viewing a homogeneous piece as a submodule over the algebra preserves membership. -/
@[simp]
theorem mem_gradingOverAlgebra_piece {M : GradedModuleCat.{v} (trivialGrading R A)}
    {p : ℤ} {x : M} : x ∈ M.gradingOverAlgebra.piece p ↔ x ∈ M.grading.piece p :=
  Iff.rfl

/-- Restricting the scalar action of a homogeneous piece recovers the original submodule. -/
@[simp]
theorem gradingOverAlgebra_piece_restrictScalars
    (M : GradedModuleCat.{v} (trivialGrading R A)) (p : ℤ) :
    (M.gradingOverAlgebra.piece p).restrictScalars R = M.grading.piece p :=
  SetLike.coe_injective rfl

/-- The algebra-valued graded object of homogeneous pieces over a trivially graded algebra. -/
@[expose, implicit_reducible]
def toGradedObjectOverAlgebraFunctor :
    GradedModuleCat.{v} (trivialGrading R A) ⥤ GradedObject ℤ (ModuleCat.{v} A) where
  obj M := M.gradingOverAlgebra.toGradedObject
  map f p := ModuleCat.ofHom <| f.hom.restrict fun _ hx ↦ map_mem f (p := p) hx

/-- The forward functor restricts the algebra-linear map to the given degree. -/
@[simp]
theorem toGradedObjectOverAlgebraFunctor_map_apply {M N : GradedModuleCat.{v} (trivialGrading R A)}
    (f : M ⟶ N) (p : ℤ) (x : M.grading.piece p) :
    Subtype.val (toGradedObjectOverAlgebraFunctor.map f p x) = f.hom x :=
  (rfl)

/-- Make an internally graded module from the external direct sum of a graded object. -/
@[expose, implicit_reducible]
noncomputable def ofGradedObjectFunctor :
    GradedObject ℤ (ModuleCat.{v} A) ⥤ GradedModuleCat.{v} (trivialGrading R A) where
  obj X := by
    let V := ⨁ p : ℤ, X p
    letI := Module.restrictScalars R A V
    letI := IsScalarTower.restrictScalars R A V
    refine
      { carrier := V
        grading :=
          { piece := fun p ↦ (InternalGrading.gradedObjectPiece A X p).restrictScalars R
            isInternal := ?_ }
        gradedSMul := ⟨?_⟩ }
    · -- Restricting the scalar action leaves the additive recomposition map unchanged.
      change DirectSum.IsInternal (InternalGrading.gradedObjectPiece A X)
      rw [← funext (InternalGrading.ofGradedObject_piece A X)]
      exact (InternalGrading.ofGradedObject A X).isInternal
    · intro p q a x ha hx
      rcases (mem_trivialGrading_iff R A).mp ha with rfl | rfl
      · rw [zero_vadd]
        exact (InternalGrading.gradedObjectPiece A X q).smul_mem a hx
      · simp only [zero_smul, Submodule.zero_mem]
  map {X Y} f := ofHom (DirectSum.lmap fun p ↦ (f p).hom) <|
    LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
      simp only [add_zero, Submodule.restrictScalars_mem] at hx ⊢
      obtain ⟨a, rfl⟩ := hx
      exact ⟨f p a, (DirectSum.lmap_lof (fun q ↦ (f q).hom) p a).symm⟩
  map_id _ := hom_ext DirectSum.lmap_id
  map_comp f g := hom_ext (DirectSum.lmap_comp (fun p ↦ (f p).hom) (fun p ↦ (g p).hom))

/-- The inverse functor assembles the component maps by acting on each direct-sum inclusion. -/
@[simp↓]
theorem ofGradedObjectFunctor_map_lof {X Y : GradedObject ℤ (ModuleCat.{v} A)}
    (f : X ⟶ Y) (p : ℤ) (x : X p) :
    (ofGradedObjectFunctor (R := R) |>.map f).hom (DirectSum.lof A ℤ (fun q ↦ X q) p x) =
      DirectSum.lof A ℤ (fun q ↦ Y q) p (f p x) :=
  DirectSum.lmap_lof (fun q ↦ (f q).hom) p x

/-- Decomposing an internally graded module and recomposing its homogeneous pieces gives
the original module, by a degree-preserving isomorphism. -/
noncomputable def ofToGradedObjectIso (M : GradedModuleCat.{v} (trivialGrading R A)) :
    M ≅ ofGradedObjectFunctor.obj (toGradedObjectOverAlgebraFunctor.obj M) := by
  let e := DirectSum.decomposeLinearEquiv M.gradingOverAlgebra.piece
  refine isoMk e fun p x ↦ ?_
  -- Membership in the recomposed piece means membership in the range of its inclusion.
  change x ∈ M.grading.piece p ↔ e x ∈
    InternalGrading.gradedObjectPiece A (toGradedObjectOverAlgebraFunctor.obj M) p
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, (DirectSum.decomposeLinearEquiv_apply_coe _ _ _).symm⟩
  · rintro ⟨y, hy⟩
    have hxy : y.val = x := calc
      _ = e.symm
          (DirectSum.lof A ℤ (fun q ↦ M.gradingOverAlgebra.piece q) p y) :=
        (DirectSum.decomposeLinearEquiv_symm_lof M.gradingOverAlgebra.piece p y).symm
      _ = _ := (congrArg
        (fun z ↦ e.symm z) hy).trans
        (e.symm_apply_apply x)
    exact hxy ▸ y.property

/-- On homogeneous elements the decomposition is the corresponding direct-sum inclusion. -/
@[simp↓]
theorem ofToGradedObjectIso_hom_apply_coe
    (M : GradedModuleCat.{v} (trivialGrading R A)) (p : ℤ) (x : M.grading.piece p) :
    (ofToGradedObjectIso M).hom.hom x =
      DirectSum.lof A ℤ (fun q ↦ M.gradingOverAlgebra.piece q) p x :=
  DirectSum.decomposeLinearEquiv_apply_coe M.gradingOverAlgebra.piece p x

/-- The copy of each component in the external direct sum recovers the original component. -/
noncomputable def ofGradedObjectToGradedObjectOverAlgebraIso
    (X : GradedObject ℤ (ModuleCat.{v} A)) :
    toGradedObjectOverAlgebraFunctor.obj (ofGradedObjectFunctor (R := R) |>.obj X) ≅ X :=
  GradedObject.isoMk _ _ fun p ↦ (InternalGrading.gradedObjectPieceEquiv A X p).symm.toModuleIso

/-- Re-including a recovered component gives the original element of the external direct sum. -/
@[simp]
theorem ofGradedObjectToGradedObjectOverAlgebraIso_hom_apply
    (X : GradedObject ℤ (ModuleCat.{v} A)) (p : ℤ)
    (x : (toGradedObjectOverAlgebraFunctor.obj (ofGradedObjectFunctor (R := R) |>.obj X)) p) :
    DirectSum.lof A ℤ (fun q ↦ X q) p
      ((ofGradedObjectToGradedObjectOverAlgebraIso (R := R) X).hom p x) = x.val := by
  let y : InternalGrading.gradedObjectPiece A X p := x
  -- The counit component is the inverse of the equivalence onto the inclusion's range.
  change DirectSum.lof A ℤ (fun q ↦ X q) p
    ((InternalGrading.gradedObjectPieceEquiv A X p).symm y) = y.val
  simp only [← InternalGrading.gradedObjectPieceEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The inverse component comparison includes a homogeneous element into the external sum. -/
@[simp]
theorem ofGradedObjectToGradedObjectOverAlgebraIso_inv_apply
    (X : GradedObject ℤ (ModuleCat.{v} A)) (p : ℤ)
    (x : X p) :
    ((ofGradedObjectToGradedObjectOverAlgebraIso (R := R) X).inv p x).val =
      DirectSum.lof A ℤ (fun q ↦ X q) p x :=
  InternalGrading.gradedObjectPieceEquiv_apply A X p x

variable (R A) in
/-- Internally graded modules over a trivially graded algebra and Mathlib's graded objects
are equivalent by restriction to homogeneous pieces and external direct sum. -/
@[expose, implicit_reducible]
noncomputable def gradedObjectEquivalence :
    GradedModuleCat.{v} (trivialGrading R A) ≌ GradedObject ℤ (ModuleCat.{v} A) where
  functor := toGradedObjectOverAlgebraFunctor
  inverse := ofGradedObjectFunctor
  unitIso := NatIso.ofComponents ofToGradedObjectIso fun {M N} f ↦ by
    apply hom_ext
    -- The grading uses the carried base module and the morphisms use the carried algebra module.
    apply InternalGrading.linearMap_ext (S := A) M.grading
    intro p x hx
    simp only [hom_comp, LinearMap.comp_apply, Functor.comp_map, Functor.id_map,
      ofToGradedObjectIso_hom_apply_coe M p ⟨x, hx⟩,
      ofToGradedObjectIso_hom_apply_coe N p ⟨f.hom x, map_mem f hx⟩]
    let F := toGradedObjectOverAlgebraFunctor (R := R) (A := A)
    -- Write the inclusions in the grading used by the forward functor.
    change DirectSum.lof A ℤ (fun q ↦ F.obj N q) p (F.map f p ⟨x, hx⟩) =
      (ofGradedObjectFunctor.map (F.map f)).hom
        (DirectSum.lof A ℤ (fun q ↦ F.obj M q) p ⟨x, hx⟩)
    simp only [F, ofGradedObjectFunctor_map_lof]
  counitIso := NatIso.ofComponents (ofGradedObjectToGradedObjectOverAlgebraIso (R := R))
    fun {X Y} f ↦ by
      ext p x
      -- Include both sides back into the external sum to compare their linear maps.
      apply DirectSum.of_injective (β := fun q ↦ Y q) p
      simp only [← DirectSum.lof_eq_of A ℤ, Functor.comp_map, Functor.id_map,
        GradedObject.categoryOfGradedObjects_comp, ModuleCat.comp_apply]
      -- Expose the component maps so their application lemmas match under the inclusions.
      change DirectSum.lof A ℤ (fun q ↦ Y q) p
        ((ofGradedObjectToGradedObjectOverAlgebraIso (R := R) Y).hom p
          (toGradedObjectOverAlgebraFunctor.map (ofGradedObjectFunctor.map f) p x)) =
        DirectSum.lof A ℤ (fun q ↦ Y q) p
          (f p ((ofGradedObjectToGradedObjectOverAlgebraIso (R := R) X).hom p x))
      simp only [ofGradedObjectToGradedObjectOverAlgebraIso_hom_apply,
        toGradedObjectOverAlgebraFunctor_map_apply]
      simp only [← ofGradedObjectFunctor_map_lof (R := R) f,
        ofGradedObjectToGradedObjectOverAlgebraIso_hom_apply]
  functor_unitIso_comp M := by
    ext p x
    simp only [NatIso.ofComponents_hom_app, GradedObject.categoryOfGradedObjects_comp,
      ModuleCat.comp_apply, GradedObject.categoryOfGradedObjects_id, ModuleCat.id_apply]
    apply DirectSum.of_injective (β := fun q ↦ toGradedObjectOverAlgebraFunctor.obj M q) p
    simp only [← DirectSum.lof_eq_of A ℤ, ofGradedObjectToGradedObjectOverAlgebraIso_hom_apply,
      toGradedObjectOverAlgebraFunctor_map_apply, ofToGradedObjectIso_hom_apply_coe]
    -- The forward functor's components are the algebra submodules used by the decomposition.
    rfl

/-- The forward functor of the equivalence takes homogeneous pieces. -/
@[simp]
theorem gradedObjectEquivalence_functor :
    (gradedObjectEquivalence R A).functor = toGradedObjectOverAlgebraFunctor (R := R) (A := A) :=
  (rfl)

/-- The inverse functor of the equivalence forms the external direct sum. -/
@[simp]
theorem gradedObjectEquivalence_inverse :
    (gradedObjectEquivalence R A).inverse = ofGradedObjectFunctor (R := R) :=
  (rfl)

/-- The degreewise comparison after taking a direct sum is the original component isomorphism. -/
@[simp]
theorem gradedObjectEquivalence_counitIso_app (X : GradedObject ℤ (ModuleCat.{v} A)) :
    (gradedObjectEquivalence R A).counitIso.app X =
      ofGradedObjectToGradedObjectOverAlgebraIso (R := R) X :=
  (rfl)

/-- The unit at an internally graded module is its decomposition isomorphism. -/
@[simp]
theorem gradedObjectEquivalence_unitIso_app (M : GradedModuleCat.{v} (trivialGrading R A)) :
    (gradedObjectEquivalence R A).unitIso.app M = ofToGradedObjectIso M :=
  (rfl)

/-- Recomposing a single summand includes its homogeneous element into the original module. -/
@[simp]
theorem ofToGradedObjectIso_inv_apply_lof
    (M : GradedModuleCat.{v} (trivialGrading R A)) (p : ℤ) (x : M.grading.piece p) :
    (ofToGradedObjectIso M).inv.hom (DirectSum.lof A ℤ (fun q ↦ M.gradingOverAlgebra.piece q) p x) =
      (x : M) :=
  DirectSum.decomposeLinearEquiv_symm_lof M.gradingOverAlgebra.piece p x

/-- Taking algebra-module pieces is an equivalence over an algebra concentrated in degree zero. -/
instance : (toGradedObjectOverAlgebraFunctor (R := R) (A := A)).IsEquivalence :=
  (gradedObjectEquivalence R A).isEquivalence_functor

end Trivial

private theorem algebraModule_smul_eq_baseModule_smul
    (M : GradedModuleCat.{v} (trivialGrading R R)) (r : R) (x : M) :
    M.isModule.smul r x = M.isModuleBase.smul r x := by
  -- Both actions are over R, so use the tower field to fix their roles.
  have h := M.isScalarTower.smul_assoc r (1 : R) x
  let := M.isModule
  rw [smul_eq_mul, mul_one, one_smul R] at h
  exact h

/-- Over the trivially graded base ring, the two homogeneous-piece functors are naturally
isomorphic by the identity on the underlying homogeneous elements. -/
def toGradedObjectOverAlgebraFunctorIso :
    (toGradedObjectOverAlgebraFunctor (R := R) (A := R)) ≅
      toGradedObjectFunctor (𝒜 := trivialGrading R R) := by
  refine NatIso.ofComponents (fun M ↦ GradedObject.isoMk _ _ fun p ↦
    LinearEquiv.toModuleIso
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun a x ↦ Subtype.ext <|
          algebraModule_smul_eq_baseModule_smul M a x.val }) ?_
  intro M N f
  ext p x
  -- The component isomorphisms are identity functions, and both maps restrict the same f.
  rfl

/-- The comparison of homogeneous-piece functors retains the underlying homogeneous element. -/
@[simp]
theorem toGradedObjectOverAlgebraFunctorIso_hom_apply
    (M : GradedModuleCat.{v} (trivialGrading R R)) (p : ℤ) (x : M.grading.piece p) :
    toGradedObjectOverAlgebraFunctorIso.hom.app M p x = x :=
  (rfl)

/-- Over the trivially graded base ring, taking the base-module pieces is also an equivalence. -/
instance : (toGradedObjectFunctor (𝒜 := trivialGrading R R)).IsEquivalence :=
  Functor.isEquivalence_of_iso toGradedObjectOverAlgebraFunctorIso

section Shift

variable {A : Type*} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}

/-- Taking homogeneous pieces intertwines the grading shift `M{n}` with Mathlib's shift
by `n` with step `-1`. Both send degree `p` to the original degree `p - n`. -/
def toGradedObjectFunctorShiftIso (n : ℤ) :
    shiftFunctor (𝒜 := 𝒜) n ⋙ toGradedObjectFunctor ≅
      toGradedObjectFunctor ⋙ CategoryTheory.shiftFunctor
        (GradedObjectWithShift (-1 : ℤ) (ModuleCat.{v} R)) n := by
  refine NatIso.ofComponents (fun M ↦ GradedObject.isoMk _ _ fun p ↦
    (LinearEquiv.ofEq _ _ (by simp)).toModuleIso) ?_
  intro M N f
  ext p x
  apply Subtype.ext
  -- The pointwise composite is computed in the grading before forgetting the subtypes.
  change Subtype.val (toGradedObjectFunctor.map ((shiftFunctor n).map f) p x) = f.hom x.val
  rw [toGradedObjectFunctor_map_apply, hom_shiftFunctor_map]

/-- The shift comparison retains the underlying homogeneous element. -/
@[simp↓]
theorem toGradedObjectFunctorShiftIso_hom_apply (n : ℤ) (M : GradedModuleCat.{v} 𝒜)
    (p : ℤ) (x : (M.shiftObj n).grading.piece p) :
    Subtype.val ((toGradedObjectFunctorShiftIso n).hom.app M p x) = x.val :=
  LinearEquiv.coe_ofEq_apply (by simp) x

end Shift

section Coproduct

variable {A : Type*} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}

/-- In each degree, the external direct sum of the homogeneous pieces is the homogeneous
piece of the coproduct of internally graded modules. -/
noncomputable def toGradedObjectFunctorCoproductIso {J : Type w}
    (M : J → GradedModuleCat.{max v w} 𝒜) (p : ℤ) :
    ∐ (fun j ↦ toGradedObjectFunctor.obj (M j) p) ≅
      toGradedObjectFunctor.obj (coproductCofan M).pt p := by
  classical
  let G := fun j ↦ (M j).grading
  exact ModuleCat.coprodIsoDirectSum _ ≪≫
    ((InternalGrading.directSumPieceEquiv G p).trans
      (LinearEquiv.ofEq _ _ (InternalGrading.directSum_piece G p).symm)).toModuleIso

/-- The comparison sends each coproduct injection to the restriction of the direct-sum inclusion. -/
@[reassoc (attr := simp)]
theorem ι_toGradedObjectFunctorCoproductIso_hom {J : Type w}
    (M : J → GradedModuleCat.{max v w} 𝒜) (p : ℤ) (j : J) :
    Sigma.ι (fun j ↦ toGradedObjectFunctor.obj (M j) p) j ≫
      (toGradedObjectFunctorCoproductIso M p).hom =
      toGradedObjectFunctor.map ((coproductCofan M).inj j) p := by
  classical
  rw [toGradedObjectFunctorCoproductIso, Iso.trans_hom, ← Category.assoc,
    ModuleCat.ι_coprodIsoDirectSum_hom]
  apply ModuleCat.hom_ext
  ext x
  apply Subtype.ext
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    toGradedObjectFunctor_map_apply]
  rw [hom_coproductCofan_inj, DirectSum.lof_eq_of A, ← DirectSum.lof_eq_of R]
  -- The carrier coercion forgets the transport along the equality of degree pieces.
  change ((InternalGrading.directSumPieceEquiv (fun j ↦ (M j).grading) p
    (DirectSum.lof R J (fun j ↦ (M j).grading.piece p) j x)).val : ⨁ j, M j) = _
  simp only [InternalGrading.directSumPieceEquiv_apply, InternalGrading.directSumPieceInclusion_lof]

end Coproduct

section Tensor

open scoped MonoidalCategory
open GradedObject.Monoidal

variable (M N : GradedModuleCat.{u} (trivialGrading R R))

private def tensorBaseEquiv :
    (M ⊗[R] N) ≃ₗ[R] (M ⊗ N : GradedModuleCat (trivialGrading R R)) := by
  -- The expected type fixes the actions on each tensor product and the linearity ring.
  apply (config := { synthAssignedInstances := false, allowSynthFailures := true })
    TensorProduct.equivOfCompatibleSMul
  -- The reverse balancing law moves the algebra action across the base tensor product.
  apply (config := { synthAssignedInstances := false }) TensorProduct.CompatibleSMul.mk
  intro r m n
  let := M.isModuleBase
  let := N.isModuleBase
  let tmul := TensorProduct.tmul R (M := M) (N := N)
  calc
    _ = tmul (M.isModuleBase.smul r m) n :=
      congrArg (tmul · n) (algebraModule_smul_eq_baseModule_smul M r m)
    _ = tmul m (N.isModuleBase.smul r n) := TensorProduct.smul_tmul (R := R) r m n
    _ = _ := congrArg (tmul m) (algebraModule_smul_eq_baseModule_smul N r n).symm

/-- Taking homogeneous pieces identifies the tensor in the existing graded-module category
with Mathlib's degreewise tensor product. -/
noncomputable def toGradedObjectFunctorTensorIso :
    GradedObject.Monoidal.tensorObj (toGradedObjectFunctor.obj M) (toGradedObjectFunctor.obj N) ≅
      toGradedObjectFunctor.obj (M ⊗ N) :=
  M.grading.tensorProductGradedObjectIso N.grading ≪≫
    GradedObject.isoMk _ _ fun p ↦
      (((tensorBaseEquiv M N).submoduleMap ((M.grading.tensorProduct N.grading).piece p)).trans
        (LinearEquiv.ofEq _ _ (by
          rw [tensorObj_grading, InternalGrading.tensorProductOver_piece]
          -- Mathlib's equivalence has `mapOfCompatibleSMul` as its underlying linear map.
          rfl))).toModuleIso

/-- On a pure tensor of homogeneous elements, the tensor comparison uses their underlying
elements in the tensor product of the internally graded modules. -/
@[simp↓]
theorem toGradedObjectFunctorTensorIso_hom_tmul {p q n : ℤ} (h : p + q = n)
    (x : M.grading.piece p) (y : N.grading.piece q) :
    Subtype.val ((toGradedObjectFunctorTensorIso M N).hom n
      (ιTensorObj (toGradedObjectFunctor.obj M) (toGradedObjectFunctor.obj N) p q n h
        (x ⊗ₜ[R] y))) = @TensorProduct.tmul R _ M N _ _ M.isModule N.isModule x.val y.val := by
  rw [toGradedObjectFunctorTensorIso, Iso.trans_hom,
    GradedObject.categoryOfGradedObjects_comp, ModuleCat.comp_apply, GradedObject.isoMk_hom]
  -- On underlying elements, the component's submodule restriction and ofEq
  -- transport reduce to applying tensorBaseEquiv.
  exact congrArg (tensorBaseEquiv M N)
    (M.grading.tensorProductGradedObjectIso_hom_tmul N.grading h x y)

/-- The inverse tensor comparison sends a pure tensor of homogeneous elements to the
corresponding bidegree summand of the graded tensor product. -/
-- The ambient tensor alone does not determine the two degrees, so this is a named rewrite.
theorem toGradedObjectFunctorTensorIso_inv_tmul {p q n : ℤ} (h : p + q = n)
    (x : M.grading.piece p) (y : N.grading.piece q) :
    (toGradedObjectFunctorTensorIso M N).inv n
      ⟨@TensorProduct.tmul R _ M N _ _ M.isModule N.isModule x.val y.val,
        toGradedObjectFunctorTensorIso_hom_tmul M N h x y ▸
          ((toGradedObjectFunctorTensorIso M N).hom n
            (ιTensorObj (toGradedObjectFunctor.obj M) (toGradedObjectFunctor.obj N) p q n h
              (x ⊗ₜ[R] y))).property⟩ =
      ιTensorObj (toGradedObjectFunctor.obj M) (toGradedObjectFunctor.obj N) p q n h
        (x ⊗ₜ[R] y) := by
  let e := (GradedObject.eval n).mapIso (toGradedObjectFunctorTensorIso M N)
  refine (congrArg e.inv ?_).trans (ModuleCat.inv_hom_apply e _)
  exact Subtype.ext (toGradedObjectFunctorTensorIso_hom_tmul M N h x y).symm

variable {M N} {M' N' : GradedModuleCat.{u} (trivialGrading R R)}

/-- The graded tensor comparison is natural in both internally graded modules. -/
@[reassoc]
theorem toGradedObjectFunctorTensorIso_naturality (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom (toGradedObjectFunctor.map f) (toGradedObjectFunctor.map g) ≫
      (toGradedObjectFunctorTensorIso M' N').hom =
    (toGradedObjectFunctorTensorIso M N).hom ≫ toGradedObjectFunctor.map (f ⊗ₘ g) := by
  apply GradedObject.hom_ext
  intro n
  apply tensorObj_ext
  intro p q h
  rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_comp,
    ι_tensorHom_assoc, ← Category.assoc]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  apply Subtype.ext
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    toGradedObjectFunctorTensorIso_hom_tmul, toGradedObjectFunctor_map_apply, tensorHom_tmul]

end Tensor

end TauCeti.GradedModuleCat
