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

Over a ring concentrated in degree zero, a graded module is an internally graded module
with no additional action data. The equivalence with Mathlib's graded objects takes the
homogeneous pieces in one direction and forms their external direct sum in the other.
The morphism formulas identify degree-preserving linear maps with families of linear maps
on the homogeneous pieces. The comparisons with reindexing, degreewise coproducts and
graded tensors respect the component maps.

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

/-- Make an internally graded module from the external direct sum of a graded object. -/
@[expose, implicit_reducible]
noncomputable def ofGradedObjectFunctor :
    GradedObject ℤ (ModuleCat.{v} R) ⥤ GradedModuleCat.{v} (trivialGrading R R) where
  obj X :=
    { carrier := ⨁ p : ℤ, X p
      grading := InternalGrading.ofGradedObject R X }
  map {X Y} f := ofHom (DirectSum.lmap fun p ↦ (f p).hom) <|
    LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
      simp only [add_zero, InternalGrading.ofGradedObject_piece] at hx ⊢
      obtain ⟨a, rfl⟩ := hx
      exact ⟨f p a, (DirectSum.lmap_lof (fun q ↦ (f q).hom) p a).symm⟩
  map_id X := by
    apply hom_ext
    apply DirectSum.linearMap_ext R
    intro p
    ext x
    simp
  map_comp {X Y Z} f g := by
    apply hom_ext
    apply DirectSum.linearMap_ext R
    intro p
    ext x
    simp

/-- The inverse functor assembles the component maps by acting on each direct-sum inclusion. -/
@[simp↓]
theorem ofGradedObjectFunctor_map_lof {X Y : GradedObject ℤ (ModuleCat.{v} R)}
    (f : X ⟶ Y) (p : ℤ) (x : X p) :
    (ofGradedObjectFunctor.map f).hom (DirectSum.lof R ℤ (fun q ↦ X q) p x) =
      DirectSum.lof R ℤ (fun q ↦ Y q) p (f p x) :=
  DirectSum.lmap_lof (fun q ↦ (f q).hom) p x

/-- Decomposing an internally graded module and recomposing its homogeneous pieces gives
the original module, by a degree-preserving isomorphism. -/
noncomputable def ofToGradedObjectIso (M : GradedModuleCat.{v} (trivialGrading R R)) :
    M ≅ ofGradedObjectFunctor.obj (toGradedObjectFunctor.obj M) := by
  let N := ofGradedObjectFunctor.obj (toGradedObjectFunctor.obj M)
  -- Use the two scalar actions carried by the graded module, even though both rings are R.
  let e := @LinearEquiv.extendScalarsOfSurjective R R _ _ _ M N _ _
    M.isModuleBase M.isModule M.isScalarTower N.isModuleBase N.isModule N.isScalarTower
    Function.surjective_id (DirectSum.decomposeLinearEquiv M.grading.piece)
  refine isoMk (M := M) (N := N) e fun p x ↦ ?_
  -- Forget the scalar extension and expose the grading projection for the range calculation.
  change x ∈ M.grading.piece p ↔ DirectSum.decomposeLinearEquiv M.grading.piece x ∈
    (InternalGrading.ofGradedObject R (toGradedObjectFunctor.obj M)).piece p
  rw [InternalGrading.ofGradedObject_piece]
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, (DirectSum.decomposeLinearEquiv_apply_coe _ _ _).symm⟩
  · rintro ⟨y, hy⟩
    have hxy : y.val = x := calc
      _ = (DirectSum.decomposeLinearEquiv M.grading.piece).symm
          (DirectSum.lof R ℤ (fun q ↦ M.grading.piece q) p y) :=
        (DirectSum.decomposeLinearEquiv_symm_lof M.grading.piece p y).symm
      _ = _ := (congrArg
        (fun z ↦ (DirectSum.decomposeLinearEquiv M.grading.piece).symm z) hy).trans
        (LinearEquiv.symm_apply_apply (DirectSum.decomposeLinearEquiv M.grading.piece) x)
    exact hxy ▸ y.property

/-- On homogeneous elements the decomposition is the corresponding direct-sum inclusion. -/
@[simp↓]
theorem ofToGradedObjectIso_hom_apply_of_mem
    (M : GradedModuleCat.{v} (trivialGrading R R)) (p : ℤ) (x : M.grading.piece p) :
    (ofToGradedObjectIso M).hom.hom x = DirectSum.lof R ℤ (fun q ↦ M.grading.piece q) p x :=
  DirectSum.decomposeLinearEquiv_apply_coe M.grading.piece p x

variable (R) in
/-- Internally graded modules over a trivially graded ring and Mathlib's graded objects
are equivalent by restriction to homogeneous pieces and external direct sum. -/
@[expose, implicit_reducible]
noncomputable def gradedObjectEquivalence :
    GradedModuleCat.{v} (trivialGrading R R) ≌ GradedObject ℤ (ModuleCat.{v} R) where
  functor := toGradedObjectFunctor
  inverse := ofGradedObjectFunctor
  unitIso := NatIso.ofComponents ofToGradedObjectIso fun {M N} f ↦ by
    apply hom_ext
    apply @InternalGrading.linearMap_ext R M _ _ M.isModuleBase ℤ _ R _ M.isModule
      _ _ _ M.grading
    intro p x hx
    simp only [hom_comp, LinearMap.comp_apply, Functor.comp_map, Functor.id_map,
      ofToGradedObjectIso_hom_apply_of_mem M p ⟨x, hx⟩,
      ofToGradedObjectIso_hom_apply_of_mem N p ⟨f.hom x, map_mem f hx⟩]
    exact (ofGradedObjectFunctor_map_lof
      (toGradedObjectFunctor.map f) p ⟨x, hx⟩).symm
  counitIso := NatIso.ofComponents (InternalGrading.ofGradedObjectToGradedObjectIso R)
    fun {X Y} f ↦ by
      ext p x
      -- Include both sides back into the external sum to compare their linear maps.
      apply DirectSum.of_injective (β := fun q ↦ Y q) p
      simp only [← DirectSum.lof_eq_of R ℤ, Functor.comp_map, Functor.id_map,
        GradedObject.categoryOfGradedObjects_comp, ModuleCat.comp_apply]
      rw [InternalGrading.ofGradedObjectToGradedObjectIso_hom_apply,
        toGradedObjectFunctor_map_apply, ← ofGradedObjectFunctor_map_lof,
        InternalGrading.ofGradedObjectToGradedObjectIso_hom_apply]
  functor_unitIso_comp M := by
    ext p x
    simp only [NatIso.ofComponents_hom_app, GradedObject.categoryOfGradedObjects_comp,
      ModuleCat.comp_apply, GradedObject.categoryOfGradedObjects_id, ModuleCat.id_apply]
    apply DirectSum.of_injective (β := fun q ↦ M.grading.piece q) p
    simp only [← DirectSum.lof_eq_of R ℤ]
    exact (InternalGrading.ofGradedObjectToGradedObjectIso_hom_apply R
      (toGradedObjectFunctor.obj M) p
      (toGradedObjectFunctor.map (ofToGradedObjectIso M).hom p x)).trans
      ((toGradedObjectFunctor_map_apply (ofToGradedObjectIso M).hom p x).trans
        (ofToGradedObjectIso_hom_apply_of_mem M p x))

/-- The forward functor of the equivalence takes homogeneous pieces. -/
@[simp]
theorem gradedObjectEquivalence_functor :
    (gradedObjectEquivalence R).functor = toGradedObjectFunctor (𝒜 := trivialGrading R R) :=
  (rfl)

/-- The inverse functor of the equivalence forms the external direct sum. -/
@[simp]
theorem gradedObjectEquivalence_inverse :
    (gradedObjectEquivalence R).inverse = ofGradedObjectFunctor.{u, v} :=
  (rfl)

/-- The degreewise comparison after taking a direct sum is the original component isomorphism. -/
@[simp]
theorem gradedObjectEquivalence_counitIso_app (X : GradedObject ℤ (ModuleCat.{v} R)) :
    (gradedObjectEquivalence R).counitIso.app X =
      InternalGrading.ofGradedObjectToGradedObjectIso R X :=
  (rfl)

/-- The unit at an internally graded module is its decomposition isomorphism. -/
@[simp]
theorem gradedObjectEquivalence_unitIso_app (M : GradedModuleCat.{v} (trivialGrading R R)) :
    (gradedObjectEquivalence R).unitIso.app M = ofToGradedObjectIso M :=
  (rfl)

/-- Recomposing a single summand includes its homogeneous element into the original module. -/
@[simp]
theorem ofToGradedObjectIso_inv_apply_lof
    (M : GradedModuleCat.{v} (trivialGrading R R)) (p : ℤ) (x : M.grading.piece p) :
    (ofToGradedObjectIso M).inv.hom (DirectSum.lof R ℤ (fun q ↦ M.grading.piece q) p x) =
      (x : M) :=
  DirectSum.decomposeLinearEquiv_symm_lof M.grading.piece p x

/-- Taking homogeneous pieces is an equivalence over a ring concentrated in degree zero.
In particular, the functor preserves the categorical direct sums of graded modules. -/
instance : (toGradedObjectFunctor (𝒜 := trivialGrading R R)).IsEquivalence :=
  (gradedObjectEquivalence R).isEquivalence_functor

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
  exact (InternalGrading.directSumPieceEquiv_apply (fun j ↦ (M j).grading) p
    (DirectSum.lof R J (fun j ↦ (M j).grading.piece p) j x)).trans
      (InternalGrading.directSumPieceInclusion_lof (fun j ↦ (M j).grading) p j x)

end Coproduct

section Tensor

open scoped MonoidalCategory
open GradedObject.Monoidal

variable (M N : GradedModuleCat.{u} (trivialGrading R R))

private def tensorBaseEquiv :
    (M ⊗[R] N) ≃ₗ[R] (M ⊗ N : GradedModuleCat (trivialGrading R R)) := by
  -- The two carried actions of the same ring agree by the scalar tower. This supplies
  -- the reverse balancing law for Mathlib's tensor-product comparison.
  have hc : @TensorProduct.CompatibleSMul R R _ _ M N _ _
      M.isModule.toDistribMulAction M.isModuleBase N.isModuleBase N.isModule.toDistribMulAction :=
    @TensorProduct.CompatibleSMul.mk R R _ _ M N _ _
      M.isModule.toDistribMulAction M.isModuleBase N.isModuleBase N.isModule.toDistribMulAction
      fun r m n ↦ by
        let tmul := @TensorProduct.tmul R _ M N _ _ M.isModuleBase N.isModuleBase
        have hm := @algebraMap_smul R _ R _ _ M _ M.isModule M.isModuleBase M.isScalarTower r m
        have hn := @algebraMap_smul R _ R _ _ N _ N.isModule N.isModuleBase N.isScalarTower r n
        exact (congrArg (tmul · n) hm).trans <|
          (@TensorProduct.smul_tmul R R _ _ M N _ _
            M.isModuleBase.toDistribMulAction M.isModuleBase N.isModuleBase
            N.isModuleBase.toDistribMulAction _ r m n).trans <|
              congrArg (tmul m) hn.symm
  exact @TensorProduct.equivOfCompatibleSMul R _ R R M N _ _
    M.isModule N.isModule _ M.isModuleBase N.isModuleBase _ _ M.isModuleBase _ _ _ hc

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
          rfl))).toModuleIso

/-- On a pure tensor of homogeneous elements, the tensor comparison uses their underlying
elements in the tensor product of the internally graded modules. -/
@[simp↓]
theorem toGradedObjectFunctorTensorIso_hom_tmul {p q n : ℤ} (h : p + q = n)
    (x : M.grading.piece p) (y : N.grading.piece q) :
    Subtype.val ((toGradedObjectFunctorTensorIso M N).hom n
      (ιTensorObj (toGradedObjectFunctor.obj M) (toGradedObjectFunctor.obj N) p q n h
        (x ⊗ₜ[R] y))) = @TensorProduct.tmul R _ M N _ _ M.isModule N.isModule x.val y.val :=
  congrArg (tensorBaseEquiv M N)
    (M.grading.tensorProductGradedObjectIso_hom_tmul N.grading h x y)

/-- The inverse tensor comparison sends a pure tensor of homogeneous elements to the
corresponding bidegree summand of the graded tensor product. -/
-- The ambient tensor alone does not determine the two degrees, so this is a named rewrite.
theorem toGradedObjectFunctorTensorIso_inv_tmul {p q n : ℤ} (h : p + q = n)
    (x : M.grading.piece p) (y : N.grading.piece q) :
    (toGradedObjectFunctorTensorIso M N).inv n
      ⟨@TensorProduct.tmul R _ M N _ _ M.isModule N.isModule x.val y.val,
        by
          rw [← toGradedObjectFunctorTensorIso_hom_tmul M N h x y]
          exact ((toGradedObjectFunctorTensorIso M N).hom n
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
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
  calc
    _ = @TensorProduct.tmul R _ M' N' _ _ M'.isModule N'.isModule (f.hom x.val) (g.hom y.val) :=
      (toGradedObjectFunctorTensorIso_hom_tmul M' N' h
        (toGradedObjectFunctor.map f p x) (toGradedObjectFunctor.map g q y)).trans
          (congrArg₂ (@TensorProduct.tmul R _ M' N' _ _ M'.isModule N'.isModule)
            (toGradedObjectFunctor_map_apply f p x)
            (toGradedObjectFunctor_map_apply g q y))
    _ = _ := by
      symm
      refine (toGradedObjectFunctor_map_apply (f ⊗ₘ g) n _).trans ?_
      rw [← tensorHom_tmul]
      exact congrArg (f ⊗ₘ g).hom (toGradedObjectFunctorTensorIso_hom_tmul M N h x y)

end Tensor

end TauCeti.GradedModuleCat
