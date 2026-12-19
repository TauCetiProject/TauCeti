/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.Algebra.Module.GradedModule.DirectSum
public import TauCeti.Algebra.Module.GradedModule.Quotient

/-!
# The category of graded modules is abelian

This file proves that the category `TauCeti.GradedModuleCat 𝒜` of graded `𝒜`-modules is abelian.
Kernels, cokernels and finite products are formed on underlying modules: the kernel of a
morphism `f : M ⟶ N` is `ker f` with the grading of `M`, its cokernel is `N ⧸ range f` with the
grading of `N`, and the product of finitely many graded modules is their direct sum, graded
degreewise. These make sense because a map of degree zero has a homogeneous kernel and a
homogeneous image.

The forgetful functor to `ModuleCat A` therefore preserves kernels and cokernels, and it reflects
isomorphisms, because the inverse of a bijective map of degree zero again has degree zero. Since
`ModuleCat A` is abelian, so is `GradedModuleCat 𝒜`. This transfer argument, which builds the
`Abelian` instance from `Abelian.PreservesCoimage.hom_coimageImageComparison`, follows Mathlib's
proof that `FGModuleCat` is abelian (`Mathlib.Algebra.Category.FGModuleCat.Abelian`).
Together with the grading shift `TauCeti.GradedModuleCat.shift 𝒜`, this makes graded modules a
graded abelian category, whose canonical exact structure is
`TauCeti.GradedExactStructure.abelian`.

## Main definitions

* `TauCeti.GradedModuleCat.kernelObj`, `TauCeti.GradedModuleCat.kernelι` and
  `TauCeti.GradedModuleCat.kernelCone`: the kernel of a morphism of graded modules, its inclusion
  and the corresponding kernel fork, formed on underlying modules.
* `TauCeti.GradedModuleCat.cokernelGrading`: the grading of `N ⧸ range f` induced from `N`.
* `TauCeti.GradedModuleCat.cokernelObj`, `TauCeti.GradedModuleCat.cokernelπ` and
  `TauCeti.GradedModuleCat.cokernelCocone`: the cokernel of a morphism of graded modules, the
  projection onto it and the corresponding cokernel cofork.
* `TauCeti.GradedModuleCat.directSumObj` and `TauCeti.GradedModuleCat.productFan`: the direct sum
  of a family of graded modules, graded degreewise, and the product fan it forms.

## Main results

* `TauCeti.GradedModuleCat.kernelIsLimit`, `TauCeti.GradedModuleCat.cokernelIsColimit` and
  `TauCeti.GradedModuleCat.productFanIsLimit`: these are limits and colimits (for `productFan`,
  when the family is finite).
* `TauCeti.GradedModuleCat.mem_kernelCone_pt_piece_iff`,
  `TauCeti.GradedModuleCat.mem_cokernelCocone_pt_piece_iff` and
  `TauCeti.GradedModuleCat.mem_productFan_pt_piece_iff`: the homogeneous elements of kernels,
  cokernels and direct-sum products (for any family).
* The instance `Abelian (TauCeti.GradedModuleCat 𝒜)`.
* `TauCeti.GradedModuleCat.epi_iff_surjective`, `TauCeti.GradedModuleCat.mono_iff_injective` and
  `TauCeti.GradedModuleCat.isIso_iff_bijective`: epimorphisms, monomorphisms and isomorphisms are
  precisely the maps whose underlying linear maps are surjective, injective and bijective,
  respectively.
* `TauCeti.GradedModuleCat.isIso_biprod_desc_of_bijective`: a map out of a binary biproduct is an
  isomorphism when the induced map out of the product of underlying modules is bijective.
* The instances `PreservesFiniteLimits`, `PreservesFiniteColimits` and `PreservesHomology` of the
  forgetful functor `TauCeti.GradedModuleCat.toModuleCat`.
* `TauCeti.GradedModuleCat.exact_iff`: a short complex of graded modules is exact exactly when its
  underlying linear maps are exact.
* `TauCeti.GradedModuleCat.shortExact_kernelι`: the inclusion of the kernel of a surjective map
  and the map itself form a short exact sequence.
* `TauCeti.GradedModuleCat.shortExact_cokernelπ`: a monomorphism and the projection onto its
  cokernel form a short exact sequence.
* `TauCeti.GradedModuleCat.map_exact_of_compToModuleCatIso` and
  `TauCeti.GradedModuleCat.preservesFiniteLimitsAndColimits_of_compToModuleCatIso`: a functor of
  graded module categories that agrees, after forgetting gradings, with an exact functor of module
  categories is exact, and so (when additive) preserves finite limits and colimits.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory Limits

universe v w uk uA

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
variable {𝒜 : ℤ → Submodule k A} {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N)

section Kernel

/-- The kernel of a morphism of graded modules: the kernel of the underlying linear map, with
the grading of the source. -/
noncomputable abbrev kernelObj : GradedModuleCat.{v} 𝒜 where
  carrier := LinearMap.ker f.hom
  grading := M.grading.ker f.isHomogeneous
  gradedSMul := inferInstance

/-- The inclusion of the kernel of a morphism of graded modules. -/
@[expose]
noncomputable def kernelι : kernelObj f ⟶ M :=
  ofHom (M := kernelObj f) (LinearMap.ker f.hom).subtype <|
    LinearMap.isHomogeneous_def.2 fun _ _ hz ↦ by simpa [kernelObj] using hz

/-- The underlying linear map of the kernel inclusion is the submodule inclusion. -/
@[simp]
theorem hom_kernelι : (kernelι f).hom = (LinearMap.ker f.hom).subtype :=
  rfl

@[reassoc (attr := simp)]
theorem kernelι_comp : kernelι f ≫ f = 0 :=
  hom_ext <| LinearMap.ext fun z ↦ z.property

/-- The kernel fork of a morphism of graded modules. -/
@[expose]
noncomputable def kernelCone : KernelFork f :=
  KernelFork.ofι (kernelι f) (kernelι_comp f)

@[simp]
theorem hom_kernelCone_ι : (kernelCone f).ι.hom = (LinearMap.ker f.hom).subtype :=
  hom_kernelι f

/-- An element of the kernel of `f` has degree `p` exactly when it has degree `p` in the source. -/
@[simp]
theorem mem_kernelCone_pt_piece_iff {p : ℤ} {z : (kernelCone f).pt} :
    z ∈ (kernelCone f).pt.grading.piece p ↔ (kernelCone f).ι.hom z ∈ M.grading.piece p :=
  InternalGrading.mem_ker_piece _ _

/-- The kernel of a morphism of graded modules is a limit. -/
noncomputable def kernelIsLimit : IsLimit (kernelCone f) :=
  KernelFork.IsLimit.ofι (kernelι f) (kernelι_comp f)
    (fun g hg ↦ ofHom (N := kernelObj f)
      (LinearMap.codRestrict _ g.hom fun x ↦
        LinearMap.mem_ker.2 (by simpa using LinearMap.congr_fun (congr_arg Hom.hom hg) x))
      (LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
        simpa [kernelObj] using map_mem g hx))
    (fun _ _ ↦ rfl) fun g hg m hm ↦ by subst hm; rfl

instance : HasKernels (GradedModuleCat.{v} 𝒜) :=
  ⟨fun f ↦ HasLimit.mk ⟨_, kernelIsLimit f⟩⟩

instance : PreservesLimit (parallelPair f 0) toModuleCat :=
  preservesLimit_of_preserves_limit_cone (kernelIsLimit f)
    ((KernelFork.isLimitMapConeEquiv _ _).symm (ModuleCat.kernelIsLimit (toModuleCat.map f)))

end Kernel

section Cokernel

/-- The grading of the quotient of `N` by the image of `f`, whose degree-`p` piece is the image
of `Nₚ`. -/
noncomputable def cokernelGrading : InternalGrading k (N ⧸ LinearMap.range f.hom) ℤ :=
  N.grading.quotient (LinearMap.range f.hom) f.isHomogeneous.isHomogeneous_range

/-- An element of the quotient of `N` by the image of `f` has degree `p` exactly when it is the
class of an element of degree `p`. -/
@[simp]
theorem mem_cokernelGrading_piece_iff {p : ℤ} {y : N ⧸ LinearMap.range f.hom} :
    y ∈ (cokernelGrading f).piece p ↔
      ∃ x ∈ N.grading.piece p, Submodule.Quotient.mk x = y :=
  InternalGrading.mem_quotient_piece_iff ..

/-- The cokernel of a morphism of graded modules: the quotient of the target by the image, with
the grading induced from the target. -/
noncomputable abbrev cokernelObj : GradedModuleCat.{v} 𝒜 where
  carrier := N ⧸ LinearMap.range f.hom
  grading := cokernelGrading f
  gradedSMul := ⟨fun {_ _} a _ ha hy ↦ by
    obtain ⟨x, hx, rfl⟩ := (mem_cokernelGrading_piece_iff f).1 hy
    exact (mem_cokernelGrading_piece_iff f).2
      ⟨a • x, SetLike.GradedSMul.smul_mem (B := N.grading.piece) ha hx, rfl⟩⟩

/-- The projection onto the cokernel of a morphism of graded modules. -/
@[expose]
noncomputable def cokernelπ : N ⟶ cokernelObj f :=
  ofHom (N := cokernelObj f) (LinearMap.range f.hom).mkQ <|
    LinearMap.isHomogeneous_def.2 fun _ x hx ↦
      (mem_cokernelGrading_piece_iff f).2 ⟨x, by simpa using hx, rfl⟩

@[reassoc (attr := simp)]
theorem comp_cokernelπ : f ≫ cokernelπ f = 0 :=
  hom_ext <| LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩

/-- The cokernel cofork of a morphism of graded modules. -/
@[expose]
noncomputable def cokernelCocone : CokernelCofork f :=
  CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)

@[simp]
theorem hom_cokernelCocone_π : (cokernelCocone f).π.hom = (LinearMap.range f.hom).mkQ :=
  rfl

/-- An element of the cokernel of `f` has degree `p` exactly when it is the class of an element
of degree `p`. -/
@[simp]
theorem mem_cokernelCocone_pt_piece_iff {p : ℤ} {y : (cokernelCocone f).pt} :
    y ∈ (cokernelCocone f).pt.grading.piece p ↔
      ∃ x ∈ N.grading.piece p, (cokernelCocone f).π.hom x = y :=
  mem_cokernelGrading_piece_iff f

/-- The cokernel of a morphism of graded modules is a colimit. -/
noncomputable def cokernelIsColimit : IsColimit (cokernelCocone f) :=
  CokernelCofork.IsColimit.ofπ (cokernelπ f) (comp_cokernelπ f)
    (fun g hg ↦ ofHom (M := cokernelObj f)
      ((LinearMap.range f.hom).liftQ g.hom (LinearMap.range_le_ker_iff.2 (congr_arg Hom.hom hg)))
      (LinearMap.isHomogeneous_def.2 fun _ _ hy ↦ by
        obtain ⟨x, hx, rfl⟩ := (mem_cokernelGrading_piece_iff f).1 hy
        simpa using map_mem g hx))
    (fun _ _ ↦ rfl) fun g hg m hm ↦ hom_ext <| Submodule.linearMap_qext _ <|
      (congr_arg Hom.hom hm).trans (Submodule.liftQ_mkQ _ _ _).symm

instance : HasCokernels (GradedModuleCat.{v} 𝒜) :=
  ⟨fun f ↦ HasColimit.mk ⟨_, cokernelIsColimit f⟩⟩

instance : PreservesColimit (parallelPair f 0) toModuleCat :=
  preservesColimit_of_preserves_colimit_cocone (cokernelIsColimit f)
    ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm
      (ModuleCat.cokernelIsColimit (toModuleCat.map f)))

end Cokernel

section DirectSum

variable {J : Type w} (M : J → GradedModuleCat.{v} 𝒜)

/-- The direct sum of a family of graded modules, graded degreewise. -/
abbrev directSumObj : GradedModuleCat.{max w v} 𝒜 where
  carrier := DirectSum J fun j ↦ M j
  grading := InternalGrading.directSum fun j ↦ (M j).grading
  gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ by
    rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hx ⊢
    exact fun j ↦ SetLike.GradedSMul.smul_mem (B := (M j).grading.piece) ha (hx j)⟩

variable {M} {N : J → GradedModuleCat.{v} 𝒜}

/-- Apply a family of graded maps independently on the direct-sum summands. -/
noncomputable def directSumMap (f : ∀ j, M j ⟶ N j) : directSumObj M ⟶ directSumObj N :=
  ofHom (DirectSum.lmap fun j ↦ (f j).hom)
    (LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
      rw [add_zero, InternalGrading.directSum_piece,
        InternalGrading.mem_directSumPiece_iff] at *
      exact fun j ↦ map_mem (f j) (hx j))

/-- The component of a direct-sum map is the given map on that summand. -/
@[simp]
theorem directSumMap_hom_apply (f : ∀ j, M j ⟶ N j) (x : directSumObj M) (j : J) :
    (directSumMap f).hom x j = (f j).hom (x j) :=
  (rfl)

/-- The direct sum of identity maps is the identity. -/
@[simp]
theorem directSumMap_id : directSumMap (fun j ↦ 𝟙 (M j)) = 𝟙 (directSumObj M) :=
  hom_ext (DirectSum.lmap_id (R := A) (M := fun j ↦ M j))

/-- Direct sums preserve composition of families of maps. -/
theorem directSumMap_comp {L : J → GradedModuleCat.{v} 𝒜}
    (f : ∀ j, M j ⟶ N j) (g : ∀ j, N j ⟶ L j) :
    directSumMap f ≫ directSumMap g = directSumMap (fun j ↦ f j ≫ g j) :=
  hom_ext (DirectSum.lmap_comp (fun j ↦ (f j).hom) (fun j ↦ (g j).hom)).symm

/-- A family of graded isomorphisms induces an isomorphism of direct sums. -/
noncomputable def directSumIso (e : ∀ j, M j ≅ N j) : directSumObj M ≅ directSumObj N where
  hom := directSumMap fun j ↦ (e j).hom
  inv := directSumMap fun j ↦ (e j).inv
  hom_inv_id := (directSumMap_comp _ _).trans (by simp only [Iso.hom_inv_id, directSumMap_id])
  inv_hom_id := (directSumMap_comp _ _).trans (by simp only [Iso.inv_hom_id, directSumMap_id])

/-- The forward direct-sum isomorphism acts componentwise. -/
@[simp]
theorem directSumIso_hom_apply (e : ∀ j, M j ≅ N j) (x : directSumObj M) (j : J) :
    (directSumIso e).hom.hom x j = (e j).hom.hom (x j) :=
  (rfl)

/-- The inverse direct-sum isomorphism acts componentwise. -/
@[simp]
theorem directSumIso_inv_apply (e : ∀ j, M j ≅ N j) (y : directSumObj N) (j : J) :
    (directSumIso e).inv.hom y j = (e j).inv.hom (y j) :=
  (rfl)

variable {C : Type*} [Category C] (F : J → C ⥤ GradedModuleCat.{v} 𝒜)

/-- The pointwise direct sum of a family of functors to graded modules.
The maps act independently on each summand. -/
-- Object carriers must reduce during inference for the binary comparison and map formulas.
-- The object equation is an explicit rewrite: simp would also rewrite dependent carrier types.
@[expose, implicit_reducible, simps -isSimp obj]
noncomputable def directSumFunctor : C ⥤ GradedModuleCat.{max w v} 𝒜 where
  obj X := directSumObj fun j ↦ (F j).obj X
  map u := directSumMap fun j ↦ (F j).map u
  map_id X := by simp only [CategoryTheory.Functor.map_id, directSumMap_id]
  map_comp u v := by simp only [CategoryTheory.Functor.map_comp, ← directSumMap_comp]

/-- A pointwise direct sum of additive functors is additive. -/
instance [Preadditive C] [∀ j, (F j).Additive] : (directSumFunctor F).Additive where
  map_add := by
    intro X Y f g
    dsimp only [directSumFunctor]
    apply hom_ext
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro j
    simp only [directSumMap, hom_ofHom, CategoryTheory.Functor.map_add,
      hom_add, LinearMap.add_apply, DirectSum.lmap_apply, DirectSum.add_apply]

/-- An element of a pointwise direct sum has degree `p` exactly when each component does. -/
@[simp]
theorem mem_directSumFunctor_obj_piece_iff (X : C) (p : ℤ)
    (x : (directSumFunctor F).obj X) :
    x ∈ ((directSumFunctor F).obj X).grading.piece p ↔
      ∀ j, DirectSum.component A J (fun j ↦ (F j).obj X) j x ∈
        ((F j).obj X).grading.piece p := by
  have h := InternalGrading.mem_directSumPiece_iff (fun j ↦ ((F j).obj X).grading) p x
  rw [← InternalGrading.directSum_piece] at h
  exact h

/-- A component of the pointwise direct-sum map is the corresponding functor map. -/
@[simp]
theorem directSumFunctor_map_hom_apply {X Y : C} (u : X ⟶ Y)
    (x : (directSumFunctor F).obj X) (j : J) :
    DirectSum.component A J (fun j ↦ (F j).obj Y) j
      (((directSumFunctor F).map u).hom x) = ((F j).map u).hom
        (DirectSum.component A J (fun j ↦ (F j).obj X) j x) :=
  (rfl)

variable (F G : C ⥤ GradedModuleCat.{v} 𝒜) (X : C)

/-- Evaluate the two functors before forming a binary direct sum.
This compares the pointwise family with the explicit two-object vector. -/
noncomputable def directSumFunctorFinTwoObjIso :
    (directSumFunctor ![F, G]).obj X ≅
      directSumObj ![F.obj X, G.obj X] :=
  directSumIso fun r ↦ Fin.cases (Iso.refl _)
    (Fin.cases (Iso.refl _) (fun t ↦ Fin.elim0 t)) r

/-- The comparison map leaves the first coordinate unchanged. -/
@[simp]
theorem directSumFunctorFinTwoObjIso_hom_apply_zero
    (x : (directSumFunctor ![F, G]).obj X) :
    (directSumFunctorFinTwoObjIso F G X).hom.hom x 0 =
      DirectSum.component A (Fin 2) (fun r ↦ (![F, G] r).obj X) 0 x :=
  (rfl)

/-- The comparison map leaves the second coordinate unchanged. -/
@[simp]
theorem directSumFunctorFinTwoObjIso_hom_apply_one
    (x : (directSumFunctor ![F, G]).obj X) :
    (directSumFunctorFinTwoObjIso F G X).hom.hom x 1 =
      DirectSum.component A (Fin 2) (fun r ↦ (![F, G] r).obj X) 1 x :=
  (rfl)

/-- The inverse comparison leaves the first coordinate unchanged. -/
@[simp]
theorem directSumFunctorFinTwoObjIso_inv_apply_zero
    (y : directSumObj ![F.obj X, G.obj X]) :
    DFunLike.coe (F := _ →ₗ[A] F.obj X)
      (DirectSum.component A (Fin 2) (fun r ↦ (![F, G] r).obj X) 0)
      ((directSumFunctorFinTwoObjIso F G X).inv.hom y) = y 0 :=
  (rfl)

/-- The inverse comparison leaves the second coordinate unchanged. -/
@[simp]
theorem directSumFunctorFinTwoObjIso_inv_apply_one
    (y : directSumObj ![F.obj X, G.obj X]) :
    DFunLike.coe (F := _ →ₗ[A] G.obj X)
      (DirectSum.component A (Fin 2) (fun r ↦ (![F, G] r).obj X) 1)
      ((directSumFunctorFinTwoObjIso F G X).inv.hom y) = y 1 :=
  (rfl)

end DirectSum

section Product

variable {J : Type} (M : J → GradedModuleCat.{v} 𝒜)

/-- The fan exhibiting the direct sum of a family of graded modules as their product, which it is
when the family is finite. -/
@[expose]
def productFan : Fan M :=
  Fan.mk (directSumObj M) fun j ↦
    ofHom (M := directSumObj M) (DirectSum.component A J (fun j ↦ M j) j) <|
      LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
        simp only [directSumObj, InternalGrading.directSum_piece,
          InternalGrading.mem_directSumPiece_iff] at hx
        rw [add_zero]
        exact hx j

@[simp]
theorem hom_productFan_proj (j : J) (x : directSumObj M) :
    ((productFan M).proj j).hom x = x j :=
  rfl

/-- An element of the direct sum has degree `p` exactly when each of its components does. -/
@[simp]
theorem mem_productFan_pt_piece_iff {p : ℤ} {x : (productFan M).pt} :
    x ∈ (productFan M).pt.grading.piece p ↔
      ∀ j, ((productFan M).proj j).hom x ∈ (M j).grading.piece p := by
  have h := InternalGrading.mem_directSumPiece_iff (fun j ↦ (M j).grading) p x
  rw [← InternalGrading.directSum_piece] at h
  exact h

variable [Finite J]

/-- The direct sum of finitely many graded modules is their product. -/
noncomputable def productFanIsLimit : IsLimit (productFan M) :=
  letI := Fintype.ofFinite J
  Fan.IsLimit.mk _
    (fun s ↦ ofHom (N := directSumObj M)
      ((DirectSum.linearEquivFunOnFintype A J fun j ↦ M j).symm.toLinearMap ∘ₗ
        LinearMap.pi fun j ↦ Hom.hom (s.proj j))
      (LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
        rw [add_zero, InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff]
        exact fun j ↦ map_mem (s.proj j) hx))
    (fun _ _ ↦ rfl)
    fun s m hm ↦ by
      refine hom_ext <| LinearMap.ext fun x ↦ DFinsupp.ext fun j ↦ ?_
      exact LinearMap.congr_fun (congr_arg Hom.hom (hm j)) x

instance : HasProduct M :=
  HasLimit.mk ⟨_, productFanIsLimit M⟩

instance : HasFiniteProducts (GradedModuleCat.{v} 𝒜) :=
  ⟨fun _ ↦ ⟨fun _ ↦ hasLimit_of_iso Discrete.natIsoFunctor.symm⟩⟩

end Product

instance : (toModuleCat (𝒜 := 𝒜)).ReflectsIsomorphisms where
  reflects {M N} f _ := by
    let e := (asIso (toModuleCat.map f)).toLinearEquiv
    have he : LinearMap.IsHomogeneous e.toLinearMap M.grading.piece N.grading.piece 0 :=
      f.isHomogeneous
    exact ⟨ofHom e.symm.toLinearMap (LinearMap.IsHomogeneous.linearEquiv_symm he),
      by ext x; exact e.symm_apply_apply x, by ext x; exact e.apply_symm_apply x⟩

instance {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) :
    IsIso (Abelian.coimageImageComparison f) := by
  have := IsIso.of_isIso_fac_right
    (Abelian.PreservesCoimage.hom_coimageImageComparison toModuleCat f).symm
  exact isIso_of_reflects_iso _ toModuleCat

instance : Abelian (GradedModuleCat.{v} 𝒜) :=
  Abelian.ofCoimageImageComparisonIsIso

/-- The forgetful functor preserves homology because kernels and cokernels are formed on
underlying modules. -/
instance : (toModuleCat (𝒜 := 𝒜)).PreservesHomology where

/-- The forgetful functor preserves finite limits, being an additive functor between abelian
categories which preserves homology. -/
instance : PreservesFiniteLimits (toModuleCat.{v} (𝒜 := 𝒜)) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- The forgetful functor preserves finite colimits, being an additive functor between abelian
categories which preserves homology. -/
instance : PreservesFiniteColimits (toModuleCat.{v} (𝒜 := 𝒜)) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- A morphism of graded modules is an epimorphism exactly when its underlying map is
surjective. -/
theorem epi_iff_surjective (f : M ⟶ N) : Epi f ↔ Function.Surjective f.hom :=
  ((toModuleCat (𝒜 := 𝒜)).epi_map_iff_epi f).symm.trans (ModuleCat.epi_iff_surjective _)

/-- A morphism of graded modules is a monomorphism exactly when its underlying map is
injective. -/
theorem mono_iff_injective (f : M ⟶ N) : Mono f ↔ Function.Injective f.hom :=
  ((toModuleCat (𝒜 := 𝒜)).mono_map_iff_mono f).symm.trans (ModuleCat.mono_iff_injective _)

/-- A morphism of graded modules is an isomorphism exactly when its underlying map is
bijective: the inverse of a bijective map of degree zero again has degree zero. -/
theorem isIso_iff_bijective (f : M ⟶ N) : IsIso f ↔ Function.Bijective f.hom := by
  rw [Function.Bijective, ← mono_iff_injective, ← epi_iff_surjective]
  exact ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ isIso_of_mono_of_epi f⟩

/-- A morphism out of a binary biproduct of graded modules is an isomorphism when the induced
map out of the product of the underlying modules is bijective. -/
theorem isIso_biprod_desc_of_bijective {Q : GradedModuleCat.{v} 𝒜} (f : M ⟶ Q) (g : N ⟶ Q)
    (h : Function.Bijective (f.hom.coprod g.hom)) : IsIso (biprod.desc f g) := by
  let F := toModuleCat (𝒜 := 𝒜)
  let q : ModuleCat.of A ((F.obj M) × (F.obj N)) ≅ F.obj Q :=
    (LinearEquiv.ofBijective _ h).toModuleIso
  have hq : (ModuleCat.biprodIsoProd (F.obj M) (F.obj N)).inv ≫
      biprod.desc (F.map f) (F.map g) = q.hom := by
    rw [biprod.desc_eq]
    simp only [Preadditive.comp_add, ← Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst,
      ModuleCat.biprodIsoProd_inv_comp_snd]
    refine ModuleCat.hom_ext (LinearMap.ext fun ⟨x, y⟩ ↦ ?_)
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, LinearMap.fst_apply, LinearMap.snd_apply]
    -- `toModuleCat` leaves underlying linear maps unchanged: both sides are `coprod` at `(x, y)`.
    exact (LinearMap.coprod_apply f.hom g.hom (x, y)).symm
  have : IsIso (biprod.desc (F.map f) (F.map g)) := IsIso.of_isIso_fac_left hq
  have : PreservesBinaryBiproduct M N F := preservesBinaryBiproduct_of_preservesBiproduct F M N
  have : IsIso (F.map (biprod.desc f g)) := biprod.mapBiprod_hom_desc F M N f g ▸ inferInstance
  exact isIso_of_reflects_iso _ F

/-- A short complex of graded modules is exact exactly when its underlying linear maps are
exact. No additional condition on the internal degrees is needed. -/
theorem exact_iff {S : ShortComplex (GradedModuleCat.{v} 𝒜)} :
    S.Exact ↔ Function.Exact S.f.hom S.g.hom := by
  rw [← S.exact_map_iff_of_faithful toModuleCat,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

/-- The kernel inclusion of a surjective morphism of graded modules followed by that morphism
is a short exact sequence. -/
theorem shortExact_kernelι (hf : Function.Surjective f.hom) :
    (ShortComplex.mk (kernelι f) f (kernelι_comp f)).ShortExact := by
  let S := ShortComplex.mk (kernelι f) f (kernelι_comp f)
  have hK : IsLimit (KernelFork.ofι S.f S.zero) := kernelIsLimit f
  exact ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hK)
    (mono_of_isLimit_fork hK) ((epi_iff_surjective f).2 hf)

/-- A monomorphism of graded modules followed by the projection onto its cokernel is a short
exact sequence. -/
theorem shortExact_cokernelπ [Mono f] :
    (ShortComplex.mk f (cokernelπ f) (comp_cokernelπ f)).ShortExact where
  exact := exact_iff.mpr (LinearMap.exact_map_mkQ_range f.hom)
  epi_g := (epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)

/-- A functor of graded module categories preserves exact sequences when, after forgetting the
gradings, it agrees with an exact functor of module categories. -/
theorem map_exact_of_compToModuleCatIso {B : Type*} [Ring B] [Algebra k B]
    {ℬ : ℤ → Submodule k B} {F : GradedModuleCat.{v} 𝒜 ⥤ GradedModuleCat.{w} ℬ}
    [F.PreservesZeroMorphisms] {G : ModuleCat.{v} A ⥤ ModuleCat.{w} B}
    [G.PreservesZeroMorphisms] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ⋙ toModuleCat ≅ toModuleCat ⋙ G) {S : ShortComplex (GradedModuleCat.{v} 𝒜)}
    (hS : S.Exact) : (S.map F).Exact := by
  rw [← (S.map F).exact_map_iff_of_faithful toModuleCat]
  exact (ShortComplex.exact_iff_of_iso (S.mapNatIso e)).2 ((hS.map toModuleCat).map G)

/-- A graded additive functor preserves finite limits and colimits if, after forgetting
gradings, it agrees with an exact functor of module categories. -/
theorem preservesFiniteLimitsAndColimits_of_compToModuleCatIso
    {B : Type*} [Ring B] [Algebra k B]
    {ℬ : ℤ → Submodule k B} {F : GradedModuleCat.{v} 𝒜 ⥤ GradedModuleCat.{w} ℬ}
    [F.Additive] {G : ModuleCat.{v} A ⥤ ModuleCat.{w} B}
    [G.PreservesZeroMorphisms] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ⋙ toModuleCat ≅ toModuleCat ⋙ G) :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  ((Functor.exact_tfae F).out 2 4).mp fun _ hS ↦ map_exact_of_compToModuleCatIso e hS

end TauCeti.GradedModuleCat
