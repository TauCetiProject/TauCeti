/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.SectionEvaluation
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-!
# Coordinates and matrices for finite free sheaves of modules

Let `I` be a finite type and `X` a scheme. The free sheaf `𝒪_X^I` is the biproduct of `I`
copies of `𝒪_X` (`FiniteLocallyFreeSheaf.freeBicone`), so a global section `𝒪_X ⟶ 𝒪_X^I` is
the same as an `I`-indexed vector of global functions on `X`
(`FiniteLocallyFreeSheaf.unitHomFreeEquiv`): the `i`-th coordinate of a section is the global
function by which its `i`-th component, an endomorphism of `𝒪_X`, multiplies.

A matrix `A : Matrix J I Γ(X, ⊤)` defines the morphism `𝒪_X^I ⟶ 𝒪_X^J` sending the `i`-th basis
vector to the `i`-th column of `A` (`FiniteLocallyFreeSheaf.freeMatrixHom`). It acts on
coordinate vectors of global sections by `Matrix.mulVec`
(`FiniteLocallyFreeSheaf.unitHomFreeEquiv_comp_freeMatrixHom`) and on families of global sections of
a sheaf of modules by linear combinations
(`FiniteLocallyFreeSheaf.freeMatrixHom_comp_sectionEvaluation`), it turns matrix products into
composites (`FiniteLocallyFreeSheaf.freeMatrixHom_mul`), and its pullback along a morphism of
schemes `f : Y ⟶ X` is, through the identification `f^* 𝒪_X^I ≅ 𝒪_Y^I`, the morphism of the
matrix obtained by pulling back every entry of `A` along `f`
(`FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom`).

Every morphism `𝒪_X^I ⟶ 𝒪_X^J` has a matrix (`FiniteLocallyFreeSheaf.freeMatrixHomEquiv`), so the
endomorphism ring of `𝒪_X^I` is the ring of matrices of global functions
(`FiniteLocallyFreeSheaf.matrixRingEquivEndFree`) and the automorphism group of `𝒪_X^I` is the
general linear group of the ring of global functions
(`FiniteLocallyFreeSheaf.generalLinearGroupMulEquivAutFree`).

These are the coordinate descriptions used for the geometric vector bundles of free sheaves,
which are affine spaces.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 5.
-/

public section

open CategoryTheory Limits MonoidalCategory Matrix

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules

variable {X : Scheme.{u}}

section Extensionality

variable {I : Type u} [Finite I]

/-- Morphisms out of the free sheaf `𝒪_X^I` agree when they agree on every basis section. -/
@[ext]
lemma free_obj_hom_ext {M : X.Modules} {f g : (free X I).obj ⟶ M}
    (h : ∀ i, SheafOfModules.ιFree i ≫ f = SheafOfModules.ιFree i ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) _ _ h

/-- Morphisms out of the free bundle `𝒪_X^I` agree when they agree on every basis section. -/
@[ext]
lemma free_hom_ext {E : FiniteLocallyFreeSheaf X} {f g : free X I ⟶ E}
    (h : ∀ i, SheafOfModules.ιFree i ≫ f.hom = SheafOfModules.ιFree i ≫ g.hom) : f = g :=
  ObjectProperty.hom_ext _ (free_obj_hom_ext h)

end Extensionality

section Coordinates

variable (X) (I : Type u) [Fintype I]

-- Reducible, with the cone point and inclusions given explicitly, so that its point is the free
-- sheaf `𝒪_X^I` itself and its inclusions are the basis inclusions, also for rewriting.
-- `TauCeti.SheafOfModules.biproductIsoFree` is stated over the site-level `ringCatSheaf X.sheaf`,
-- which is not reducibly `X.ringCatSheaf`, so its biproduct does not live in `X.Modules`.
/-- The free sheaf `𝒪_X^I` on a finite type `I`, as a bicone over `I` copies of `𝒪_X`: its
inclusions are the basis inclusions `SheafOfModules.ιFree` and its projections are the coordinate
projections. It is a biproduct (`FiniteLocallyFreeSheaf.isBilimitFreeBicone`). -/
abbrev freeBicone : Bicone (C := X.Modules) fun _ : I ↦ 𝟙_ X.Modules :=
  { Bicone.ofColimitCocone (C := X.Modules) (SheafOfModules.isColimitFreeCofan I) with
    pt := (free X I).obj
    ι := SheafOfModules.ιFree }

/-- The free sheaf on a finite type is the biproduct of copies of `𝒪_X`. -/
def isBilimitFreeBicone : (freeBicone X I).IsBilimit :=
  biconeIsBilimitOfColimitCoconeOfIsColimit (SheafOfModules.isColimitFreeCofan I)

variable {X} {I}

/-- The `j`-th component of `∑ i, v i • ιFree i` is multiplication by `v j`. -/
private lemma sum_comp_freeBicone_π (v : I → Γ(X, ⊤)) (j : I) :
    (∑ i, globalSectionsSmul (𝟙_ X.Modules) (v i) ≫ (freeBicone X I).ι i) ≫
        (freeBicone X I).π j =
      globalSectionsSmul _ (v j) := by
  rw [Preadditive.sum_comp, Finset.sum_eq_single j
    (fun i _ hij ↦ by rw [Category.assoc, Bicone.ι_π]; split; exacts [absurd ‹_› hij, comp_zero])
    (fun h ↦ absurd (Finset.mem_univ j) h), Category.assoc, Bicone.ι_π]
  split
  · rw [eqToHom_refl, Category.comp_id]
  · exact absurd rfl ‹_›

variable (X I) in
/-- **Coordinates of a global section of a free sheaf.** For a finite type `I`, global sections
`𝒪_X ⟶ 𝒪_X^I` of the free sheaf correspond additively to `I`-indexed vectors of global
functions. The `i`-th coordinate of a section `s` is the global function by which the endomorphism
`s ≫ π_i` of `𝒪_X` multiplies, and the vector `v` corresponds to the section
`∑ i, v i • ιFree i`. -/
def unitHomFreeEquiv : (𝟙_ X.Modules ⟶ (free X I).obj) ≃+ (I → Γ(X, ⊤)) where
  toFun s i := (globalSectionsActionRingEquiv (𝟙_ X.Modules)).symm
    (End.of (s ≫ (freeBicone X I).π i))
  invFun v := ∑ i, globalSectionsSmul (𝟙_ X.Modules) (v i) ≫ (freeBicone X I).ι i
  left_inv s := (isBilimitFreeBicone X I).isLimit.hom_ext fun ⟨j⟩ ↦
    (sum_comp_freeBicone_π _ j).trans (globalSectionsSmul_globalSectionsActionRingEquiv_symm _ _)
  right_inv v := funext fun j ↦
    (congrArg _ (congrArg End.of (sum_comp_freeBicone_π v j))).trans
      (globalSectionsActionRingEquiv_symm_globalSectionsSmul _ (v j))
  map_add' s t := funext fun i ↦ by
    rw [Pi.add_apply, Preadditive.add_comp]
    exact map_add (globalSectionsActionRingEquiv (𝟙_ X.Modules)).symm _ _

/-- The `i`-th coordinate of a global section `s` of `𝒪_X^I` is the global function by which the
`i`-th component `s ≫ π_i` multiplies. -/
lemma globalSectionsSmul_unitHomFreeEquiv_apply (s : 𝟙_ X.Modules ⟶ (free X I).obj) (i : I) :
    globalSectionsSmul _ (unitHomFreeEquiv X I s i) =
      s ≫ (freeBicone X I).π i :=
  globalSectionsSmul_globalSectionsActionRingEquiv_symm _ _

/-- The global section of `𝒪_X^I` with coordinate vector `v` is `∑ i, v i • ιFree i`. -/
lemma unitHomFreeEquiv_symm_apply (v : I → Γ(X, ⊤)) :
    (unitHomFreeEquiv X I).symm v =
      ∑ i, globalSectionsSmul (𝟙_ X.Modules) (v i) ≫ (freeBicone X I).ι i :=
  (rfl)

/-- The basis section `ιFree i` of `𝒪_X^I` has coordinate vector `Pi.single i 1`. -/
@[simp]
lemma unitHomFreeEquiv_ιFree [DecidableEq I] (i : I) :
    unitHomFreeEquiv X I (SheafOfModules.ιFree i) = Pi.single i 1 := by
  -- The basis inclusions are those of `freeBicone`, whose composites live in `X.Modules`.
  change unitHomFreeEquiv X I ((freeBicone X I).ι i) = _
  refine ((unitHomFreeEquiv X I).eq_symm_apply).1 ?_
  rw [unitHomFreeEquiv_symm_apply, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, globalSectionsSmul_zero, zero_comp])
    (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, globalSectionsSmul_one,
    Category.id_comp]

/-- Multiplying a global section of `𝒪_X^I` by a global function `r` multiplies its coordinate
vector by `r`. -/
@[simp]
lemma unitHomFreeEquiv_globalSectionsSmul_comp (r : Γ(X, ⊤))
    (s : 𝟙_ X.Modules ⟶ (free X I).obj) :
    unitHomFreeEquiv X I (globalSectionsSmul _ r ≫ s) = r • unitHomFreeEquiv X I s := by
  funext i
  refine (globalSectionsActionRingEquiv (𝟙_ X.Modules)).injective (End.ext ?_)
  rw [Pi.smul_apply, smul_eq_mul, map_mul, End.mul_asHom, globalSectionsActionRingEquiv_apply,
    globalSectionsActionRingEquiv_apply, globalSectionsActionRingEquiv_apply,
    globalSectionsSmul_unitHomFreeEquiv_apply, globalSectionsSmul_unitHomFreeEquiv_apply]
  exact (Category.assoc _ _ _).trans (globalSectionsSmul_naturality _ r)

end Coordinates

section Matrix

variable {I J : Type u} [Fintype I] [Fintype J]

/-- The morphism of free sheaves `𝒪_X^I ⟶ 𝒪_X^J` with matrix `A : Matrix J I Γ(X, ⊤)`: it sends
the `i`-th basis vector `ιFree i` to the global section of `𝒪_X^J` whose coordinates are the
`i`-th column of `A`. -/
def freeMatrixHom (A : Matrix J I Γ(X, ⊤)) : free X I ⟶ free X J :=
  ObjectProperty.homMk <| Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan I) fun i ↦
    (unitHomFreeEquiv X J).symm fun j ↦ A j i

/-- The morphism with matrix `A` sends the `i`-th basis vector to the `i`-th column of `A`. -/
@[simp, reassoc]
lemma ιFree_freeMatrixHom (A : Matrix J I Γ(X, ⊤)) (i : I) :
    SheafOfModules.ιFree i ≫ (freeMatrixHom A).hom = (unitHomFreeEquiv X J).symm fun j ↦ A j i :=
  Cofan.IsColimit.fac _ _ i

/-- **Matrices act on coordinates.** Composing a global section of `𝒪_X^I` with the morphism of
matrix `A` multiplies its coordinate vector by `A`. -/
@[simp]
lemma unitHomFreeEquiv_comp_freeMatrixHom (A : Matrix J I Γ(X, ⊤))
    (s : 𝟙_ X.Modules ⟶ (free X I).obj) :
    unitHomFreeEquiv X J (s ≫ (freeMatrixHom A).hom) = A *ᵥ unitHomFreeEquiv X I s := by
  obtain ⟨v, rfl⟩ := (unitHomFreeEquiv X I).symm.surjective s
  -- The basis vector `i` scaled by `v i` is sent to the `i`-th column of `A` scaled by `v i`.
  have h (i : I) : unitHomFreeEquiv X J
      ((globalSectionsSmul (𝟙_ X.Modules) (v i) ≫ (freeBicone X I).ι i) ≫ (freeMatrixHom A).hom) =
        v i • fun j ↦ A j i := by
    -- The inclusions of the reducible `freeBicone` are by definition the basis inclusions
    -- `SheafOfModules.ιFree`, so `ιFree_freeMatrixHom` applies to them up to `show`.
    rw [Category.assoc, show (freeBicone X I).ι i ≫ (freeMatrixHom A).hom = _ from
      ιFree_freeMatrixHom A i, unitHomFreeEquiv_globalSectionsSmul_comp, AddEquiv.apply_symm_apply]
  rw [AddEquiv.apply_symm_apply, unitHomFreeEquiv_symm_apply, Preadditive.sum_comp, map_sum]
  simp only [h]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_comm]

/-- The morphism of free sheaves with the identity matrix is the identity. -/
@[simp]
lemma freeMatrixHom_one [DecidableEq I] :
    freeMatrixHom (1 : Matrix I I Γ(X, ⊤)) = 𝟙 _ :=
  -- Composites with Mathlib's `ιFree` are not reducibly composites in `X.Modules`, so they are
  -- rewritten by `Eq.trans` rather than `rw`.
  free_hom_ext fun i ↦ (ιFree_freeMatrixHom 1 i).trans <| ((unitHomFreeEquiv X I).symm_apply_eq.2 <|
    (funext fun j ↦ by simp [Matrix.one_apply, Pi.single_apply, eq_comm]).trans
      (unitHomFreeEquiv_ιFree i).symm).trans (Category.comp_id _).symm

/-- The morphism of free sheaves with matrix `A * B` is the composite of those with matrices `B`
and `A`. -/
lemma freeMatrixHom_mul {K : Type u} [Fintype K] (A : Matrix K J Γ(X, ⊤))
    (B : Matrix J I Γ(X, ⊤)) :
    freeMatrixHom (A * B) = freeMatrixHom B ≫ freeMatrixHom A :=
  -- Composites with Mathlib's `ιFree` are not reducibly composites in `X.Modules`, so they are
  -- rewritten by `Eq.trans` rather than `rw`.
  free_hom_ext fun i ↦ (ιFree_freeMatrixHom (A * B) i).trans <|
    ((unitHomFreeEquiv X K).symm_apply_eq.2 <|
      (funext fun k ↦ by simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]).trans
        ((unitHomFreeEquiv_comp_freeMatrixHom A _).trans
          (congrArg (A *ᵥ ·) ((unitHomFreeEquiv X J).apply_symm_apply _))).symm).trans
      (ιFree_freeMatrixHom_assoc B i (freeMatrixHom A).hom).symm

/-- The morphism of free sheaves with matrix `A + B` is the sum of those with matrices `A` and
`B`. -/
lemma freeMatrixHom_add (A B : Matrix J I Γ(X, ⊤)) :
    freeMatrixHom (A + B) = freeMatrixHom A + freeMatrixHom B :=
  -- Composites with Mathlib's `ιFree` are not reducibly composites in `X.Modules`, so they are
  -- rewritten by `Eq.trans` rather than `rw`.
  free_hom_ext fun i ↦ (ιFree_freeMatrixHom (A + B) i).trans <|
    (map_add (unitHomFreeEquiv X J).symm (fun j ↦ A j i) fun j ↦ B j i).trans <|
      (congrArg₂ (fun a b : 𝟙_ X.Modules ⟶ (free X J).obj ↦ a + b)
        (ιFree_freeMatrixHom A i) (ιFree_freeMatrixHom B i)).symm.trans
          (Preadditive.comp_add _ _ _ _ _ _).symm

/-- Morphisms of free sheaves `𝒪_X^I ⟶ 𝒪_X^J` correspond additively to matrices of global functions,
by `freeMatrixHom`. -/
def freeMatrixHomEquiv : Matrix J I Γ(X, ⊤) ≃+ (free X I ⟶ free X J) where
  toFun := freeMatrixHom
  invFun f := .of fun j i ↦ unitHomFreeEquiv X J (SheafOfModules.ιFree i ≫ f.hom) j
  left_inv A := by
    ext j i
    exact congrFun ((unitHomFreeEquiv X J).symm_apply_eq.1 (ιFree_freeMatrixHom A i).symm).symm j
  -- As in `freeMatrixHom_add`, `rw` does not rewrite the composites with `ιFree`.
  right_inv f := free_hom_ext fun i ↦ (ιFree_freeMatrixHom _ i).trans
    ((unitHomFreeEquiv X J).symm_apply_apply _)
  map_add' := freeMatrixHom_add

/-- The morphism with matrix `A` is `freeMatrixHom A`. -/
@[simp]
lemma freeMatrixHomEquiv_apply (A : Matrix J I Γ(X, ⊤)) :
    freeMatrixHomEquiv A = freeMatrixHom A :=
  (rfl)

/-- The matrix of a morphism `f` of free sheaves has as its `i`-th column the coordinates of the
image of the `i`-th basis vector. -/
lemma freeMatrixHomEquiv_symm_apply (f : free X I ⟶ free X J) (j : J) (i : I) :
    freeMatrixHomEquiv.symm f j i = unitHomFreeEquiv X J (SheafOfModules.ιFree i ≫ f.hom) j :=
  (rfl)

/-- The matrix of `freeMatrixHom A` is `A`. -/
@[simp]
lemma freeMatrixHomEquiv_symm_freeMatrixHom (A : Matrix J I Γ(X, ⊤)) :
    freeMatrixHomEquiv.symm (freeMatrixHom A) = A :=
  freeMatrixHomEquiv.symm_apply_apply A

/-- A morphism of free sheaves is the one given by its matrix. -/
@[simp]
lemma freeMatrixHom_freeMatrixHomEquiv_symm (f : free X I ⟶ free X J) :
    freeMatrixHom (freeMatrixHomEquiv.symm f) = f :=
  freeMatrixHomEquiv.apply_symm_apply f

/-- The endomorphism ring of `𝒪_X^I` is the ring of matrices of global functions. -/
def matrixRingEquivEndFree : Matrix I I Γ(X, ⊤) ≃+* End (free X I) where
  toEquiv := freeMatrixHomEquiv.toEquiv.trans End.homEquiv.symm
  map_mul' A B := End.ext (freeMatrixHom_mul A B)
  map_add' A B := End.ext (freeMatrixHom_add A B)

/-- The endomorphism with matrix `A` is `freeMatrixHom A`. -/
@[simp]
lemma matrixRingEquivEndFree_apply_asHom (A : Matrix I I Γ(X, ⊤)) :
    (matrixRingEquivEndFree A).asHom = freeMatrixHom A :=
  (rfl)

/-- The matrix of an endomorphism is its matrix as a morphism. This is not a `simp` lemma, because
it would hide the inverse from `RingEquiv.apply_symm_apply`. -/
lemma matrixRingEquivEndFree_symm_apply (f : End (free X I)) :
    matrixRingEquivEndFree.symm f = freeMatrixHomEquiv.symm f.asHom :=
  (rfl)

/-- **Automorphisms of a free sheaf.** The automorphism group of `𝒪_X^I` is the general linear group
of the ring of global functions, acting by `freeMatrixHom`. -/
def generalLinearGroupMulEquivAutFree [DecidableEq I] : GL I Γ(X, ⊤) ≃* Aut (free X I) :=
  (Units.mapEquiv matrixRingEquivEndFree.toMulEquiv).trans (Aut.unitsEndEquivAut _)

/-- The automorphism given by an invertible matrix `A` is `freeMatrixHom A`. -/
@[simp]
lemma generalLinearGroupMulEquivAutFree_apply_asIso_hom [DecidableEq I] (A : GL I Γ(X, ⊤)) :
    (generalLinearGroupMulEquivAutFree A).asIso.hom = freeMatrixHom A.val :=
  (rfl)

/-- The inverse of the automorphism given by an invertible matrix `A` is `freeMatrixHom A⁻¹`. -/
@[simp]
lemma generalLinearGroupMulEquivAutFree_apply_asIso_inv [DecidableEq I] (A : GL I Γ(X, ⊤)) :
    (generalLinearGroupMulEquivAutFree A).asIso.inv = freeMatrixHom (A⁻¹).val :=
  (rfl)

/-- The invertible matrix of an automorphism is the matrix of the underlying morphism. -/
@[simp]
lemma generalLinearGroupMulEquivAutFree_symm_apply_val [DecidableEq I] (a : Aut (free X I)) :
    (generalLinearGroupMulEquivAutFree.symm a).val = freeMatrixHomEquiv.symm a.asIso.hom :=
  (rfl)

variable (X) in
/-- The automorphism group of the free sheaf of rank `n`, as a sheaf of fixed rank, is
`GL_n(Γ(X, 𝒪_X))`, acting by `freeMatrixHom`. -/
def FixedRank.generalLinearGroupMulEquivAutFree (n : ℕ) :
    GL (Fin n) Γ(X, ⊤) ≃* Aut (FixedRank.free X n) :=
  (GeneralLinearGroup.reindex _ Equiv.ulift.symm).trans <|
    FiniteLocallyFreeSheaf.generalLinearGroupMulEquivAutFree.trans
      ((ObjectProperty.fullyFaithfulι _).autMulEquivOfFullyFaithful (FixedRank.free X n)).symm

/-- The automorphism of the free sheaf of rank `n` given by an invertible matrix `A` is the morphism
with matrix `A`. -/
@[simp]
lemma FixedRank.generalLinearGroupMulEquivAutFree_apply_asIso_hom_hom {n : ℕ}
    (A : GL (Fin n) Γ(X, ⊤)) :
    (FixedRank.generalLinearGroupMulEquivAutFree X n A).asIso.hom.hom =
      freeMatrixHom (A.val.submatrix ULift.down ULift.down) :=
  -- An automorphism of a sheaf of fixed rank has the same underlying morphism as one of finite
  -- locally free sheaves, and reindexing `A` along `ULift.up` is taking this submatrix, both by
  -- definition.
  FiniteLocallyFreeSheaf.generalLinearGroupMulEquivAutFree_apply_asIso_hom
    (A.reindex _ Equiv.ulift.{u}.symm)

/-- The inverse of the automorphism of the free sheaf of rank `n` given by an invertible matrix `A`
is the morphism with matrix `A⁻¹`. -/
@[simp]
lemma FixedRank.generalLinearGroupMulEquivAutFree_apply_asIso_inv_hom {n : ℕ}
    (A : GL (Fin n) Γ(X, ⊤)) :
    (FixedRank.generalLinearGroupMulEquivAutFree X n A).asIso.inv.hom =
      freeMatrixHom ((A⁻¹).val.submatrix ULift.down ULift.down) :=
  -- As in `FixedRank.generalLinearGroupMulEquivAutFree_apply_asIso_hom_hom`.
  FiniteLocallyFreeSheaf.generalLinearGroupMulEquivAutFree_apply_asIso_inv
    (A.reindex _ Equiv.ulift.{u}.symm)

/-- Every automorphism of the free sheaf of rank `n` is given by an invertible matrix. -/
lemma FixedRank.exists_freeMatrixHom_eq_hom {n : ℕ}
    (e : FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin n)) ≅
      FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin n))) :
    ∃ A : GL (Fin n) Γ(X, ⊤), freeMatrixHom (A.val.submatrix ULift.down ULift.down) = e.hom := by
  obtain ⟨A, hA⟩ := (FixedRank.generalLinearGroupMulEquivAutFree X n).surjective
    ⟨ObjectProperty.isoMk _ e⟩
  -- The morphism of sheaves underlying `ObjectProperty.isoMk _ e` is `e.hom`, by definition.
  exact ⟨A, (FixedRank.generalLinearGroupMulEquivAutFree_apply_asIso_hom_hom A).symm.trans
    congr(($hA).asIso.hom.hom)⟩

/-- Evaluating a family `s` of global sections of `M` on the global section of `𝒪_X^I` with
coordinates `v` gives the linear combination `∑ i, v i • s i`. -/
lemma unitHomFreeEquiv_symm_comp_sectionEvaluation (M : X.Modules) (v : I → Γ(X, ⊤))
    (s : I → Γ(M, ⊤)) :
    (unitHomFreeEquiv X I).symm v ≫ M.sectionEvaluation s =
      M.unitHomEquivTop.symm (∑ i, v i • s i) := by
  -- The source of `sectionEvaluation` is Mathlib's free sheaf, which is not reducibly
  -- `(free X I).obj`, so `rw` does not match these composites and the rules enter by `Eq.trans`.
  have h (i : I) : (globalSectionsSmul (𝟙_ X.Modules) (v i) ≫ (freeBicone X I).ι i) ≫
      M.sectionEvaluation s = M.unitHomAddEquivTop.symm (v i • s i) :=
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (M.ιFree_sectionEvaluation s i)).trans <|
      (M.globalSectionsSmul_comp_unitHomEquivTop_symm (v i) (s i)).trans
        (M.unitHomAddEquivTop_symm_apply _).symm
  rw [unitHomFreeEquiv_symm_apply, ← unitHomAddEquivTop_symm_apply, map_sum]
  exact (Preadditive.sum_comp (C := X.Modules) _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ h i)

/-- **Matrices act on families of sections.** The morphism with matrix `A` followed by the
evaluation of a family `s` of global sections of `M` is the evaluation of the family of linear
combinations `∑ j, A j i • s j`. -/
lemma freeMatrixHom_comp_sectionEvaluation (M : X.Modules) (A : Matrix J I Γ(X, ⊤))
    (s : J → Γ(M, ⊤)) :
    (freeMatrixHom A).hom ≫ M.sectionEvaluation s =
      M.sectionEvaluation fun i ↦ ∑ j, A j i • s j :=
  free_obj_hom_ext fun i ↦ (ιFree_freeMatrixHom_assoc A i _).trans <|
    (unitHomFreeEquiv_symm_comp_sectionEvaluation M _ s).trans
      (M.ιFree_sectionEvaluation (fun i ↦ ∑ j, A j i • s j) i).symm

end Matrix

section Pullback

variable {Y : Scheme.{u}} (f : Y ⟶ X) {I J : Type u}

/-- **Pullback of a morphism of free sheaves with a matrix.** Through the identifications
`f^* 𝒪_X^I ≅ 𝒪_Y^I` and `f^* 𝒪_X^J ≅ 𝒪_Y^J`, the pullback along `f : Y ⟶ X` of the morphism with
matrix `A` is the morphism whose matrix is obtained by pulling back every entry of `A` along
`f`. -/
lemma pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom [Fintype I] [Fintype J]
    (A : Matrix J I Γ(X, ⊤)) :
    (Scheme.Modules.pullback f).map (freeMatrixHom A).hom ≫
        (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom J).hom =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom ≫
        (freeMatrixHom (A.map f.appTop)).hom := by
  let u := pullbackObjUnitIso f
  -- Composites with Mathlib's `ιFree` and `pullbackObjFreeIso` are not reducibly composites in
  -- `Y.Modules`, so `rw [Category.assoc]` finds no match and they are rewritten by `Eq.trans`.
  refine (Iso.inv_comp_eq _).1 (free_obj_hom_ext fun i ↦ ?_)
  refine Eq.trans ?_ (ιFree_freeMatrixHom (A.map f.appTop) i).symm
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (ιFree_pullbackObjFreeIso_inv f i))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (u.inv ≫ ·)
    ((Functor.map_comp_assoc _ _ _ _).symm.trans (congrArg
      (fun t ↦ (Scheme.Modules.pullback f).map t ≫ _) (ιFree_freeMatrixHom A i)))).trans ?_)
  rw [unitHomFreeEquiv_symm_apply, unitHomFreeEquiv_symm_apply, Functor.map_sum]
  -- The sums are formed in `Y.Modules`, where the free sheaf `𝒪_Y^J` has its additive structure.
  refine (congrArg (u.inv ≫ ·)
    (Preadditive.sum_comp (C := Y.Modules) (R := (free Y J).obj) _ _ _)).trans ?_
  refine (Preadditive.comp_sum _ _ _).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (congrArg (u.inv ≫ ·)
    (pullback_map_globalSectionsSmul_comp_ιFree_comp_pullbackObjFreeIso_hom f (A j i) j)).trans
      (Iso.inv_hom_id_assoc u _)

/-- Pulling back the morphism of finite free sheaves with matrix `A` along `f` pulls back the
entries of `A`: the form of `pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom` for finite
locally free sheaves. -/
@[reassoc]
lemma pullback_map_freeMatrixHom_comp_pullbackFreeIso_hom [Fintype I] [Fintype J]
    (A : Matrix J I Γ(X, ⊤)) :
    (pullback f).map (freeMatrixHom A) ≫ (pullbackFreeIso f J).hom =
      (pullbackFreeIso f I).hom ≫ freeMatrixHom (A.map f.appTop) := by
  -- The module underlying `free Y K` is Mathlib's free module by definition. The identifications
  -- of modules are read as morphisms `e` of `Y.Modules`, so that they compose with the others.
  let e (K : Type u) [Finite K] :
      (Scheme.Modules.pullback f).obj (free X K).obj ⟶ (free Y K).obj :=
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom K).hom
  have he (K : Type u) [Finite K] :
      (pullbackFreeIso f K).hom.hom = eqToHom (pullback_obj_obj f _) ≫ e K :=
    pullbackFreeIso_hom_hom f K
  have h : (Scheme.Modules.pullback f).map (freeMatrixHom A).hom ≫ e J =
      e I ≫ (freeMatrixHom (A.map f.appTop)).hom :=
    pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom f A
  refine ObjectProperty.hom_ext _ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullback_map_hom, he]
  simp [h]

/-- The form of `pullback_map_freeMatrixHom_comp_pullbackFreeIso_hom` for an invertible matrix `A`
acting on the free sheaf of rank `n`: the entries of `A` are pulled back by
`Matrix.GeneralLinearGroup.map`. -/
@[reassoc]
lemma pullback_map_freeMatrixHom_val_comp_pullbackFreeIso_hom {n : ℕ}
    (A : GL (Fin n) Γ(X, ⊤)) :
    (pullback f).map (freeMatrixHom (A.val.submatrix ULift.down.{u} ULift.down.{u})) ≫
        (pullbackFreeIso f _).hom =
      (pullbackFreeIso f _).hom ≫
        freeMatrixHom ((A.map f.appTop.hom).val.submatrix ULift.down ULift.down) := by
  have h : (A.val.submatrix ULift.down.{u} ULift.down.{u}).map f.appTop =
      (A.map f.appTop.hom).val.submatrix ULift.down ULift.down := by
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, GeneralLinearGroup.map_apply]
  rw [pullback_map_freeMatrixHom_comp_pullbackFreeIso_hom, h]

end Pullback

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
