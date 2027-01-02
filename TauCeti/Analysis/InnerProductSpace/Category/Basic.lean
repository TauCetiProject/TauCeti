/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.CStarAlgebra.Category.Basic
public import TauCeti.Analysis.CStarAlgebra.Category.Subcategory
public import TauCeti.CategoryTheory.Dagger.Functor
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.Normed.Module.Basic

/-!
# The dagger and C*-category of Hilbert spaces

`TauCeti.HilbertCat 𝕜` bundles complete inner product spaces over an `RCLike` field.
Its morphisms are Mathlib continuous linear maps, with their existing Banach-space
structures. Composition and addition give the native linear category structure, and
Mathlib's `ContinuousLinearMap.adjoint` supplies the conjugate-linear dagger.

Unitary arrows are precisely the maps underlying linear isometric equivalences, an isomorphism is
unitary exactly when it preserves inner products
(`CategoryTheory.Iso.isUnitary_hom_iff_forall_inner`), endomorphism algebras `End X` identify as
`⋆`-algebras with `X →L[𝕜] X`, and categorical zero objects are characterized by `Subsingleton`. The
operator norm satisfies the C*-identity in categorical composition order, and complex Hilbert spaces
form a `TauCeti.CStarCategory` whose spectral order on `End X` matches the Loewner inner-product
order on `X →L[ℂ] X`.

A self-adjoint idempotent `p` of a Hilbert space is the orthogonal projection onto its range, which
is closed. The inclusion `v` of the range is an isometry whose adjoint is the corestriction of `p`,
so `v† v = 1` and `v v† = p`. Hence Hilbert spaces have unitary splittings
(`TauCeti.HilbertCat.instHasUnitarySplittings`). Finite-dimensionality is stable under retracts
(`TauCeti.HilbertCat.isStableUnderRetracts_isFiniteDimensional`), so finite-dimensional Hilbert
spaces have unitary splittings too, by
`CategoryTheory.ObjectProperty.hasUnitarySplittings_fullSubcategory`.

The full subcategory `TauCeti.FDHilbertCat 𝕜` of finite-dimensional spaces inherits the linear
dagger structure with finite-dimensional Banach Hom spaces, and over `ℂ` automatically inherits its
`TauCeti.CStarCategory` structure via
`CategoryTheory.ObjectProperty.instCStarCategoryFullSubcategory`, with explicit zero-object
(`PUnit`, `‖𝟙 _‖ = 0`) and nontrivial (`ℂ`, `‖𝟙 _‖ = 1`) behavior. The faithful linear functor
`TauCeti.FDHilbertCat.forgetToModule` forgets to `ModuleCat 𝕜`, and a linear isometric
equivalence gives the unitary isomorphism `LinearIsometryEquiv.toFDHilbertCatIso`.
-/

public section

noncomputable section

open CategoryTheory
open scoped BigOperators

universe u v

namespace TauCeti

/-- Complete inner product spaces over `𝕜`, with continuous linear maps as morphisms. -/
structure HilbertCat (𝕜 : Type u) [RCLike 𝕜] where
  /-- The underlying type. -/
  carrier : Type v
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace 𝕜 carrier]
  [completeSpace : CompleteSpace carrier]

attribute [instance] HilbertCat.normedAddCommGroup HilbertCat.innerProductSpace
  HilbertCat.completeSpace

namespace HilbertCat

variable {𝕜 : Type u} [RCLike 𝕜]

instance : CoeSort (HilbertCat.{u, v} 𝕜) (Type v) := ⟨carrier⟩

/-- Bundle a Hilbert space, retaining the supplied norm and inner product structures. -/
abbrev of (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] : HilbertCat 𝕜 := ⟨E⟩

instance : Category (HilbertCat.{u, v} 𝕜) where
  Hom X Y := X →L[𝕜] Y
  id X := ContinuousLinearMap.id 𝕜 X
  comp f g := g.comp f
  id_comp _ := ContinuousLinearMap.comp_id _
  comp_id _ := ContinuousLinearMap.id_comp _
  assoc _ _ _ := (ContinuousLinearMap.comp_assoc _ _ _).symm

instance : ConcreteCategory (HilbertCat.{u, v} 𝕜) (fun X Y => X →L[𝕜] Y) where
  hom f := f
  ofHom f := f

/-- Bundle a continuous linear map between unbundled Hilbert spaces as a morphism. -/
abbrev ofHom {E F : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (f : E →L[𝕜] F) : of 𝕜 E ⟶ of 𝕜 F :=
  ConcreteCategory.ofHom f

/-- Hom spaces retain the continuous-linear-map normed group structure. -/
instance (X Y : HilbertCat.{u, v} 𝕜) : NormedAddCommGroup (X ⟶ Y) :=
  inferInstanceAs (NormedAddCommGroup (X →L[𝕜] Y))

instance (X Y : HilbertCat.{u, v} 𝕜) : NormedSpace 𝕜 (X ⟶ Y) :=
  inferInstanceAs (NormedSpace 𝕜 (X →L[𝕜] Y))

instance (X Y : HilbertCat.{u, v} 𝕜) : CompleteSpace (X ⟶ Y) :=
  inferInstanceAs (CompleteSpace (X →L[𝕜] Y))

instance : Preadditive (HilbertCat.{u, v} 𝕜) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X →L[𝕜] Y))
  add_comp _ _ _ _ _ _ := ContinuousLinearMap.comp_add _ _ _
  comp_add _ _ _ _ _ _ := ContinuousLinearMap.add_comp _ _ _

instance : Linear 𝕜 (HilbertCat.{u, v} 𝕜) where
  homModule X Y := inferInstanceAs (Module 𝕜 (X →L[𝕜] Y))
  smul_comp _ _ _ _ _ _ := ContinuousLinearMap.comp_smul _ _ _
  comp_smul _ _ _ _ _ _ := ContinuousLinearMap.smul_comp _ _ _

instance : DaggerCategory (HilbertCat.{u, v} 𝕜) where
  dagger f := ContinuousLinearMap.adjoint f
  dagger_id _ := ContinuousLinearMap.adjoint_id
  dagger_comp f g := ContinuousLinearMap.adjoint_comp g f
  dagger_dagger f := ContinuousLinearMap.adjoint_adjoint f

instance : DaggerPreadditive (HilbertCat.{u, v} 𝕜) where
  dagger_add f g := map_add ContinuousLinearMap.adjoint f g

instance : DaggerLinear 𝕜 (HilbertCat.{u, v} 𝕜) where
  dagger_smul r f := map_smulₛₗ ContinuousLinearMap.adjoint r f

variable {X Y Z : HilbertCat.{u, v} 𝕜}

/-- The concrete-category projection retains the underlying continuous linear map. -/
theorem hom_eq (f : X ⟶ Y) : ConcreteCategory.hom f = (f : X →L[𝕜] Y) := (rfl)

/-- Bundling a continuous linear map retains the original map as a categorical arrow. -/
theorem ofHom_eq (f : X →L[𝕜] Y) :
    ConcreteCategory.ofHom (C := HilbertCat 𝕜) (X := X) (Y := Y) f =
      (f : X ⟶ Y) := (rfl)

/-- Bundling the zero continuous linear map gives the zero arrow. -/
@[simp] theorem ofHom_zero :
    ConcreteCategory.ofHom (C := HilbertCat 𝕜) (X := X) (Y := Y) 0 = 0 := (rfl)

section

variable {E F G : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Bundling the continuous linear identity gives the categorical identity. -/
@[simp] theorem ofHom_id : ofHom (ContinuousLinearMap.id 𝕜 E) = 𝟙 (of 𝕜 E) := (rfl)

/-- Bundling continuous-linear-map composition gives categorical composition. -/
@[simp] theorem ofHom_comp (f : E →L[𝕜] F) (g : F →L[𝕜] G) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := (rfl)

/-- Bundling continuous linear maps preserves addition. -/
@[simp] theorem ofHom_add (f g : E →L[𝕜] F) :
    ofHom (f + g) = ofHom f + ofHom g := (rfl)

/-- Bundling continuous linear maps preserves negation. -/
@[simp] theorem ofHom_neg (f : E →L[𝕜] F) : ofHom (-f) = -ofHom f := (rfl)

/-- Bundling continuous linear maps preserves subtraction. -/
@[simp] theorem ofHom_sub (f g : E →L[𝕜] F) :
    ofHom (f - g) = ofHom f - ofHom g := (rfl)

/-- Bundling continuous linear maps preserves natural scalar multiplication. -/
@[simp] theorem ofHom_nsmul (n : ℕ) (f : E →L[𝕜] F) :
    ofHom (n • f) = n • ofHom f := (rfl)

/-- Bundling continuous linear maps preserves integer scalar multiplication. -/
@[simp] theorem ofHom_zsmul (n : ℤ) (f : E →L[𝕜] F) :
    ofHom (n • f) = n • ofHom f := (rfl)

/-- Bundling continuous linear maps preserves field scalar multiplication. -/
@[simp] theorem ofHom_smul (r : 𝕜) (f : E →L[𝕜] F) :
    ofHom (r • f) = r • ofHom f := (rfl)

/-- Bundling continuous linear maps preserves finite sums. -/
@[simp] theorem ofHom_sum {ι : Type*} (s : Finset ι) (f : ι → (E →L[𝕜] F)) :
    ofHom (∑ i ∈ s, f i) = ∑ i ∈ s, ofHom (f i) := (rfl)

end

/-- Bundling a continuous linear map preserves its operator norm. -/
@[simp] theorem norm_ofHom (f : X →L[𝕜] Y) :
    ‖ConcreteCategory.ofHom (C := HilbertCat 𝕜) (X := X) (Y := Y) f‖ = ‖f‖ := (rfl)

/-- Taking the dagger of a bundled continuous linear map gives its adjoint. -/
@[simp] theorem dagger_ofHom (f : X →L[𝕜] Y) :
    dagger (ConcreteCategory.ofHom (C := HilbertCat 𝕜) (X := X) (Y := Y) f) =
      ConcreteCategory.ofHom (C := HilbertCat 𝕜) (X := Y) (Y := X)
        (ContinuousLinearMap.adjoint f) := (rfl)

/-- The underlying map of the zero morphism is zero. -/
@[simp] theorem hom_zero : ConcreteCategory.hom (0 : X ⟶ Y) = 0 := (rfl)

/-- The underlying map of a sum is the sum of the underlying maps. -/
@[simp] theorem hom_add (f g : X ⟶ Y) :
    ConcreteCategory.hom (f + g) = ConcreteCategory.hom f + ConcreteCategory.hom g := (rfl)

/-- The underlying map of a negated morphism is the negated underlying map. -/
@[simp] theorem hom_neg (f : X ⟶ Y) :
    ConcreteCategory.hom (-f) = -ConcreteCategory.hom f := (rfl)

/-- The underlying map of a difference is the difference of the underlying maps. -/
@[simp] theorem hom_sub (f g : X ⟶ Y) :
    ConcreteCategory.hom (f - g) = ConcreteCategory.hom f - ConcreteCategory.hom g := (rfl)

/-- Natural scalar multiplication commutes with the underlying-map projection. -/
@[simp] theorem hom_nsmul (n : ℕ) (f : X ⟶ Y) :
    ConcreteCategory.hom (n • f) = n • ConcreteCategory.hom f := (rfl)

/-- Integer scalar multiplication commutes with the underlying-map projection. -/
@[simp] theorem hom_zsmul (n : ℤ) (f : X ⟶ Y) :
    ConcreteCategory.hom (n • f) = n • ConcreteCategory.hom f := (rfl)

/-- Field scalar multiplication commutes with the underlying-map projection. -/
@[simp] theorem hom_smul (r : 𝕜) (f : X ⟶ Y) :
    ConcreteCategory.hom (r • f) = r • ConcreteCategory.hom f := (rfl)

/-- The underlying map of a finite sum is the finite sum of the underlying maps. -/
@[simp] theorem hom_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    ConcreteCategory.hom (∑ i ∈ s, f i) = ∑ i ∈ s, ConcreteCategory.hom (f i) := (rfl)

/-- The categorical identity is the continuous linear identity. -/
theorem id_eq_id (X : HilbertCat 𝕜) :
    (𝟙 X : X ⟶ X) = ContinuousLinearMap.id 𝕜 X := (rfl)

/-- Composition agrees with continuous-linear-map composition. -/
theorem comp_eq_comp (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = g.comp f := (rfl)

/-- The categorical dagger is Mathlib's Hilbert-space adjoint. -/
theorem dagger_eq_adjoint (f : X ⟶ Y) : dagger f = ContinuousLinearMap.adjoint f := (rfl)

/-- The dagger satisfies the adjoint inner-product identity. -/
theorem inner_dagger_left (f : X ⟶ Y) (x : X) (y : Y) :
    inner 𝕜 (dagger f y) x = inner 𝕜 y (f x) :=
  ContinuousLinearMap.adjoint_inner_left f x y

/-- The dagger satisfies the adjoint inner-product identity in the right argument. -/
theorem inner_dagger_right (f : X ⟶ Y) (x : X) (y : Y) :
    inner 𝕜 x (dagger f y) = inner 𝕜 (f x) y :=
  ContinuousLinearMap.adjoint_inner_right f x y

/-- The operator norm is submultiplicative under composition. -/
theorem norm_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) : ‖f ≫ g‖ ≤ ‖g‖ * ‖f‖ :=
  ContinuousLinearMap.opNorm_comp_le g f

/-- The dagger preserves the operator norm. -/
@[simp] theorem norm_dagger (f : X ⟶ Y) : ‖dagger f‖ = ‖f‖ :=
  ContinuousLinearMap.adjoint.norm_map f

/-- The C*-identity for Hilbert-space morphisms, in categorical composition order. -/
theorem norm_self_comp_dagger (f : X ⟶ Y) : ‖f ≫ dagger f‖ = ‖f‖ ^ 2 := by
  rw [comp_eq_comp, dagger_eq_adjoint, pow_two]
  exact ContinuousLinearMap.norm_adjoint_comp_self f

/-- A linear isometric equivalence gives a unitary Hilbert-space arrow. -/
theorem isUnitary_linearIsometryEquiv (e : X ≃ₗᵢ[𝕜] Y) :
    IsUnitary (C := HilbertCat 𝕜) (X := X) (Y := Y) (e : X →L[𝕜] Y) := by
  rw [isUnitary_iff]
  constructor <;> ext x <;>
    simp [comp_eq_comp, id_eq_id, dagger_eq_adjoint, hom_eq,
      LinearIsometryEquiv.adjoint_eq_symm]

/-- An isomorphism of Hilbert spaces is unitary exactly when it preserves inner products. -/
theorem _root_.CategoryTheory.Iso.isUnitary_hom_iff_forall_inner (e : X ≅ Y) :
    IsUnitary e.hom ↔ ∀ x x' : X,
      inner 𝕜 ((e.hom : X →L[𝕜] Y) x) ((e.hom : X →L[𝕜] Y) x') = inner 𝕜 x x' := by
  rw [Iso.isUnitary_hom_iff, ← Iso.hom_comp_eq_id, comp_eq_comp, dagger_eq_adjoint, id_eq_id,
    ← ContinuousLinearMap.one_def]
  exact (ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self (e.hom : X →L[𝕜] Y)).symm

/-- Bundling a linear isometric equivalence gives a unitary Hilbert-space arrow. -/
@[simp] theorem isUnitary_ofHom_linearIsometryEquiv {E F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (e : E ≃ₗᵢ[𝕜] F) : IsUnitary (ofHom (e : E →L[𝕜] F)) :=
  isUnitary_linearIsometryEquiv (X := of 𝕜 E) (Y := of 𝕜 F) e

/-- Recover the linear isometric equivalence from a unitary arrow. -/
def linearIsometryEquivOfUnitary (f : X ⟶ Y) (hf : IsUnitary f) :
    X ≃ₗᵢ[𝕜] Y := by
  have adjoint_comp_self : (ContinuousLinearMap.adjoint f).comp f =
      ContinuousLinearMap.id 𝕜 X := by
    simpa only [comp_eq_comp, id_eq_id, dagger_eq_adjoint] using hf.hom_dagger_id
  have self_comp_adjoint : f.comp (ContinuousLinearMap.adjoint f) =
      ContinuousLinearMap.id 𝕜 Y := by
    simpa only [comp_eq_comp, id_eq_id, dagger_eq_adjoint] using hf.dagger_hom_id
  have forward_inverse : f.toLinearMap.comp (dagger f).toLinearMap = LinearMap.id := by
    simpa only [dagger_eq_adjoint, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.coe_id] using
      congrArg ContinuousLinearMap.toLinearMap self_comp_adjoint
  have inverse_forward : (dagger f).toLinearMap.comp f.toLinearMap = LinearMap.id := by
    simpa only [dagger_eq_adjoint, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.coe_id] using
      congrArg ContinuousLinearMap.toLinearMap adjoint_comp_self
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap f.toLinearMap (dagger f).toLinearMap
        forward_inverse inverse_forward
      norm_map' := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self f).2
        (by simpa only [ContinuousLinearMap.one_def] using adjoint_comp_self) }

/-- The recovered equivalence has the original continuous linear map. -/
@[simp] theorem linearIsometryEquivOfUnitary_toContinuousLinearMap
    (f : X ⟶ Y) (hf : IsUnitary f) :
    (linearIsometryEquivOfUnitary f hf : X →L[𝕜] Y) = f := (rfl)

/-- The recovered equivalence has the original arrow as its forward map. -/
theorem linearIsometryEquivOfUnitary_apply (f : X ⟶ Y) (hf : IsUnitary f) (x : X) :
    linearIsometryEquivOfUnitary f hf x = f x := (rfl)

/-- The inverse of the recovered equivalence is the dagger. -/
theorem linearIsometryEquivOfUnitary_symm_apply (f : X ⟶ Y) (hf : IsUnitary f)
    (y : Y) : (linearIsometryEquivOfUnitary f hf).symm y = dagger f y := (rfl)

/-- Unitary arrows between Hilbert spaces are exactly linear isometric equivalences. -/
def unitaryEquivLinearIsometryEquiv :
    { f : X ⟶ Y // IsUnitary f } ≃ (X ≃ₗᵢ[𝕜] Y) where
  toFun f := linearIsometryEquivOfUnitary f.val f.property
  invFun e := ⟨(e : X →L[𝕜] Y), isUnitary_linearIsometryEquiv e⟩
  left_inv f := by apply Subtype.ext; ext x; rfl
  right_inv e := by ext x; rfl

/-- The unitary-to-isometry correspondence uses the recovered isometric equivalence. -/
theorem unitaryEquivLinearIsometryEquiv_apply (f : { f : X ⟶ Y // IsUnitary f }) :
    unitaryEquivLinearIsometryEquiv f = linearIsometryEquivOfUnitary f.val f.property := (rfl)

/-- The unitary-to-isometry correspondence preserves the underlying continuous linear map. -/
@[simp] theorem unitaryEquivLinearIsometryEquiv_toContinuousLinearMap
    (f : { f : X ⟶ Y // IsUnitary f }) :
    (unitaryEquivLinearIsometryEquiv f : X →L[𝕜] Y) = f.val := (rfl)

/-- The inverse correspondence has the isometry's underlying continuous linear map. -/
@[simp] theorem unitaryEquivLinearIsometryEquiv_symm_val (e : X ≃ₗᵢ[𝕜] Y) :
    (unitaryEquivLinearIsometryEquiv.symm e).val = ofHom (e : X →L[𝕜] Y) := (rfl)

/-- The unitary-to-isometry correspondence preserves evaluation. -/
theorem unitaryEquivLinearIsometryEquiv_apply_apply
    (f : { f : X ⟶ Y // IsUnitary f }) (x : X) :
    unitaryEquivLinearIsometryEquiv f x = f.val x := (rfl)

/-- The inverse correspondence regards an isometry as its continuous linear map. -/
theorem unitaryEquivLinearIsometryEquiv_symm_val_apply
    (e : X ≃ₗᵢ[𝕜] Y) (x : X) :
    (unitaryEquivLinearIsometryEquiv.symm e).val x = e x := (rfl)

/-- The operator norms of a Hom space satisfy the normed space axioms. -/
theorem normedSpaceCore (X Y : HilbertCat.{u, v} 𝕜) : NormedSpace.Core 𝕜 (X ⟶ Y) where
  norm_nonneg := norm_nonneg
  norm_smul := norm_smul
  norm_triangle := norm_add_le
  norm_eq_zero_iff _ := norm_eq_zero

/-- For a morphism `f` of complex Hilbert spaces, the positive operator `f†f` is `g†g` for its
square root `g`. -/
theorem exists_self_comp_dagger_eq {X Y : HilbertCat.{0, v} ℂ} (f : X ⟶ Y) :
    ∃ g : X ⟶ X, f ≫ dagger f = g ≫ dagger g := by
  have hf : 0 ≤ (ContinuousLinearMap.adjoint f).comp f :=
    ContinuousLinearMap.nonneg_iff_isPositive.2 (ContinuousLinearMap.isPositive_adjoint_comp_self f)
  obtain ⟨g, hg⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hf
  exact ⟨g, by simpa [comp_eq_comp, dagger_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def] using hg⟩

/-- Complex Hilbert spaces with operator norms and adjoints form a C*-category. -/
instance : CStarCategory (HilbertCat.{0, v} ℂ) where
  normedSpaceCore := normedSpaceCore
  completeSpace X Y := NormedAddCommGroup.completeSpace_ofCore (normedSpaceCore X Y)
  norm_comp_le f g := (norm_comp_le f g).trans_eq (mul_comm _ _)
  norm_mul_self_le f := by rw [norm_self_comp_dagger, pow_two]
  exists_self_comp_dagger_eq := exists_self_comp_dagger_eq

/-- The topology on Hom spaces of `HilbertCat ℂ` induced by `CStarCategory` agrees with the
native continuous-linear-map topology. -/
theorem cstarNormedAddCommGroup_toTopologicalSpace (X Y : HilbertCat.{0, v} ℂ) :
    (CStarCategory.normedAddCommGroup X Y).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (X ⟶ Y)) :=
  NormedAddCommGroup.ofCore_toTopologicalSpace (normedSpaceCore X Y)

/-- A bundled Hilbert space is a categorical zero object precisely when its underlying type is a
subsingleton. -/
theorem isZero_iff_subsingleton (X : HilbertCat.{u, v} 𝕜) :
    Limits.IsZero X ↔ Subsingleton X := by
  rw [Limits.IsZero.iff_id_eq_zero, id_eq_id]
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx : (ContinuousLinearMap.id 𝕜 X) x = 0 := by simp [h]
    have hy : (ContinuousLinearMap.id 𝕜 X) y = 0 := by simp [h]
    simpa using hx.trans hy.symm
  · intro
    exact ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _

/-- A subsingleton Hilbert space is a zero object of `HilbertCat 𝕜`. -/
theorem isZero_of_subsingleton (X : HilbertCat.{u, v} 𝕜) [Subsingleton X] :
    Limits.IsZero X :=
  (isZero_iff_subsingleton X).mpr inferInstance

/-- A nontrivial Hilbert space is not a zero object of `HilbertCat 𝕜`. -/
theorem not_isZero_of_nontrivial (X : HilbertCat.{u, v} 𝕜) [Nontrivial X] :
    ¬ Limits.IsZero X := by
  rw [isZero_iff_subsingleton]
  exact not_subsingleton X

/-- Because `CategoryTheory.End X` multiplies in operator order while `HilbertCat 𝕜` composes
arrows in diagrammatic order, `End X` is canonically `⋆`-algebra equivalent to `X →L[𝕜] X`. -/
def endStarAlgEquiv (X : HilbertCat.{u, v} 𝕜) : End X ≃⋆ₐ[𝕜] (X →L[𝕜] X) where
  toFun a := a.asHom
  invFun f := End.of f
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Forward evaluation of `HilbertCat.endStarAlgEquiv`. -/
@[simp] theorem endStarAlgEquiv_apply (X : HilbertCat.{u, v} 𝕜) (a : End X) :
    X.endStarAlgEquiv a = a.asHom := (rfl)

/-- Inverse evaluation of `HilbertCat.endStarAlgEquiv`. -/
@[simp] theorem endStarAlgEquiv_symm_apply (X : HilbertCat.{u, v} 𝕜) (f : X →L[𝕜] X) :
    X.endStarAlgEquiv.symm f = End.of f := (rfl)

/-- `HilbertCat.endStarAlgEquiv` is isometric on endomorphisms. -/
theorem norm_endStarAlgEquiv (X : HilbertCat.{u, v} 𝕜) (a : End X) :
    ‖X.endStarAlgEquiv a‖ = ‖a‖ := (rfl)

/-- The spectral order on `End.of` in `HilbertCat ℂ` matches the Loewner order on `X →L[ℂ] X`. -/
@[simp] theorem endOf_le_iff {X : HilbertCat.{0, v} ℂ} {f g : X →L[ℂ] X} :
    End.of (X := X) f ≤ End.of g ↔ f ≤ g :=
  (map_le_map_iff X.endStarAlgEquiv).symm

/-- Spectral positivity on `End.of` in `HilbertCat ℂ` matches Loewner positivity on `X →L[ℂ] X`. -/
@[simp] theorem endOf_nonneg_iff {X : HilbertCat.{0, v} ℂ} {f : X →L[ℂ] X} :
    0 ≤ End.of (X := X) f ↔ 0 ≤ f := by
  simpa only [End.of_zero] using endOf_le_iff (X := X) (f := 0) (g := f)

/-- Hilbert spaces have unitary splittings: a self-adjoint idempotent is split by the inclusion of
its range. -/
instance instHasUnitarySplittings : HasUnitarySplittings (HilbertCat.{u, v} 𝕜) where
  exists_isometry X p hp hpp := by
    -- `HilbertCat` takes its morphisms, composition and dagger from continuous linear maps, so the
    -- statements about `p` are statements about the operator `q`.
    let q : X →L[𝕜] X := p
    have hq : IsStarProjection q := ⟨hpp, hp⟩
    obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.1 hq
    have : CompleteSpace q.range :=
      (ContinuousLinearMap.IsIdempotentElem.isClosed_range hq.isIdempotentElem).completeSpace_coe
    have hv : (ContinuousLinearMap.adjoint q.range.subtypeL).comp q.range.subtypeL =
        .id 𝕜 q.range := by
      ext; simp [Submodule.adjoint_subtypeL]
    have hvq : q.range.subtypeL.comp (ContinuousLinearMap.adjoint q.range.subtypeL) = q := by
      rw [Submodule.adjoint_subtypeL]
      exact h.symm
    exact ⟨of 𝕜 q.range, ofHom q.range.subtypeL, hv, hvq⟩

/-- Finite-dimensional Hilbert spaces, as an object property on `HilbertCat 𝕜`. -/
abbrev isFiniteDimensional (𝕜 : Type u) [RCLike 𝕜] : ObjectProperty (HilbertCat.{u, v} 𝕜) :=
  fun H => FiniteDimensional 𝕜 H

/-- Membership in `HilbertCat.isFiniteDimensional` means `FiniteDimensional 𝕜 H`. -/
@[simp] theorem isFiniteDimensional_iff (H : HilbertCat.{u, v} 𝕜) :
    isFiniteDimensional 𝕜 H ↔ FiniteDimensional 𝕜 H := Iff.rfl

/-- A retract of a finite-dimensional Hilbert space is finite-dimensional. -/
instance isStableUnderRetracts_isFiniteDimensional :
    (isFiniteDimensional.{u, v} 𝕜).IsStableUnderRetracts where
  of_retract {X Y} h hY :=
    have : FiniteDimensional 𝕜 Y := hY
    have hri : (h.r : Y →L[𝕜] X).comp (h.i : X →L[𝕜] Y) = .id 𝕜 X := by
      simpa only [comp_eq_comp, id_eq_id] using h.retract
    .of_injective (h.i : X →L[𝕜] Y).toLinearMap <|
      Function.LeftInverse.injective (g := (h.r : Y →L[𝕜] X)) (DFunLike.congr_fun hri)

end HilbertCat

/-- The full subcategory of finite-dimensional Hilbert spaces over `𝕜`. It inherits linear and
dagger structures (and over `ℂ`, the C*-category structure) from `HilbertCat 𝕜`. -/
abbrev FDHilbertCat (𝕜 : Type u) [RCLike 𝕜] :=
  (HilbertCat.isFiniteDimensional.{u, v} 𝕜).FullSubcategory

namespace FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜]

instance : CoeSort (FDHilbertCat.{u, v} 𝕜) (Type v) := ⟨fun H => H.obj.carrier⟩

instance (H : FDHilbertCat.{u, v} 𝕜) : FiniteDimensional 𝕜 H := H.property

/-- Bundle a finite-dimensional inner product space as an object of `FDHilbertCat 𝕜`.
Completeness is supplied automatically by finite-dimensionality. -/
abbrev of (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [hE : FiniteDimensional 𝕜 E] : FDHilbertCat.{u, v} 𝕜 :=
  let _ := FiniteDimensional.completeSpace 𝕜 E
  ⟨HilbertCat.of 𝕜 E, hE⟩

/-- The underlying `HilbertCat 𝕜` object of `FDHilbertCat.of 𝕜 E` has carrier `E`. -/
@[simp] theorem of_carrier (E : Type v) [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    (of 𝕜 E : Type v) = E := (rfl)

/-- The operator norms on Hom spaces of `FDHilbertCat 𝕜` satisfy the normed-space axioms. -/
theorem normedSpaceCore (X Y : FDHilbertCat.{u, v} 𝕜) : NormedSpace.Core 𝕜 (X ⟶ Y) :=
  InducedCategory.normedSpaceCoreOf ObjectProperty.FullSubcategory.obj
    (HilbertCat.normedSpaceCore X.obj Y.obj)

/-- Hom spaces in `FDHilbertCat 𝕜` carry the normed group structure of their underlying
continuous linear maps. -/
instance (X Y : FDHilbertCat.{u, v} 𝕜) : NormedAddCommGroup (X ⟶ Y) :=
  .ofCore (normedSpaceCore X Y)

/-- Hom spaces in `FDHilbertCat 𝕜` are normed spaces over `𝕜`. -/
instance (X Y : FDHilbertCat.{u, v} 𝕜) : NormedSpace 𝕜 (X ⟶ Y) :=
  .ofCore (normedSpaceCore X Y)

/-- Every Hom space between finite-dimensional Hilbert spaces is finite-dimensional. -/
instance instFiniteDimensionalHom (X Y : FDHilbertCat.{u, v} 𝕜) :
    FiniteDimensional 𝕜 (X ⟶ Y) := by
  have : FiniteDimensional 𝕜 X.obj := X.property
  have : FiniteDimensional 𝕜 Y.obj := Y.property
  have : FiniteDimensional 𝕜 (X.obj ⟶ Y.obj) :=
    inferInstanceAs (FiniteDimensional 𝕜 (X.obj →L[𝕜] Y.obj))
  exact Module.Finite.equiv
    (InducedCategory.homLinearEquiv (R := 𝕜) (F := ObjectProperty.FullSubcategory.obj)
      (X := X) (Y := Y)).symm

/-- Hom spaces in `FDHilbertCat 𝕜` are complete. -/
instance (X Y : FDHilbertCat.{u, v} 𝕜) : CompleteSpace (X ⟶ Y) :=
  FiniteDimensional.completeSpace 𝕜 _

/-- An object of `FDHilbertCat 𝕜` is a categorical zero object if and only if its carrier is a
subsingleton. -/
theorem isZero_iff_subsingleton (X : FDHilbertCat.{u, v} 𝕜) :
    Limits.IsZero X ↔ Subsingleton X := by
  let ι := (HilbertCat.isFiniteDimensional.{u, v} 𝕜).ι
  refine ⟨fun hX => X.obj.isZero_iff_subsingleton.mp (ι.map_isZero hX), fun hX => ?_⟩
  exact Limits.IsZero.of_full_of_faithful_of_isZero ι X (X.obj.isZero_iff_subsingleton.mpr hX)

/-- A subsingleton finite-dimensional Hilbert space is a zero object of `FDHilbertCat 𝕜`. -/
theorem isZero_of_subsingleton (X : FDHilbertCat.{u, v} 𝕜) [Subsingleton X] :
    Limits.IsZero X :=
  (isZero_iff_subsingleton X).mpr inferInstance

/-- A nontrivial finite-dimensional Hilbert space is not a zero object of `FDHilbertCat 𝕜`. -/
theorem not_isZero_of_nontrivial (X : FDHilbertCat.{u, v} 𝕜) [Nontrivial X] :
    ¬ Limits.IsZero X := by
  rw [isZero_iff_subsingleton]
  exact not_subsingleton X

/-- Endomorphisms of `X : FDHilbertCat 𝕜` identify as a `⋆`-algebra with `X →L[𝕜] X`,
composing `CategoryTheory.Functor.mapEndStarAlgEquiv` along the full subcategory inclusion
with `HilbertCat.endStarAlgEquiv`. -/
def endStarAlgEquiv (X : FDHilbertCat.{u, v} 𝕜) : End X ≃⋆ₐ[𝕜] (X →L[𝕜] X) :=
  (((HilbertCat.isFiniteDimensional.{u, v} 𝕜).ι).mapEndStarAlgEquiv 𝕜 X).trans
    X.obj.endStarAlgEquiv

/-- Forward evaluation of `FDHilbertCat.endStarAlgEquiv`. -/
@[simp] theorem endStarAlgEquiv_apply (X : FDHilbertCat.{u, v} 𝕜) (a : End X) :
    X.endStarAlgEquiv a = a.asHom.hom := by
  unfold endStarAlgEquiv
  simp only [StarAlgEquiv.trans_apply, HilbertCat.endStarAlgEquiv_apply,
    Functor.mapEndStarAlgEquiv_apply_asHom, ObjectProperty.ι_map]

/-- Inverse evaluation of `FDHilbertCat.endStarAlgEquiv`. -/
@[simp] theorem endStarAlgEquiv_symm_apply (X : FDHilbertCat.{u, v} 𝕜) (f : X →L[𝕜] X) :
    X.endStarAlgEquiv.symm f = End.of (ObjectProperty.homMk f) :=
  EquivLike.injective X.endStarAlgEquiv <| by
    rw [StarAlgEquiv.apply_symm_apply, endStarAlgEquiv_apply]
    rfl

/-- `FDHilbertCat.endStarAlgEquiv` is isometric on endomorphisms. -/
theorem norm_endStarAlgEquiv (X : FDHilbertCat.{u, v} 𝕜) (a : End X) :
    ‖X.endStarAlgEquiv a‖ = ‖a‖ := by
  rw [endStarAlgEquiv_apply, End.norm_def, ObjectProperty.norm_def]

/-- The spectral order on `End.of` in `FDHilbertCat ℂ` matches the Loewner order on underlying
operators in `X →L[ℂ] X`. -/
@[simp] theorem endOf_le_iff {X : FDHilbertCat.{0, v} ℂ} {a b : X ⟶ X} :
    End.of a ≤ End.of b ↔ @LE.le (X →L[ℂ] X) _ a.hom b.hom := by
  simpa only [endStarAlgEquiv_apply] using
    (map_le_map_iff X.endStarAlgEquiv (a := End.of a) (b := End.of b)).symm

/-- Spectral positivity on `End.of` in `FDHilbertCat ℂ` matches Loewner positivity on underlying
operators in `X →L[ℂ] X`. -/
@[simp] theorem endOf_nonneg_iff {X : FDHilbertCat.{0, v} ℂ} {a : X ⟶ X} :
    0 ≤ End.of a ↔ @LE.le (X →L[ℂ] X) _ 0 a.hom := by
  rw [← End.of_zero]
  exact endOf_le_iff

/-- The topology on Hom spaces of `FDHilbertCat ℂ` induced by `CStarCategory` agrees with the
native normed-space topology. -/
theorem cstarNormedAddCommGroup_toTopologicalSpace (X Y : FDHilbertCat.{0, v} ℂ) :
    (CStarCategory.normedAddCommGroup X Y).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (X ⟶ Y)) :=
  NormedAddCommGroup.ofCore_toTopologicalSpace (CStarCategory.normedSpaceCore X Y)

-- `FDHilbertCat ℂ` inherits `CStarCategory` automatically as a full subcategory of `HilbertCat ℂ`.
example : CStarCategory (FDHilbertCat.{0, v} ℂ) := inferInstance

-- Explicit zero-object (`PUnit`) vs nontrivial-object (`ℂ`) norm checks in `FDHilbertCat ℂ`.
example : ‖(𝟙 (FDHilbertCat.of ℂ PUnit.{v + 1}))‖ = 0 :=
  (isZero_of_subsingleton (FDHilbertCat.of ℂ PUnit.{v + 1})).norm_id

example : ‖(𝟙 (FDHilbertCat.of ℂ ℂ))‖ = 1 :=
  CStarCategory.norm_id (not_isZero_of_nontrivial (FDHilbertCat.of ℂ ℂ))

/-! ### The forgetful functor to modules -/

/-- The forgetful functor from finite-dimensional Hilbert spaces to `𝕜`-modules. -/
@[expose] def forgetToModule : FDHilbertCat.{u, v} 𝕜 ⥤ ModuleCat.{v} 𝕜 where
  obj X := ModuleCat.of 𝕜 X
  map f := ModuleCat.ofHom (f.hom : _ →L[𝕜] _).toLinearMap

/-- The forgetful functor sends a Hilbert space to its underlying module. -/
@[simp] theorem forgetToModule_obj (X : FDHilbertCat.{u, v} 𝕜) :
    forgetToModule.obj X = ModuleCat.of 𝕜 X := (rfl)

/-- The forgetful functor sends an arrow to its underlying linear map. -/
@[simp] theorem forgetToModule_map {X Y : FDHilbertCat.{u, v} 𝕜} (f : X ⟶ Y) :
    forgetToModule.map f = ModuleCat.ofHom (f.hom : X →L[𝕜] Y).toLinearMap := (rfl)

instance : (forgetToModule (𝕜 := 𝕜) : FDHilbertCat.{u, v} 𝕜 ⥤ _).Faithful where
  map_injective {_ _} _ _ h := by
    ext x
    exact congrArg (fun g ↦ g.hom x) h

instance : (forgetToModule (𝕜 := 𝕜) : FDHilbertCat.{u, v} 𝕜 ⥤ _).Additive where
  map_add := rfl

instance : (forgetToModule (𝕜 := 𝕜) : FDHilbertCat.{u, v} 𝕜 ⥤ _).Linear 𝕜 where
  map_smul _ _ := rfl

end FDHilbertCat

end TauCeti

/-! ### Isomorphisms from linear isometric equivalences -/

namespace LinearIsometryEquiv

open TauCeti

variable {𝕜 : Type u} [RCLike 𝕜] {X Y : FDHilbertCat.{u, v} 𝕜}

/-- The isomorphism of finite-dimensional Hilbert spaces given by a linear isometric
equivalence. -/
def toFDHilbertCatIso (e : X ≃ₗᵢ[𝕜] Y) : X ≅ Y where
  hom := ObjectProperty.homMk (e : X →L[𝕜] Y)
  inv := ObjectProperty.homMk (e.symm : Y →L[𝕜] X)
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

/-- The forward arrow of `LinearIsometryEquiv.toFDHilbertCatIso` is the equivalence. -/
@[simp] theorem toFDHilbertCatIso_hom_hom (e : X ≃ₗᵢ[𝕜] Y) :
    e.toFDHilbertCatIso.hom.hom = (e : X →L[𝕜] Y) := (rfl)

/-- The inverse arrow of `LinearIsometryEquiv.toFDHilbertCatIso` is the inverse equivalence. -/
@[simp] theorem toFDHilbertCatIso_inv_hom (e : X ≃ₗᵢ[𝕜] Y) :
    e.toFDHilbertCatIso.inv.hom = (e.symm : Y →L[𝕜] X) := (rfl)

/-- The isomorphism of a linear isometric equivalence is unitary. -/
@[simp] theorem isUnitary_toFDHilbertCatIso_hom (e : X ≃ₗᵢ[𝕜] Y) :
    IsUnitary e.toFDHilbertCatIso.hom :=
  (Functor.isUnitary_map_iff (HilbertCat.isFiniteDimensional.{u, v} 𝕜).ι _).1
    (HilbertCat.isUnitary_linearIsometryEquiv (X := X.obj) (Y := Y.obj) e)

end LinearIsometryEquiv
