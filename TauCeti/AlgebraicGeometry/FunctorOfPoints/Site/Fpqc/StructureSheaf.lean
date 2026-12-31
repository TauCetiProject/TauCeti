/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf
public import TauCeti.Algebra.Category.CommAlgCat.TensorModule
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.AlgHom
import Mathlib.Algebra.Category.AlgCat.Limits
import Mathlib.CategoryTheory.Monoidal.Preadditive
import TauCeti.Algebra.Category.CommAlgCat.Basic
import TauCeti.Algebra.Category.CommAlgCat.Limits
import TauCeti.Algebra.Category.CommAlgCat.PolynomialPresentation
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Sheaf
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Subcanonical
import TauCeti.CategoryTheory.Yoneda
import TauCeti.RingTheory.Flat.Amitsur.Basic

/-!
# The structure sheaf and the quasi-coherent sheaves of the affine fpqc site

For a commutative ring `k`, the presheaf `R ↦ R` on the affine site of commutative `k`-algebras is
a sheaf for the fpqc topology `TauCeti.CommAlgCat.fpqcTopology k`: it is represented by the affine
line, and the topology is subcanonical.

Hence families of elements, indexed by an arbitrary type, glue along an fpqc covering sieve. This is
the form in which the sheaf condition applies to the coefficients of a power series or of a Laurent
series, in `TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.LaurentSeries`.

More generally the presheaf `R ↦ R ⊗ M` of a `k`-module `M` is an fpqc sheaf. It is not
representable in general, and the proof is the criterion
`TauCeti.CommAlgCat.isSheaf_fpqcTopology_iff`: tensor products commute with finite products, and
vectors descend along faithfully flat maps by exactness of the Amitsur complex.

## Main definitions

* `TauCeti.CommAlgCat.tensorPresheaf M`: the presheaf of sets `R ↦ R ⊗ M`, obtained from the functor
  `CommAlgCat.tensorModule`.

## Main results

* `TauCeti.CommAlgCat.isSheaf_forget_fpqcTopology`: `R ↦ R` is an fpqc sheaf.
* `TauCeti.CommAlgCat.existsUnique_unop_apply_eq_of_mem_fpqcTopology`: compatible families of
  elements glue uniquely along an fpqc covering sieve.
* `TauCeti.CommAlgCat.isSheaf_tensorPresheaf_fpqcTopology`: `R ↦ R ⊗ M` is an fpqc sheaf.
* `TauCeti.CommAlgCat.existsUnique_rTensor_unop_eq_of_mem_fpqcTopology`: compatible families of
  vectors of the modules `R ⊗ M` glue uniquely along an fpqc covering sieve.
* `TauCeti.CommAlgCat.existsUnique_linearMap_baseChangeAlgHom_eq_of_mem_fpqcTopology` and
  `TauCeti.CommAlgCat.existsUnique_linearEquiv_baseChangeAlgHom_eq_of_mem_fpqcTopology`: compatible
  families of linear maps, and of linear equivalences, `R' ⊗ M → R' ⊗ N` glue uniquely along an
  fpqc covering sieve.

## References

* [Stacks Project, Lemma 35.8.1](https://stacks.math.columbia.edu/tag/03DT), the fpqc sheaf of a
  quasi-coherent module.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TensorProduct

universe u

namespace TauCeti.CommAlgCat

/-- **The structure presheaf is an fpqc sheaf.** The presheaf `R ↦ R` on the affine site of
commutative `k`-algebras is a sheaf for the fpqc topology: it is represented by the affine line. -/
theorem isSheaf_forget_fpqcTopology (k : Type u) [CommRing k] :
    Presheaf.IsSheaf (fpqcTopology k) (unopUnop _ ⋙ forget (_root_.CommAlgCat.{u} k)) := by
  rw [isSheaf_iff_isSheaf_of_type]
  have := (_root_.CommAlgCat.forgetCorepresentableBy.{u, u} k).unopUnop.isRepresentable
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- **Compatible families of elements glue.** For an fpqc covering sieve of `R`, a family of
functions `a f : ι → R'`, one for each `f : R ⟶ R'` in the sieve, comes from a unique function
`ι → R` when it is compatible at each index. -/
theorem existsUnique_unop_apply_eq_of_mem_fpqcTopology {k : Type u} [CommRing k]
    {X : (_root_.CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X} (hS : S ∈ fpqcTopology k X) {ι : Type*}
    (a : ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X), S f → ι → Y.unop)
    (ha : ∀ ⦃Y Z : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : S f) (i : ι),
      a (g ≫ f) (S.downward_closed hf g) i = g.unop (a f hf i)) :
    ∃! c : ι → X.unop, ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (hf : S f) (i : ι),
      f.unop (c i) = a f hf i := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_forget_fpqcTopology k) S hS
  choose c hc huniq using fun i ↦ h (fun Y f hf ↦ a f hf i)
    ((Presieve.compatible_iff_sieveCompatible _).mpr fun Y Z f g hf ↦ ha f g hf i)
  exact ⟨c, fun Y f hf i ↦ hc i f hf,
    fun d hd ↦ funext fun i ↦ huniq i (d i) fun Y f hf ↦ hd f hf i⟩

/-- The presheaf of sets `R ↦ R ⊗ M` on the affine site of commutative `k`-algebras, for a
`k`-module `M`. -/
@[expose]
noncomputable def tensorPresheaf {k : Type u} [CommRing k] (M : ModuleCat.{u} k) :
    (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u :=
  unopUnop _ ⋙ _root_.CommAlgCat.tensorModule k M ⋙ forget (ModuleCat.{u} k)

theorem tensorPresheaf_obj {k : Type u} [CommRing k] (M : ModuleCat.{u} k)
    (X : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ) :
    (tensorPresheaf M).obj X = (X.unop.unop ⊗[k] M) :=
  -- `CommAlgCat.tensorModule k M` uses the `k`-algebra structure of `R` through `k → k`. This is
  -- the given structure by definition, here and in `tensorPresheaf_map_apply`.
  rfl

/-- The restriction maps of `R ↦ R ⊗ M` are the maps `r ⊗ m ↦ f r ⊗ m`. -/
@[simp]
theorem tensorPresheaf_map_apply {k : Type u} [CommRing k] (M : ModuleCat.{u} k)
    {X Y : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ} (f : X ⟶ Y) (x : X.unop.unop ⊗[k] M) :
    (tensorPresheaf M).map f x = f.unop.unop.hom.toLinearMap.rTensor M x :=
  rfl

/-- **Quasi-coherent modules are fpqc sheaves.** For a `k`-module `M`, the presheaf `R ↦ R ⊗ M` on
the affine site of commutative `k`-algebras is a sheaf for the fpqc topology. -/
theorem isSheaf_tensorPresheaf_fpqcTopology {k : Type u} [CommRing k] (M : ModuleCat.{u} k) :
    Presheaf.IsSheaf (fpqcTopology k) (tensorPresheaf M) := by
  rw [isSheaf_iff_isSheaf_of_type, isSheaf_fpqcTopology_iff]
  have : PreservesFiniteProducts (forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
      forget₂ (AlgCat.{u} k) (ModuleCat.{u} k) ⋙ tensorRight M) := inferInstance
  have : PreservesFiniteProducts (_root_.CommAlgCat.tensorModule k M) :=
    ⟨fun _ ↦ preservesLimitsOfShape_of_natIso (_root_.CommAlgCat.tensorModuleSelfIso M).symm⟩
  -- `tensorPresheaf M` is, by definition, the composite of three functors with this property.
  have : PreservesFiniteProducts (tensorPresheaf M) :=
    inferInstanceAs (PreservesFiniteProducts
      (unopUnop _ ⋙ _root_.CommAlgCat.tensorModule k M ⋙ forget (ModuleCat.{u} k)))
  refine ⟨this, fun {A B} f hf x hx ↦ ?_⟩
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq' f.hom.comp_algebraMap.symm
  have hf' : IsScalarTower.toAlgHom k A B = f.hom := by
    ext a
    simp [RingHom.algebraMap_toAlgebra]
  have : Module.FaithfullyFlat A B := RingHom.faithfullyFlat_algebraMap_iff.mp hf
  let i₁ : B ⟶ .of k (B ⊗[A] B) := _root_.CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k)
  let i₂ : B ⟶ .of k (B ⊗[A] B) := _root_.CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k)
  have hi : f ≫ i₁ = f ≫ i₂ := by
    ext a
    simp only [i₁, i₂, _root_.CommAlgCat.hom_comp, _root_.CommAlgCat.hom_ofHom, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, ← hf', IsScalarTower.coe_toAlgHom', AlgHom.commutes]
  -- The two images of `x` agree over the pushout, hence over `B ⊗[A] B`.
  have h := congrArg ((tensorPresheaf M).map (pushout.desc i₁ i₂ hi).op.op) hx
  simp only [← types_comp_apply, ← Functor.map_comp, ← op_comp, pushout.inl_desc,
    pushout.inr_desc] at h
  obtain ⟨y, hy, hu⟩ := Module.FaithfullyFlat.existsUnique_rTensor_eq (A := A) B M <|
    (tensorPresheaf_map_apply M i₁.op.op x).symm.trans <|
      h.trans (tensorPresheaf_map_apply M i₂.op.op x)
  rw [hf'] at hy
  simp only [hf'] at hu
  exact ⟨y, (tensorPresheaf_map_apply M f.op.op y).trans hy,
    fun z hz ↦ hu z ((tensorPresheaf_map_apply M f.op.op z).symm.trans hz)⟩

/-- **Compatible families of vectors glue.** For an fpqc covering sieve of `R`, a compatible family
of vectors `a f ∈ R' ⊗ M`, one for each `f : R ⟶ R'` in the sieve, comes from a unique vector of
`R ⊗ M`. -/
theorem existsUnique_rTensor_unop_eq_of_mem_fpqcTopology {k : Type u} [CommRing k]
    {X : (_root_.CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X} (hS : S ∈ fpqcTopology k X) {M : Type u}
    [AddCommGroup M] [Module k M]
    (a : ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X), S f → Y.unop ⊗[k] M)
    (ha : ∀ ⦃Y Z : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : S f),
      a (g ≫ f) (S.downward_closed hf g) = g.unop.hom.toLinearMap.rTensor M (a f hf)) :
    ∃! c : X.unop ⊗[k] M, ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (hf : S f),
      f.unop.hom.toLinearMap.rTensor M c = a f hf := by
  -- The vectors are sections of `tensorPresheaf (.of k M)` by `tensorPresheaf_obj`.
  let F := tensorPresheaf (.of k M)
  have hF {Y Z : (_root_.CommAlgCat.{u} k)ᵒᵖ} (g : Z ⟶ Y) (x : Y.unop ⊗[k] M) :
      F.map g.op x = g.unop.hom.toLinearMap.rTensor M x :=
    tensorPresheaf_map_apply (.of k M) g.op x
  obtain ⟨c, hc, hu⟩ := (isSheaf_iff_isSheaf_of_type _ _).mp
    (isSheaf_tensorPresheaf_fpqcTopology (.of k M)) S hS a <|
      (Presieve.compatible_iff_sieveCompatible _).mpr fun Y Z f g hf ↦
        (ha f g hf).trans (hF g (a f hf)).symm
  exact ⟨c, fun Y f hf ↦ (hF f c).symm.trans (hc f hf),
    fun d hd ↦ hu d fun Y f hf ↦ (hF f d).trans (hd f hf)⟩

/-- Two vectors of `R ⊗ M` which agree after extension of scalars along every map of an fpqc
covering sieve are equal. -/
theorem rTensor_unop_ext_of_mem_fpqcTopology {k : Type u} [CommRing k]
    {X : (_root_.CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X} (hS : S ∈ fpqcTopology k X) {M : Type u}
    [AddCommGroup M] [Module k M] {x y : X.unop ⊗[k] M}
    (h : ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X), S f →
      f.unop.hom.toLinearMap.rTensor M x = f.unop.hom.toLinearMap.rTensor M y) : x = y :=
  (existsUnique_rTensor_unop_eq_of_mem_fpqcTopology hS
    (fun _ f _ ↦ f.unop.hom.toLinearMap.rTensor M y) fun _ _ f g _ ↦ by
      simp only [unop_comp, _root_.CommAlgCat.hom_comp, AlgHom.comp_toLinearMap,
        LinearMap.rTensor_comp_apply]).unique h fun _ _ _ ↦ rfl

/-- **Compatible families of linear maps glue.** For an fpqc covering sieve of `R` and `k`-modules
`M` and `N`, a family of `R'`-linear maps `a f : R' ⊗ M → R' ⊗ N`, one for each `f : R ⟶ R'` in the
sieve, which is compatible with extension of scalars, comes from a unique `R`-linear map
`R ⊗ M → R ⊗ N`. -/
theorem existsUnique_linearMap_baseChangeAlgHom_eq_of_mem_fpqcTopology {k : Type u} [CommRing k]
    {X : (_root_.CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X} (hS : S ∈ fpqcTopology k X) {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (a : ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X), S f →
      Y.unop ⊗[k] M →ₗ[Y.unop] Y.unop ⊗[k] N)
    (ha : ∀ ⦃Y Z : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : S f),
      a (g ≫ f) (S.downward_closed hf g) = (a f hf).baseChangeAlgHom g.unop.hom) :
    ∃! c : X.unop ⊗[k] M →ₗ[X.unop] X.unop ⊗[k] N, ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄
      (f : Y ⟶ X) (hf : S f), c.baseChangeAlgHom f.unop.hom = a f hf := by
  -- Glue the images of the vectors `1 ⊗ m`; the glued map is linear because it is so locally.
  have key (m : M) := (existsUnique_rTensor_unop_eq_of_mem_fpqcTopology hS
    (fun Y f hf ↦ a f hf (1 ⊗ₜ[k] m)) fun Y Z f g hf ↦ by
      rw [ha f g hf, LinearMap.baseChangeAlgHom_tmul, one_smul]).exists
  choose c hc using key
  let c' : M →ₗ[k] X.unop ⊗[k] N :=
    { toFun := c
      map_add' m m' := rTensor_unop_ext_of_mem_fpqcTopology hS fun Y f hf ↦ by
        simp [hc _ f hf, tmul_add]
      map_smul' r m := rTensor_unop_ext_of_mem_fpqcTopology hS fun Y f hf ↦ by
        simp [hc _ f hf, tmul_smul] }
  refine ⟨c'.liftBaseChange X.unop, fun Y f hf ↦ ?_, fun d hd ↦ ?_⟩
  · refine (LinearMap.liftBaseChangeEquiv _).symm.injective <| LinearMap.ext fun m ↦ ?_
    simp [c', hc m f hf]
  · refine (LinearMap.liftBaseChangeEquiv _).symm.injective <| LinearMap.ext fun m ↦
      rTensor_unop_ext_of_mem_fpqcTopology hS fun Y f hf ↦ ?_
    have h := congrArg (fun φ ↦ φ (1 ⊗ₜ[k] m)) (hd f hf)
    simp only [LinearMap.baseChangeAlgHom_tmul, one_smul] at h
    simp [c', hc m f hf, h]

/-- **Compatible families of linear equivalences glue.** For an fpqc covering sieve of `R` and
`k`-modules `M` and `N`, a family of `R'`-linear equivalences `a f : R' ⊗ M ≃ R' ⊗ N`, one for each
`f : R ⟶ R'` in the sieve, which is compatible with extension of scalars, comes from a unique
`R`-linear equivalence `R ⊗ M ≃ R ⊗ N`. -/
theorem existsUnique_linearEquiv_baseChangeAlgHom_eq_of_mem_fpqcTopology {k : Type u} [CommRing k]
    {X : (_root_.CommAlgCat.{u} k)ᵒᵖ} {S : Sieve X} (hS : S ∈ fpqcTopology k X) {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (a : ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X), S f →
      Y.unop ⊗[k] M ≃ₗ[Y.unop] Y.unop ⊗[k] N)
    (ha : ∀ ⦃Y Z : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : S f),
      a (g ≫ f) (S.downward_closed hf g) = (a f hf).baseChangeAlgHom g.unop.hom) :
    ∃! c : X.unop ⊗[k] M ≃ₗ[X.unop] X.unop ⊗[k] N, ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄
      (f : Y ⟶ X) (hf : S f), c.baseChangeAlgHom f.unop.hom = a f hf := by
  -- Glue the maps and their inverses. The composites are identities along the sieve.
  have hext {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
      {c d : X.unop ⊗[k] M →ₗ[X.unop] X.unop ⊗[k] N}
      (h : ∀ ⦃Y : (_root_.CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ X), S f →
        c.baseChangeAlgHom f.unop.hom = d.baseChangeAlgHom f.unop.hom) : c = d :=
    (existsUnique_linearMap_baseChangeAlgHom_eq_of_mem_fpqcTopology hS
      (fun _ f _ ↦ d.baseChangeAlgHom f.unop.hom) fun _ _ f g _ ↦ by
        rw [LinearMap.baseChangeAlgHom_baseChangeAlgHom]; rfl).unique h fun _ _ _ ↦ rfl
  obtain ⟨c, hc, -⟩ := existsUnique_linearMap_baseChangeAlgHom_eq_of_mem_fpqcTopology hS
    (fun Y f hf ↦ (a f hf).toLinearMap) fun Y Z f g hf ↦ by
      rw [ha f g hf, LinearEquiv.coe_baseChangeAlgHom]
  obtain ⟨d, hd, -⟩ := existsUnique_linearMap_baseChangeAlgHom_eq_of_mem_fpqcTopology hS
    (fun Y f hf ↦ (a f hf).symm.toLinearMap) fun Y Z f g hf ↦ by
      rw [ha f g hf, LinearEquiv.baseChangeAlgHom_symm, LinearEquiv.coe_baseChangeAlgHom]
  refine ⟨.ofLinearMap c d (hext fun Y f hf ↦ ?_) (hext fun Y f hf ↦ ?_),
    fun Y f hf ↦ LinearEquiv.toLinearMap_injective ?_,
    fun e he ↦ LinearEquiv.toLinearMap_injective (hext fun Y f hf ↦ ?_)⟩
  · simp [hc f hf, hd f hf]
  · simp [hc f hf, hd f hf]
  · simp [hc f hf]
  · simp [hc f hf, ← he f hf]

end TauCeti.CommAlgCat
