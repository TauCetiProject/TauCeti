/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.Algebra.Homology.Monoidal.Homology.Coefficients.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Coefficients
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Regular.Category
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Module.Torsion.Regular
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Tensoring a complex of modules with a module of coefficients

Let `P` be a complex of modules over a commutative ring `A`, of any shape. For an `A`-module `N`,
the *homology of `P` with coefficients in `N`* is the homology of the complex `N ⊗_A P`, whose terms
are `N ⊗_A Pᵢ`. It is an `A`-linear functor of `N`, and `N = A` gives the homology of `P`. The
functors `N ↦ N ⊗_A P` (`HomologicalComplex.tensorCoefficients P`) and `N ↦ Hᵢ(N ⊗_A P)`
(`HomologicalComplex.homologyCoefficients P i`) are defined in
`TauCeti.Algebra.Homology.Monoidal.Tensor.Coefficients`, for any monoidal category; this file has
the results that concern modules. If the terms of `P` are flat, a short exact sequence of
coefficients gives a long exact sequence. For `P` a projective resolution of a module `M` this is
`Tor(N, M)`; for `P` a K-flat cochain complex of modules, `N ⊗_A P` computes the derived tensor
product of `N` with `P`.

For any `P` and a module `N` over an `A`-algebra `S`, the complex `N ⊗_A P` can be computed over
`S`, from the extension of scalars of `P`.

## Main definitions

* `HomologicalComplex.tensorCoefficientsRestrictScalarsIso`: `N ⊗_S (S ⊗_A P) ≅ N ⊗_A P`.
* `HomologicalComplex.homologyCoefficientsIsoOfFlat`: `Hᵢ(N ⊗_A P) ≅ Hᵢ(P) ⊗_A N` for `N` flat.

## Main results

* `HomologicalComplex.shortExact_map_tensorCoefficients`: exactness for `P` with flat terms.
* `HomologicalComplex.exactAt_tensorCoefficients_restrictScalars_iff`: `N ⊗_A P` is exact in a given
  degree if and only if `N ⊗_S (S ⊗_A P)` is.
* `HomologicalComplex.homologyCoefficients_map_smul_id`,
  `HomologicalComplex.smul_homologyCoefficients_eq_zero`: scalars act on homology with coefficients
  through the coefficients.
* `HomologicalComplex.range_homologyCoefficients_map_subtype`: for a flat ideal `I`, the image of
  `Hᵢ(I ⊗_A P)` in `Hᵢ(A ⊗_A P)` is `I Hᵢ(A ⊗_A P)`.
* `HomologicalComplex.homologyCoefficients_map_subtype_injective_iff`: for a flat ideal `I`, the map
  `Hᵢ(I ⊗_A P) → Hᵢ(A ⊗_A P)` is injective if and only if `Hᵢ(A ⊗_A P) ⊗ I → Hᵢ(A ⊗_A P) ⊗ A` is.
* `HomologicalComplex.isZero_homologyCoefficients_restrictScalars_iff`: vanishing under change of
  rings.
* `HomologicalComplex.exact_homologyCoefficients` and
  `HomologicalComplex.exists_exact_exact_homologyCoefficients`: the long exact sequence, for
  `P` with flat terms.
* `HomologicalComplex.isZero_homologyCoefficients_X₁`,
  `HomologicalComplex.isZero_homologyCoefficients_X₂`,
  `HomologicalComplex.isZero_homologyCoefficients_X₃` and
  `HomologicalComplex.homologyCoefficients_map_f_injective`: consequences of vanishing, for
  `P` with flat terms.
* `HomologicalComplex.isSMulRegular_homologyCoefficients` and
  `HomologicalComplex.pow_smul_homologyCoefficients_eq_zero`: for `P` with flat terms, regularity of
  `r ∈ A`, and a bound on the `r`-power torsion, pass from `N` to homology with coefficients in `N`
  when homology with coefficients in the reduction modulo `r` (of `N`, respectively of `N` modulo
  its `r`-power torsion) vanishes in the previous degree.
* `HomologicalComplex.quasiIso_tensorCoefficients_map_smul_id`: for `P` with flat terms, `r ∈ A`
  acts invertibly on homology with coefficients in `N` when homology with coefficients in the
  `r`-torsion of `N` and in `N ⧸ r N` vanishes.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti
open scoped TensorProduct

universe u

namespace HomologicalComplex

variable {A : Type u} [CommRing A] {ι : Type*} {c : ComplexShape ι}
  (P : HomologicalComplex (ModuleCat.{u} A) c)

/-- Tensoring a complex of flat modules with a short exact sequence of modules gives a short exact
sequence of complexes. -/
theorem shortExact_map_tensorCoefficients (hP : ∀ i, Module.Flat A (P.X i))
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) :
    (S.map P.tensorCoefficients).ShortExact :=
  -- `P.tensorCoefficients` is by definition `asFunctor` of the complex of functors with terms
  -- `tensorRight (P.X i)`, which are exact
  shortExact_map_asFunctor (((tensoringRight _).mapHomologicalComplex c).obj P) hS
    (fun i ↦ have := hP i; inferInstanceAs (tensorRight (P.X i)).PreservesMonomorphisms)
    fun i ↦ inferInstanceAs (PreservesColimit _ (tensorRight (P.X i)))

/-- **Change of rings.** For a homomorphism `f : A → S` of commutative rings and an `S`-module `N`,
the complex `N ⊗_S (S ⊗_A P)`, restricted to `A`, is `N ⊗_A P`. -/
def tensorCoefficientsRestrictScalarsIso {S : Type u} [CommRing S] (f : A →+* S)
    (N : ModuleCat.{u} S) :
    ((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex c).obj
        ((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex c).obj
          P).tensorCoefficients.obj N) ≅
      P.tensorCoefficients.obj ((ModuleCat.restrictScalars f).obj N) :=
  -- by definition, the term of `N ⊗ P` in degree `i` is `N ⊗ P.X i` and its differential is
  -- `N ◁ P.d i j` (`tensorCoefficients_obj_X`, `tensorCoefficients_obj_d`), so both complexes are
  -- the images of `P` under the functors that `extendScalarsCompTensorLeftIso` compares
  Hom.isoOfComponents (fun i ↦ (ModuleCat.extendScalarsCompTensorLeftIso f N).app (P.X i))
    fun i j _ ↦ ((ModuleCat.extendScalarsCompTensorLeftIso f N).hom.naturality (P.d i j)).symm

/-- In each degree, `tensorCoefficientsRestrictScalarsIso` is the isomorphism
`ModuleCat.extendScalarsCompTensorLeftIso` of modules. -/
@[simp]
theorem tensorCoefficientsRestrictScalarsIso_hom_f {S : Type u} [CommRing S] (f : A →+* S)
    (N : ModuleCat.{u} S) (i : ι) :
    (P.tensorCoefficientsRestrictScalarsIso f N).hom.f i =
      (ModuleCat.extendScalarsCompTensorLeftIso f N).hom.app (P.X i) :=
  (rfl)

/-- In each degree, the inverse of `tensorCoefficientsRestrictScalarsIso` is the inverse of
`ModuleCat.extendScalarsCompTensorLeftIso`. -/
@[simp]
theorem tensorCoefficientsRestrictScalarsIso_inv_f {S : Type u} [CommRing S] (f : A →+* S)
    (N : ModuleCat.{u} S) (i : ι) :
    (P.tensorCoefficientsRestrictScalarsIso f N).inv.f i =
      (ModuleCat.extendScalarsCompTensorLeftIso f N).inv.app (P.X i) :=
  (rfl)

/-- `tensorCoefficientsRestrictScalarsIso` is natural in the module of coefficients. -/
@[reassoc]
theorem tensorCoefficientsRestrictScalarsIso_hom_naturality_left {S : Type u} [CommRing S]
    (f : A →+* S) {N N' : ModuleCat.{u} S} (g : N ⟶ N') :
    (P.tensorCoefficientsRestrictScalarsIso f N).hom ≫
        P.tensorCoefficients.map ((ModuleCat.restrictScalars f).map g) =
      ((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex c).map
          ((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex c).obj
            P).tensorCoefficients.map g) ≫
        (P.tensorCoefficientsRestrictScalarsIso f N').hom := by
  refine hom_ext _ _ fun i ↦ ?_
  simp only [comp_f, tensorCoefficientsRestrictScalarsIso_hom_f, tensorCoefficients_map_f,
    Functor.mapHomologicalComplex_map_f]
  -- the term of `N ⊗ P` in degree `i` is `N ⊗ P.X i` by definition (`tensorCoefficients_obj_X`)
  exact ModuleCat.extendScalarsCompTensorLeftIso_hom_app_naturality f g (P.X i)

variable {P} in
/-- `tensorCoefficientsRestrictScalarsIso` is natural in the complex. -/
@[reassoc]
theorem tensorCoefficientsRestrictScalarsIso_hom_naturality_right {S : Type u} [CommRing S]
    (f : A →+* S) (N : ModuleCat.{u} S) {P' : HomologicalComplex (ModuleCat.{u} A) c}
    (φ : P ⟶ P') :
    (P.tensorCoefficientsRestrictScalarsIso f N).hom ≫
        (tensorCoefficientsMap φ).app ((ModuleCat.restrictScalars f).obj N) =
      ((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex c).map
          ((tensorCoefficientsMap
            (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex c).map φ)).app N) ≫
        (P'.tensorCoefficientsRestrictScalarsIso f N).hom := by
  refine hom_ext _ _ fun i ↦ ?_
  simp only [comp_f, tensorCoefficientsRestrictScalarsIso_hom_f, tensorCoefficientsMap_app_f,
    Functor.mapHomologicalComplex_map_f]
  -- the term of `N ⊗ P` in degree `i` is `N ⊗ P.X i` by definition (`tensorCoefficients_obj_X`)
  exact ((ModuleCat.extendScalarsCompTensorLeftIso f N).hom.naturality (φ.f i)).symm

/-- **Exactness under change of rings.** For a homomorphism `f : A → S` of commutative rings and an
`S`-module `N`, the complex `N ⊗_A P` is exact in degree `i` if and only if `N ⊗_S (S ⊗_A P)` is. -/
theorem exactAt_tensorCoefficients_restrictScalars_iff {S : Type u} [CommRing S] (f : A →+* S)
    (N : ModuleCat.{u} S) (i : ι) :
    (P.tensorCoefficients.obj ((ModuleCat.restrictScalars f).obj N)).ExactAt i ↔
      ((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex c).obj
        P).tensorCoefficients.obj N).ExactAt i := by
  let e := P.tensorCoefficientsRestrictScalarsIso f N
  let K := (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex c).obj
    P).tensorCoefficients.obj N
  -- Restriction of scalars is exact and faithful, so it neither creates nor destroys exactness. The
  -- short complex of the image of `K` in degree `i` is by definition the image of `K.sc i`.
  have h : (((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex c).obj K).ExactAt i ↔
      K.ExactAt i :=
    (K.sc i).exact_map_iff_of_faithful (ModuleCat.restrictScalars.{u} f)
  exact ⟨fun hP ↦ h.1 (hP.of_iso e.symm), fun hK ↦ (h.2 hK).of_iso e⟩

/-! ### Coefficients in the ring -/

/-- `tensorCoefficientsUnitIso` sends `a ⊗ x` to `a • x`. This is not a `simp` lemma, since `simp`
rewrites the left-hand side with `tensorCoefficientsUnitIso_hom_f`. -/
theorem tensorCoefficientsUnitIso_hom_f_tmul (i : ι) (a : A) (x : P.X i) :
    P.tensorCoefficientsUnitIso.hom.f i (a ⊗ₜ[A] x) = a • x :=
  -- the term of `𝟙_ ⊗ P` in degree `i` is `A ⊗ P.X i` by definition (`tensorCoefficients_obj_X`)
  (ConcreteCategory.congr_hom (P.tensorCoefficientsUnitIso_hom_f i) _).trans
    (ModuleCat.MonoidalCategory.leftUnitor_hom_apply a x)

/-- The inverse of `tensorCoefficientsUnitIso` sends `x` to `1 ⊗ x`. This is not a `simp` lemma,
since `simp` rewrites the left-hand side with `tensorCoefficientsUnitIso_inv_f`. -/
theorem tensorCoefficientsUnitIso_inv_f_apply (i : ι) (x : P.X i) :
    P.tensorCoefficientsUnitIso.inv.f i x = (1 : A) ⊗ₜ[A] x :=
  -- the term of `𝟙_ ⊗ P` in degree `i` is `A ⊗ P.X i` by definition (`tensorCoefficients_obj_X`)
  (ConcreteCategory.congr_hom (P.tensorCoefficientsUnitIso_inv_f i) x).trans
    (ModuleCat.MonoidalCategory.leftUnitor_inv_apply x)

/-! ### Scalars -/

variable {P} in
/-- A scalar acts on homology with coefficients in `N` through its action on `N`. -/
theorem homologyCoefficients_map_smul_id (N : ModuleCat.{u} A) (f : A) {i : ι}
    (y : (P.homologyCoefficients i).obj N) :
    (P.homologyCoefficients i).map (f • 𝟙 N) y = f • y := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  simp

variable {P} in
/-- If the composite `u ≫ v` is multiplication by `a`, so is the composite of the induced maps on
homology with coefficients. -/
theorem homologyCoefficients_map_map_eq_smul {X Y : ModuleCat.{u} A} {u : X ⟶ Y} {v : Y ⟶ X}
    {a : A} (h : u ≫ v = a • 𝟙 X) {i : ι} (y : (P.homologyCoefficients i).obj X) :
    (P.homologyCoefficients i).map v ((P.homologyCoefficients i).map u y) = a • y := by
  rw [← ModuleCat.comp_apply, ← Functor.map_comp, h, homologyCoefficients_map_smul_id]

variable {P} in
/-- If `f` acts as zero on `N`, it acts as zero on homology with coefficients in `N`. -/
theorem smul_homologyCoefficients_eq_zero {N : ModuleCat.{u} A} {f : A}
    (hf : ∀ x : N, f • x = 0) {i : ι} (y : (P.homologyCoefficients i).obj N) : f • y = 0 := by
  have h : f • 𝟙 N = 0 := by ext x; exact hf x
  rw [← homologyCoefficients_map_smul_id, h, Functor.map_zero]
  simp

/-! ### Flat coefficients -/

/-- **Flat coefficients.** For a flat module `N`, the homology of `P` with coefficients in `N` is
`Hᵢ(P) ⊗ N`. -/
def homologyCoefficientsIsoOfFlat (N : ModuleCat.{u} A) [Module.Flat A N] (i : ι) :
    (P.homologyCoefficients i).obj N ≅ P.homology i ⊗ N :=
  have := isIso_homologyTensorToHomology_of_flat P N i
  (asIso (homologyTensorToHomology P N i) ≪≫
    (homologyFunctor _ c i).mapIso (P.tensorRightIsoTensorCoefficients N)).symm

/-- The inverse of `homologyCoefficientsIsoOfFlat` is the comparison map `homologyTensorToHomology`,
followed by the symmetry of the tensor product. -/
theorem homologyCoefficientsIsoOfFlat_inv (N : ModuleCat.{u} A) [Module.Flat A N] (i : ι) :
    (P.homologyCoefficientsIsoOfFlat N i).inv =
      homologyTensorToHomology P N i ≫
        homologyMap (P.tensorRightIsoTensorCoefficients N).hom i :=
  (rfl)

/-- `homologyCoefficientsIsoOfFlat` is natural in the module of coefficients. -/
theorem homologyCoefficientsIsoOfFlat_inv_naturality {N N' : ModuleCat.{u} A} [Module.Flat A N]
    [Module.Flat A N'] (f : N ⟶ N') (i : ι) :
    P.homology i ◁ f ≫ (P.homologyCoefficientsIsoOfFlat N' i).inv =
      (P.homologyCoefficientsIsoOfFlat N i).inv ≫ (P.homologyCoefficients i).map f := by
  rw [homologyCoefficientsIsoOfFlat_inv, homologyCoefficientsIsoOfFlat_inv,
    homologyTensorToHomology_naturality_right_assoc, ← homologyMap_comp,
    tensorRightIsoTensorCoefficients_hom_naturality, homologyMap_comp, Category.assoc,
    Functor.comp_map, homologyFunctor_map]

/-- `homologyCoefficientsIsoOfFlat` is natural in the module of coefficients. -/
theorem homologyCoefficientsIsoOfFlat_hom_naturality {N N' : ModuleCat.{u} A} [Module.Flat A N]
    [Module.Flat A N'] (f : N ⟶ N') (i : ι) :
    (P.homologyCoefficients i).map f ≫ (P.homologyCoefficientsIsoOfFlat N' i).hom =
      (P.homologyCoefficientsIsoOfFlat N i).hom ≫ P.homology i ◁ f := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← homologyCoefficientsIsoOfFlat_inv_naturality,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On pure tensors, a map `f` of flat coefficients acts on `Hᵢ(P) ⊗ N` through its action
on `N`. -/
theorem homologyCoefficients_map_homologyCoefficientsIsoOfFlat_inv_tmul {N N' : ModuleCat.{u} A}
    [Module.Flat A N] [Module.Flat A N'] (f : N ⟶ N') (i : ι) (x : P.homology i) (n : N) :
    (P.homologyCoefficients i).map f ((P.homologyCoefficientsIsoOfFlat N i).inv (x ⊗ₜ[A] n)) =
      (P.homologyCoefficientsIsoOfFlat N' i).inv (x ⊗ₜ[A] f n) :=
  (ConcreteCategory.congr_hom (P.homologyCoefficientsIsoOfFlat_inv_naturality f i) (x ⊗ₜ[A] n)).symm

/-- For a flat ideal `I`, the map from homology with coefficients in `I` to homology with
coefficients in `A` is injective if and only if `Hᵢ(A ⊗ P) ⊗ I → Hᵢ(A ⊗ P) ⊗ A` is. -/
theorem homologyCoefficients_map_subtype_injective_iff (I : Ideal A) [Module.Flat A I] (i : ι) :
    Function.Injective ((P.homologyCoefficients i).map (ModuleCat.ofHom I.subtype)) ↔
      Function.Injective (I.subtype.lTensor ((P.homologyCoefficients i).obj (.of A A))) := by
  let eI : (P.homologyCoefficients i).obj (.of A I) ≃ₗ[A] P.homology i ⊗[A] I :=
    (P.homologyCoefficientsIsoOfFlat (.of A I) i).toLinearEquiv
  let eA : (P.homologyCoefficients i).obj (.of A A) ≃ₗ[A] P.homology i ⊗[A] A :=
    (P.homologyCoefficientsIsoOfFlat (.of A A) i).toLinearEquiv
  have h (t : P.homology i ⊗[A] I) :
      eA.symm (I.subtype.lTensor (P.homology i) t) =
        (P.homologyCoefficients i).map (ModuleCat.ofHom I.subtype) (eI.symm t) :=
    ConcreteCategory.congr_hom
      (P.homologyCoefficientsIsoOfFlat_inv_naturality (ModuleCat.ofHom I.subtype) i) t
  -- the monoidal unit of the category of modules is `A` by definition
  let e : (P.homologyCoefficients i).obj (.of A A) ≃ₗ[A] P.homology i :=
    (P.homologyCoefficientsUnitIso i).toLinearEquiv
  rw [LinearMap.lTensor_inj_iff_rTensor_inj, LinearMap.injective_rTensor_congr _ e,
    ← LinearMap.lTensor_inj_iff_rTensor_inj, ← EquivLike.injective_comp eI.symm,
    ← EquivLike.comp_injective _ eA.symm]
  exact iff_of_eq (congrArg Function.Injective (funext h)).symm

/-- For a flat ideal `I`, the image of homology with coefficients in `I` in homology with
coefficients in `A` is `I Hᵢ(A ⊗ P)`. -/
theorem range_homologyCoefficients_map_subtype (I : Ideal A) [Module.Flat A I] (i : ι) :
    LinearMap.range ((P.homologyCoefficients i).map (ModuleCat.ofHom I.subtype)).hom = I • ⊤ := by
  let eI : (P.homologyCoefficients i).obj (.of A I) ≃ₗ[A] P.homology i ⊗[A] I :=
    (P.homologyCoefficientsIsoOfFlat (.of A I) i).toLinearEquiv
  let eA : (P.homologyCoefficients i).obj (.of A A) ≃ₗ[A] P.homology i ⊗[A] A :=
    (P.homologyCoefficientsIsoOfFlat (.of A A) i).toLinearEquiv
  refine le_antisymm ?_ (Submodule.smul_le.2 fun a ha y _ ↦ ?_)
  · rintro _ ⟨y, rfl⟩
    obtain ⟨t, rfl⟩ := eI.symm.surjective y
    induction t with
    | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht
    | tmul x a =>
      have h : ((P.homologyCoefficients i).map (ModuleCat.ofHom I.subtype)).hom
          (eI.symm (x ⊗ₜ[A] a)) = eA.symm (x ⊗ₜ[A] (a : A)) :=
        P.homologyCoefficients_map_homologyCoefficientsIsoOfFlat_inv_tmul
          (ModuleCat.ofHom I.subtype) i x a
      rw [h, ← mul_one (a : A), ← smul_eq_mul, TensorProduct.tmul_smul, map_smul]
      exact Submodule.smul_mem_smul a.property Submodule.mem_top
  · -- multiplication by `a ∈ I` on `A` factors through `I`
    exact ⟨_, homologyCoefficients_map_map_eq_smul
      (u := ModuleCat.ofHom (LinearMap.toSpanSingleton A I ⟨a, ha⟩)) (by ext; simp) y⟩

/-- **Change of rings.** Let `f : A → S` be a ring homomorphism and `N` an `S`-module. The
homology of `P` with coefficients in the restriction of `N` to `A` vanishes in degree `i` if and
only if the homology of the extension of scalars of `P` with coefficients in `N` does. -/
theorem isZero_homologyCoefficients_restrictScalars_iff {S : Type u} [CommRing S] (f : A →+* S)
    (N : ModuleCat.{u} S) (i : ι) :
    IsZero ((P.homologyCoefficients i).obj ((ModuleCat.restrictScalars f).obj N)) ↔
      IsZero (((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex c).obj
        P).homologyCoefficients i).obj N) :=
  (P.isZero_homologyCoefficients_iff_exactAt _ i).trans <|
    (P.exactAt_tensorCoefficients_restrictScalars_iff f N i).trans <|
      (isZero_homologyCoefficients_iff_exactAt _ N i).symm

/-! ### The long exact sequence -/

section LongExactSequence

/-! In this section the terms of `P` are flat. By definition, `P.homologyCoefficients i` is
`P.tensorCoefficients` followed by homology in degree `i`. So the results below are the exactness
statements of the homology sequence of the short exact sequence of complexes
`S.map P.tensorCoefficients`. -/

variable (hP : ∀ i, Module.Flat A (P.X i)) {S : ShortComplex (ModuleCat.{u} A)}
  (hS : S.ShortExact)
include hP hS

/-- The long exact sequence of coefficients at `Hᵢ(X₂ ⊗ P)`, for `P` with flat terms. -/
theorem exact_homologyCoefficients (i : ι) :
    Function.Exact ((P.homologyCoefficients i).map S.f) ((P.homologyCoefficients i).map S.g) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((P.shortExact_map_tensorCoefficients hP hS).homology_exact₂ i)

/-- The long exact sequence of coefficients at `Hᵢ(X₃ ⊗ P)` and `Hⱼ(X₁ ⊗ P)`, for `P` with flat
terms, where the differential of `P` goes from degree `i` to degree `j`. -/
theorem exists_exact_exact_homologyCoefficients {i j : ι} (h : c.Rel i j) :
    ∃ δ : (P.homologyCoefficients i).obj S.X₃ ⟶ (P.homologyCoefficients j).obj S.X₁,
      Function.Exact ((P.homologyCoefficients i).map S.g) δ ∧
        Function.Exact δ ((P.homologyCoefficients j).map S.f) :=
  have h' := P.shortExact_map_tensorCoefficients hP hS
  ⟨h'.δ i j h, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (h'.homology_exact₃ i j h),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h'.homology_exact₁ i j h)⟩

/-- Let `P` have flat terms. If homology with coefficients in the outer terms of a short exact
sequence vanishes in degree `i`, so does homology with coefficients in the middle term. -/
theorem isZero_homologyCoefficients_X₂ {i : ι}
    (h₁ : IsZero ((P.homologyCoefficients i).obj S.X₁))
    (h₃ : IsZero ((P.homologyCoefficients i).obj S.X₃)) :
    IsZero ((P.homologyCoefficients i).obj S.X₂) :=
  ((P.shortExact_map_tensorCoefficients hP hS).homology_exact₂ i).isZero_of_both_isZero h₁ h₃

/-- Let `P` have flat terms. If homology with coefficients in the last term of a short exact
sequence vanishes in degree `i`, then homology with coefficients in the first term embeds in that
with coefficients in the middle term in the next degree `j`. -/
theorem homologyCoefficients_map_f_injective {i j : ι} (h : c.Rel i j)
    (h₃ : IsZero ((P.homologyCoefficients i).obj S.X₃)) :
    Function.Injective ((P.homologyCoefficients j).map S.f) :=
  (ModuleCat.mono_iff_injective _).1 <|
    ((P.shortExact_map_tensorCoefficients hP hS).homology_exact₁ i j h).mono_g
      (h₃.eq_zero_of_src _)

/-- Let `P` have flat terms. If homology with coefficients vanishes for the last term of a short
exact sequence in degree `i` and for the middle term in the next degree `j`, then it vanishes for
the first term in degree `j`. -/
theorem isZero_homologyCoefficients_X₁ {i j : ι} (h : c.Rel i j)
    (h₃ : IsZero ((P.homologyCoefficients i).obj S.X₃))
    (h₂ : IsZero ((P.homologyCoefficients j).obj S.X₂)) :
    IsZero ((P.homologyCoefficients j).obj S.X₁) :=
  ((P.shortExact_map_tensorCoefficients hP hS).homology_exact₁ i j h).isZero_of_both_isZero h₃ h₂

/-- Let `P` have flat terms. If homology with coefficients in the middle term of a short exact
sequence vanishes in degree `i`, and homology with coefficients in the first term embeds in that
with coefficients in the middle term in the next degree `j`, then homology with coefficients in the
last term vanishes in degree `i`. -/
theorem isZero_homologyCoefficients_X₃_of_injective {i j : ι} (h : c.Rel i j)
    (h₂ : IsZero ((P.homologyCoefficients i).obj S.X₂))
    (hf : Function.Injective ((P.homologyCoefficients j).map S.f)) :
    IsZero ((P.homologyCoefficients i).obj S.X₃) :=
  have hS' := P.shortExact_map_tensorCoefficients hP hS
  -- the connecting map `Hᵢ(X₃ ⊗ P) ⟶ Hⱼ(X₁ ⊗ P)` vanishes, since the map after it is injective
  (hS'.homology_exact₃ i j h).isZero_of_both_zeros (h₂.eq_zero_of_src _)
    ((hS'.homology_exact₁ i j h).mono_g_iff.1 ((ModuleCat.mono_iff_injective _).2 hf))

/-- Let `P` have flat terms. If homology with coefficients vanishes for the middle term of a short
exact sequence in degree `i` and for the first term in the next degree `j`, then it vanishes for the
last term in degree `i`. -/
theorem isZero_homologyCoefficients_X₃ {i j : ι} (h : c.Rel i j)
    (h₂ : IsZero ((P.homologyCoefficients i).obj S.X₂))
    (h₁ : IsZero ((P.homologyCoefficients j).obj S.X₁)) :
    IsZero ((P.homologyCoefficients i).obj S.X₃) :=
  ((P.shortExact_map_tensorCoefficients hP hS).homology_exact₃ i j h).isZero_of_both_isZero h₂ h₁

end LongExactSequence

/-! ### Torsion -/

section Torsion

variable (hP : ∀ i, Module.Flat A (P.X i)) {N : ModuleCat.{u} A} {r : A} {i j : ι}
include hP

/-- Let `P` have flat terms and let `r` be regular on `N`. If homology with coefficients in
`N ⧸ r N` vanishes in degree `i`, then `r` is regular on homology with coefficients in `N` in
the next degree `j`. -/
theorem isSMulRegular_homologyCoefficients (hij : c.Rel i j) (hr : IsSMulRegular N r)
    (h : IsZero ((P.homologyCoefficients i).obj (.of A (QuotSMulTop r N)))) :
    IsSMulRegular ((P.homologyCoefficients j).obj N) r := by
  -- the third term of `ModuleCat.smulShortComplex N r` is `N ⧸ r N` by definition
  have hf := P.homologyCoefficients_map_f_injective hP hr.smulShortComplex_shortExact hij h
  have hmap (y : (P.homologyCoefficients j).obj N) :
      (P.homologyCoefficients j).map (ModuleCat.smulShortComplex N r).f y = r • y := by
    rw [ModuleCat.smulShortComplex_f_eq_smul_id]
    exact homologyCoefficients_map_smul_id N r y
  exact fun y z hyz ↦ hf ((hmap y).trans (hyz.trans (hmap z).symm))

/-- Let `P` have flat terms. Let `T` be the `r ^ k`-torsion of `N`, and suppose that it is all the
`r`-power torsion of `N`. If homology with coefficients in `(N ⧸ T) ⧸ r` vanishes in degree `i`,
then `r ^ k` kills the `r`-power torsion of homology with coefficients in `N` in the next degree
`j`. -/
theorem pow_smul_homologyCoefficients_eq_zero {k : ℕ} (hij : c.Rel i j)
    (hk : ∀ x : N, r ^ (k + 1) • x = 0 → r ^ k • x = 0)
    (h : IsZero ((P.homologyCoefficients i).obj
      (.of A (QuotSMulTop r (N ⧸ Submodule.torsionBy A N (r ^ k))))))
    {m : ℕ} {y : (P.homologyCoefficients j).obj N} (hy : r ^ m • y = 0) : r ^ k • y = 0 := by
  have hreg := P.isSMulRegular_homologyCoefficients hP
    (N := .of A (N ⧸ Submodule.torsionBy A N (r ^ k))) hij (.quotient_torsionBy_pow hk) h
  obtain ⟨z, rfl⟩ := (P.exact_homologyCoefficients hP
    (Submodule.torsionBy A N (r ^ k)).shortExact_quotientShortComplex j y).1 <|
      (hreg.pow m).right_eq_zero_of_smul (by rw [← map_smul, hy, map_zero])
  rw [← map_smul, smul_homologyCoefficients_eq_zero (fun x ↦ Submodule.smul_torsionBy _ x),
    map_zero]

open scoped Pointwise in
/-- Let `P` have flat terms. If homology with coefficients in the `r`-torsion of `N` and in
`N ⧸ r N` vanishes in every degree, then multiplication by `r` on `N` induces a quasi-isomorphism
of `N ⊗ P`: `r` acts invertibly on homology with coefficients in `N`. No regularity of `r` on `N`
is assumed. -/
theorem quasiIso_tensorCoefficients_map_smul_id
    (h₁ : ∀ i, IsZero ((P.homologyCoefficients i).obj (.of A (Submodule.torsionBy A N r))))
    (h₂ : ∀ i, IsZero ((P.homologyCoefficients i).obj (.of A (QuotSMulTop r N)))) :
    QuasiIso (P.tensorCoefficients.map (r • 𝟙 N)) := by
  -- multiplication by `r` on `N` is `N ↠ N ⧸ T ≅ r N ↪ N`, where `T` is the `r`-torsion of `N`
  let φ := DistribSMul.toLinearMap A N r
  have hrange : LinearMap.range φ = r • (⊤ : Submodule A N) := by
    rw [Submodule.pointwise_smul_def, Submodule.map_top]
  have hker : Submodule.torsionBy A N r = LinearMap.ker φ := by
    ext x
    rw [Submodule.mem_torsionBy_iff, LinearMap.mem_ker, DistribSMul.toLinearMap_apply]
  let e : (N ⧸ Submodule.torsionBy A N r) ≃ₗ[A] ↥(r • (⊤ : Submodule A N)) :=
    (Submodule.quotEquivOfEq _ _ hker).trans
      (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))
  have hfac : r • 𝟙 N = (Submodule.torsionBy A N r).quotientShortComplex.g ≫
      e.toModuleIso.hom ≫ (r • (⊤ : Submodule A N)).quotientShortComplex.f := by
    -- both sides send `x` to `r • x`
    ext x
    simp [e, φ, Submodule.quotientShortComplex]
  -- the quotient map and the inclusion induce quasi-isomorphisms, since `T ⊗ P` and
  -- `(N ⧸ r N) ⊗ P` are acyclic
  have : QuasiIso (P.tensorCoefficients.map
      (Submodule.torsionBy A N r).quotientShortComplex.g) :=
    ((P.shortExact_map_tensorCoefficients hP
      (Submodule.torsionBy A N r).shortExact_quotientShortComplex).quasiIso_g_iff).2
        fun i ↦ (P.isZero_homologyCoefficients_iff_exactAt _ i).1 (h₁ i)
  have : QuasiIso (P.tensorCoefficients.map
      (r • (⊤ : Submodule A N)).quotientShortComplex.f) :=
    ((P.shortExact_map_tensorCoefficients hP
      (r • (⊤ : Submodule A N)).shortExact_quotientShortComplex).quasiIso_f_iff).2
        fun i ↦ (P.isZero_homologyCoefficients_iff_exactAt _ i).1 (h₂ i)
  rw [hfac, Functor.map_comp, Functor.map_comp]
  exact quasiIso_comp _ _

end Torsion

end HomologicalComplex
