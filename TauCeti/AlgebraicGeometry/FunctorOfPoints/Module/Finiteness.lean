/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import TauCeti.Algebra.Category.CommAlgCat.Away.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Affine
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Colimits
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Monoidal
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Finiteness of modules over functors of points

`Module.IsFiniteType` and `Module.IsFinitePresentation` require finite generation and
finite presentation, respectively, at every point. On a corepresentable functor,
`Module.isFiniteType_iff_finite_universal` and
`Module.isFinitePresentation_iff_finitePresentation_universal` test these conditions
on the module given by `moduleCorepresentableEquiv`, at the universal point.

Both conditions are local on the base for the algebraic fpqc topology. They are stable under base
change of points (`Module.finite_obj_map`) and under pullback (`Module.IsFiniteType.pullback`).
Conversely, finite generation (finite presentation) at a point `x ∈ F(A)` follows from finite
generation (finite presentation) at the images of `x` under a finite family of algebra maps
`A → Bᵢ` with `A → ∏ Bᵢ` faithfully flat (`Module.finite_obj_of_faithfullyFlat`), in particular
under a finite principal-localization cover (`Module.finite_obj_of_span_eq_top`). This is the
algebraic Zariski locality and faithfully flat descent of finiteness
([Stacks 00EO](https://stacks.math.columbia.edu/tag/00EO),
[Stacks 08XB](https://stacks.math.columbia.edu/tag/08XB)), applied to the base change
isomorphisms `Bᵢ ⊗_A M_x ≅ M_{F(φᵢ) x}`. Hence both conditions can be checked after pullback along
an fpqc-locally surjective morphism of presheaves (`Module.isFiniteType_pullback_iff`,
`Module.isFinitePresentation_pullback_iff`).

Since cokernels, finite biproducts and tensor products of modules over `F` are computed pointwise,
the algebraic closure properties of finite generation and finite presentation
([Stacks 0519](https://stacks.math.columbia.edu/tag/0519)) pass to modules over `F`. Both
conditions are stable under finite biproducts and tensor products. Finite generation passes to
quotients (`Module.IsFiniteType.of_epi`), and cokernels of maps from modules of finite type to
finitely presented modules are finitely presented (`Module.IsFinitePresentation.cokernel`). Both
conditions are stable under extensions in short complexes that are exact at every point
(`Module.IsFiniteType.of_exact`, `Module.IsFinitePresentation.of_shortExact`); exactness is
imposed pointwise because kernels of modules over `F` are not computed pointwise.

## Main declarations

* `Module.IsFiniteType`, `Module.IsFinitePresentation`: finiteness at every point.
* `Module.isFiniteType_iff_finite_universal`,
  `Module.isFinitePresentation_iff_finitePresentation_universal`: the affine case.
* `Module.finite_obj_of_faithfullyFlat`, `Module.finitePresentation_obj_of_faithfullyFlat`:
  descent at a point along an fpqc covering family of the test algebra.
* `Module.isFiniteType_pullback_iff`, `Module.isFinitePresentation_pullback_iff`: fpqc locality
  on the base.
* `Module.IsFiniteType.biprod`, `Module.IsFiniteType.biproduct`, `Module.IsFiniteType.tensorObj`
  and their analogues for `Module.IsFinitePresentation`: stability under finite direct sums and
  tensor products.
* `Module.IsFiniteType.of_epi`, `Module.IsFinitePresentation.cokernel`: quotients and cokernels.
* `Module.IsFiniteType.of_exact`, `Module.IsFinitePresentation.of_shortExact`: extensions.
-/

public section

open CategoryTheory Opposite TensorProduct Limits

universe u

namespace TauCeti.FunctorOfPoints.Module

variable {R : Type u} [CommRing R] {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- A module over `F` is of finite type if its value at every point is a finitely generated
module over the corresponding test algebra. -/
structure IsFiniteType (M : Module F) : Prop where
  /-- Finite generation of the value at a point `x` over the test algebra `A`. -/
  finiteType {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) : _root_.Module.Finite A (M.obj x)

/-- A module over `F` is finitely presented if its value at every point is a finitely
presented module over the corresponding test algebra. -/
structure IsFinitePresentation (M : Module F) : Prop where
  /-- Finite presentation of the value at a point `x` over the test algebra `A`. -/
  finitePresentation {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    _root_.Module.FinitePresentation A (M.obj x)

/-- A finitely presented module over `F` is of finite type. -/
theorem IsFinitePresentation.isFiniteType {M : Module F} (h : M.IsFinitePresentation) :
    M.IsFiniteType :=
  ⟨fun x ↦ have := h.finitePresentation x; inferInstance⟩

section Affine

variable {B : CommAlgCat.{u} R}

/-- Finite generation on the functor corepresented by `B` is equivalent to finite
generation over `B` at the universal point. -/
theorem isFiniteType_iff_finite_universal (M : Module (yoneda.obj (op B))) :
    M.IsFiniteType ↔ _root_.Module.Finite B ((moduleCorepresentableEquiv B).functor.obj M) := by
  rw [moduleCorepresentableEquiv_functor, evalUniversal_obj]
  refine ⟨fun h ↦ h.finiteType (𝟙 (op B)), fun h ↦ ⟨?_⟩⟩
  intro A x
  let : _root_.Module.Finite B (M.obj (𝟙 (op B))) := h
  exact _root_.Module.Finite.equiv (M.universalBaseChange x).toLinearEquiv

/-- Finite presentation on the functor corepresented by `B` is equivalent to finite
presentation over `B` at the universal point. -/
theorem isFinitePresentation_iff_finitePresentation_universal
    (M : Module (yoneda.obj (op B))) :
    M.IsFinitePresentation ↔
      _root_.Module.FinitePresentation B ((moduleCorepresentableEquiv B).functor.obj M) := by
  rw [moduleCorepresentableEquiv_functor, evalUniversal_obj]
  refine ⟨fun h ↦ h.finitePresentation (𝟙 (op B)), fun h ↦ ⟨?_⟩⟩
  intro A x
  let : _root_.Module.FinitePresentation B (M.obj (𝟙 (op B))) := h
  exact (M.universalBaseChange x).toLinearEquiv.finitePresentation_iff.mp inferInstance

end Affine

section BaseChange

variable (M : Module F) {A A' : CommAlgCat.{u} R}

/-- The base change isomorphism `A' ⊗_A M_x ≅ M_{F(φ) x}` as a linear equivalence, for the
algebra structure given by `φ`. -/
private noncomputable def objMapLinearEquiv (φ : A ⟶ A') (x : F.obj (op (op A))) :
    letI := φ.hom.toRingHom.toAlgebra
    A' ⊗[A] M.obj x ≃ₗ[A'] M.obj (F.map φ.op.op x) :=
  letI := φ.hom.toRingHom.toAlgebra
  ((ModuleCat.extendScalarsAlgebraMapIso (M.obj x)).symm ≪≫ M.baseChange φ x).toLinearEquiv

/-- Finite generation at a point is preserved by base change along an algebra map. -/
theorem finite_obj_map (φ : A ⟶ A') (x : F.obj (op (op A))) [_root_.Module.Finite A (M.obj x)] :
    _root_.Module.Finite A' (M.obj (F.map φ.op.op x)) :=
  .equiv (M.baseChange φ x).toLinearEquiv

/-- Finite presentation at a point is preserved by base change along an algebra map. -/
theorem finitePresentation_obj_map (φ : A ⟶ A') (x : F.obj (op (op A)))
    [_root_.Module.FinitePresentation A (M.obj x)] :
    _root_.Module.FinitePresentation A' (M.obj (F.map φ.op.op x)) :=
  .of_equiv (M.baseChange φ x).toLinearEquiv

variable {ι : Type*} [Finite ι] {B : ι → CommAlgCat.{u} R}

/-- **Finite generation at a point descends along an fpqc covering family.** Let `x ∈ F(A)` and
let `fᵢ : A → Bᵢ` be finitely many algebra maps with `A → ∏ Bᵢ` faithfully flat. If the value of
`M` at each image `F(fᵢ) x` is finitely generated, then so is its value at `x`. -/
theorem finite_obj_of_faithfullyFlat (x : F.obj (op (op A))) (f : ∀ i, A ⟶ B i)
    (hf : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat)
    (h : ∀ i, _root_.Module.Finite (B i) (M.obj (F.map (f i).op.op x))) :
    _root_.Module.Finite A (M.obj x) := by
  let (i : ι) : Algebra A (B i) := (f i).hom.toRingHom.toAlgebra
  have := (TauCeti.faithfullyFlat_pi_iff_module fun i ↦ (f i).hom.toRingHom).mp hf
  exact .of_finite_tensorProduct_of_faithfullyFlat_pi fun i ↦
    have := h i
    .equiv (M.objMapLinearEquiv (f i) x).symm

/-- **Finite presentation at a point descends along an fpqc covering family.** Let `x ∈ F(A)` and
let `fᵢ : A → Bᵢ` be finitely many algebra maps with `A → ∏ Bᵢ` faithfully flat. If the value of
`M` at each image `F(fᵢ) x` is finitely presented, then so is its value at `x`. -/
theorem finitePresentation_obj_of_faithfullyFlat (x : F.obj (op (op A))) (f : ∀ i, A ⟶ B i)
    (hf : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat)
    (h : ∀ i, _root_.Module.FinitePresentation (B i) (M.obj (F.map (f i).op.op x))) :
    _root_.Module.FinitePresentation A (M.obj x) := by
  let (i : ι) : Algebra A (B i) := (f i).hom.toRingHom.toAlgebra
  have := (TauCeti.faithfullyFlat_pi_iff_module fun i ↦ (f i).hom.toRingHom).mp hf
  exact .of_finitePresentation_tensorProduct_of_faithfullyFlat_pi fun i ↦
    have := h i
    .of_equiv (M.objMapLinearEquiv (f i) x).symm

/-- **Finite generation at a point is Zariski local.** If `sᵢ` generate the unit ideal of `A` and
the value of `M` at the image of `x ∈ F(A)` in each `F(A[1/sᵢ])` is finitely generated, then so is
its value at `x`. -/
theorem finite_obj_of_span_eq_top (x : F.obj (op (op A))) (s : ι → A)
    (hs : Ideal.span (Set.range s) = ⊤)
    (h : ∀ i, _root_.Module.Finite (Localization.Away (s i))
      (M.obj (F.map (CommAlgCat.principalLocalizationMap A (s i)).op.op x))) :
    _root_.Module.Finite A (M.obj x) :=
  M.finite_obj_of_faithfullyFlat x (fun i ↦ CommAlgCat.principalLocalizationMap A (s i))
    ((funext fun i ↦ CommAlgCat.principalLocalizationMap_hom_toRingHom A (s i)) ▸
      RingHom.FaithfullyFlat.pi_algebraMap_localizationAway s hs) h

/-- **Finite presentation at a point is Zariski local.** If `sᵢ` generate the unit ideal of `A`
and the value of `M` at the image of `x ∈ F(A)` in each `F(A[1/sᵢ])` is finitely presented, then
so is its value at `x`. -/
theorem finitePresentation_obj_of_span_eq_top (x : F.obj (op (op A))) (s : ι → A)
    (hs : Ideal.span (Set.range s) = ⊤)
    (h : ∀ i, _root_.Module.FinitePresentation (Localization.Away (s i))
      (M.obj (F.map (CommAlgCat.principalLocalizationMap A (s i)).op.op x))) :
    _root_.Module.FinitePresentation A (M.obj x) :=
  M.finitePresentation_obj_of_faithfullyFlat x
    (fun i ↦ CommAlgCat.principalLocalizationMap A (s i))
    ((funext fun i ↦ CommAlgCat.principalLocalizationMap_hom_toRingHom A (s i)) ▸
      RingHom.FaithfullyFlat.pi_algebraMap_localizationAway s hs) h

end BaseChange

section Pullback

variable {M : Module F}

/-- The pullback of a module of finite type is of finite type. -/
theorem IsFiniteType.pullback (h : M.IsFiniteType) (α : G ⟶ F) :
    ((pullback α).obj M).IsFiniteType :=
  ⟨fun x ↦ h.finiteType (α.app _ x)⟩

/-- The pullback of a finitely presented module is finitely presented. -/
theorem IsFinitePresentation.pullback (h : M.IsFinitePresentation) (α : G ⟶ F) :
    ((pullback α).obj M).IsFinitePresentation :=
  ⟨fun x ↦ h.finitePresentation (α.app _ x)⟩

/-- **Finite generation is fpqc local on the base.** Along an fpqc-locally surjective morphism
`α : G ⟶ F`, a module over `F` is of finite type iff its pullback to `G` is. -/
theorem isFiniteType_pullback_iff (α : G ⟶ F)
    [Presheaf.IsLocallySurjective (CommAlgCat.fpqcTopology R) α] :
    ((pullback α).obj M).IsFiniteType ↔ M.IsFiniteType := by
  refine ⟨fun h ↦ ⟨fun {A} x ↦ ?_⟩, fun h ↦ h.pullback α⟩
  -- The points of `F` over which `x` lifts to `G` form an fpqc covering sieve.
  obtain ⟨n, B, f, hf, hS⟩ := CommAlgCat.mem_fpqcTopology_iff.mp
    (Presheaf.imageSieve_mem (CommAlgCat.fpqcTopology R) α x)
  refine M.finite_obj_of_faithfullyFlat x f hf fun i ↦ ?_
  obtain ⟨t, ht⟩ := hS i
  rw [← ht]
  exact h.finiteType t

/-- **Finite presentation is fpqc local on the base.** Along an fpqc-locally surjective morphism
`α : G ⟶ F`, a module over `F` is finitely presented iff its pullback to `G` is. -/
theorem isFinitePresentation_pullback_iff (α : G ⟶ F)
    [Presheaf.IsLocallySurjective (CommAlgCat.fpqcTopology R) α] :
    ((pullback α).obj M).IsFinitePresentation ↔ M.IsFinitePresentation := by
  refine ⟨fun h ↦ ⟨fun {A} x ↦ ?_⟩, fun h ↦ h.pullback α⟩
  -- The points of `F` over which `x` lifts to `G` form an fpqc covering sieve.
  obtain ⟨n, B, f, hf, hS⟩ := CommAlgCat.mem_fpqcTopology_iff.mp
    (Presheaf.imageSieve_mem (CommAlgCat.fpqcTopology R) α x)
  refine M.finitePresentation_obj_of_faithfullyFlat x f hf fun i ↦ ?_
  obtain ⟨t, ht⟩ := hS i
  rw [← ht]
  exact h.finitePresentation t

end Pullback

section Closure

variable {M N : Module F}

/-- A quotient of a module of finite type is of finite type. -/
theorem IsFiniteType.of_epi (f : M ⟶ N) [Epi f] (hM : M.IsFiniteType) : N.IsFiniteType :=
  ⟨fun x ↦ have := hM.finiteType x; .of_surjective (f.app x).hom ((epi_iff_surjective f).mp ‹_› x)⟩

/-- The cokernel of a morphism from a module of finite type to a finitely presented module is
finitely presented. -/
theorem IsFinitePresentation.cokernel (f : M ⟶ N) (hM : M.IsFiniteType)
    (hN : N.IsFinitePresentation) : (Limits.cokernel f).IsFinitePresentation := by
  refine ⟨fun {A} x ↦ ?_⟩
  have := hM.finiteType x
  have := hN.finitePresentation x
  -- The cokernel is computed pointwise, as the quotient by the range of `f` at `x`.
  let e : (N.obj x ⧸ (f.app x).hom.range) ≃ₗ[A] (Limits.cokernel f).obj x :=
    (PreservesCokernel.iso (evalAt x) f ≪≫ ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv.symm
  have : _root_.Module.FinitePresentation A (N.obj x ⧸ (f.app x).hom.range) :=
    .quotient (Submodule.fg_range _)
  exact .of_equiv e

/-- The value of the biproduct `M ⊞ N` at a point is the product of the values of `M` and `N`. -/
private noncomputable def biprodObjLinearEquiv {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (M.obj x × N.obj x) ≃ₗ[A] (M ⊞ N).obj x :=
  ((evalAt x).mapBiprod M N ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.symm

/-- The biproduct of two modules of finite type is of finite type. -/
theorem IsFiniteType.biprod (hM : M.IsFiniteType) (hN : N.IsFiniteType) :
    (M ⊞ N).IsFiniteType :=
  ⟨fun {A} x ↦
    have : _root_.Module.Finite A (M.obj x) := hM.finiteType x
    have : _root_.Module.Finite A (N.obj x) := hN.finiteType x
    .equiv (biprodObjLinearEquiv x)⟩

/-- The biproduct of two finitely presented modules is finitely presented. -/
theorem IsFinitePresentation.biprod (hM : M.IsFinitePresentation)
    (hN : N.IsFinitePresentation) : (M ⊞ N).IsFinitePresentation :=
  ⟨fun x ↦ have := hM.finitePresentation x; have := hN.finitePresentation x
    .of_equiv (biprodObjLinearEquiv x)⟩

/-- The value of a finite biproduct `⨁ M` at a point is the product of the values of the `M i`. -/
private noncomputable def biproductObjLinearEquiv {ι : Type} [Finite ι] (M : ι → Module F)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (∀ i, (M i).obj x) ≃ₗ[A] (⨁ M).obj x :=
  ((evalAt x).mapBiproduct M ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv.symm

/-- A finite biproduct of modules of finite type is of finite type. -/
theorem IsFiniteType.biproduct {ι : Type} [Finite ι] (M : ι → Module F)
    (h : ∀ i, (M i).IsFiniteType) : (⨁ M).IsFiniteType :=
  ⟨fun x ↦ have (i : ι) := (h i).finiteType x; .equiv (biproductObjLinearEquiv M x)⟩

/-- A finite biproduct of finitely presented modules is finitely presented. -/
theorem IsFinitePresentation.biproduct {ι : Type} [Finite ι] (M : ι → Module F)
    (h : ∀ i, (M i).IsFinitePresentation) : (⨁ M).IsFinitePresentation :=
  ⟨fun x ↦ have (i : ι) := (h i).finitePresentation x; .of_equiv (biproductObjLinearEquiv M x)⟩

open MonoidalCategory in
/-- The tensor product of two modules of finite type is of finite type. -/
theorem IsFiniteType.tensorObj (hM : M.IsFiniteType) (hN : N.IsFiniteType) :
    (M ⊗ N).IsFiniteType :=
  ⟨fun {A} x ↦ have := hM.finiteType x; have := hN.finiteType x
    inferInstanceAs (_root_.Module.Finite A (TensorProduct A (M.obj x) (N.obj x)))⟩

open MonoidalCategory in
/-- The tensor product of two finitely presented modules is finitely presented. -/
theorem IsFinitePresentation.tensorObj (hM : M.IsFinitePresentation)
    (hN : N.IsFinitePresentation) : (M ⊗ N).IsFinitePresentation :=
  ⟨fun {A} x ↦ have := hM.finitePresentation x; have := hN.finitePresentation x
    inferInstanceAs (_root_.Module.FinitePresentation A (TensorProduct A (M.obj x) (N.obj x)))⟩

variable (S : ShortComplex (Module F))

/-- **Finite generation is stable under extensions.** If `S.X₁ → S.X₂ → S.X₃` is exact at every
point and `S.g` is an epimorphism, and `S.X₁` and `S.X₃` are of finite type, then so is `S.X₂`. -/
theorem IsFiniteType.of_exact
    (hS : ∀ {A : CommAlgCat.{u} R} (x : F.obj (op (op A))), (S.map (evalAt x)).Exact) [Epi S.g]
    (h₁ : S.X₁.IsFiniteType) (h₃ : S.X₃.IsFiniteType) : S.X₂.IsFiniteType :=
  ⟨fun {A} x ↦
    have : _root_.Module.Finite A (S.map (evalAt x)).X₁ := h₁.finiteType x
    have : _root_.Module.Finite A (S.map (evalAt x)).X₃ := h₃.finiteType x
    .of_exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS x))
      ((epi_iff_surjective S.g).mp ‹_› x)⟩

/-- **Finite presentation is stable under extensions.** If `0 → S.X₁ → S.X₂ → S.X₃ → 0` is short
exact at every point, and `S.X₁` and `S.X₃` are finitely presented, then so is `S.X₂`. -/
theorem IsFinitePresentation.of_shortExact
    (hS : ∀ {A : CommAlgCat.{u} R} (x : F.obj (op (op A))), (S.map (evalAt x)).ShortExact)
    (h₁ : S.X₁.IsFinitePresentation) (h₃ : S.X₃.IsFinitePresentation) :
    S.X₂.IsFinitePresentation :=
  ⟨fun {A} x ↦
    have : _root_.Module.FinitePresentation A (S.map (evalAt x)).X₁ := h₁.finitePresentation x
    have : _root_.Module.FinitePresentation A (S.map (evalAt x)).X₃ := h₃.finitePresentation x
    .of_exact (hS x).moduleCat_injective_f
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS x).exact)
      (hS x).moduleCat_surjective_g⟩

end Closure

end TauCeti.FunctorOfPoints.Module
