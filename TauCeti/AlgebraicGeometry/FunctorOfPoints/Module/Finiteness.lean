/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import TauCeti.Algebra.Category.CommAlgCat.Away.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Affine
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import TauCeti.RingTheory.Finiteness.Descent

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

## Main declarations

* `Module.IsFiniteType`, `Module.IsFinitePresentation`: finiteness at every point.
* `Module.isFiniteType_iff_finite_universal`,
  `Module.isFinitePresentation_iff_finitePresentation_universal`: the affine case.
* `Module.finite_obj_of_faithfullyFlat`, `Module.finitePresentation_obj_of_faithfullyFlat`:
  descent at a point along an fpqc covering family of the test algebra.
* `Module.isFiniteType_pullback_iff`, `Module.isFinitePresentation_pullback_iff`: fpqc locality
  on the base.
-/

public section

open CategoryTheory Opposite TensorProduct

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

omit [Finite ι] in
/-- For the algebra structures given by `fᵢ : A ⟶ Bᵢ`, faithful flatness of the ring map
`A →+* ∏ Bᵢ` is faithful flatness of `∏ Bᵢ` as an `A`-module: the structure map of the product
algebra is, by definition, `RingHom.pi` of the structure maps `fᵢ`. -/
private theorem faithfullyFlat_pi_of_faithfullyFlat_ringHomPi (f : ∀ i, A ⟶ B i)
    (hf : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat) :
    letI (i : ι) : Algebra A (B i) := (f i).hom.toRingHom.toAlgebra
    _root_.Module.FaithfullyFlat A (∀ i, B i) :=
  letI (i : ι) : Algebra A (B i) := (f i).hom.toRingHom.toAlgebra
  RingHom.faithfullyFlat_algebraMap_iff.mp hf

/-- **Finite generation at a point descends along an fpqc covering family.** Let `x ∈ F(A)` and
let `fᵢ : A → Bᵢ` be finitely many algebra maps with `A → ∏ Bᵢ` faithfully flat. If the value of
`M` at each image `F(fᵢ) x` is finitely generated, then so is its value at `x`. -/
theorem finite_obj_of_faithfullyFlat (x : F.obj (op (op A))) (f : ∀ i, A ⟶ B i)
    (hf : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat)
    (h : ∀ i, _root_.Module.Finite (B i) (M.obj (F.map (f i).op.op x))) :
    _root_.Module.Finite A (M.obj x) := by
  let (i : ι) : Algebra A (B i) := (f i).hom.toRingHom.toAlgebra
  have := faithfullyFlat_pi_of_faithfullyFlat_ringHomPi f hf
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
  have := faithfullyFlat_pi_of_faithfullyFlat_ringHomPi f hf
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
    (CommAlgCat.faithfullyFlat_pi_principalLocalizationMap s hs) h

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
    (CommAlgCat.faithfullyFlat_pi_principalLocalizationMap s hs) h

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

end TauCeti.FunctorOfPoints.Module
