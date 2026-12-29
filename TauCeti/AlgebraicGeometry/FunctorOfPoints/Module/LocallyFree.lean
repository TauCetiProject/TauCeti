/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.RingTheory.Flat.Descent
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Finite locally free modules over functors of points

A module `M` over a presheaf `F` on the algebraic affine site is finite locally free
(`Module.IsFiniteLocallyFree`) if its value `M_x` at every point `x ∈ F(A)` is a finitely
generated projective `A`-module. These are the vector bundles on `F`.

Since a finitely generated projective module is finitely presented, and a finitely presented
flat module is projective ([Stacks 00NX](https://stacks.math.columbia.edu/tag/00NX)), finite
local freeness is finite presentation together with flatness at every point
(`Module.isFiniteLocallyFree_iff_isFinitePresentation_and_flat`). On the functor corepresented
by `B`, it is finite projectivity over `B` of the module given by `moduleCorepresentableEquiv`
(`Module.isFiniteLocallyFree_iff_finite_and_projective_universal`).

Projectivity at a point is preserved by base change of points (`Module.projective_obj_map`), and
flatness at a point descends along a finite family of algebra maps `A → Bᵢ` with `A → ∏ Bᵢ`
faithfully flat (`Module.flat_obj_of_faithfullyFlat`), in particular along a principal-localization
cover (`Module.flat_obj_of_span_eq_top`). Together with the corresponding statements for finite
presentation, this makes finite local freeness fpqc local on the base: it can be checked after
pullback along an fpqc-locally surjective morphism of presheaves
(`Module.isFiniteLocallyFree_pullback_iff`).

The structure sheaf is finite locally free, and finite local freeness is stable under finite
biproducts and tensor products. The rank of `M_x` on the prime spectrum of `A` is Mathlib's
`Module.rankAtStalk`; wherever `M_x` is finite and flat, in particular for finite locally free
modules, it is compatible with base change of points (`Module.rankAtStalk_obj_map`), additive on
biproducts and multiplicative on tensor products.

## Main declarations

* `Module.IsFiniteLocallyFree`: finite projectivity at every point.
* `Module.isFiniteLocallyFree_iff_isFinitePresentation_and_flat`: finite presentation and
  pointwise flatness.
* `Module.isFiniteLocallyFree_iff_finite_and_projective_universal`: the affine case.
* `Module.isFiniteLocallyFree_pullback_iff`: fpqc locality on the base.
* `Module.rankAtStalk_obj_map`: compatibility of the pointwise rank with base change.
-/

public section

open CategoryTheory Opposite TensorProduct Limits MonoidalCategory

universe u

namespace TauCeti.FunctorOfPoints.Module

variable {R : Type u} [CommRing R] {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- A module over `F` is finite locally free if its value at every point is a finitely generated
projective module over the corresponding test algebra. -/
structure IsFiniteLocallyFree (M : Module F) : Prop where
  /-- Finite generation of the value at a point `x` over the test algebra `A`. -/
  finite {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) : _root_.Module.Finite A (M.obj x)
  /-- Projectivity of the value at a point `x` over the test algebra `A`. -/
  projective {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    _root_.Module.Projective A (M.obj x)

variable {M N : Module F}

/-- A finite locally free module over `F` is finitely presented. -/
theorem IsFiniteLocallyFree.isFinitePresentation (h : M.IsFiniteLocallyFree) :
    M.IsFinitePresentation :=
  ⟨fun x ↦ have := h.finite x; have := h.projective x
    _root_.Module.finitePresentation_of_projective _ _⟩

/-- A finite locally free module over `F` is of finite type. -/
theorem IsFiniteLocallyFree.isFiniteType (h : M.IsFiniteLocallyFree) : M.IsFiniteType :=
  h.isFinitePresentation.isFiniteType

/-- **Finite locally free modules are the finitely presented, pointwise flat modules.** -/
theorem isFiniteLocallyFree_iff_isFinitePresentation_and_flat :
    M.IsFiniteLocallyFree ↔ M.IsFinitePresentation ∧
      ∀ {A : CommAlgCat.{u} R} (x : F.obj (op (op A))), _root_.Module.Flat A (M.obj x) :=
  ⟨fun h ↦ ⟨h.isFinitePresentation, fun x ↦ have := h.projective x; inferInstance⟩,
    fun ⟨h, hf⟩ ↦ ⟨h.isFiniteType.finiteType, fun x ↦
      have := h.finitePresentation x; have := hf x
      _root_.Module.Flat.projective_of_finitePresentation⟩⟩

section BaseChange

variable (M) {A A' : CommAlgCat.{u} R}

/-- Projectivity at a point is preserved by base change along an algebra map. -/
theorem projective_obj_map (φ : A ⟶ A') (x : F.obj (op (op A)))
    [_root_.Module.Projective A (M.obj x)] :
    _root_.Module.Projective A' (M.obj (F.map φ.op.op x)) :=
  letI := φ.hom.toRingHom.toAlgebra
  .of_equiv' (M.objMapLinearEquiv φ x)

/-- **The rank at a point is compatible with base change.** If the value of `M` at `x ∈ F(A)` is
finite and flat, then the rank of the value at the image of `x` under `φ : A ⟶ A'`, at a prime `p`
of `A'`, is the rank of the value at `x` at the prime of `A` below `p`. -/
theorem rankAtStalk_obj_map (φ : A ⟶ A') (x : F.obj (op (op A)))
    [_root_.Module.Finite A (M.obj x)] [_root_.Module.Flat A (M.obj x)] (p : PrimeSpectrum A') :
    _root_.Module.rankAtStalk (M.obj (F.map φ.op.op x)) p =
      _root_.Module.rankAtStalk (M.obj x) (p.comap φ.hom.toRingHom) := by
  let := φ.hom.toRingHom.toAlgebra
  rw [← _root_.Module.rankAtStalk_eq_of_equiv (M.objMapLinearEquiv φ x)]
  exact _root_.Module.rankAtStalk_baseChange p

variable {ι : Type*} [Finite ι] {B : ι → CommAlgCat.{u} R}

/-- **Flatness at a point descends along an fpqc covering family.** Let `x ∈ F(A)` and let
`fᵢ : A → Bᵢ` be finitely many algebra maps with `A → ∏ Bᵢ` faithfully flat. If the value of `M`
at each image `F(fᵢ) x` is flat, then so is its value at `x`. -/
theorem flat_obj_of_faithfullyFlat (x : F.obj (op (op A))) (f : ∀ i, A ⟶ B i)
    (hf : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat)
    (h : ∀ i, _root_.Module.Flat (B i) (M.obj (F.map (f i).op.op x))) :
    _root_.Module.Flat A (M.obj x) := by
  let (i : ι) : Algebra A (B i) := (f i).hom.toRingHom.toAlgebra
  have := (TauCeti.faithfullyFlat_pi_iff_module fun i ↦ (f i).hom.toRingHom).mp hf
  exact .of_flat_tensorProduct_of_faithfullyFlat_pi fun i ↦
    have := h i
    .of_linearEquiv (M.objMapLinearEquiv (f i) x)

/-- **Flatness at a point is Zariski local.** If `sᵢ` generate the unit ideal of `A` and the value
of `M` at the image of `x ∈ F(A)` in each `F(A[1/sᵢ])` is flat, then so is its value at `x`. -/
theorem flat_obj_of_span_eq_top (x : F.obj (op (op A))) (s : ι → A)
    (hs : Ideal.span (Set.range s) = ⊤)
    (h : ∀ i, _root_.Module.Flat (Localization.Away (s i))
      (M.obj (F.map (CommAlgCat.principalLocalizationMap A (s i)).op.op x))) :
    _root_.Module.Flat A (M.obj x) :=
  M.flat_obj_of_faithfullyFlat x (fun i ↦ CommAlgCat.principalLocalizationMap A (s i))
    ((funext fun i ↦ CommAlgCat.principalLocalizationMap_hom_toRingHom A (s i)) ▸
      RingHom.FaithfullyFlat.pi_algebraMap_localizationAway s hs) h

end BaseChange

section Affine

variable {B : CommAlgCat.{u} R}

/-- Finite local freeness on the functor corepresented by `B` is equivalent to finite
projectivity over `B` at the universal point. -/
theorem isFiniteLocallyFree_iff_finite_and_projective_universal (M : Module (yoneda.obj (op B))) :
    M.IsFiniteLocallyFree ↔
      _root_.Module.Finite B ((moduleCorepresentableEquiv B).functor.obj M) ∧
        _root_.Module.Projective B ((moduleCorepresentableEquiv B).functor.obj M) := by
  rw [← isFiniteType_iff_finite_universal, moduleCorepresentableEquiv_functor, evalUniversal_obj]
  refine ⟨fun h ↦ ⟨h.isFiniteType, h.projective (𝟙 (op B))⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁.finiteType, ?_⟩⟩
  intro A x
  -- Transport along the base change isomorphism from the universal point `𝟙 B` to `x`.
  let := x.unop.hom.toRingHom.toAlgebra
  exact .of_equiv' (M.universalBaseChange x).toLinearEquiv

end Affine

section Pullback

/-- The pullback of a finite locally free module is finite locally free. -/
theorem IsFiniteLocallyFree.pullback (h : M.IsFiniteLocallyFree) (α : G ⟶ F) :
    ((pullback α).obj M).IsFiniteLocallyFree :=
  ⟨fun x ↦ h.finite (α.app _ x), fun x ↦ h.projective (α.app _ x)⟩

/-- **Finite local freeness is fpqc local on the base.** Along an fpqc-locally surjective morphism
`α : G ⟶ F`, a module over `F` is finite locally free iff its pullback to `G` is. -/
theorem isFiniteLocallyFree_pullback_iff (α : G ⟶ F)
    [Presheaf.IsLocallySurjective (CommAlgCat.fpqcTopology R) α] :
    ((pullback α).obj M).IsFiniteLocallyFree ↔ M.IsFiniteLocallyFree := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback α⟩
  rw [isFiniteLocallyFree_iff_isFinitePresentation_and_flat] at h ⊢
  refine ⟨(isFinitePresentation_pullback_iff α).mp h.1, fun {A} x ↦ ?_⟩
  -- The points of `F` over which `x` lifts to `G` form an fpqc covering sieve.
  obtain ⟨n, B, f, hf, hS⟩ := CommAlgCat.mem_fpqcTopology_iff.mp
    (Presheaf.imageSieve_mem (CommAlgCat.fpqcTopology R) α x)
  refine M.flat_obj_of_faithfullyFlat x f hf fun i ↦ ?_
  obtain ⟨t, ht⟩ := hS i
  rw [← ht]
  exact h.2 t

end Pullback

section Closure

variable (F) in
/-- The structure sheaf is finite locally free. -/
theorem isFiniteLocallyFree_structureSheaf : (structureSheaf F).IsFiniteLocallyFree :=
  -- By definition `(structureSheaf F).obj x = 𝟙_ (ModuleCat A)`, and the monoidal unit of
  -- `ModuleCat A` is `ModuleCat.of A A`, so `inferInstanceAs` reads off the instances for `A`.
  ⟨fun {A} _ ↦ inferInstanceAs (_root_.Module.Finite A A),
    fun {A} _ ↦ inferInstanceAs (_root_.Module.Projective A A)⟩

/-- The biproduct of two finite locally free modules is finite locally free. -/
theorem IsFiniteLocallyFree.biprod (hM : M.IsFiniteLocallyFree) (hN : N.IsFiniteLocallyFree) :
    (M ⊞ N).IsFiniteLocallyFree :=
  ⟨(hM.isFiniteType.biprod hN.isFiniteType).finiteType, fun x ↦
    have := hM.projective x; have := hN.projective x
    .of_equiv' (biprodObjLinearEquiv x)⟩

/-- A finite biproduct of finite locally free modules is finite locally free. -/
theorem IsFiniteLocallyFree.biproduct {ι : Type} [Finite ι] (M : ι → Module F)
    (h : ∀ i, (M i).IsFiniteLocallyFree) : (⨁ M).IsFiniteLocallyFree :=
  ⟨(IsFiniteType.biproduct M fun i ↦ (h i).isFiniteType).finiteType, fun x ↦
    have (i : ι) := (h i).projective x
    .of_equiv' (biproductObjLinearEquiv M x)⟩

/-- The tensor product of two finite locally free modules is finite locally free. -/
theorem IsFiniteLocallyFree.tensorObj (hM : M.IsFiniteLocallyFree) (hN : N.IsFiniteLocallyFree) :
    (M ⊗ N).IsFiniteLocallyFree :=
  ⟨(hM.isFiniteType.tensorObj hN.isFiniteType).finiteType, fun {A} x ↦
    have := hM.projective x; have := hN.projective x
    inferInstanceAs (_root_.Module.Projective A (TensorProduct A (M.obj x) (N.obj x)))⟩

/-- **The rank is additive on biproducts.** At a point where the values of `M` and `N` are finite
and flat, the rank of the biproduct is the sum of their ranks. -/
theorem rankAtStalk_biprod {A : CommAlgCat.{u} R} (x : F.obj (op (op A)))
    [_root_.Module.Finite A (M.obj x)] [_root_.Module.Flat A (M.obj x)]
    [_root_.Module.Finite A (N.obj x)] [_root_.Module.Flat A (N.obj x)] :
    _root_.Module.rankAtStalk (R := A) ((M ⊞ N).obj x) =
      _root_.Module.rankAtStalk (M.obj x) + _root_.Module.rankAtStalk (N.obj x) := by
  rw [← _root_.Module.rankAtStalk_eq_of_equiv (biprodObjLinearEquiv x)]
  exact _root_.Module.rankAtStalk_prod _ _

/-- **The rank is multiplicative on tensor products.** At a point where the values of `M` and `N`
are finite and flat, the rank of the tensor product is the product of their ranks. -/
theorem rankAtStalk_tensorObj {A : CommAlgCat.{u} R} (x : F.obj (op (op A)))
    [_root_.Module.Finite A (M.obj x)] [_root_.Module.Flat A (M.obj x)]
    [_root_.Module.Finite A (N.obj x)] [_root_.Module.Flat A (N.obj x)] :
    _root_.Module.rankAtStalk (R := A) ((M ⊗ N).obj x) =
      _root_.Module.rankAtStalk (M.obj x) * _root_.Module.rankAtStalk (N.obj x) := by
  -- The value of `M ⊗ N` at `x` is `M.obj x ⊗[A] N.obj x` (`tensorObj_obj'`).
  rw [tensorObj_obj']
  exact _root_.Module.rankAtStalk_tensorProduct (N.obj x)

end Closure

end TauCeti.FunctorOfPoints.Module
