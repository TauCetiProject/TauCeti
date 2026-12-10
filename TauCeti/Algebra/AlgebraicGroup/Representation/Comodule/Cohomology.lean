/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Abelian
public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Invariants
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence

import all TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Equivalence
import all TauCeti.Algebra.Coalgebra.Comodule.Fixed
import all TauCeti.Algebra.Coalgebra.Subcomodule.Basic

/-!
# Hochschild cohomology of natural point representations

The Hochschild complex of a natural representation of an affine group is the complex of its
associated comodule. Thus coefficient maps act on the first tensor factor, and degree-zero
cohomology consists of the vectors fixed by every algebra-valued point. Testing only
field-valued points would lose infinitesimal actions.

For a flat coordinate Hopf algebra, short exact sequences of representations give short exact
sequences of these complexes, hence the usual long exact cohomology sequence. The connecting
maps agree with those of the comodule complex and are natural in coefficient sequences. No
finiteness or flatness is imposed on the representations themselves. The coefficient modules
and coordinate algebra lie in the same universe, as in the comodule cohomology library.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §§2.10, 4.2, 4.14–4.16.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.PointRepresentationCat

universe u v w

variable (R : Type u) [CommRing R] (H : Type v) [CommRing H] [HopfAlgebra R H]

/-- The invariants functor of natural point representations: vectors fixed after scalar
extension by every algebra-valued point. -/
-- Expose the object module so invariant vectors can be arguments of component equations.
@[expose]
def invariantsFunctor : PointRepresentationCat.{u, v, w} R H ⥤ ModuleCat.{w} R where
  obj V := ModuleCat.of R V.representation.invariants
  map f := ModuleCat.ofHom (f.toLinearMap.restrict fun _ hm ↦
    HopfAlgebra.PointRepresentation.apply_mem_invariants f.toLinearMap f.intertwines hm)
  map_id V := by
    ext m
    exact DFunLike.congr_fun (toLinearMap_id R H V) (m : V)
  map_comp {V W U} f g := by
    ext m
    exact DFunLike.congr_fun (toLinearMap_comp R H f g) (m : V)

/-- The value of the invariants functor is the module of point-fixed vectors. -/
@[simp]
theorem invariantsFunctor_obj (V : PointRepresentationCat.{u, v, w} R H) :
    (invariantsFunctor R H).obj V = ModuleCat.of R V.representation.invariants := (rfl)

/-- A coefficient map acts on invariant vectors by its underlying linear map. -/
@[simp]
theorem invariantsFunctor_map_apply {V W : PointRepresentationCat.{u, v, w} R H}
    (f : V ⟶ W) (m : V.representation.invariants) :
    (((invariantsFunctor R H).map f).hom m).val = f m := (rfl)

/-- Restricting coefficient maps to invariant vectors preserves addition. -/
instance : (invariantsFunctor.{u, v, w} R H).Additive where
  map_add := by
    intro V W f g
    ext m
    apply Subtype.ext
    exact DFunLike.congr_fun (toLinearMap_add f g) m.val

/-- The regular Hochschild complex of a natural point representation. Its degree `n` term is
the coefficient module tensored with `n` copies of the coordinate Hopf algebra. -/
-- Expose the composition so its maps have the existing complexes as source and target.
@[expose]
def cochainComplexFunctor :
    PointRepresentationCat.{u, v, v} R H ⥤ CochainComplex (ModuleCat.{v} R) ℕ :=
  toComodule R H ⋙ Comodule.Cohomology.cochainComplexFunctor R H

/-- The complex of a point representation is the existing complex of its associated comodule. -/
@[simp]
theorem cochainComplexFunctor_obj (V : PointRepresentationCat.{u, v, v} R H) :
    (cochainComplexFunctor R H).obj V =
      Comodule.hochschildComplex R H ((toComodule R H).obj V) := (rfl)

/-- Coefficient maps are the existing comodule maps of Hochschild complexes. -/
@[simp]
theorem cochainComplexFunctor_map {V W : PointRepresentationCat.{u, v, v} R H} (f : V ⟶ W) :
    (cochainComplexFunctor R H).map f =
      Comodule.Cohomology.cochainComplexMap ((toComodule R H).map f) := (rfl)

/-- The Hochschild complex depends additively on equivariant coefficient maps. -/
instance : (cochainComplexFunctor R H).Additive := by
  unfold cochainComplexFunctor
  infer_instance

/-- The `n`-th Hochschild cohomology functor on natural point representations. -/
-- Expose the homology objects for the typed connecting-map comparison below.
@[expose]
def cohomologyFunctor (n : ℕ) : PointRepresentationCat.{u, v, v} R H ⥤ ModuleCat.{v} R :=
  cochainComplexFunctor R H ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- Cohomology is additive in equivariant coefficient maps. -/
instance (n : ℕ) : (cohomologyFunctor R H n).Additive := by
  unfold cohomologyFunctor
  infer_instance

/-- Cohomology agrees with the cohomology of the associated comodule. -/
@[simp]
theorem cohomologyFunctor_obj (n : ℕ) (V : PointRepresentationCat.{u, v, v} R H) :
    (cohomologyFunctor R H n).obj V =
      Comodule.Cohomology.cohomology R H ((toComodule R H).obj V) n := (rfl)

/-- Coefficient maps on cohomology are induced by the same maps of comodule complexes. -/
@[simp]
theorem cohomologyFunctor_map (n : ℕ) {V W : PointRepresentationCat.{u, v, v} R H}
    (f : V ⟶ W) :
    (cohomologyFunctor R H n).map f =
      HomologicalComplex.homologyMap
        (Comodule.Cohomology.cochainComplexMap ((toComodule R H).map f)) n := (rfl)

/-- Degree-zero cohomology is naturally the module of vectors fixed by all algebra-valued
points. -/
def cohomologyZeroIso : cohomologyFunctor R H 0 ≅ invariantsFunctor R H :=
  NatIso.ofComponents
    (fun V ↦ Comodule.Cohomology.cohomologyZeroIso R H ((toComodule R H).obj V) ≪≫
      (Comodule.fixedSubcomodule R H ((toComodule R H).obj V)).toSubmoduleEquiv.toModuleIso ≪≫
      (LinearEquiv.ofEq _ _
        (HopfAlgebra.PointRepresentation.invariants_eq_toSubmodule_fixedSubcomodule
          V.representation).symm).toModuleIso)
    (by
      intro V W f
      have h := Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom
        ((toComodule R H).map f)
      refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ Subtype.ext ?_)
      -- Both submodule equivalences leave vectors unchanged. The functor objects and maps
      -- are spelled through bundled carriers, so use their definitional identifications here.
      exact congrArg (fun a ↦ (a.hom m).val) h)

/-- A degree-zero cohomology class is sent to its represented invariant vector.
The heterogeneous equality accommodates the bundled comodule carrier of the complex. -/
@[simp]
theorem cohomologyZeroIso_hom_app_homologyπ (V : PointRepresentationCat.{u, v, v} R H)
    (x : ((cochainComplexFunctor R H).obj V).cycles 0) :
    HEq (((cohomologyZeroIso R H).hom.app V).hom
      ((((cochainComplexFunctor R H).obj V).homologyπ 0).hom x)).val
      ((((cochainComplexFunctor R H).obj V).iCycles 0).hom x) := by
  exact heq_of_eq (Comodule.Cohomology.coe_cohomologyZeroIso_hom_homologyπ R H
    ((toComodule R H).obj V) x)

section LongExactSequence

variable [Module.Flat R H]
  {S : ShortComplex (PointRepresentationCat.{u, v, v} R H)} (hS : S.ShortExact)

include hS

/-- A short exact coefficient sequence gives a short exact sequence of Hochschild complexes.
Mathlib's homology-sequence API therefore supplies its long exact sequence. -/
theorem map_cochainComplexFunctor_shortExact :
    (S.map (cochainComplexFunctor R H)).ShortExact := by
  exact Comodule.Cohomology.map_cochainComplexFunctor_shortExact
    (hS.map_of_exact (toComodule R H))

/-- The connecting map of a short exact sequence of natural point representations. -/
def δ (i j : ℕ) (hij : i + 1 = j) :
    (cohomologyFunctor R H i).obj S.X₃ ⟶ (cohomologyFunctor R H j).obj S.X₁ :=
  (map_cochainComplexFunctor_shortExact R H hS).δ i j hij

/-- The representation--comodule dictionary preserves the connecting map. -/
theorem δ_eq_comodule (i j : ℕ) (hij : i + 1 = j) :
    δ R H hS i j hij = Comodule.Cohomology.δ
      (hS.map_of_exact (toComodule R H)) i j hij := (rfl)

omit hS in
variable {R H} in
/-- Connecting maps are natural in morphisms of short exact coefficient sequences. -/
theorem δ_naturality {S₁ S₂ : ShortComplex (PointRepresentationCat.{u, v, v} R H)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (f : S₁ ⟶ S₂)
    (i j : ℕ) (hij : i + 1 = j) :
    δ R H hS₁ i j hij ≫ (cohomologyFunctor R H j).map f.τ₁ =
      (cohomologyFunctor R H i).map f.τ₃ ≫ δ R H hS₂ i j hij := by
  exact HomologicalComplex.HomologySequence.δ_naturality
    ((cochainComplexFunctor R H).mapShortComplex.map f)
    (map_cochainComplexFunctor_shortExact R H hS₁)
    (map_cochainComplexFunctor_shortExact R H hS₂) i j hij

end LongExactSequence

end TauCeti.PointRepresentationCat
