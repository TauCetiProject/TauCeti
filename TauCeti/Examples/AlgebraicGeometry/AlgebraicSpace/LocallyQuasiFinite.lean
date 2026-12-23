/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.Jacobson.DimensionLEOne

/-!
# Examples for locally quasi-finite morphisms of algebraic spaces

Étale atlases are locally quasi-finite, and open immersions of schemes are, as monomorphisms locally
of finite type. The affine line over a field is of finite type and not locally quasi-finite. The
monomorphism `Spec ℚ ⟶ Spec ℤ` is locally quasi-finite in the sense of Mathlib, and not in the sense
of the Stacks Project, since it is not locally of finite type.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Spaces

universe u

-- An étale atlas of an algebraic space is locally quasi-finite.
example {F : SchemePresheaf.{u}} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) :
    LocallyQuasiFiniteSpace a :=
  -- Instance search does not recover this parent of the `IsMultiplicative` instance.
  have : MorphismProperty.ContainsIdentities @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  .of_etale (.of_etale ha.etale)

-- Monomorphisms of schemes locally of finite type are locally quasi-finite.
example {X Y : Scheme.{u}} (f : X ⟶ Y) [Mono f] [LocallyOfFiniteType f] :
    LocallyQuasiFiniteSpace (yoneda.map f) :=
  .of_mono (EtaleLocal.yoneda_map ‹_›)

-- The affine line over a field is not locally quasi-finite.
example (k : Type u) [Field k] : ¬ LocallyQuasiFiniteSpace (yoneda.map
    (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))) := by
  rw [LocallyQuasiFiniteSpace.yoneda_map_iff,
    HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite), CommRingCat.hom_ofHom,
    RingHom.quasiFinite_algebraMap, Algebra.QuasiFinite.iff_of_isArtinianRing]
  exact fun h ↦ Polynomial.not_finite h.2

-- The inclusion of the generic point of `Spec ℤ` is locally quasi-finite in the sense of Mathlib,
-- and is not locally quasi-finite as a morphism of algebraic spaces.
example : LocallyQuasiFinite (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) ∧
    ¬ LocallyQuasiFiniteSpace (yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))) := by
  rw [LocallyQuasiFiniteSpace.yoneda_map_iff,
    HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite),
    HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
    RingHom.quasiFinite_algebraMap, RingHom.finiteType_algebraMap]
  refine ⟨inferInstance, fun ⟨h, _⟩ ↦ Int.not_isField ?_⟩
  have : Module.Finite ℤ ℚ := finite_of_finite_type_of_isJacobsonRing ℤ ℚ
  exact isField_of_isIntegral_of_isField (algebraMap ℤ ℚ).injective_int (Field.toIsField ℚ)
