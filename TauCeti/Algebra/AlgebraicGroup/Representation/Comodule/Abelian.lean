/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import Mathlib.CategoryTheory.Abelian.Transfer

import all TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Equivalence

/-!
# Exact sequences of natural point representations

Natural representations of an affine group with flat coordinate Hopf algebra form an abelian
category. The equivalence with comodules preserves and reflects exact sequences. In particular,
exactness can be tested on the underlying linear maps, without finite-generation or flatness
conditions on the coefficient modules. This supplies the coefficient sequences used in rational
cohomology.

The abelian structure is transported using Mathlib's `abelianOfEquivalence` from the existing
abelian category of comodules over a flat coalgebra.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.PointRepresentationCat

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
  [Module.Flat R H]

/-- Natural point representations of a flat affine group admit finite limits. -/
instance : HasFiniteLimits (PointRepresentationCat.{u, v, w} R H) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (toComodule R H)⟩

/-- Natural point representations of a flat affine group form an abelian category. -/
instance : Abelian (PointRepresentationCat.{u, v, w} R H) :=
  abelianOfEquivalence (toComodule R H)

/-- A sequence of natural point representations is exact exactly when its underlying linear
maps are exact. -/
theorem _root_.CategoryTheory.ShortComplex.pointRepresentationCat_exact_iff_function_exact
    (S : ShortComplex (PointRepresentationCat.{u, v, w} R H)) :
    S.Exact ↔ Function.Exact S.f S.g := by
  rw [← S.exact_map_iff_of_faithful (toComodule R H),
    ShortComplex.comoduleCat_exact_iff_function_exact]
  -- The comodule functor retains the carrier and linear map; the coercions of its
  -- morphisms and of the module forgetful functor therefore evaluate to the original map.
  rfl

/-- An equivariant map is a monomorphism exactly when it is injective on vectors. -/
theorem mono_iff_injective {V W : PointRepresentationCat.{u, v, w} R H} (f : V ⟶ W) :
    Mono f ↔ Function.Injective f := by
  rw [← (toComodule R H).mono_map_iff_mono,
    ← (forget₂ (ComoduleCat.{u, v, w} R H) (ModuleCat.{w} R)).mono_map_iff_mono,
    ModuleCat.mono_iff_injective]
  -- The comodule functor retains the carrier and linear map; the coercions of its
  -- morphisms and of the module forgetful functor therefore evaluate to the original map.
  rfl

omit [Module.Flat R H] in
/-- An equivariant map is an epimorphism exactly when it is surjective on vectors. -/
theorem epi_iff_surjective {V W : PointRepresentationCat.{u, v, w} R H} (f : V ⟶ W) :
    Epi f ↔ Function.Surjective f := by
  rw [← (toComodule R H).epi_map_iff_epi,
    ← (forget₂ (ComoduleCat.{u, v, w} R H) (ModuleCat.{w} R)).epi_map_iff_epi,
    ModuleCat.epi_iff_surjective]
  -- The comodule functor retains the carrier and linear map; the coercions of its
  -- morphisms and of the module forgetful functor therefore evaluate to the original map.
  rfl

/-- A coefficient sequence is short exact exactly when its linear maps are exact, injective
at the first term, and surjective at the last term. -/
theorem _root_.CategoryTheory.ShortComplex.pointRepresentationCat_shortExact_iff
    (S : ShortComplex (PointRepresentationCat.{u, v, w} R H)) :
    S.ShortExact ↔ Function.Exact S.f S.g ∧ Function.Injective S.f ∧
      Function.Surjective S.g := by
  constructor
  · intro h
    exact ⟨S.pointRepresentationCat_exact_iff_function_exact.mp h.exact,
      (mono_iff_injective S.f).mp h.mono_f, (epi_iff_surjective S.g).mp h.epi_g⟩
  · rintro ⟨he, hi, hs⟩
    exact { exact := S.pointRepresentationCat_exact_iff_function_exact.mpr he
            mono_f := (mono_iff_injective S.f).mpr hi
            epi_g := (epi_iff_surjective S.g).mpr hs }

end TauCeti.PointRepresentationCat
