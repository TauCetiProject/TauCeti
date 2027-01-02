/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
import TauCeti.LinearAlgebra.LinearMap.BaseChange

/-!
# Exactness and faithfully flat descent properties of scalar extension

Scalar extension on linearized Frobenius modules preserves finite colimits. It also preserves
finite limits when the module scalar-extension functors along both Frobenius endomorphisms and
the ring map do. For example, this holds when the endomorphisms are automorphisms and the ring
map is flat. Faithful flatness gives faithfulness and reflection of isomorphisms, and with the
finite-limit assumptions on the Frobenius endomorphisms it gives preservation and reflection of
short exact sequences. For a projective quotient carrier the underlying module sequence
splits, so extension along any commuting ring map preserves that short exact sequence.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti.FrobeniusModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : f.comp σ = τ.comp f)

/-- Scalar extension of linearized Frobenius modules is additive. -/
instance additive_extendScalars : (extendScalars f h).Additive where
  map_add {_ _} φ ψ := hom_ext <| by
    simp only [extendScalars_map_hom_f, add_hom_f]
    exact Functor.map_add (ModuleCat.extendScalars f)

/-- Scalar extension restricted to finite projective modules is additive. -/
instance additive_extendScalarsFiniteProjective (f : R →+* S) (hf : f.comp σ = τ.comp f) :
    (extendScalarsFiniteProjective f hf).Additive :=
  Functor.instAdditiveFullSubcategoryLift ((isFiniteProjective σ).ι ⋙ extendScalars f hf)
    (isFiniteProjective τ) (fun M ↦ isFiniteProjective_extendScalars f hf M.obj M.property)

/-- Scalar extension of linearized Frobenius modules preserves finite colimits. -/
noncomputable instance preservesFiniteColimits_extendScalars :
    PreservesFiniteColimits (extendScalars f h) := by
  have : PreservesFiniteColimits (extendScalars f h ⋙ forget τ) :=
    preservesFiniteColimits_of_natIso (extendScalarsCompForgetIso f h).symm
  exact preservesFiniteColimits_of_reflects_of_preserves (extendScalars f h) (forget τ)

/-- Scalar extension on linearized Frobenius modules preserves finite limits when the module
scalar-extension functors along `σ`, `τ`, and `f` preserve finite limits. -/
noncomputable instance preservesFiniteLimits_extendScalars
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f)] :
    PreservesFiniteLimits (extendScalars f h) := by
  have : PreservesFiniteLimits (extendScalars f h ⋙ forget τ) :=
    preservesFiniteLimits_of_natIso (extendScalarsCompForgetIso f h).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (extendScalars f h) (forget τ)

/-- Scalar extension along a faithfully flat ring map reflects isomorphisms on linearized
Frobenius modules. -/
theorem reflectsIsomorphisms_extendScalars_of_faithfullyFlat (hf : f.FaithfullyFlat) :
    (extendScalars f h).ReflectsIsomorphisms := by
  have := ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hf
  have : (extendScalars f h ⋙ forget τ).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (extendScalarsCompForgetIso f h).symm
  exact reflectsIsomorphisms_of_comp (extendScalars f h) (forget τ)

/-- Scalar extension along a faithfully flat ring map is faithful on linearized Frobenius
modules. -/
theorem faithful_extendScalars_of_faithfullyFlat (hf : f.FaithfullyFlat) :
    (extendScalars f h).Faithful where
  map_injective {M N} φ ψ hφψ := by
    algebraize [f]
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.baseChange_injective (A := S)
    have h' : (ModuleCat.extendScalars f).map φ.hom.f =
        (ModuleCat.extendScalars f).map ψ.hom.f := by
      rw [← extendScalars_map_hom_f f h φ, ← extendScalars_map_hom_f f h ψ]
      exact congrArg (fun u ↦ u.hom.f) hφψ
    have hbc := congrArg (· ≫ (ModuleCat.extendScalarsAlgebraMapIso (S := S) N.carrier).hom) h'
    dsimp only at hbc
    -- `algebraize [f]` gives `algebraMap R S` definitionally equal to `f` via `f.toAlgebra`.
    change (ModuleCat.extendScalars (algebraMap R S)).map φ.hom.f ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := S) N.carrier).hom =
      (ModuleCat.extendScalars (algebraMap R S)).map ψ.hom.f ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := S) N.carrier).hom at hbc
    rw [ModuleCat.extendScalarsAlgebraMapIso_hom_naturality,
      ModuleCat.extendScalarsAlgebraMapIso_hom_naturality, cancel_epi] at hbc
    simpa only [ModuleCat.hom_ofHom] using congrArg ModuleCat.Hom.hom hbc

/-- Scalar extension along a faithfully flat ring map preserves and reflects short exact
sequences of linearized Frobenius modules when module scalar extension along `σ` and `τ`
preserves finite limits. -/
theorem shortExact_map_extendScalars_iff
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]
    (hf : f.FaithfullyFlat) (S : ShortComplex (FrobeniusModuleCat σ)) :
    (S.map (extendScalars f h)).ShortExact ↔ S.ShortExact := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} f) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf.flat
  have : (extendScalars f h).Faithful := faithful_extendScalars_of_faithfullyFlat f h hf
  exact CategoryTheory.ShortExact.shortExact_map_iff (extendScalars f h)

/-- Scalar extension along any ring map commuting with the endomorphisms preserves short exactness
on underlying modules when the quotient term is projective, because the sequence of underlying
modules splits. No flatness is needed. -/
theorem shortExact_map_extendScalars_map_forget_of_projective
    {T : ShortComplex (FrobeniusModuleCat σ)} (hT : (T.map (forget σ)).ShortExact)
    [hP : Module.Projective R T.X₃.carrier] :
    ((T.map (extendScalars f h)).map (forget τ)).ShortExact := by
  -- The functor `forget σ` sends `T.X₃` to `T.X₃.carrier`, by definition.
  have : Module.Projective R (T.map (forget σ)).X₃ := hP
  let e : (T.map (extendScalars f h)).map (forget τ) ≅
      (T.map (forget σ)).map (ModuleCat.extendScalars f) :=
    T.mapNatIso (extendScalarsCompForgetIso f h)
  exact ((hT.splittingOfProjective.map (ModuleCat.extendScalars f)).ofIso e.symm).shortExact

/-- Scalar extension preserves a short exact sequence of linearized Frobenius modules whose
quotient term is projective over the base ring, because the underlying module sequence splits. -/
theorem shortExact_map_extendScalars_of_projective
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} τ)]
    {S₀ : ShortComplex (FrobeniusModuleCat σ)} (hS : S₀.ShortExact)
    [Module.Projective R S₀.X₃.carrier] :
    (S₀.map (extendScalars f h)).ShortExact :=
  (CategoryTheory.ShortExact.shortExact_map_iff (forget τ)).mp <|
    shortExact_map_extendScalars_map_forget_of_projective f h
      ((CategoryTheory.ShortExact.shortExact_map_iff (forget σ)).mpr hS)

/-- Scalar extension along any ring map commuting with the endomorphisms preserves the short exact
sequences of finite projective linearized modules, since these split on underlying modules. No
flatness is needed, so short exactness is stated for the underlying modules. -/
theorem shortExact_map_extendScalarsFiniteProjective_map_ι_forget
    {T : ShortComplex (isFiniteProjective σ).FullSubcategory}
    (hT : (T.map ((isFiniteProjective σ).ι ⋙ forget σ)).ShortExact) :
    ((T.map (extendScalarsFiniteProjective f h)).map
      ((isFiniteProjective τ).ι ⋙ forget τ)).ShortExact := by
  -- By definition, the inclusion `ι` keeps the objects, and `T.map (ι ⋙ forget σ)` is
  -- `(T.map ι).map (forget σ)`. The restricted functor also is `extendScalars f h` on objects.
  have : Module.Projective R (T.map (isFiniteProjective σ).ι).X₃.carrier :=
    (isFiniteProjective_iff.mp T.X₃.property).2
  exact shortExact_map_extendScalars_map_forget_of_projective f h
    (T := T.map (isFiniteProjective σ).ι) hT

end TauCeti.FrobeniusModuleCat

namespace TauCeti.FrobeniusModuleCat

variable {K L : Type u} [Field K] [CommRing L] [Nontrivial L] [Algebra K L]
  {σ : K →+* K} {τ : L →+* L}
  {h : (algebraMap K L).comp σ = τ.comp (algebraMap K L)} in
/-- Extending scalars from a field to a nontrivial algebra is faithful on difference modules. -/
instance : (extendScalars (algebraMap K L) h).Faithful :=
  faithful_extendScalars_of_faithfullyFlat (algebraMap K L) h
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

variable {K L : Type u} [Field K] [CommRing L] [Nontrivial L] [Algebra K L]
  {σ : K →+* K} {τ : L →+* L}
  {h : (algebraMap K L).comp σ = τ.comp (algebraMap K L)} in
/-- Extending scalars from a field to a nontrivial algebra reflects isomorphisms. -/
instance : (extendScalars (algebraMap K L) h).ReflectsIsomorphisms :=
  reflectsIsomorphisms_extendScalars_of_faithfullyFlat (algebraMap K L) h
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

end TauCeti.FrobeniusModuleCat
