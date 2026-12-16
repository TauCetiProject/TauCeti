/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Zero
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Abelian

/-!
# Exactness for finitely generated modules

Over any ring `R`, the middle term of a short exact sequence of `R`-modules with finitely
generated ends is finitely generated. Equivalently, `ModuleCat.isFG R` is closed under extensions
for the canonical exact structure of the abelian category `ModuleCat R`, which gives the instance
of Mathlib's `CategoryTheory.ObjectProperty.IsClosedUnderExtensions` for `ModuleCat.isFG R`.
Short exactness of a complex of finitely generated modules is moreover detected in all
modules: the complex is short exact if and only if its image under the inclusion into
`ModuleCat R` is.

## Main statements

* `TauCeti.isExtensionClosed_finiteModules`: `ModuleCat.isFG R` is extension closed.
* `TauCeti.shortExact_map_isFG_ι_iff`: over any ring, a short complex of
  finitely generated modules is short exact if and only if its image in all modules is.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v

variable (R : Type u) [Ring R]

/-- **The finitely generated modules are extension closed**: the middle term of a short exact
sequence with finitely generated ends is finitely generated. -/
theorem isExtensionClosed_finiteModules :
    (ExactStructure.abelian (ModuleCat.{v} R)).IsExtensionClosed (ModuleCat.isFG R) where
  prop_X₂ {S} hS h₁ h₃ := by
    rw [ExactStructure.abelian_conflation] at hS
    have : Module.Finite R S.X₁ := (ModuleCat.isFG_iff S.X₁).mp h₁
    have : Module.Finite R S.X₃ := (ModuleCat.isFG_iff S.X₃).mp h₃
    exact (ModuleCat.isFG_iff S.X₂).mpr <|
      Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)
      hS.moduleCat_surjective_g

instance : (ModuleCat.isFG.{v} R).IsClosedUnderExtensions :=
  (ExactStructure.isExtensionClosed_abelian_iff _).1 (isExtensionClosed_finiteModules R)

/-- A complex of finitely generated modules whose image in all modules is short
exact is short exact. -/
private lemma shortExact_of_map_shortExact
    {C : ShortComplex (FGModuleCat.{v} R)}
    (h : (C.map (ModuleCat.isFG R).ι).ShortExact) : C.ShortExact := by
  have hi : IsLimit (KernelFork.ofι C.f C.zero) :=
    isLimitOfReflects (ModuleCat.isFG R).ι
      ((isLimitMapConeForkEquiv' _ C.zero).symm h.fIsKernel)
  have hp : IsColimit (CokernelCofork.ofπ C.g C.zero) :=
    isColimitOfReflects (ModuleCat.isFG R).ι
      ((isColimitMapCoconeCoforkEquiv' _ C.zero).symm h.gIsCokernel)
  have hf' : hi.lift (KernelFork.ofι C.f C.zero) = 𝟙 C.X₁ := by
    apply Fork.IsLimit.hom_ext hi; simp
  have hg' : hp.desc (CokernelCofork.ofπ C.g C.zero) = 𝟙 C.X₃ := by
    apply Cofork.IsColimit.hom_ext hp; simp
  have hz : IsZero (FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))) :=
    (FGModuleCat.isZero_iff_subsingleton
      (M := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂)))).mpr inferInstance
  let leftData : C.LeftHomologyData :=
    { K := C.X₁
      H := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))
      i := C.f
      π := 0
      wi := C.zero
      hi := hi
      wπ := comp_zero
      hπ := CokernelCofork.IsColimit.ofEpiOfIsZero _
        (hf' ▸ (inferInstance : Epi (𝟙 C.X₁))) hz }
  let rightData : C.RightHomologyData :=
    { Q := C.X₃
      H := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))
      p := C.g
      ι := 0
      wp := C.zero
      hp := hp
      wι := zero_comp
      hι := KernelFork.IsLimit.ofMonoOfIsZero _
        (hg' ▸ (inferInstance : Mono (𝟙 C.X₃))) hz }
  let homData : C.HomologyData :=
    { left := leftData
      right := rightData
      iso := Iso.refl _ }
  exact {
    exact := ⟨⟨homData, hz⟩⟩
    mono_f := ConcreteCategory.mono_of_injective C.f h.moduleCat_injective_f
    epi_g := ConcreteCategory.epi_of_surjective C.g h.moduleCat_surjective_g }

/-- **Short exactness of a complex of finitely generated modules is detected in all
modules**: over any ring, a short complex of finitely generated modules is short
exact if and only if its image under the inclusion into all modules is short exact. -/
theorem shortExact_map_isFG_ι_iff {C : ShortComplex (FGModuleCat.{v} R)} :
    (C.map (ModuleCat.isFG R).ι).ShortExact ↔ C.ShortExact := by
  constructor
  · intro h
    exact shortExact_of_map_shortExact (R := R) h
  · intro hC
    have : Mono C.f := hC.mono_f
    have : Epi C.g := hC.epi_g
    have : Balanced (FGModuleCat.{v} R) := by
      refine ⟨fun {X Y} f _ _ => ?_⟩
      have : Mono ((forget₂ (FGModuleCat R) (ModuleCat R)).map f) :=
        ConcreteCategory.mono_of_injective _ (FGModuleCat.injective_of_mono f)
      have : Epi ((forget₂ (FGModuleCat R) (ModuleCat R)).map f) :=
        ConcreteCategory.epi_of_surjective _
          ((ModuleCat.epi_iff_surjective _).1
            ((forget₂ (FGModuleCat R) (ModuleCat R)).map_epi f))
      have : IsIso ((forget₂ (FGModuleCat R) (ModuleCat R)).map f) :=
        isIso_of_mono_of_epi _
      exact isIso_of_reflects_iso f (forget₂ (FGModuleCat R) (ModuleCat R))
    -- Definitional crossings: `(ModuleCat.isFG R).ι` agrees definitionally with
    -- `forget₂ (FGModuleCat R) (ModuleCat R)`, so cokernel preservation for
    -- `forget₂` applies to the mapped complex `C.map (ModuleCat.isFG R).ι`; and
    -- `FGModuleCat.injective_of_mono C.f` and `(forget₂ _ _).map_epi C.g` are
    -- used where facts about the mapped complex's `f` and `g` are expected.
    exact ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _
        (CokernelCofork.mapIsColimit _ hC.gIsCokernel
          (forget₂ (FGModuleCat R) (ModuleCat R))))
      (ConcreteCategory.mono_of_injective _ (FGModuleCat.injective_of_mono C.f))
      ((forget₂ (FGModuleCat R) (ModuleCat R)).map_epi C.g)

end TauCeti
