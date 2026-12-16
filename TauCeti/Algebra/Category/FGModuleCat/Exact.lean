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

/-- If the composite of two morphisms of finitely generated modules is zero, then
the second morphism sends every value of the first to zero. -/
private lemma apply_eq_zero_of_comp_eq_zero {X Y Z : FGModuleCat.{v} R}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0) (a : X) : g (f a) = 0 := by
  have h2 : (f ≫ g) a = 0 := by
    rw [h]
    -- The zero morphism applies definitionally as the zero function.
    rfl
  rwa [CategoryTheory.comp_apply] at h2

/-- A complex of finitely generated modules whose image in all modules is short
exact is short exact: the kernel and cokernel universal properties in all modules,
given by short exactness of the image, are reflected along the fully faithful
inclusion `(ModuleCat.isFG R).ι`, giving `C.X₁` as the kernel of `C.g` and `C.X₃`
as the cokernel of `C.f`; the induced maps `f'` and `g'` are then identities, so
the homology is zero on both sides. -/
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
    have hex : Function.Exact (C.map (ModuleCat.isFG R).ι).f
        (C.map (ModuleCat.isFG R).ι).g := by
      intro x
      constructor
      · intro hx
        -- Definitional crossing: `hx`
        -- is about the mapped complex, whose `g` applies as `C.g` itself.
        have hx0 : C.g x = 0 := hx
        have := hC.exact.hasHomology
        let A : FGModuleCat.{v} R := FGModuleCat.of R (↥(Submodule.span R {x}))
        have : Module.Finite R (↥(Submodule.span R {x})) :=
          Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton x)
        let incl : A ⟶ C.X₂ := FGModuleCat.ofHom (Submodule.span R {x}).subtype
        have hcomp : incl ≫ C.g = 0 :=
          (FGModuleCat.span_singleton_subtype_comp_eq_zero_iff C.X₂ x C.g).2 hx0
        let cyc := C.liftCycles incl hcomp
        have : Epi C.toCycles := hC.exact.epi_toCycles
        have hsurj : Function.Surjective C.toCycles :=
          (ModuleCat.epi_iff_surjective _).1
            ((forget₂ (FGModuleCat R) (ModuleCat R)).map_epi C.toCycles)
        obtain ⟨y, hy⟩ := hsurj (cyc ⟨x, Submodule.mem_span_singleton_self x⟩)
        refine ⟨y, ?_⟩
        have h2 : C.iCycles (cyc ⟨x, Submodule.mem_span_singleton_self x⟩) = x := by
          rw [← CategoryTheory.comp_apply, C.liftCycles_i]
          -- `incl` is the subtype inclusion: it applies definitionally as the value.
          rfl
        have h1 : C.f y = C.iCycles (cyc ⟨x, Submodule.mem_span_singleton_self x⟩) := by
          have h3 : (C.toCycles ≫ C.iCycles) y = C.f y := by rw [C.toCycles_i]
          rw [CategoryTheory.comp_apply, hy] at h3
          exact h3.symm
        -- Definitional crossing: the mapped complex's `f` applies as `C.f`.
        change C.f y = x
        rw [h1, h2]
      · rintro ⟨y, rfl⟩
        -- Definitional crossing: the mapped complex's `g` applies as `C.g`.
        change C.g (C.f y) = 0
        exact apply_eq_zero_of_comp_eq_zero (R := R) C.zero y
    have : Mono C.f := hC.mono_f
    have : Epi C.g := hC.epi_g
    have hsurj : Function.Surjective C.g := (ModuleCat.epi_iff_surjective _).1
      ((forget₂ (FGModuleCat R) (ModuleCat R)).map_epi C.g)
    exact ModuleCat.shortComplex_shortExact _ hex
      (FGModuleCat.injective_of_mono C.f) hsurj

end TauCeti
