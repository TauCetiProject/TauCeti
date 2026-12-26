/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# The abelian category of finite comodules

Finitely generated comodules over a flat coalgebra over a Noetherian commutative ring form
an abelian category. Their kernels and cokernels are computed in the category of all comodules.
In particular, finite-dimensional comodules over a field form an abelian category, with an
exact forgetful functor to vector spaces. Hence epimorphisms and monomorphisms of finite
comodules are surjective and injective (`TauCeti.FGComoduleCat.surjective_of_epi`,
`TauCeti.FGComoduleCat.injective_of_mono`). For coordinate Hopf algebras this supplies the
abelian and exact structures of the Tannakian representation category.

The full-subcategory argument shows that finite generation is closed under kernels and
cokernels; closure under finite products is in
`TauCeti.Algebra.Coalgebra.Comodule.Finite.Product`. Mathlib's `ObjectProperty`
abelian-subcategory instance then makes finite comodules abelian, and
`CategoryTheory.ObjectProperty.preservesFiniteLimits_ι` and
`CategoryTheory.ObjectProperty.preservesFiniteColimits_ι` make their inclusion into all comodules
exact.

## Main results

* `TauCeti.FGComoduleCat.exact_iff_function_exact`: a short complex of finite comodules is exact
  exactly when its underlying linear maps are exact.
* `TauCeti.FGComoduleCat.shortExact_iff`: a short complex of finite comodules is short exact exactly
  when its underlying linear maps form a short exact sequence.
* `TauCeti.FGComoduleCat.isZero_iff_subsingleton`: the zero objects are the trivial modules.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u v w

variable {R : Type u} [CommRing R]
variable {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

noncomputable section

namespace ComoduleCat

/-- Cokernels of morphisms between finite comodules are finite. -/
instance isFG_isClosedUnderCokernels :
    (isFG.{u, v, w} R C).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, s, hs, _, hN⟩
    let : Module.Finite R _ := hN
    exact Module.Finite.equiv (isoToLinearEquiv (R := R) (C := C)
      ((cokernelIsoRangeQuotient f).symm ≪≫ colimit.isoColimitCocone ⟨s, hs⟩))

variable [IsNoetherianRing R] [Module.Flat R C]

/-- Kernels of morphisms between finite comodules are finite over a Noetherian base. -/
instance isFG_isClosedUnderKernels :
    (isFG.{u, v, w} R C).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, s, hs, hM, _⟩
    let : Module.Finite R _ := hM
    have : Module.Finite R f.ker := f.ker.finite
    exact Module.Finite.equiv (isoToLinearEquiv (R := R) (C := C)
      ((kernelIsoKer f).symm ≪≫ limit.isoLimitCone ⟨s, hs⟩))

end ComoduleCat

namespace FGComoduleCat

variable [IsNoetherianRing R] [Module.Flat R C]

/-- The underlying-module functor on finite comodules preserves finite limits. -/
instance : PreservesFiniteLimits
    (forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)) :=
  inferInstanceAs (PreservesFiniteLimits
    (incl ⋙ forget₂ (ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)))

omit [IsNoetherianRing R] [Module.Flat R C] in
/-- The underlying-module functor on finite comodules preserves finite colimits. -/
instance : PreservesFiniteColimits
    (forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)) :=
  inferInstanceAs (PreservesFiniteColimits
    (incl ⋙ forget₂ (ComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)))

/-- A morphism of finite comodules whose underlying function is an isomorphism is an isomorphism. -/
instance forget_reflectsIsomorphisms {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C]
    [Module R C] [Coalgebra R C] :
    (forget (FGComoduleCat.{u, v, w} R C)).ReflectsIsomorphisms :=
  -- The forgetful functor factors through the inclusion into all comodules, by definition.
  inferInstanceAs (incl ⋙ forget (ComoduleCat.{u, v, w} R C)).ReflectsIsomorphisms

/-- The underlying-module functor on finite comodules reflects finite limits. -/
instance : ReflectsFiniteLimits (forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)) where
  reflects _ _ _ := reflectsLimitsOfShape_of_reflectsIsomorphisms

omit [IsNoetherianRing R] [Module.Flat R C] in
/-- The underlying-module functor on finite comodules reflects finite colimits. -/
instance : ReflectsFiniteColimits (forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)) := by
  have : HasCoequalizers (FGComoduleCat.{u, v, w} R C) :=
    Preadditive.hasCoequalizers_of_hasCokernels
  have : HasFiniteColimits (FGComoduleCat.{u, v, w} R C) :=
    hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
  exact { reflects _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms }

omit [IsNoetherianRing R] [Module.Flat R C] in
/-- An epimorphism of finite comodules is surjective. -/
theorem surjective_of_epi {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) [Epi f] :
    Function.Surjective f :=
  (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).map f))

/-- A monomorphism of finite comodules over a flat coalgebra over a Noetherian ring is
injective. -/
theorem injective_of_mono {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) [Mono f] :
    Function.Injective f :=
  (ModuleCat.mono_iff_injective _).1
    (inferInstance : Mono ((forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).map f))

/-- A short complex of finite comodules over a flat coalgebra over a Noetherian ring is exact
exactly when its underlying linear maps are exact. -/
theorem exact_iff_function_exact (S : ShortComplex (FGComoduleCat.{u, v, w} R C)) :
    S.Exact ↔ Function.Exact S.f S.g :=
  (S.exact_map_iff_of_faithful (forget₂ _ (ModuleCat.{w} R))).symm.trans
    -- The forgetful functor to modules does not change the underlying functions, by definition.
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _)

/-- A short complex of finite comodules over a flat coalgebra over a Noetherian ring is short exact
exactly when its underlying linear maps form a short exact sequence. -/
theorem shortExact_iff (S : ShortComplex (FGComoduleCat.{u, v, w} R C)) :
    S.ShortExact ↔
      Function.Injective S.f ∧ Function.Exact S.f S.g ∧ Function.Surjective S.g := by
  rw [← exact_iff_function_exact]
  refine ⟨fun h ↦ ?_, fun ⟨hf, h, hg⟩ ↦ .mk' h (ConcreteCategory.mono_of_injective _ hf)
    (ConcreteCategory.epi_of_surjective _ hg)⟩
  have := h.mono_f
  have := h.epi_g
  exact ⟨injective_of_mono S.f, h.exact, surjective_of_epi S.g⟩

/-- The zero objects among the finite comodules are those whose underlying module is trivial. -/
theorem isZero_iff_subsingleton {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C]
    [Module R C] [Coalgebra R C] {M : FGComoduleCat.{u, v, w} R C} :
    IsZero M ↔ Subsingleton M := by
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 fun m ↦ ?_, fun _ ↦
    ⟨fun N ↦ ⟨⟨⟨0⟩, fun f ↦ ConcreteCategory.hom_ext _ _ fun m ↦ ?_⟩⟩,
      fun N ↦ ⟨⟨⟨0⟩, fun f ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _⟩⟩⟩⟩
  · simpa using ConcreteCategory.congr_hom (h.eq_of_src (𝟙 M) 0) m
  · rw [Subsingleton.elim m 0, map_zero, map_zero]

end FGComoduleCat

end

end TauCeti
