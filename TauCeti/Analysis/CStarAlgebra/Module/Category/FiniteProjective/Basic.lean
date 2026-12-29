/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs
public import TauCeti.Analysis.CStarAlgebra.Module.Category.Biproduct
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.FiniteProjective

/-!
# Finitely generated Hilbert C⋆-modules are finitely generated projective modules

Let `A` be a unital C⋆-algebra. Forgetting the norm and the inner product is an equivalence from the
category of finitely generated right Hilbert `A`-modules, with adjointable operators as morphisms,
to the category of finitely generated projective right `A`-modules, with all `A`-linear maps
(`TauCeti.HilbertModuleCat.toFiniteProjectiveModules`). Right `A`-modules are left modules over
`Aᵐᵒᵖ`:

* a finitely generated Hilbert C⋆-module has a finite Parseval frame, so it is projective;
* an `A`-linear map out of a finitely generated Hilbert C⋆-module is adjointable, so the functor is
  full;
* a finitely generated projective module is isomorphic to the range of a projection on some `Aⁿ`,
  so the functor is essentially surjective.

The Hilbert C⋆-module structure on a finitely generated projective module is not canonical, but any
two are unitarily isomorphic
(`TauCeti.HilbertModuleCat.exists_isUnitary_iff_nonempty_linearEquiv`). The equivalence identifies
the split Grothendieck group of finitely generated right Hilbert `A`-modules with the algebraic
`K₀(A)` (`TauCeti.HilbertModuleCat.kZeroEquiv`).

For example, for `A = C(X)` with `X` compact Hausdorff, the sections of a Hermitian vector bundle
over `X` form a finitely generated Hilbert C⋆-module, and forgetting its inner product is forgetting
the metric of the bundle.

## Main declarations

* `TauCeti.HilbertModuleCat.isFG A`: the finitely generated right Hilbert `A`-modules, as a
  property of objects.
* `TauCeti.HilbertModuleCat.forget₂_moduleCat_map_bijective`: module maps out of a finitely
  generated Hilbert C⋆-module are the same as adjointable operators.
* `TauCeti.HilbertModuleCat.toFiniteProjectiveModules A`: the forgetful functor to finitely
  generated projective modules, which is an equivalence of categories.
* `TauCeti.HilbertModuleCat.exists_isUnitary_iff_nonempty_linearEquiv`: finitely generated Hilbert
  C⋆-modules with isomorphic underlying modules are unitarily isomorphic.
* `TauCeti.HilbertModuleCat.kZeroEquiv A`: the split Grothendieck group of finitely generated right
  Hilbert `A`-modules is `K₀(A)`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 3.
* B. Blackadar, *K-Theory for Operator Algebras*, §4.6, for unitary uniqueness on projections.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped WithCStarModule

universe v u

namespace TauCeti.HilbertModuleCat

section IsFG

variable (A : Type u) [SeminormedRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A]

/-- The right Hilbert C⋆-modules over a unital coefficient ring `A` whose underlying right
`A`-module is finitely generated. -/
def isFG : ObjectProperty (HilbertModuleCat.{v} Aᵐᵒᵖ) :=
  (ModuleCat.isFG Aᵐᵒᵖ).inverseImage (forget₂ (HilbertModuleCat.{v} Aᵐᵒᵖ) (ModuleCat.{v} Aᵐᵒᵖ))

variable {A}

/-- A right Hilbert C⋆-module belongs to `TauCeti.HilbertModuleCat.isFG` exactly when it is finitely
generated as an algebraic module. -/
@[simp]
theorem isFG_iff {X : HilbertModuleCat.{v} Aᵐᵒᵖ} : isFG A X ↔ Module.Finite Aᵐᵒᵖ X :=
  ModuleCat.isFG_iff _

/-- The objects of the full subcategory are finitely generated. -/
instance (X : (isFG.{v} A).FullSubcategory) : Module.Finite Aᵐᵒᵖ X.obj :=
  isFG_iff.1 X.property

instance : (isFG.{v} A).IsClosedUnderIsomorphisms := by
  unfold isFG
  infer_instance

end IsFG

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

instance : (isFG.{v} A).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := HilbertModuleCat.{v} Aᵐᵒᵖ)
    have := (isZero_iff_subsingleton Z).1 hZ
    exact ⟨Z, hZ, isFG_iff.2 inferInstance⟩

instance : (isFG.{v} A).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun X Y hX hY ↦
    have : PreservesBinaryBiproducts (forget₂ (HilbertModuleCat.{v} Aᵐᵒᵖ) (ModuleCat.{v} Aᵐᵒᵖ)) :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    (ModuleCat.isFG Aᵐᵒᵖ).prop_of_iso
      ((forget₂ (HilbertModuleCat.{v} Aᵐᵒᵖ) (ModuleCat.{v} Aᵐᵒᵖ)).mapBiprod X Y).symm
      ((ModuleCat.isFG Aᵐᵒᵖ).prop_biprod_of_isClosedUnderBinaryProducts hX hY)

/-- The module underlying a finitely generated Hilbert C⋆-module is projective: a finite Parseval
frame splits a map from a free module onto it. -/
instance (X : (isFG.{v} A).FullSubcategory) : Module.Projective Aᵐᵒᵖ X.obj :=
  (AdjointableMap.exists_isParsevalFrame_iff_finite_projective.1
    AdjointableMap.exists_isParsevalFrame_of_finite).2

/-- **Module maps out of a finitely generated Hilbert C⋆-module are adjointable.** For `X` finitely
generated and `Y` arbitrary, the forgetful functor identifies the morphisms `X ⟶ Y` with the
`A`-linear maps. -/
theorem forget₂_moduleCat_map_bijective (X Y : HilbertModuleCat.{v} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ X] :
    Function.Bijective
      ((forget₂ (HilbertModuleCat.{v} Aᵐᵒᵖ) (ModuleCat.{v} Aᵐᵒᵖ)).map (X := X) (Y := Y)) :=
  ⟨(forget₂ _ _).map_injective, fun f ↦
    ⟨ofHom (LinearMap.toAdjointableMap (E := X) (F := Y) f.hom), ModuleCat.hom_ext <| by simp⟩⟩

/-- **Independence of the metric.** A finitely generated Hilbert C⋆-module is unitarily isomorphic
to any other Hilbert C⋆-module whose underlying module is isomorphic to its own. -/
theorem exists_isUnitary_iff_nonempty_linearEquiv {X Y : HilbertModuleCat.{v} Aᵐᵒᵖ}
    [Module.Finite Aᵐᵒᵖ X] : (∃ U : X ⟶ Y, IsUnitary U) ↔ Nonempty (X ≃ₗ[Aᵐᵒᵖ] Y) := by
  rw [← CStarModuleUnitary.nonempty_iff_nonempty_linearEquiv,
    ← unitaryEquivCStarModuleUnitary.nonempty_congr, nonempty_subtype]

variable (A) in
/-- The forgetful functor from finitely generated right Hilbert `A`-modules and adjointable
operators to finitely generated projective right `A`-modules and linear maps. It is an equivalence
of categories. It is exposed so that the module underlying an object of the source is available as
an object of the target by definition. -/
@[expose]
def toFiniteProjectiveModules :
    (isFG.{u} A).FullSubcategory ⥤ (finiteProjectiveModules Aᵐᵒᵖ).FullSubcategory :=
  (finiteProjectiveModules Aᵐᵒᵖ).lift
    ((isFG A).ι ⋙ forget₂ (HilbertModuleCat.{u} Aᵐᵒᵖ) (ModuleCat.{u} Aᵐᵒᵖ))
    fun X ↦ finiteProjectiveModules_iff.2
      ⟨inferInstanceAs (Module.Finite Aᵐᵒᵖ X.obj), inferInstanceAs (Module.Projective Aᵐᵒᵖ X.obj)⟩

@[simp]
theorem toFiniteProjectiveModules_obj_obj (X : (isFG.{u} A).FullSubcategory) :
    ((toFiniteProjectiveModules A).obj X).obj = ModuleCat.of Aᵐᵒᵖ X.obj :=
  (rfl)

@[simp]
theorem toFiniteProjectiveModules_map_hom_hom {X Y : (isFG.{u} A).FullSubcategory} (f : X ⟶ Y) :
    ((toFiniteProjectiveModules A).map f).hom.hom = f.hom.hom.toCoeffLinearMap :=
  (rfl)

instance : (toFiniteProjectiveModules A).Additive := by
  unfold toFiniteProjectiveModules
  infer_instance

instance : (toFiniteProjectiveModules A).Faithful := by
  unfold toFiniteProjectiveModules
  infer_instance

/-- Every module map between finitely generated Hilbert C⋆-modules is adjointable. -/
instance : (toFiniteProjectiveModules A).Full where
  map_surjective {X Y} f := by
    obtain ⟨g, hg⟩ := (forget₂_moduleCat_map_bijective X.obj Y.obj).2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩

/-- Every finitely generated projective module carries a Hilbert C⋆-module structure, that of the
range of a projection on some `Aⁿ`. -/
instance : (toFiniteProjectiveModules A).EssSurj where
  mem_essImage P := by
    obtain ⟨n, p, hp, ⟨e⟩⟩ :=
      AdjointableMap.exists_isStarProjection_nonempty_linearEquiv Aᵐᵒᵖ P.obj
    have := AdjointableMap.completeSpace_rangeSubmodule_of_isIdempotentElem hp.isIdempotentElem
    exact ⟨⟨of Aᵐᵒᵖ p.rangeSubmodule, isFG_iff.2 (.equiv e)⟩,
      ⟨ObjectProperty.isoMk _ e.symm.toModuleIso⟩⟩

/-- **Finitely generated Hilbert C⋆-modules are finitely generated projective modules**: forgetting
the norm and the inner product is an equivalence of categories. -/
instance : (toFiniteProjectiveModules A).IsEquivalence where

instance : HasFiniteBiproducts (isFG.{v} A).FullSubcategory :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := (isFG.{v} A).FullSubcategory)
  .of_hasFiniteProducts

instance : EssentiallySmall.{u} (isFG.{u} A).FullSubcategory :=
  essentiallySmall_congr (toFiniteProjectiveModules A).asEquivalence |>.2 inferInstance

/-! ### Comparison of Grothendieck groups -/

variable (A) in
/-- **`K₀` from Hilbert C⋆-modules.** The split Grothendieck group of finitely generated right
Hilbert `A`-modules is the algebraic `K₀(A)`, by sending the class of a Hilbert C⋆-module to the
class of its underlying module. -/
def kZeroEquiv : SplitK0.{u} (isFG.{u} A).FullSubcategory ≃+ KZero A :=
  SplitK0.mapEquiv (toFiniteProjectiveModules A).asEquivalence

@[simp]
theorem kZeroEquiv_of (X : (isFG.{u} A).FullSubcategory) :
    kZeroEquiv A (SplitK0.of.{u} X) = SplitK0.of.{u} ((toFiniteProjectiveModules A).obj X) :=
  SplitK0.mapEquiv_of _ X

@[simp]
theorem kZeroEquiv_symm_of (X : (isFG.{u} A).FullSubcategory) :
    (kZeroEquiv A).symm (SplitK0.of.{u} ((toFiniteProjectiveModules A).obj X)) =
      SplitK0.of.{u} X := by
  rw [AddEquiv.symm_apply_eq, kZeroEquiv_of]

end TauCeti.HilbertModuleCat
