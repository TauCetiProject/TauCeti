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
category of finitely generated Hilbert C⋆-modules over `A`, with adjointable operators as morphisms,
to the category of finitely generated projective `A`-modules, with all `A`-linear maps
(`TauCeti.HilbertModuleCat.toFiniteProjectiveModules`):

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

* `TauCeti.HilbertModuleCat.finiteModules A`: the finitely generated Hilbert C⋆-modules over `A`,
  as a property of objects.
* `TauCeti.HilbertModuleCat.bijective_forget₂_moduleCat_map`: module maps out of a finitely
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

section FiniteModules

variable (A : Type u) [Ring A] [StarRing A] [Module ℂ A] [StarModule ℂ A] [PartialOrder A] [Norm A]

/-- The Hilbert C⋆-modules over a unital coefficient ring whose underlying module is finitely
generated. -/
def finiteModules : ObjectProperty (HilbertModuleCat.{v} A) :=
  (ModuleCat.isFG A).inverseImage (forget₂ (HilbertModuleCat.{v} A) (ModuleCat.{v} A))

variable {A}

/-- A Hilbert C⋆-module belongs to `TauCeti.HilbertModuleCat.finiteModules` exactly when it is
finitely generated as an algebraic module. -/
@[simp]
theorem finiteModules_iff {X : HilbertModuleCat.{v} A} : finiteModules A X ↔ Module.Finite A X :=
  ModuleCat.isFG_iff _

/-- The objects of the full subcategory are finitely generated. -/
instance (X : (finiteModules.{v} A).FullSubcategory) : Module.Finite A X.obj :=
  finiteModules_iff.1 X.property

instance : (finiteModules.{v} A).IsClosedUnderIsomorphisms := by
  unfold finiteModules
  infer_instance

end FiniteModules

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

instance : (finiteModules.{v} A).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := HilbertModuleCat.{v} A)
    have := (isZero_iff_subsingleton Z).1 hZ
    exact ⟨Z, hZ, finiteModules_iff.2 inferInstance⟩

instance : (finiteModules.{v} A).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun X Y hX hY ↦
    have : PreservesBinaryBiproducts (forget₂ (HilbertModuleCat.{v} A) (ModuleCat.{v} A)) :=
      preservesBinaryBiproducts_of_preservesBiproducts _
    (ModuleCat.isFG A).prop_of_iso
      ((forget₂ (HilbertModuleCat.{v} A) (ModuleCat.{v} A)).mapBiprod X Y).symm
      ((ModuleCat.isFG A).prop_biprod_of_isClosedUnderBinaryProducts hX hY)

/-- The module underlying a finitely generated Hilbert C⋆-module is projective: a finite Parseval
frame splits a map from a free module onto it. -/
instance (X : (finiteModules.{v} A).FullSubcategory) : Module.Projective A X.obj :=
  (AdjointableMap.exists_isParsevalFrame_iff_finite_projective.1
    AdjointableMap.exists_isParsevalFrame_of_finite).2

/-- **Module maps out of a finitely generated Hilbert C⋆-module are adjointable.** For `X` finitely
generated and `Y` arbitrary, the forgetful functor identifies the morphisms `X ⟶ Y` with the
`A`-linear maps. -/
theorem bijective_forget₂_moduleCat_map (X Y : HilbertModuleCat.{v} A) [Module.Finite A X] :
    Function.Bijective
      ((forget₂ (HilbertModuleCat.{v} A) (ModuleCat.{v} A)).map (X := X) (Y := Y)) :=
  ⟨(forget₂ _ _).map_injective, fun f ↦
    ⟨ofHom (LinearMap.toAdjointableMap (E := X) (F := Y) f.hom), ModuleCat.hom_ext <| by simp⟩⟩

/-- **Independence of the metric.** A finitely generated Hilbert C⋆-module is unitarily isomorphic
to any other Hilbert C⋆-module whose underlying module is isomorphic to its own. -/
theorem exists_isUnitary_iff_nonempty_linearEquiv {X Y : HilbertModuleCat.{v} A}
    [Module.Finite A X] : (∃ U : X ⟶ Y, IsUnitary U) ↔ Nonempty (X ≃ₗ[A] Y) := by
  rw [← CStarModuleUnitary.nonempty_iff_nonempty_linearEquiv,
    ← unitaryEquivCStarModuleUnitary.nonempty_congr, nonempty_subtype]

variable (A) in
/-- The forgetful functor from finitely generated Hilbert C⋆-modules and adjointable operators to
finitely generated projective modules and linear maps. It is an equivalence of categories. It is
exposed so that the module underlying an object of the source is available as an object of the
target by definition. -/
@[expose]
def toFiniteProjectiveModules :
    (finiteModules.{u} A).FullSubcategory ⥤ (finiteProjectiveModules A).FullSubcategory :=
  (finiteProjectiveModules A).lift
    ((finiteModules A).ι ⋙ forget₂ (HilbertModuleCat.{u} A) (ModuleCat.{u} A))
    fun X ↦ finiteProjectiveModules_iff.2
      ⟨inferInstanceAs (Module.Finite A X.obj), inferInstanceAs (Module.Projective A X.obj)⟩

@[simp]
theorem toFiniteProjectiveModules_obj_obj (X : (finiteModules.{u} A).FullSubcategory) :
    ((toFiniteProjectiveModules A).obj X).obj = ModuleCat.of A X.obj :=
  (rfl)

theorem toFiniteProjectiveModules_map_hom_hom {X Y : (finiteModules.{u} A).FullSubcategory}
    (f : X ⟶ Y) :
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
    obtain ⟨g, hg⟩ := (bijective_forget₂_moduleCat_map X.obj Y.obj).2 f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩

/-- Every finitely generated projective module carries a Hilbert C⋆-module structure, that of the
range of a projection on some `Aⁿ`. -/
instance : (toFiniteProjectiveModules A).EssSurj where
  mem_essImage P := by
    obtain ⟨n, p, hp, ⟨e⟩⟩ :=
      AdjointableMap.exists_isStarProjection_nonempty_linearEquiv A P.obj
    have := AdjointableMap.completeSpace_rangeSubmodule_of_isIdempotentElem hp.isIdempotentElem
    exact ⟨⟨of A p.rangeSubmodule, finiteModules_iff.2 (.equiv e)⟩,
      ⟨ObjectProperty.isoMk _ e.symm.toModuleIso⟩⟩

/-- **Finitely generated Hilbert C⋆-modules are finitely generated projective modules**: forgetting
the norm and the inner product is an equivalence of categories. -/
instance : (toFiniteProjectiveModules A).IsEquivalence where

instance : HasFiniteBiproducts (finiteModules.{v} A).FullSubcategory :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := (finiteModules.{v} A).FullSubcategory)
  .of_hasFiniteProducts

instance : EssentiallySmall.{u} (finiteModules.{u} A).FullSubcategory :=
  essentiallySmall_congr (toFiniteProjectiveModules A).asEquivalence |>.2 inferInstance

/-! ### Comparison of Grothendieck groups -/

variable (A) in
/-- **`K₀` from Hilbert C⋆-modules.** The split Grothendieck group of finitely generated right
Hilbert `A`-modules is the algebraic `K₀(A)`, by sending the class of a Hilbert C⋆-module to the
class of its underlying module. -/
def kZeroEquiv : SplitK0.{u} (finiteModules.{u} Aᵐᵒᵖ).FullSubcategory ≃+ KZero A :=
  SplitK0.mapEquiv (toFiniteProjectiveModules Aᵐᵒᵖ).asEquivalence

@[simp]
theorem kZeroEquiv_of (X : (finiteModules.{u} Aᵐᵒᵖ).FullSubcategory) :
    kZeroEquiv A (SplitK0.of.{u} X) = SplitK0.of.{u} ((toFiniteProjectiveModules Aᵐᵒᵖ).obj X) :=
  SplitK0.mapEquiv_of _ X

@[simp]
theorem kZeroEquiv_symm_of (X : (finiteModules.{u} Aᵐᵒᵖ).FullSubcategory) :
    (kZeroEquiv A).symm (SplitK0.of.{u} ((toFiniteProjectiveModules Aᵐᵒᵖ).obj X)) =
      SplitK0.of.{u} X := by
  rw [AddEquiv.symm_apply_eq, kZeroEquiv_of]

end TauCeti.HilbertModuleCat
