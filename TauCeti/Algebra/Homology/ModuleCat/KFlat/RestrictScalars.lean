/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Basic
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Map
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.RingTheory.RingHom.Flat

/-!
# Restriction of scalars and the derived tensor product

Let `f : A → B` be a flat homomorphism of commutative rings such that restriction of scalars from
`B`-modules to `A`-modules is full, for example the localization of `A` at a multiplicative subset.
Then the derived tensor products over `A` and over `B` agree: for `M` and `N` in `D(B)`, there is an
isomorphism `res M ⊗^L_A res N ≅ res (M ⊗^L_B N)` in `D(A)`, natural in `M` and `N`
(`TauCeti.restrictScalarsDerivedTensorIso`).

Fullness gives `M ⊗_A N ≅ M ⊗_B N` for `B`-modules `M` and `N`
(`ModuleCat.isIso_laxMonoidal_μ_restrictScalars`), hence the same for complexes of `B`-modules
(`Functor.mapCochainTensorCurriedIso`). The isomorphism on derived categories is the canonical
comparison `Functor.mapDerivedTensorComparison` of this isomorphism of cochain complexes, so it does
not depend on resolutions. Flatness makes it invertible: the free cellular resolution of a complex
of `B`-modules stays K-flat over `A`
(`TauCeti.isKFlat_restrictScalars_kFlatResolutionFunctor_obj`).

Neither hypothesis can be omitted. The projection `ℤ → ℤ/p` is surjective, so restriction of scalars
along it is full, but `ℤ/p ⊗^L_ℤ ℤ/p` has homology in two degrees. The inclusion `k → k[x]` for a
field `k` is flat, but the multiplication `k[x] ⊗_k k[x] → k[x]` is not injective.

The unit comparison `A → res B` is `f`, which is usually not an isomorphism. So restriction of
scalars is only a lax monoidal functor, although its comparison of tensor products is invertible.

## Main results

* `TauCeti.isIso_mapDerivedTensorComparison_restrictScalars`: the canonical comparison of derived
  tensor products is invertible.
* `TauCeti.restrictScalarsDerivedTensorIso`: the natural isomorphism
  `res M ⊗^L_A res N ≅ res (M ⊗^L_B N)`.

## References

* [Stacks Project, Section 15.60](https://stacks.math.columbia.edu/tag/06XY), for derived tensor
  products of complexes of modules.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CochainComplex

universe w w' u

namespace TauCeti

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

variable {f} in
/-- Let `f : A →+* B` be flat. The free cellular resolution of a complex of `B`-modules, without
any boundedness assumption, is K-flat as a complex of `A`-modules. -/
theorem isKFlat_restrictScalars_kFlatResolutionFunctor_obj (hf : f.Flat)
    (K : CochainComplex (ModuleCat.{u} B) ℤ) :
    IsKFlat (((ModuleCat.restrictScalars.{u} f).mapHomologicalComplex (.up ℤ)).obj
      ((kFlatResolutionFunctor
        (forget (ModuleCat.{u} B) ⋙ ModuleCat.free B) (ModuleCat.adj B).counit).obj K)) := by
  have (X : ModuleCat.{u} B) : PreservesFiniteLimits (tensorLeft
      ((ModuleCat.restrictScalars.{u} f).obj
        ((forget (ModuleCat.{u} B) ⋙ ModuleCat.free B).obj X))) :=
    -- The restricted module has the carrier of the free `B`-module. `M` is given so that flatness
    -- over `B` is found there, and `mS := _` takes the restricted action of `A` from the goal.
    (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).1
      (.of_flat_of_smul_eq (M := (ModuleCat.free B).obj ((forget (ModuleCat.{u} B)).obj X)) f hf
        (mS := _) (ModuleCat.restrictScalars.smul_def (M := (ModuleCat.free B).obj _) f))
  rw [kFlatResolutionFunctor_obj]
  exact (ModuleCat.restrictScalars.{u} f).isKFlat_map_kFlatResolution _ _ K

variable [(ModuleCat.restrictScalars.{u} f).Full]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

/-- Let `f : A →+* B` be flat with full restriction of scalars. Then the canonical comparison
`res M ⊗^L_A res N ⟶ res (M ⊗^L_B N)` of derived tensor products is invertible. -/
theorem isIso_mapDerivedTensorComparison_restrictScalars (hf : f.Flat) :
    IsIso ((ModuleCat.restrictScalars.{u} f).mapDerivedTensorComparison
      (ModuleCat.restrictScalars.{u} f).mapCochainTensorCurriedIso.hom) :=
  (ModuleCat.restrictScalars.{u} f).isIso_mapDerivedTensorComparison_of_exists_quasiIso_isKFlat_map
    _ fun K ↦ ⟨_, (kFlatResolutionNatTrans (forget (ModuleCat.{u} B) ⋙ ModuleCat.free B)
      (ModuleCat.adj B).counit).app K, inferInstance,
        isKFlat_restrictScalars_kFlatResolutionFunctor_obj hf K, fun _ _ ↦ inferInstance⟩

/-- **Restriction of scalars commutes with derived tensor products** along a flat ring homomorphism
`f : A →+* B` for which restriction of scalars is full, such as a localization:
`res M ⊗^L_A res N ≅ res (M ⊗^L_B N)`, naturally in the objects `M` and `N` of `D(B)`. -/
def restrictScalarsDerivedTensorIso (hf : f.Flat) :
    (ModuleCat.restrictScalars.{u} f).derivedTensorOfMap ≅
      (ModuleCat.restrictScalars.{u} f).mapDerivedTensor :=
  haveI := isIso_mapDerivedTensorComparison_restrictScalars f hf
  asIso ((ModuleCat.restrictScalars.{u} f).mapDerivedTensorComparison
    (ModuleCat.restrictScalars.{u} f).mapCochainTensorCurriedIso.hom)

/-- The isomorphism `res M ⊗^L_A res N ≅ res (M ⊗^L_B N)` is the canonical derived tensor
comparison. Its values on complexes are characterized by
`CategoryTheory.Functor.mapDerivedTensorComparison_fac_app_app`. -/
@[simp]
theorem restrictScalarsDerivedTensorIso_hom (hf : f.Flat) :
    (restrictScalarsDerivedTensorIso f hf).hom =
      (ModuleCat.restrictScalars.{u} f).mapDerivedTensorComparison
        (ModuleCat.restrictScalars.{u} f).mapCochainTensorCurriedIso.hom :=
  (rfl)

end TauCeti
