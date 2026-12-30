/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
import TauCeti.Algebra.Module.Projective.Lift
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Iso
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Pullback of modules to a nilpotent closed subscheme

Let `i : X ⟶ S` be a closed immersion with nilpotent ideal sheaf. A morphism `M ⟶ N` of
`𝒪_S`-modules with `N` flat is an isomorphism as soon as its restriction to `X` is. On the stalks
this is Nakayama's lemma for a nilpotent ideal, so `M` can be arbitrary, and `S` need not be affine.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_pullback_map_iff_of_isNilpotent_ker`: isomorphisms onto a
  flat module are detected on a nilpotent closed subscheme.
-/

public section

open CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

/-- **Isomorphisms onto a flat module are detected on a nilpotent closed subscheme.** Let
`i : X ⟶ S` be a closed immersion with nilpotent ideal sheaf, `N` an `𝒪_S`-module with flat stalks,
for instance a finite locally free sheaf, and `M` any `𝒪_S`-module. A morphism `φ : M ⟶ N` is an
isomorphism exactly when its restriction to `X` is. -/
theorem isIso_pullback_map_iff_of_isNilpotent_ker (i : X ⟶ S) [IsClosedImmersion i]
    (hnil : IsNilpotent i.ker) {M N : S.Modules}
    (hN : ∀ s : S, Module.Flat (S.presheaf.stalk s) (N.presheaf.stalk s)) (φ : M ⟶ N) :
    IsIso ((pullback i).map φ) ↔ IsIso φ := by
  refine ⟨fun h ↦ (Hom.isIso_iff_forall_bijective_stalkₗ φ).mpr fun s ↦ ?_, fun _ ↦ inferInstance⟩
  have := isThickening_of_isNilpotent_ker i hnil
  obtain ⟨x, rfl⟩ := i.surjective s
  let : Algebra (S.presheaf.stalk (i x)) (X.presheaf.stalk x) :=
    TauCeti.SheafOfModules.stalkAlgebra i.toRingCatSheafHom x
  have halg : algebraMap (S.presheaf.stalk (i x)) (X.presheaf.stalk x) = (i.stalkMap x).hom :=
    congrArg CommRingCat.Hom.hom (i.ringStalkMap_toRingCatSheafHom x)
  have := hN (i x)
  refine LinearMap.bijective_of_baseChange_bijective (S := X.presheaf.stalk x)
    (halg ▸ i.stalkMap_surjective x) ?_ (φ.stalkₗ (i x)) ?_
  · obtain ⟨n, hn⟩ := hnil
    refine ⟨n, ?_⟩
    rw [halg, Hom.ker_stalkMap_of_isClosedImmersion, ← IdealSheafData.stalkIdeal_pow, hn]
    simp
  · have hx := (Hom.isIso_iff_forall_bijective_stalkₗ _).mp h x
    rw [Hom.stalkₗ_eq_stalkMapCommRing] at hx ⊢
    exact (TauCeti.SheafOfModules.bijective_stalkMapCommRing_pullback_map_iff
      i.toRingCatSheafHom M x φ).mp hx

end AlgebraicGeometry.Scheme.Modules
