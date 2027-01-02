/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.AssociatedCoefficient.Exact
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.AssociatedCoefficient.HopfTorsor.Basic

/-!
# Exactness of associated bundles

Let `s : S ⟶ Spec R` and let `P` be an fpqc torsor under the base change of `G = Spec A` to `S`.
The functor `V ↦ P ×^G V` from `A`-comodules to modules on `S` preserves all small colimits.
In particular it is right exact. It carries a short complex exact on underlying `R`-modules to an
exact short complex in the following cases.

* The base `S` is flat over `Spec R`: `TauCeti.GroupScheme.HopfTorsor.exact_map_bundle` and
  `TauCeti.GroupScheme.HopfTorsor.shortExact_map_bundle`.
* The sequence is short exact with flat last term:
  `TauCeti.GroupScheme.HopfTorsor.shortExact_map_bundle_of_flat_X₃`.
* The sequence splits over `R`: `TauCeti.GroupScheme.HopfTorsor.shortExact_map_bundle_of_splitting`.

The criteria `TauCeti.GroupScheme.HopfTorsor.exact_map_bundle_iff` and
`TauCeti.GroupScheme.HopfTorsor.shortExact_map_bundle_iff` test arbitrary short complexes by
applying tilde to the underlying modules and pulling back along `s`. If both `S` and the group are
flat over `R`, the functor preserves finite limits.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme.HopfTorsor

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A] {S : Scheme.{u}}
  {s : S ⟶ Spec (.of R)} (P : HopfTorsor A s) {K : ShortComplex (ComoduleCat.{u, u, u} R A)}

/-- The associated bundle is additive in the comodule. -/
instance : P.bundle.Additive := by
  rw [P.bundle_def]
  infer_instance

/-- The associated bundle is left exact in the comodule if the base and the group are flat. -/
instance [Flat s] [Module.Flat R A] : PreservesFiniteLimits P.bundle := by
  rw [P.bundle_def]
  exact preservesFiniteLimits_associatedCoefficient_comp_toModules P.property le_rfl

/-- The associated bundle preserves all small colimits of comodules. -/
instance : PreservesColimits P.bundle := by
  rw [P.bundle_def]
  exact preservesColimits_associatedCoefficient_comp_toModules P.property le_rfl

/-- The complex of associated bundles is exact if and only if the underlying complex
of modules becomes exact after sheafification and pullback to `S`. -/
theorem exact_map_bundle_iff (K : ShortComplex (ComoduleCat.{u, u, u} R A)) :
    (K.map P.bundle).Exact ↔
      (K.map (forget₂ (ComoduleCat.{u, u, u} R A) (ModuleCat.{u} R) ⋙ tilde.functor (.of R) ⋙
        Scheme.Modules.pullback s)).Exact := by
  simp only [P.bundle_def]
  exact exact_map_associatedCoefficient_comp_toModules_iff P.property le_rfl K

/-- The complex of associated bundles is short exact if and only if the underlying complex
of modules becomes short exact after sheafification and pullback to `S`. -/
theorem shortExact_map_bundle_iff (K : ShortComplex (ComoduleCat.{u, u, u} R A)) :
    (K.map P.bundle).ShortExact ↔
      (K.map (forget₂ (ComoduleCat.{u, u, u} R A) (ModuleCat.{u} R) ⋙ tilde.functor (.of R) ⋙
        Scheme.Modules.pullback s)).ShortExact := by
  simp only [P.bundle_def]
  exact shortExact_map_associatedCoefficient_comp_toModules_iff P.property le_rfl K

/-- Over a base flat over `Spec R`, exactness in `ModuleCat R` gives exactness of bundles. -/
theorem exact_map_bundle [Flat s]
    (hK : (K.map (forget₂ (ComoduleCat.{u, u, u} R A) (ModuleCat.{u} R))).Exact) :
    (K.map P.bundle).Exact := by
  simp only [P.bundle_def]
  exact exact_map_associatedCoefficient_comp_toModules P.property le_rfl hK

/-- Over a base flat over `Spec R`, short exactness in `ModuleCat R` gives short exactness
of bundles. -/
theorem shortExact_map_bundle [Flat s]
    (hK : (K.map (forget₂ (ComoduleCat.{u, u, u} R A) (ModuleCat.{u} R))).ShortExact) :
    (K.map P.bundle).ShortExact := by
  simp only [P.bundle_def]
  exact shortExact_map_associatedCoefficient_comp_toModules P.property le_rfl hK

/-- A short exact sequence in `ModuleCat R` with flat last term gives a short exact sequence of
bundles over every base. -/
theorem shortExact_map_bundle_of_flat_X₃
    (hK : (K.map (forget₂ (ComoduleCat.{u, u, u} R A) (ModuleCat.{u} R))).ShortExact)
    [Module.Flat R K.X₃] : (K.map P.bundle).ShortExact := by
  simp only [P.bundle_def]
  exact shortExact_map_associatedCoefficient_comp_toModules_of_flat_X₃ P.property le_rfl hK

/-- A sequence of comodules that splits over `R` gives a short exact sequence of bundles over every
base. -/
theorem shortExact_map_bundle_of_splitting
    (σ : (K.map (forget₂ (ComoduleCat.{u, u, u} R A) (ModuleCat.{u} R))).Splitting) :
    (K.map P.bundle).ShortExact := by
  simp only [P.bundle_def]
  exact shortExact_map_associatedCoefficient_comp_toModules_of_splitting P.property le_rfl σ

end TauCeti.GroupScheme.HopfTorsor
