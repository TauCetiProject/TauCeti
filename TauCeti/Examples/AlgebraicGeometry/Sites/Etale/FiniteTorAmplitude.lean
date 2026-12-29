/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.FiniteTorAmplitude
public import TauCeti.Examples.Algebra.Homology.ModuleCat.TorAmplitude

/-!
# A constructible sheaf which is not of finite Tor amplitude

Let `X` be a scheme. The constant sheaf `ℤ/2`, as an étale sheaf of `ℤ/4`-modules on `X`, is in
`Dᵇ_c(X, ℤ/4)`, but not in `Dᵇ_ctf(X, ℤ/4)` if `X` is nonempty: the `ℤ/4`-module `ℤ/2`
(`TauCeti.UnboundedFlat.residue`) does not have finite Tor amplitude.

## Main results

* `TauCeti.Examples.boundedConstructible_constantSheaf_residue` and
  `TauCeti.Examples.not_boundedConstructibleFiniteTor_constantSheaf_residue`.
-/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry Scheme TauCeti.UnboundedFlat

universe w

namespace TauCeti.Examples

variable (X : Scheme.{0})
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology X) (ModuleCat.{0} (ZMod 4)))]

/-- The constant sheaf `ℤ/2`, as a sheaf of `ℤ/4`-modules placed in degree `0`, is in
`Dᵇ_c(X, ℤ/4)`. -/
theorem boundedConstructible_constantSheaf_residue :
    X.boundedConstructible (ZMod 4) ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology X) (ModuleCat.{0} (ZMod 4))).obj residue)) :=
  (boundedConstructible_singleFunctor_obj_iff _ 0).2 (constructibleSheaf_constantSheaf _)

/-- On a nonempty scheme, the constant sheaf `ℤ/2`, as a sheaf of `ℤ/4`-modules placed in degree
`0`, is not in `Dᵇ_ctf(X, ℤ/4)`. -/
theorem not_boundedConstructibleFiniteTor_constantSheaf_residue [Nonempty X] :
    ¬ X.boundedConstructibleFiniteTor (ZMod 4) ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology X) (ModuleCat.{0} (ZMod 4))).obj residue)) :=
  let : HasDerivedCategory (ModuleCat.{0} (ZMod 4)) := .standard _
  (boundedConstructibleFiniteTor_constantSheaf_iff residue 0).not.2 not_finiteTorAmplitude_residue

end TauCeti.Examples
