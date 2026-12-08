/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Open partial homeomorphisms which are smooth in both directions

An open partial homeomorphism `Θ` between manifolds which is `C^n` on its source, with `C^n`
inverse on its target, is a `C^n` partial diffeomorphism. This generalises
`TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph` from model spaces to manifolds. Hence `Θ` is a
`C^n` local diffeomorphism at every point of its source, and its inverse is one at every point of
its target.

## Main definitions

* `TauCeti.PartialDiffeomorph.ofContMDiffOn`: an open partial homeomorphism between manifolds which
  is `C^n` in both directions, as a partial diffeomorphism.

## Main results

* `OpenPartialHomeomorph.isLocalDiffeomorphAt_of_contMDiffOn`,
  `OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_contMDiffOn`: such a `Θ` and its inverse are
  `C^n` local diffeomorphisms on the source and the target of `Θ`.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : WithTop ℕ∞}

namespace TauCeti

/-- An open partial homeomorphism between manifolds which is `C^n` on its source, with `C^n`
inverse on its target, is a `C^n` partial diffeomorphism. -/
def PartialDiffeomorph.ofContMDiffOn (Θ : OpenPartialHomeomorph M N)
    (hΘ : ContMDiffOn I J n Θ Θ.source) (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) :
    PartialDiffeomorph I J M N n where
  toPartialEquiv := Θ.toPartialEquiv
  open_source := Θ.open_source
  open_target := Θ.open_target
  contMDiffOn_toFun := hΘ
  contMDiffOn_invFun := hΘsymm

/-- The partial equivalence underlying `PartialDiffeomorph.ofContMDiffOn Θ hΘ hΘsymm` is that of
`Θ`. -/
@[simp]
theorem PartialDiffeomorph.ofContMDiffOn_toPartialEquiv (Θ : OpenPartialHomeomorph M N)
    (hΘ : ContMDiffOn I J n Θ Θ.source) (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) :
    (PartialDiffeomorph.ofContMDiffOn Θ hΘ hΘsymm).toPartialEquiv = Θ.toPartialEquiv :=
  (rfl)

end TauCeti

namespace OpenPartialHomeomorph

variable (Θ : OpenPartialHomeomorph M N)

/-- An open partial homeomorphism which is `C^n` in both directions is a `C^n` local
diffeomorphism at every point of its source. -/
theorem isLocalDiffeomorphAt_of_contMDiffOn (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) {x : M} (hx : x ∈ Θ.source) :
    IsLocalDiffeomorphAt I J n Θ x :=
  TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := TauCeti.PartialDiffeomorph.ofContMDiffOn Θ hΘ hΘsymm)
    hx fun _ _ ↦ rfl

/-- The inverse of an open partial homeomorphism which is `C^n` in both directions is a `C^n` local
diffeomorphism at every point of its target. -/
theorem isLocalDiffeomorphAt_symm_of_contMDiffOn (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) {y : N} (hy : y ∈ Θ.target) :
    IsLocalDiffeomorphAt J I n Θ.symm y :=
  TauCeti.isLocalDiffeomorphAt_of_eqOn
    (Φ := (TauCeti.PartialDiffeomorph.ofContMDiffOn Θ hΘ hΘsymm).symm) hy fun _ _ ↦ rfl

end OpenPartialHomeomorph
