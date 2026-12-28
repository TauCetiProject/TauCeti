/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Forget

import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Properties

/-!
# Properness of flag bundles and forgetful morphisms

Let `E` be a quasi-coherent sheaf of finite type on a scheme `X`. For any list of quotient ranks,
the flag bundle of `E` is proper over `X`. Every projection to a single step and every morphism
forgetting steps is proper. In particular, for any family of partial flags parametrized by a
scheme `T`, the scheme of refinements is proper over `T` by base change.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isProper_flagBundleToBase`: properness over the base.
* `AlgebraicGeometry.Scheme.Modules.isProper_flagBundleForget`: properness of the morphism
  retaining the steps indexed by any monotone map, allowing repetitions.
* `AlgebraicGeometry.Scheme.Modules.isProper_flagBundleπ`: properness of the projection to the
  relative Grassmannian of each step.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971),
  (9.9.3) and (9.9.8), for incidence and forgetting a subsequence of steps.

## Source

Adapted from Richard Eager's unpublished Lean formalization
`Grassmannians.Refinement.GlobalProper`. The structure morphism case follows
`AlgebraicGeometry.Scheme.Modules.isProper_grassmannianToBase` using
`TauCeti.AlgebraicGeometry.isProper_flagScheme_hom` over affine opens.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] [E.IsFiniteType]
  {n : ℕ} (q : Fin n → ℕ)

/-- The flag bundle of a quasi-coherent sheaf of finite type is proper over the base. -/
instance isProper_flagBundleToBase : IsProper (flagBundleToBase E q) :=
  (flagBundleToBase_iff E q @IsProper).mpr fun U ↦
    have := E.finite_sections_of_isAffineOpen U.val U.property
    inferInstance

/-- The morphism retaining the steps indexed by a monotone map is proper. -/
instance isProper_flagBundleForget {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    IsProper (flagBundleForget E q he) := by
  rw [← IsProper.comp_iff (g := flagBundleToBase E (q ∘ e)), flagBundleForget_toBase]
  infer_instance

/-- Projection to the relative Grassmannian of any one step is proper. -/
instance isProper_flagBundleπ (i : Fin n) : IsProper (flagBundleπ E q i) := by
  rw [← IsProper.comp_iff (g := E.grassmannianToBase (q i)), flagBundleπ_toBase]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
