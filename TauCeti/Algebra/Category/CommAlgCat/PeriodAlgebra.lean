/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.CommAlgCat.AdicCompletion.Basic
public import TauCeti.Algebra.Category.CommAlgCat.WittVector

/-!
# Period algebras and period coefficients

Let `k` be a commutative ring, `W(k)` its `p`-typical Witt vectors and `Λ` a `W(k)`-algebra. For a
`k`-algebra `b`, the period algebra is `P_Λ(b) = (Λ ⊗_{W(k)} W(b))^`, the `p`-adic completion of the
base change to `Λ` of the Witt vectors of `b`. It is a functor `CommAlgCat.periodAlg p k Λ` from
`k`-algebras to `Λ`-algebras. For a `Λ`-algebra `K`, the period coefficients `b ↦ K ⊗_Λ P_Λ(b)` form
a functor `CommAlgCat.periodCoeff p k Λ K` to `K`-modules.

## Main definitions

* `CommAlgCat.periodAlg`: the functor `b ↦ P_Λ(b) = (Λ ⊗_{W(k)} W(b))^` on `k`-algebras.
* `CommAlgCat.periodCoeff`: the functor `b ↦ K ⊗_Λ P_Λ(b)` from `k`-algebras to `K`-modules.

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/Descent/TestCategory.lean` (`New.Variety.periodAlg`).
-/

public section

open CategoryTheory

universe u v

namespace CommAlgCat

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]
variable (Λ : Type v) [CommRing Λ] [Algebra (WittVector p k) Λ]

/-- The period algebra `P_Λ(b) = (Λ ⊗_{W(k)} W(b))^` of a `k`-algebra `b`, the `p`-adic completion
of the base change to `Λ` of the Witt vectors of `b`, as a functor from `k`-algebras to
`Λ`-algebras. -/
noncomputable abbrev periodAlg : CommAlgCat.{v} k ⥤ CommAlgCat.{v} Λ :=
  wittVector p k ⋙
    completedExtendScalars.{u, v, v} (WittVector p k) Λ (Ideal.span {(p : WittVector p k)})
      (Submodule.fg_span_singleton _) ⋙
    ObjectProperty.ι _

variable (K : Type v) [CommRing K] [Algebra Λ K]

/-- The period coefficients `b ↦ K ⊗_Λ P_Λ(b)` of a `Λ`-algebra `K`, as a functor from `k`-algebras
to `K`-modules. -/
noncomputable abbrev periodCoeff : CommAlgCat.{v} k ⥤ ModuleCat.{v} K :=
  periodAlg p k Λ ⋙ forget₂ (CommAlgCat.{v} Λ) (AlgCat.{v} Λ) ⋙
    forget₂ (AlgCat.{v} Λ) (ModuleCat.{v} Λ) ⋙ ModuleCat.extendScalars (algebraMap Λ K)

end CommAlgCat
