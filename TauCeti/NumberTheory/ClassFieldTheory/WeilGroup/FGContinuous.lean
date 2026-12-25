/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.RepresentationTheory.Continuous.FGContinuous

/-!
# FG-continuous representations of the Weil group

Let `K` be a nonarchimedean local field with Weil group `W_K` and inertia group `I_K`. The
representations of `W_K` that are continuous in the sense of Fargues and Scholze are those that are
FG-continuous over `ℤ_ℓ` (`Representation.IsFGContinuous`). Since `I_K` is an open subgroup of
`W_K`, FG-continuity imposes no condition on the action of a Frobenius element: it only concerns the
restriction to `I_K`. Since `I_K` is compact, it is a condition on one function, the action map
`I_K → End_Λ(M)`.

## Main results

* `TauCeti.ClassFieldTheory.isFGContinuous_comp_inertiaToWeil_iff`: a representation of `W_K` is
  FG-continuous exactly when its restriction to `I_K` is.
* `TauCeti.ClassFieldTheory.isFGContinuous_weilGroup_iff`: this holds exactly when `σ ↦ ρ σ` is an
  FG-continuous function on `I_K`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1 and
  §IX.1.
-/

public section

namespace TauCeti.ClassFieldTheory

open Representation

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {R Λ M : Type*} [Semiring R] [TopologicalSpace R] [Semiring Λ]
  [SMul R Λ] [AddCommMonoid M] [Module R M] [Module Λ M] [IsScalarTower R Λ M]
  [SMulCommClass Λ R M] {ρ : Representation Λ (WeilGroup K) M}

/-- A representation of the Weil group is FG-continuous exactly when its restriction to the inertia
group is. -/
theorem isFGContinuous_comp_inertiaToWeil_iff :
    IsFGContinuous R (ρ.comp (inertiaToWeil K)) ↔ IsFGContinuous R ρ :=
  isFGContinuous_comp_iff_of_isOpenEmbedding (isOpenEmbedding_inertiaToWeil K)

/-- A representation `ρ` of the Weil group is FG-continuous exactly when `σ ↦ ρ σ` is an
FG-continuous function on the inertia group. -/
theorem isFGContinuous_weilGroup_iff :
    IsFGContinuous R ρ ↔ FGContinuous R fun σ : inertiaSubgroup K ↦ ρ (inertiaToWeil K σ) := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  rw [← isFGContinuous_comp_inertiaToWeil_iff, isFGContinuous_iff_of_compactSpace]
  simp only [MonoidHom.comp_apply]

end TauCeti.ClassFieldTheory
