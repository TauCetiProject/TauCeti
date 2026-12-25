/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Eigenspace.Decomposition

/-!
# The filtration of an endomorphism by weights of its eigenvalues

Let `f` be an endomorphism of a `K`-module `M` and let `ω : K → R` assign a weight in a preorder `R`
to each scalar. The step at `r` of the weight filtration of `f` is the sum of the maximal
generalized eigenspaces of `f` for the eigenvalues of weight at most `r`. It is increasing in `r`
and stable under every endomorphism that commutes with `f`.

The motivating case is a Frobenius endomorphism, with the weight `2 log_q |ι μ|` of an eigenvalue
`μ` for an embedding `ι` of the coefficient field in `ℂ`, or the integral weight of a Weil number.

## Main definitions

* `Module.End.weightFiltration`: the sum of the generalized eigenspaces of weights at most `r`.

## Main results

* `Module.End.weightFiltration_mono`: the filtration is increasing.
* `Module.End.mapsTo_weightFiltration_of_comm`: it is stable under commuting endomorphisms.
* `Module.End.weightFiltration_congr`: it depends only on the generalized eigenspaces.
* `Module.End.weightFiltration_eq_bot`: it is zero below all weights of eigenvalues.
* `Module.End.weightFiltration_eq_top`: if the generalized eigenspaces span, it is the whole space
  from the largest weight of an eigenvalue on.
-/

public section

namespace Module.End

variable {K M R : Type*} [CommRing K] [AddCommGroup M] [Module K M] [Preorder R]

/-- The step at `r` of the filtration of `f` by the weights `ω`: the sum of the maximal generalized
eigenspaces of `f` for the scalars `μ` with `ω μ ≤ r`. -/
def weightFiltration (f : End K M) (ω : K → R) (r : R) : Submodule K M :=
  ⨆ (μ) (_ : ω μ ≤ r), f.maxGenEigenspace μ

variable {f g : End K M} {ω : K → R} {r s : R}

theorem weightFiltration_def (f : End K M) (ω : K → R) (r : R) :
    f.weightFiltration ω r = ⨆ (μ) (_ : ω μ ≤ r), f.maxGenEigenspace μ :=
  (rfl)

/-- A generalized eigenspace of weight at most `r` lies in the step at `r`. -/
theorem maxGenEigenspace_le_weightFiltration {μ : K} (h : ω μ ≤ r) :
    f.maxGenEigenspace μ ≤ f.weightFiltration ω r :=
  le_iSup₂_of_le μ h le_rfl

/-- A submodule contains the step at `r` exactly when it contains the generalized eigenspaces of
weights at most `r`. -/
theorem weightFiltration_le_iff {N : Submodule K M} :
    f.weightFiltration ω r ≤ N ↔ ∀ μ, ω μ ≤ r → f.maxGenEigenspace μ ≤ N :=
  iSup₂_le_iff

variable (f ω) in
/-- The weight filtration is increasing. -/
theorem weightFiltration_mono : Monotone (f.weightFiltration ω) := fun _ _ h ↦
  weightFiltration_le_iff.mpr fun _ hμ ↦ maxGenEigenspace_le_weightFiltration (hμ.trans h)

/-- Endomorphisms with the same generalized eigenspaces have the same weight filtration. -/
theorem weightFiltration_congr (h : ∀ μ, f.maxGenEigenspace μ = g.maxGenEigenspace μ) :
    f.weightFiltration ω = g.weightFiltration ω :=
  funext fun r ↦ by simp only [weightFiltration_def, h]

/-- An endomorphism that commutes with `f` preserves the weight filtration of `f`. -/
theorem mapsTo_weightFiltration_of_comm (h : Commute f g) (r : R) :
    Set.MapsTo g (f.weightFiltration ω r) (f.weightFiltration ω r) :=
  weightFiltration_le_iff (N := (f.weightFiltration ω r).comap g).mpr fun μ hμ _ hx ↦
    maxGenEigenspace_le_weightFiltration hμ (mapsTo_maxGenEigenspace_of_comm h μ hx)

/-- If no eigenvalue of `f` has weight at most `r`, then the step at `r` is zero. -/
theorem weightFiltration_eq_bot (h : ∀ μ, f.HasEigenvalue μ → ¬ω μ ≤ r) :
    f.weightFiltration ω r = ⊥ :=
  eq_bot_iff.mpr <| weightFiltration_le_iff.mpr fun μ hμ ↦
    (not_ne_iff.mp fun hne ↦ h μ (maxGenEigenspace_ne_bot_iff.mp hne) hμ).le

/-- If the generalized eigenspaces of `f` span and all eigenvalues have weight at most `r`, then the
step at `r` is everything. -/
theorem weightFiltration_eq_top (hf : ⨆ μ, f.maxGenEigenspace μ = ⊤)
    (h : ∀ μ, f.HasEigenvalue μ → ω μ ≤ r) : f.weightFiltration ω r = ⊤ := by
  refine eq_top_iff.mpr (hf ▸ iSup_le fun μ ↦ ?_)
  by_cases hμ : f.maxGenEigenspace μ = ⊥
  · exact hμ ▸ bot_le
  · exact maxGenEigenspace_le_weightFiltration (h μ (maxGenEigenspace_ne_bot_iff.mp hμ))

end Module.End
