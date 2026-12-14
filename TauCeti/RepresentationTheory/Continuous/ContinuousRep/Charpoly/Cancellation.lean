/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
import TauCeti.Analysis.Polynomial.Monic.Ultrametric
import TauCeti.RepresentationTheory.Character.Charpoly

/-!
# Ultrametric characteristic-polynomial cancellation for continuous subrepresentations

Over a characteristic-zero ultrametric normed field `K`, if a subrepresentation `σ` of a
continuous representation `ρ : ContinuousRep G K M` has character `χ_ρ - ∑ l, ψ l` for a finite
family of scalar characters `ψ l : G →* Kˣ`, then `(ρ g).charpoly` factors as
`(σ g).charpoly * ∏ l, (X - C (ψ l g : K))`
(`Representation.charpoly_eq_mul_prod_of_trace_eq_sub_sum`).
By ultrametric monic factor cancellation (`Polynomial.Monic.norm_coeff_le_of_mul`), any
coefficientwise norm bound on `(ρ g).charpoly - Q * ∏ l, (X - C (ψ l g : K))` therefore passes
directly to `(σ g).charpoly - Q`.

## Main results

* `TauCeti.ContinuousRep.norm_coeff_subrepresentation_charpoly_sub_le`: transfers a coefficientwise
  norm bound on `(ρ g).charpoly - Q * ∏ l, (X - C (ψ l g : K))` to `(σ g).charpoly - Q`.

## Provenance

Factored from `New.GaloisRep.Attached.exists_attached_of_mul_prod` in
`src/Lib/GaloisRep/Main/AllRanks.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial
open scoped Polynomial

namespace TauCeti.ContinuousRep

/-- If `σ` is a subrepresentation of `ρ` whose character equals `χ_ρ - ∑ l, ψ l` over a
characteristic-zero ultrametric normed field `K`, then any coefficientwise bound on
`(ρ g).charpoly - Q * ∏ l, (X - C (ψ l g))` passes to `(σ g).charpoly - Q`. -/
theorem norm_coeff_subrepresentation_charpoly_sub_le {G K M ι : Type*} [Monoid G]
    [TopologicalSpace G] [NormedField K] [CharZero K] [IsUltrametricDist K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M] [Fintype ι]
    (ρ : ContinuousRep G K M) (σ : Subrepresentation ρ.toRepresentation)
    {ψ : ι → G →* Kˣ}
    (hσ_char : ∀ g, σ.toRepresentation.character g =
      ρ.toRepresentation.character g - ∑ l : ι, (ψ l g : K))
    {g : G} {Q : K[X]} {η : ℝ}
    (hbound : ∀ i : ℕ, ‖((ρ g).charpoly - Q * ∏ l : ι, (X - C (ψ l g : K))).coeff i‖ ≤ η)
    (i : ℕ) :
    ‖((ρ.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule g).charpoly - Q).coeff i‖ ≤
      η := by
  have hcp := Representation.charpoly_eq_mul_prod_of_trace_eq_sub_sum (ρ := ρ.toRepresentation)
    (σ := (ρ.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule).toRepresentation)
    (ψ := fun l ↦ (Units.coeHom K).comp (ψ l)) (fun x ↦ by
      rw [ρ.toRepresentation_subrepresentation_toSubmodule σ]
      simpa [Representation.character] using hσ_char x) g
  simp only [ContinuousRep.coe_toRepresentation, MonoidHom.comp_apply, Units.coeHom_apply] at hcp
  refine Polynomial.Monic.norm_coeff_le_of_mul (q := ∏ l : ι, (X - C (ψ l g : K)))
    (Polynomial.monic_prod_X_sub_C _ _) (fun j ↦ ?_) i
  rw [sub_mul, ← hcp]
  exact hbound j

end TauCeti.ContinuousRep
