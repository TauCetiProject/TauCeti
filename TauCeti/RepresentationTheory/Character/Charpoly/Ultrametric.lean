/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.Analysis.Polynomial.Monic.Ultrametric
import TauCeti.RepresentationTheory.Character.Charpoly.Basic

/-!
# Ultrametric characteristic-polynomial cancellation from trace identities

Over an additively torsion-free ultrametric normed commutative ring `K` with multiplicative norm,
if two finite free representations `ρ` and `σ` of a monoid `G` satisfy
`tr (σ g) = tr (ρ g) - ∑ l, ψ l g` for a finite family of scalar characters `ψ l : G →* K`, then
`(ρ g).charpoly` factors as `(σ g).charpoly * ∏ l, (X - C (ψ l g))`
(`Representation.charpoly_eq_mul_prod_of_trace_eq_sub_sum`). By ultrametric monic factor
cancellation (`Polynomial.Monic.norm_coeff_le_of_mul`), any coefficientwise norm bound on
`(ρ g).charpoly - Q * ∏ l, (X - C (ψ l g))` passes directly to `(σ g).charpoly - Q`.

## Main results

* `Representation.norm_coeff_charpoly_sub_le_of_trace_eq_sub_sum`: transfers a coefficientwise
  norm bound on `(ρ g).charpoly - Q * ∏ l, (X - C (ψ l g))` to `(σ g).charpoly - Q` for finite
  free representations over an ultrametric normed commutative ring with multiplicative norm and
  unique division.
* `Representation.norm_coeff_charpoly_sub_le_of_character_eq_sub_sum`: specialization over a
  characteristic-zero ultrametric normed field taking `Representation.character` and `Kˣ`-valued
  characters `ψ : ι → G →* Kˣ`.

## Provenance

Factored from `New.GaloisRep.Attached.exists_attached_of_mul_prod` in
`src/Lib/GaloisRep/Main/AllRanks.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial
open scoped Polynomial

namespace Representation

/-- If `ρ` and `σ` are finite free representations of a monoid `G` over an ultrametric normed
commutative ring `K` with multiplicative norm and unique division satisfying
`tr (σ g) = tr (ρ g) - ∑ l, ψ l g` for a finite family of scalar characters `ψ l : G →* K`, then
any coefficientwise norm bound on `(ρ g).charpoly - Q * ∏ l, (X - C (ψ l g))` passes to
`(σ g).charpoly - Q`. -/
theorem norm_coeff_charpoly_sub_le_of_trace_eq_sub_sum {G K M N ι : Type*} [Monoid G]
    [NormedCommRing K] [NormMulClass K] [HasUniqueDiv K] [IsUltrametricDist K]
    [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Free K N] [Module.Finite K N] [Fintype ι]
    (ρ : Representation K G M) (σ : Representation K G N) {ψ : ι → G →* K}
    (hσ : ∀ g : G, LinearMap.trace K N (σ g) = LinearMap.trace K M (ρ g) - ∑ l : ι, ψ l g)
    {g : G} {Q : K[X]} {η : ℝ}
    (hbound : ∀ i : ℕ, ‖((ρ g).charpoly - Q * ∏ l : ι, (X - C (ψ l g))).coeff i‖ ≤ η)
    (i : ℕ) :
    ‖((σ g).charpoly - Q).coeff i‖ ≤ η := by
  have hcp := charpoly_eq_mul_prod_of_trace_eq_sub_sum (ρ := ρ) (σ := σ) (ψ := ψ) hσ g
  refine Polynomial.Monic.norm_coeff_le_of_mul (q := ∏ l : ι, (X - C (ψ l g)))
    (Polynomial.monic_prod_X_sub_C _ _) (fun j ↦ ?_) i
  rw [sub_mul, ← hcp]
  exact hbound j

/-- Specialization of `Representation.norm_coeff_charpoly_sub_le_of_trace_eq_sub_sum` over a
characteristic-zero ultrametric normed field taking a character identity
`σ.character g = ρ.character g - ∑ l, (ψ l g : K)` for `Kˣ`-valued characters `ψ`. -/
theorem norm_coeff_charpoly_sub_le_of_character_eq_sub_sum {G K M N ι : Type*} [Monoid G]
    [NormedField K] [CharZero K] [IsUltrametricDist K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] [Fintype ι]
    (ρ : Representation K G M) (σ : Representation K G N) {ψ : ι → G →* Kˣ}
    (hσ : ∀ g : G, σ.character g = ρ.character g - ∑ l : ι, (ψ l g : K))
    {g : G} {Q : K[X]} {η : ℝ}
    (hbound : ∀ i : ℕ, ‖((ρ g).charpoly - Q * ∏ l : ι, (X - C (ψ l g : K))).coeff i‖ ≤ η)
    (i : ℕ) :
    ‖((σ g).charpoly - Q).coeff i‖ ≤ η :=
  norm_coeff_charpoly_sub_le_of_trace_eq_sub_sum ρ σ (ψ := fun l ↦ (Units.coeHom K).comp (ψ l))
    (fun g ↦ by
      simpa only [Representation.character, MonoidHom.comp_apply, Units.coeHom_apply] using hσ g)
    (fun j ↦ by simpa only [MonoidHom.comp_apply, Units.coeHom_apply] using hbound j) i

end Representation
