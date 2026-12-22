/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

/-!
# Coweights representing `2ρ`

Let `D` be a Cartan datum with symmetrizer `d`. A coweight `y ∈ Y` represents `2ρ` when
`⟨αᵢ, y⟩ = 2dᵢ` for every simple root `αᵢ`. The toral element `K_y` of the quantized enveloping
algebra then implements the inverse of the square of the antipode.

If `x = Σ cⱼαⱼ` satisfies `⟨x, hᵢ⟩ = 2` for all `i`, then replacing each `αⱼ` by the toral direction
`dⱼhⱼ` (`TauCeti.CartanDatum.simpleTorus`) gives such a `y`, because `dᵢaᵢⱼ` is symmetric. The
condition fixes `y` only up to coweights orthogonal to every root; the sum `Σ cⱼdⱼhⱼ` is the
representative in the span of the toral directions.

## Main definitions

* `TauCeti.CartanDatum.IsTwoRho`: the condition `⟨αᵢ, y⟩ = 2dᵢ`.

## Main results

* `TauCeti.CartanDatum.pairing_root_linearCombination_simpleTorus`: the coweight `y = Σ cⱼdⱼhⱼ`
  satisfies `⟨αᵢ, y⟩ = dᵢ⟨x, hᵢ⟩` for `x = Σ cⱼαⱼ`.
* `TauCeti.CartanDatum.isTwoRho_linearCombination_simpleTorus`: if `⟨x, hᵢ⟩ = 2` for all `i`, then
  this `y` represents `2ρ`.
* `TauCeti.CartanDatum.exists_isTwoRho_of_mem_span_root`: the resulting existence statement.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- A coweight `y` represents `2ρ` if `⟨αᵢ, y⟩ = 2dᵢ` for every simple root `αᵢ`. -/
def IsTwoRho (y : Y) : Prop :=
  ∀ i, D.pairing (D.root i) y = 2 * D.symmetrizer i

variable {D}

theorem isTwoRho_iff {y : Y} :
    D.IsTwoRho y ↔ ∀ i, D.pairing (D.root i) y = 2 * D.symmetrizer i :=
  Iff.rfl

/-- Replacing each `αⱼ` by the toral direction `dⱼhⱼ` in the root lattice vector `x = Σ cⱼαⱼ` gives
`y = Σ cⱼdⱼhⱼ` with `⟨αᵢ, y⟩ = dᵢ⟨x, hᵢ⟩` for all `i`. -/
theorem pairing_root_linearCombination_simpleTorus (c : ι →₀ ℤ) (i : ι) :
    D.pairing (D.root i) (Finsupp.linearCombination ℤ D.simpleTorus c) =
      D.symmetrizer i * D.pairing (Finsupp.linearCombination ℤ D.root c) (D.coroot i) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, LinearMap.add_apply, hc, hc', mul_add]
  | single j n =>
    simp only [Finsupp.linearCombination_single, map_smul, LinearMap.smul_apply, smul_eq_mul,
      pairing_root_simpleTorus, pairing_root_coroot]
    ring

/-- If the root lattice vector `Σ cⱼαⱼ` pairs to `2` with every simple coroot, then `Σ cⱼdⱼhⱼ`
represents `2ρ`. -/
theorem isTwoRho_linearCombination_simpleTorus {c : ι →₀ ℤ}
    (h : ∀ i, D.pairing (Finsupp.linearCombination ℤ D.root c) (D.coroot i) = 2) :
    D.IsTwoRho (Finsupp.linearCombination ℤ D.simpleTorus c) := fun i => by
  rw [pairing_root_linearCombination_simpleTorus, h, mul_comm]

/-- A vector of the root lattice pairing to `2` with every simple coroot gives an element of the
span of the toral directions `dᵢhᵢ` representing `2ρ`. -/
theorem exists_isTwoRho_of_mem_span_root {x : X} (hx : x ∈ Submodule.span ℤ (Set.range D.root))
    (h : ∀ i, D.pairing x (D.coroot i) = 2) :
    ∃ y ∈ Submodule.span ℤ (Set.range D.simpleTorus), D.IsTwoRho y := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx
  exact ⟨_, Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩,
    isTwoRho_linearCombination_simpleTorus h⟩

end TauCeti.CartanDatum
