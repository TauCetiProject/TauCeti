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

If `x ∈ X` is an integer combination of simple roots with `⟨x, hᵢ⟩ = 2` for all `i`, then replacing
each `αⱼ` by `dⱼhⱼ` gives such a `y`, because `dᵢaᵢⱼ` is symmetric.

## Main definitions

* `TauCeti.CartanDatum.IsTwoRho`: the condition `⟨αᵢ, y⟩ = 2dᵢ`.

## Main results

* `TauCeti.CartanDatum.exists_isTwoRho_of_mem_span_root`: existence of `y` in the
  coroot lattice from a vector of the root lattice pairing to `2` with every simple coroot.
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

/-- For `x` in the root lattice there is `y` in the coroot lattice with `⟨αᵢ, y⟩ = dᵢ⟨x, hᵢ⟩` for
all `i`. -/
theorem exists_pairing_root_eq_symmetrizer_mul {x : X}
    (hx : x ∈ Submodule.span ℤ (Set.range D.root)) :
    ∃ y ∈ Submodule.span ℤ (Set.range D.coroot),
      ∀ i, D.pairing (D.root i) y = D.symmetrizer i * D.pairing x (D.coroot i) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨D.symmetrizer j • D.coroot j,
      Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), fun i => ?_⟩
    rw [map_nsmul, nsmul_eq_mul, D.symmetrizer_mul_pairing]
  | zero => exact ⟨0, zero_mem _, fun i => by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨y, hys, hy⟩ := hx
    obtain ⟨y', hys', hy'⟩ := hx'
    exact ⟨y + y', add_mem hys hys', fun i => by
      rw [map_add, hy, hy', map_add, LinearMap.add_apply, mul_add]⟩
  | smul c x _ hx =>
    obtain ⟨y, hys, hy⟩ := hx
    exact ⟨c • y, Submodule.smul_mem _ c hys, fun i => by
      rw [map_smul, hy, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩

/-- A vector of the root lattice pairing to `2` with every simple coroot gives an element of the
coroot lattice representing `2ρ`. -/
theorem exists_isTwoRho_of_mem_span_root {x : X} (hx : x ∈ Submodule.span ℤ (Set.range D.root))
    (h : ∀ i, D.pairing x (D.coroot i) = 2) :
    ∃ y ∈ Submodule.span ℤ (Set.range D.coroot), D.IsTwoRho y := by
  obtain ⟨y, hys, hy⟩ := exists_pairing_root_eq_symmetrizer_mul hx
  exact ⟨y, hys, fun i => by rw [hy, h, mul_comm]⟩

end TauCeti.CartanDatum
