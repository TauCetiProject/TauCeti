/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

/-!
# Signed modular transport of normalized period lattices

For `A : GL(2, ℤ)` with real image `g`, the map `z ↦ denom g τ * σ g z` takes the normalized
lattice at `g • τ` onto the normalized lattice at `τ`. In the ordered periods `(τ, 1)`, the
coordinate change is right multiplication of row vectors by `A`.

## Main declarations

* `UpperHalfPlane.denom_mul_σ_periodMap` gives the coordinate formula.
* `UpperHalfPlane.mem_lattice_periodPair_smul_iff` gives the lattice membership equivalence.

## References

* [GenusOneModularMarking] from Lean Low-Dimensional Topology treats determinant one
  ([Apache 2.0 license][reference-license]).

[GenusOneModularMarking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneModularMarking.lean#L55-L99
[reference-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

open Matrix
open scoped MatrixGroups UpperHalfPlane

namespace UpperHalfPlane

/-- For the real image `g` of `A`, multiplication by `denom g τ` after `σ g` changes the row
of integer coordinates `y` in `(g • τ, 1)` to `y ᵥ* A` in `(τ, 1)`. -/
theorem denom_mul_σ_periodMap (A : GL (Fin 2) ℤ) (τ : ℍ) (y : Fin 2 → ℤ) :
    denom (GeneralLinearGroup.map (Int.castRingHom ℝ) A) τ *
        σ (GeneralLinearGroup.map (Int.castRingHom ℝ) A)
          ((GeneralLinearGroup.map (Int.castRingHom ℝ) A • τ).periodPair.periodMap (y 0, y 1)) =
      τ.periodPair.periodMap ((y ᵥ* A.val) 0, (y ᵥ* A.val) 1) := by
  let g := GeneralLinearGroup.map (Int.castRingHom ℝ) A
  have hnum : denom g τ * σ g (↑(g • τ) : ℂ) = num g τ := by
    rw [coe_smul, σ_sq, mul_div_cancel₀ _ (denom_ne_zero g τ)]
  change denom g τ * σ g ((g • τ).periodPair.periodMap (y 0, y 1)) = _
  simp only [PeriodPair.periodMap_apply, periodPair_ω₁, periodPair_ω₂, mul_one, map_add, map_mul,
    map_intCast, mul_add, mul_left_comm (denom g τ), hnum]
  simp only [g, num, denom, GeneralLinearGroup.map_apply, Int.coe_castRingHom,
    Complex.ofReal_intCast, vecMul_apply_eq_sum, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  ring

/-- For the real image `g` of `A`, `z` belongs to the normalized lattice at `g • τ`
if and only if `denom g τ * σ g z` belongs to the normalized lattice at `τ`. -/
theorem mem_lattice_periodPair_smul_iff (A : GL (Fin 2) ℤ) (τ : ℍ) (z : ℂ) :
    z ∈ (GeneralLinearGroup.map (Int.castRingHom ℝ) A • τ).periodPair.lattice ↔
      denom (GeneralLinearGroup.map (Int.castRingHom ℝ) A) τ *
        σ (GeneralLinearGroup.map (Int.castRingHom ℝ) A) z ∈ τ.periodPair.lattice := by
  let g := GeneralLinearGroup.map (Int.castRingHom ℝ) A
  change z ∈ (g • τ).periodPair.lattice ↔ denom g τ * σ g z ∈ τ.periodPair.lattice
  rw [← (g • τ).periodPair.range_periodMap, ← τ.periodPair.range_periodMap]
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    exact ⟨_, (denom_mul_σ_periodMap A τ ![m, n]).symm⟩
  · rintro ⟨⟨m, n⟩, hz⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin 2 → ℤ, y ᵥ* A.val = ![m, n] :=
      vecMul_surjective_iff_isUnit.mpr A.isUnit ![m, n]
    refine ⟨(y 0, y 1), EquivLike.injective (σ g) (mul_left_cancel₀ (denom_ne_zero g τ) ?_)⟩
    rw [denom_mul_σ_periodMap A τ y, hy]
    exact hz

end UpperHalfPlane
