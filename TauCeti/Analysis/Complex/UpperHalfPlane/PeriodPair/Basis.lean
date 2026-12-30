/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Upper half-plane parameters of lattice bases

The second period of an integer basis of a discrete rank-two lattice in `ℂ` divided by the first
is nonreal. Either the given order or its column swap yields an upper-half-plane ratio `τ`.
Scaling by the inverse of the first period then identifies the lattice with `ℤ + τ ℤ`.

## Main declarations

* `Module.Basis.complexPeriodRatio_im_ne_zero` shows that the period ratio is nonreal.
* `Module.Basis.complexPeriodRatio_reindex_swap_im_pos` gives positivity after a column swap.
* `Module.Basis.exists_reindex_complexPeriodRatio_im_pos` gives an order with ratio in `ℍ`.
* `Module.Basis.upperHalfPlaneRatio` packages the ratio with coercion rule
  `Module.Basis.coe_upperHalfPlaneRatio`.
* `Module.Basis.inv_smul_eq_periodPair_lattice` identifies the lattice after scaling.

## References

* [Oriented period calculation][period-normalization] from shuxuezhuyi/lean-low-dimensional-topology
  ([Apache 2.0 license][reference-license]).

[period-normalization]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOnePeriodNormalization.lean#L23-L50
[reference-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

open scoped Pointwise UpperHalfPlane

namespace Module.Basis

variable {Λ : Submodule ℤ ℂ} (b : Basis (Fin 2) ℤ Λ)

/-- The second period of a discrete rank-two lattice basis divided by its first is nonreal. -/
theorem complexPeriodRatio_im_ne_zero [DiscreteTopology Λ] :
    ((b 1 : ℂ) / (b 0 : ℂ)).im ≠ 0 := by
  let : IsZLattice ℝ Λ := ⟨Submodule.eq_top_of_finrank_eq (by
    rw [← Set.finrank, setFinrank_real_eq_finrank_int Λ, Module.finrank_eq_card_basis b,
      Fintype.card_fin, Complex.finrank_real_complex])⟩
  let r := b.ofZLatticeBasis ℝ Λ
  have hr : ![r 0, r 1] = ⇑r := FinVec.etaExpand_eq r
  let L : PeriodPair := ⟨r 0, r 1, by
    rw [hr]
    exact r.linearIndependent⟩
  simpa only [L, r, Basis.ofZLatticeBasis_apply] using L.im_ω₂_div_ω₁_ne_zero

/-- Swapping the basis columns gives a ratio in the upper half-plane when its original
imaginary part is negative. -/
theorem complexPeriodRatio_reindex_swap_im_pos (h : ((b 1 : ℂ) / (b 0 : ℂ)).im < 0) :
    0 < ((b.reindex (Equiv.swap 0 1) 1 : ℂ) / (b.reindex (Equiv.swap 0 1) 0 : ℂ)).im := by
  rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right,
    Equiv.swap_apply_left, ← inv_div]
  simpa only [UpperHalfPlane.coe_mk, neg_neg] using
    UpperHalfPlane.im_inv_neg_coe_pos
      ⟨-((b 1 : ℂ) / (b 0 : ℂ)), by simpa only [Complex.neg_im] using neg_pos.mpr h⟩

/-- Either the given basis or its column swap has period ratio in the upper half-plane. -/
theorem exists_reindex_complexPeriodRatio_im_pos [DiscreteTopology Λ] :
    ∃ e : Equiv.Perm (Fin 2), 0 < ((b.reindex e 1 : ℂ) / (b.reindex e 0 : ℂ)).im := by
  rcases b.complexPeriodRatio_im_ne_zero.lt_or_gt with h | h
  · exact ⟨Equiv.swap 0 1, b.complexPeriodRatio_reindex_swap_im_pos h⟩
  · exact ⟨Equiv.refl _, by simpa only [Basis.reindex_refl] using h⟩

variable (h : 0 < ((b 1 : ℂ) / (b 0 : ℂ)).im)

/-- The second period divided by the first, as an upper-half-plane point. -/
noncomputable def upperHalfPlaneRatio : ℍ :=
  ⟨(b 1 : ℂ) / (b 0 : ℂ), h⟩

/-- The complex value of the normalized parameter is the ratio of the two given periods. -/
@[simp]
theorem coe_upperHalfPlaneRatio : (b.upperHalfPlaneRatio h : ℂ) = (b 1 : ℂ) / (b 0 : ℂ) := by
  unfold upperHalfPlaneRatio
  rfl

/-- Division by the first basis period takes the lattice onto the standard lattice of the ratio. -/
theorem inv_smul_eq_periodPair_lattice :
    (b 0 : ℂ)⁻¹ • Λ = (b.upperHalfPlaneRatio h).periodPair.lattice := by
  calc
    _ = (b 0 : ℂ)⁻¹ • Submodule.span ℤ (Set.range fun i ↦ (b i : ℂ)) :=
      congrArg ((b 0 : ℂ)⁻¹ • ·) b.span_range_coe.symm
    _ = _ := by
      rw [Submodule.smul_span, Set.smul_set_range,
        ← (b.upperHalfPlaneRatio h).periodPair.latticeBasis.span_range_coe,
        Fin.range_fin_two, Fin.range_fin_two]
      simp only [smul_eq_mul, ← div_eq_inv_mul, div_self (b.linearIndependent_coe_basis.ne_zero 0),
        PeriodPair.latticeBasis_zero, PeriodPair.latticeBasis_one, UpperHalfPlane.periodPair_ω₁,
        UpperHalfPlane.periodPair_ω₂, coe_upperHalfPlaneRatio, Set.pair_comm]

end Module.Basis
