/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.MarkedTorus
import TauCeti.Geometry.Manifold.Algebra.Quotient.Dilation
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Complex torus normalization for a chosen lattice basis

The two periods `u`, `v` of an integer basis of a discrete rank-two lattice in `ℂ` have a
nonreal ratio `v / u`. Swapping the columns if needed makes the ratio a point `τ` of the
upper half-plane. Division by `u` then induces a biholomorphism of the quotient tori and
carries the loops along `u` and `v` to the loops along `1` and `τ`, respectively.

## Main declarations

* `Module.Basis.exists_reindex_complexPeriodRatio_im_pos`: a reindexing in positive order.
* `Module.Basis.upperHalfPlaneRatio`: the ratio of the positively ordered periods.
* `Module.Basis.inv_smul_eq_periodPair_lattice`: the resulting lattice with periods `1` and `τ`.
* `Module.Basis.complexTorusNormalization`: the induced biholomorphism, with its covering equation
  `Module.Basis.complexTorusNormalization_mk` and loop equation
  `Module.Basis.complexTorusNormalization_periodLoop_apply`.

## References

* See the [oriented period calculation][period-normalization] and [affine descent][affine-descent]
  in shuxuezhuyi/lean-low-dimensional-topology, under the [Apache 2.0 license][reference-license].

[period-normalization]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOnePeriodNormalization.lean#L23-L50
[affine-descent]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/TorusAffineDescent.lean#L23-L42
[reference-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

open unitInterval
open scoped ContDiff Manifold Pointwise UpperHalfPlane

namespace Module.Basis

variable {Λ : Submodule ℤ ℂ} (b : Basis (Fin 2) ℤ Λ)

private theorem coe_apply_ne_zero (i : Fin 2) : (b i : ℂ) ≠ 0 :=
  Submodule.coe_eq_zero.not.mpr (b.ne_zero i)

/-- The second period of a discrete rank-two lattice basis divided by its first is nonreal. -/
theorem complexPeriodRatio_im_ne_zero [DiscreteTopology Λ] :
    ((b 1 : ℂ) / (b 0 : ℂ)).im ≠ 0 := by
  let : IsZLattice ℝ Λ := ⟨Submodule.eq_top_of_finrank_eq (by
    change Set.finrank ℝ (Λ : Set ℂ) = Module.finrank ℝ ℂ
    rw [setFinrank_real_eq_finrank_int Λ, Module.finrank_eq_card_basis b, Fintype.card_fin,
      Complex.finrank_real_complex])⟩
  let r := b.ofZLatticeBasis ℝ Λ
  let L : PeriodPair := ⟨r 1, r 0, LinearIndependent.pair_symm_iff.mpr (by
    convert r.linearIndependent using 1
    ext i
    fin_cases i <;> rfl)⟩
  simpa only [L, r, Basis.ofZLatticeBasis_apply] using L.im_ω₁_div_ω₂_ne_zero

/-- Swapping the basis columns gives a ratio in the upper half-plane when its original
imaginary part is negative. -/
theorem complexPeriodRatio_reindex_swap_im_pos (h : ((b 1 : ℂ) / (b 0 : ℂ)).im < 0) :
    0 < ((b.reindex (Equiv.swap 0 1) 1 : ℂ) / (b.reindex (Equiv.swap 0 1) 0 : ℂ)).im := by
  rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right,
    Equiv.swap_apply_left, ← inv_div, Complex.inv_im]
  exact div_pos (neg_pos.mpr h)
    (Complex.normSq_pos.mpr (div_ne_zero (b.coe_apply_ne_zero 1) (b.coe_apply_ne_zero 0)))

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

/-- Dividing each given period by the first gives the corresponding standard period, in order. -/
theorem div_eq_torusPeriod (i : Fin 2) :
    (b i : ℂ) / (b 0 : ℂ) = ((b.upperHalfPlaneRatio h).torusPeriod i : ℂ) := by
  rw [UpperHalfPlane.coe_torusPeriod]
  fin_cases i
  · exact div_self (b.coe_apply_ne_zero 0)
  · exact (b.coe_upperHalfPlaneRatio h).symm

/-- Division by the first basis period takes the lattice onto the standard lattice of the ratio. -/
theorem inv_smul_eq_periodPair_lattice :
    (b 0 : ℂ)⁻¹ • Λ = (b.upperHalfPlaneRatio h).periodPair.lattice := by
  calc
    _ = (b 0 : ℂ)⁻¹ • Submodule.span ℤ (Set.range fun i ↦ (b i : ℂ)) :=
      congrArg ((b 0 : ℂ)⁻¹ • ·) b.span_range_coe.symm
    _ = _ := by
      rw [Submodule.smul_span, Set.smul_set_range,
        ← (b.upperHalfPlaneRatio h).torusPeriod.span_range_coe]
      congr 1
      exact congrArg Set.range (funext fun i ↦ by
        simpa only [smul_eq_mul, ← div_eq_inv_mul] using b.div_eq_torusPeriod h i)

variable [DiscreteTopology Λ]

/-- Division by the first basis period induces a biholomorphism to the torus of the ratio. -/
noncomputable def complexTorusNormalization :
    AddAction.orbitRel.Quotient Λ ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (b.upperHalfPlaneRatio h).ComplexTorus :=
  Λ.orbitRelQuotientDilation _ (n := ω) (Units.mk0 (b 0 : ℂ) (b.coe_apply_ne_zero 0))⁻¹ (by
    simpa only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
      using b.inv_smul_eq_periodPair_lattice h)

/-- On a covering representative the normalization divides by the first period. -/
@[simp]
theorem complexTorusNormalization_mk (z : ℂ) :
    b.complexTorusNormalization h (Quotient.mk (AddAction.orbitRel Λ ℂ) z) =
      Quotient.mk (AddAction.orbitRel (b.upperHalfPlaneRatio h).periodPair.lattice ℂ)
        (z / (b 0 : ℂ)) := by
  rw [complexTorusNormalization, Submodule.orbitRelQuotientDilation_mk]
  simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, div_eq_inv_mul]

/-- The normalization takes each zero-based loop of the given basis to its corresponding
standard period loop, pointwise along the segment. -/
theorem complexTorusNormalization_periodLoop_apply (i : Fin 2) (t : I) :
    b.complexTorusNormalization h (Λ.toAddSubgroup.orbitRelQuotientPeriodLoop 0 (b i) t) =
      (b.upperHalfPlaneRatio h).periodPair.lattice.toAddSubgroup.orbitRelQuotientPeriodLoop 0
        ((b.upperHalfPlaneRatio h).torusPeriod i) t := by
  simp only [AddSubgroup.orbitRelQuotientPeriodLoop_zero_apply]
  -- A submodule and its additive subgroup give the same orbit relation.
  change b.complexTorusNormalization h
      (Quotient.mk (AddAction.orbitRel Λ ℂ) ((t : ℝ) • (b i : ℂ))) =
    Quotient.mk (AddAction.orbitRel (b.upperHalfPlaneRatio h).periodPair.lattice ℂ)
      ((t : ℝ) • ((b.upperHalfPlaneRatio h).torusPeriod i : ℂ))
  rw [b.complexTorusNormalization_mk, smul_div_assoc, b.div_eq_torusPeriod]

end Module.Basis
