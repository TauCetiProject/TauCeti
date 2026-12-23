/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.OptimalConstant.Basic
public import TauCeti.Analysis.Normed.Order.Lattice.Power
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic

/-!
# Khintchine's inequalities in ordered vector spaces

For a finite family `x` of vectors of an ordered real vector space `E` and `1 ≤ a < ∞`, the
lattice square function `P₂(x) = (∑ i, |xᵢ| ^ 2) ^ (1 / 2)` and the sign average of order `a`,
`Zₐ(x) = (𝔼 |∑ i, εᵢ xᵢ| ^ a) ^ (1 / a)`, are both lattice `ℓᵖ` sums
(`TauCeti.LatticePower`): `P₂(x)` of the family `x` at exponent `2`, and `Zₐ(x)` of the
`2 ^ n` signed sums `ε ↦ ∑ i, εᵢ • xᵢ`, weighted by `2 ^ (-n / a)`, at exponent `a`, where
`n` is the number of vectors. Khintchine's inequalities for real scalars transfer to these
lattice expressions with the same constants:

* `TauCeti.latticePower_two_le_smul_of_rademacherMoment_two_le`: if `‖v‖₂ ≤ C Kₐ(v)` for
  every real family `v`, where `Kₐ` is the Rademacher moment `TauCeti.rademacherMoment a`, then
  `P₂(x) ≤ C Zₐ(x)`;
* `TauCeti.latticePower_signs_le_smul_of_rademacherMoment_le`: if `Kₐ(v) ≤ K ‖v‖₂` for every
  real family `v`, then `Zₐ(x) ≤ K P₂(x)`.

With the optimal universal sign constants `TauCeti.bestSignConstant` this gives
`P₂(x) ≤ κ(2, a) Zₐ(x)` and `Zₐ(x) ≤ κ(a, 2) P₂(x)`
(`TauCeti.latticePower_two_le_bestSignConstant_smul`,
`TauCeti.latticePower_signs_le_bestSignConstant_smul`).

Both expressions are suprema of the same linear combinations of `x`, so the inequalities follow
from the duality between the coefficient balls (`TauCeti.LatticePower.le_smul_of_forall_norm_le`
and `TauCeti.LatticePower.le_smul_of_forall_norm_le_mul_norm`). In particular they hold in every
real Banach lattice, where the lattice `ℓᵖ` sums exist (`TauCeti.existsUnique_latticePower`). In a
space of functions they are the scalar inequalities applied pointwise.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.2, pp. 86–88, and Appendix F.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces II*, Section 1.d.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] {a : ℝ}

/-- The weighted signed sums are the family transformed by the matrix of weighted signs. -/
private theorem smul_sum_units_smul_eq [AddCommGroup E] [Module ℝ E] (c : ℝ) (x : ι → E) :
    (fun ε : ι → ℤˣ ↦ c • ∑ i, ε i • x i) = fun ε ↦ ∑ i, (c * ((ε i : ℤ) : ℝ)) • x i := by
  funext ε
  simp only [Finset.smul_sum, mul_smul, Units.smul_def, Int.cast_smul_eq_zsmul]

variable [DecidableEq ι]

/-- For real scalars, the `ℓᵃ` norm over the sign cube of the weighted signed sums is the
Rademacher moment of order `a`. -/
private theorem norm_toLp_sum_mul_eq_rademacherMoment (ha : 1 ≤ a) (v : ι → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal a) fun ε : ι → ℤˣ ↦
        ∑ i, ((2 : ℝ) ^ Fintype.card ι) ^ (-(1 / a)) * ((ε i : ℤ) : ℝ) * v i‖ =
      rademacherMoment a v := by
  have : Fact (1 ≤ ENNReal.ofReal a) := ⟨ENNReal.one_le_ofReal.2 ha⟩
  have hc : 0 ≤ ((2 : ℝ) ^ Fintype.card ι) ^ (-(1 / a)) := by positivity
  have h : (fun ε : ι → ℤˣ ↦
      ∑ i, ((2 : ℝ) ^ Fintype.card ι) ^ (-(1 / a)) * ((ε i : ℤ) : ℝ) * v i) =
      ((2 : ℝ) ^ Fintype.card ι) ^ (-(1 / a)) • fun ε : ι → ℤˣ ↦ ∑ i, ε i • v i := by
    funext ε
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Units.smul_def, zsmul_eq_mul,
      mul_assoc]
  rw [h, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc,
    rademacherMoment_eq_mul_norm_toLp (zero_lt_one.trans_le ha)]

/-- For real scalars, the `ℓ²` norm is the Rademacher moment of order two. -/
private theorem norm_toLp_two_eq_rademacherMoment (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ = rademacherMoment 2 v := by
  rw [rademacherMoment_two, rademacherSecondMoment_eq_norm_toLp_two ℝ]

variable [AddCommGroup E] [PartialOrder E] [Module ℝ E] [PosSMulMono ℝ E] {x : ι → E} {y z : E}

/-- **Lattice Khintchine inequality, lower bound.** Let `1 ≤ a < ∞`. If `C` bounds the `ℓ²`
norm of every real family by `C` times its Rademacher moment of order `a`, then the lattice
square function `y` of `x` is at most `C` times the lattice sign average `z` of order `a`, the
lattice `ℓᵃ` sum of the signed sums `ε ↦ ∑ i, εᵢ • xᵢ` weighted by `2 ^ (-n / a)`. -/
theorem latticePower_two_le_smul_of_rademacherMoment_two_le [SMulPosMono ℝ E] (ha : 1 ≤ a)
    (hy : LatticePower 2 x y)
    (hz : LatticePower (ENNReal.ofReal a)
      (fun ε : ι → ℤˣ ↦ ((2 : ℝ) ^ Fintype.card ι) ^ (-(1 / a)) • ∑ i, ε i • x i) z)
    {C : ℝ≥0} (hC : ∀ v : ι → ℝ, rademacherMoment 2 v ≤ C * rademacherMoment a v) :
    y ≤ (C : ℝ) • z := by
  have : Fact (1 ≤ ENNReal.ofReal a) := ⟨ENNReal.one_le_ofReal.2 ha⟩
  rw [smul_sum_units_smul_eq] at hz
  refine hy.le_smul_of_forall_norm_le_mul_norm _ hz fun v ↦ ?_
  rw [norm_toLp_two_eq_rademacherMoment, norm_toLp_sum_mul_eq_rademacherMoment ha]
  exact hC v

/-- **Lattice Khintchine inequality, upper bound.** Let `1 ≤ a < ∞`. If `K` bounds the
Rademacher moment of order `a` of every real family by `K` times its `ℓ²` norm, then the lattice
sign average `z` of order `a` of `x`, the lattice `ℓᵃ` sum of the signed sums
`ε ↦ ∑ i, εᵢ • xᵢ` weighted by `2 ^ (-n / a)`, is at most `K` times the lattice square function
`y` of `x`. -/
theorem latticePower_signs_le_smul_of_rademacherMoment_le (ha : 1 ≤ a) (hy : LatticePower 2 x y)
    (hz : LatticePower (ENNReal.ofReal a)
      (fun ε : ι → ℤˣ ↦ ((2 : ℝ) ^ Fintype.card ι) ^ (-(1 / a)) • ∑ i, ε i • x i) z)
    {K : ℝ≥0} (hK : ∀ v : ι → ℝ, rademacherMoment a v ≤ K * rademacherMoment 2 v) :
    z ≤ (K : ℝ) • y := by
  have : Fact (1 ≤ ENNReal.ofReal a) := ⟨ENNReal.one_le_ofReal.2 ha⟩
  rw [smul_sum_units_smul_eq] at hz
  refine hy.le_smul_of_forall_norm_le _ hz fun v ↦ ?_
  rw [norm_toLp_two_eq_rademacherMoment, norm_toLp_sum_mul_eq_rademacherMoment ha]
  exact hK v

/-- **Lattice Khintchine inequality with the optimal sign constant, lower bound.** For
`1 ≤ a < ∞`, the lattice square function `y` of `x` is at most `κ(2, a)` times the lattice sign
average `z` of order `a`, where `κ(2, a)` is `TauCeti.bestSignConstant 2 a`. -/
theorem latticePower_two_le_bestSignConstant_smul [SMulPosMono ℝ E] (ha : 1 ≤ a)
    (hy : LatticePower 2 x y)
    (hz : LatticePower (ENNReal.ofReal a)
      (fun ε : ι → ℤˣ ↦ ((2 : ℝ) ^ Fintype.card ι) ^ (-(1 / a)) • ∑ i, ε i • x i) z) :
    y ≤ (bestSignConstant 2 a : ℝ) • z :=
  latticePower_two_le_smul_of_rademacherMoment_two_le ha hy hz fun v ↦
    rademacherMoment_le_bestSignConstant_mul (zero_lt_one.trans_le ha) two_pos v

/-- **Lattice Khintchine inequality with the optimal sign constant, upper bound.** For
`1 ≤ a < ∞`, the lattice sign average `z` of order `a` of `x` is at most `κ(a, 2)` times the
lattice square function `y` of `x`, where `κ(a, 2)` is `TauCeti.bestSignConstant a 2`. -/
theorem latticePower_signs_le_bestSignConstant_smul (ha : 1 ≤ a) (hy : LatticePower 2 x y)
    (hz : LatticePower (ENNReal.ofReal a)
      (fun ε : ι → ℤˣ ↦ ((2 : ℝ) ^ Fintype.card ι) ^ (-(1 / a)) • ∑ i, ε i • x i) z) :
    z ≤ (bestSignConstant a 2 : ℝ) • y :=
  latticePower_signs_le_smul_of_rademacherMoment_le ha hy hz fun v ↦
    rademacherMoment_le_bestSignConstant_mul two_pos (zero_lt_one.trans_le ha) v

end TauCeti
