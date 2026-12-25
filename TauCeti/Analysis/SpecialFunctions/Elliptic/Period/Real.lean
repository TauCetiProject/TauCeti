/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.RealPeriod
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Conjugation
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
-- Proof-only: real derivatives of complex functions.
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The period lattice of a real elliptic curve

A lattice `Λ ⊆ ℂ` stable under complex conjugation has a positive **least positive real period**
`Λ.leastPositiveRealPeriod`, and has one of exactly two shapes
(`Submodule.exists_eq_span_rectangular_or_rhombic`, in
`TauCeti.Algebra.Module.ZLattice.RealPeriod`): with `x` its least positive real period and some
`y > 0`, it is either **rectangular**, `Λ = ℤ x ⊕ ℤ y i`, or **rhombic**,
`Λ = ℤ x ⊕ ℤ (x / 2 + y i)`.

The shape is read off from the sign of the discriminant `Δ = g₂³ - 27 g₃²`, which is real for such a
lattice. With `eᵢ = ℘(uᵢ)` the values of the Weierstrass function at the three points of order two,
`Δ = 16 ((e₁ - e₂) (e₁ - e₃) (e₂ - e₃))²`. Since `℘` commutes with complex conjugation, in the
rectangular case all three `eᵢ` are real and `Δ > 0`
(`PeriodPair.weierstrassCurve_Δ_pos_of_conj_ω₂_eq_neg`), while in the rhombic case conjugation
swaps two of them and `Δ < 0` (`PeriodPair.weierstrassCurve_Δ_neg_of_conj_ω₂_eq_sub`).

For an elliptic curve `W` over `ℝ`, the period lattice of `W` over `ℂ` is stable under complex
conjugation, and its discriminant is `Δ(W)`. So it is rectangular when `Δ(W) > 0`
(`WeierstrassCurve.periodLattice_rectangular_of_pos`) and rhombic when `Δ(W) < 0`
(`WeierstrassCurve.periodLattice_rhombic_of_neg`). Classically, these are the cases in which `W(ℝ)`
has two connected components and one connected component respectively.

For a conjugation-stable lattice, `℘` and `℘'` commute with conjugation, so they are real on the
real line (`PeriodPair.ofReal_re_weierstrassP`, `PeriodPair.ofReal_re_derivWeierstrassP`), and there
the differential equation reads `(Re ℘')² = 4 (Re ℘)³ - Re g₂ Re ℘ - Re g₃`
(`PeriodPair.re_derivWeierstrassP_sq`). For every lattice, `Re ℘(t) → +∞` as `t → 0⁺`
(`PeriodPair.tendsto_re_weierstrassP`).

## Main results

* `PeriodPair.weierstrassCurve_Δ_pos_of_conj_ω₂_eq_neg`,
  `PeriodPair.weierstrassCurve_Δ_neg_of_conj_ω₂_eq_sub`: the sign of the discriminant of a
  rectangular and of a rhombic lattice.
* `PeriodPair.tendsto_re_weierstrassP`: `Re ℘(t) → +∞` as `t → 0⁺` along the real line.
* `PeriodPair.ofReal_re_weierstrassP`, `PeriodPair.ofReal_re_derivWeierstrassP`,
  `PeriodPair.re_derivWeierstrassP_sq`: for a conjugation-stable lattice, `℘` and `℘'` are real on
  the real line and satisfy the differential equation there.
* `WeierstrassCurve.leastPositiveRealPeriod_pos`,
  `WeierstrassCurve.ofReal_leastPositiveRealPeriod_mem`: the least positive real period of an
  elliptic curve over `ℝ` is a positive period.
* `WeierstrassCurve.periodLattice_rectangular_of_pos`,
  `WeierstrassCurve.periodLattice_rhombic_of_neg`: the shape of the period lattice of an elliptic
  curve over `ℝ`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §V.2.
-/

public noncomputable section

open Complex
open scoped ComplexConjugate ComplexOrder

/-! ### The sign of the discriminant of a conjugation-stable lattice -/

namespace PeriodPair

variable (L : PeriodPair)

/-- The product `(e₁ - e₂) (e₁ - e₃) (e₂ - e₃)` of the differences of the values `e₁ = ℘(ω₁ / 2)`,
`e₂ = ℘(ω₂ / 2)` and `e₃ = ℘((ω₁ + ω₂) / 2)` at the three points of order two. -/
private def halfPeriodsProd : ℂ :=
  (℘[L] (L.ω₁ / 2) - ℘[L] (L.ω₂ / 2)) * (℘[L] (L.ω₁ / 2) - ℘[L] ((L.ω₁ + L.ω₂) / 2)) *
    (℘[L] (L.ω₂ / 2) - ℘[L] ((L.ω₁ + L.ω₂) / 2))

/-- The discriminant of `L` is `16 p²` for `p = L.halfPeriodsProd`. -/
private theorem weierstrassCurve_Δ_eq_halfPeriodsProd :
    L.weierstrassCurve.Δ = 16 * L.halfPeriodsProd ^ 2 := by
  -- Every point below is `(m ω₁ + n ω₂) / 2` with `m` or `n` odd.
  have hnot (m n : ℤ) (hmn : ¬(Even m ∧ Even n)) {u : ℂ} (hu : u = (m * L.ω₁ + n * L.ω₂) / 2) :
      u ∉ L.lattice := hu ▸ (L.div_two_mem_lattice_iff m n).not.mpr hmn
  have h2 (u : ℂ) (hu : u ∈ L.lattice) : 2 * (u / 2) ∈ L.lattice := by
    rwa [mul_div_cancel₀ _ two_ne_zero]
  exact L.weierstrassCurve_Δ_eq_sixteen_mul_sq L.ω₁_div_two_notMem_lattice
    L.ω₂_div_two_notMem_lattice (hnot 1 1 (by decide) (by push_cast; ring))
    (h2 _ L.ω₁_mem_lattice) (h2 _ L.ω₂_mem_lattice)
    (h2 _ (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice))
    (hnot 1 (-1) (by decide) (by push_cast; ring)) (hnot 0 (-1) (by decide) (by push_cast; ring))
    (hnot (-1) 0 (by decide) (by push_cast; ring))

/-- If `p = s conj p` for `p = L.halfPeriodsProd` and a real `s`, then the discriminant of `L` is
the real number `s · 16 |p|²`, with `|p|² > 0`. -/
private theorem weierstrassCurve_Δ_eq_ofReal_mul_normSq {s : ℝ}
    (hs : L.halfPeriodsProd = s * conj L.halfPeriodsProd) :
    L.weierstrassCurve.Δ = (s * (16 * normSq L.halfPeriodsProd) : ℝ) ∧
      0 < 16 * normSq L.halfPeriodsProd := by
  have hp0 : L.halfPeriodsProd ≠ 0 := fun hp0 ↦
    L.weierstrassCurve_Δ_ne_zero (by rw [weierstrassCurve_Δ_eq_halfPeriodsProd, hp0]; ring)
  refine ⟨?_, mul_pos (by norm_num) (normSq_pos.mpr hp0)⟩
  rw [weierstrassCurve_Δ_eq_halfPeriodsProd, sq]
  nth_rw 1 [hs]
  push_cast
  rw [normSq_eq_conj_mul_self]
  ring

/-- **A rectangular lattice has positive discriminant**: if `ω₁` is real and `ω₂` is purely
imaginary, then `Δ = g₂³ - 27 g₃²` is positive. -/
theorem weierstrassCurve_Δ_pos_of_conj_ω₂_eq_neg (h₁ : conj L.ω₁ = L.ω₁)
    (h₂ : conj L.ω₂ = -L.ω₂) : 0 < L.weierstrassCurve.Δ := by
  have hc (z : ℂ) := (L.weierstrassP_conj_of_conj_mem (by rw [h₁]; exact L.ω₁_mem_lattice)
    (by rw [h₂]; exact neg_mem L.ω₂_mem_lattice) z).symm
  have he₁ : conj (℘[L] (L.ω₁ / 2)) = ℘[L] (L.ω₁ / 2) := by
    rw [hc, map_div₀, h₁, map_ofNat]
  have he₂ : conj (℘[L] (L.ω₂ / 2)) = ℘[L] (L.ω₂ / 2) := by
    rw [hc, map_div₀, h₂, map_ofNat, neg_div, weierstrassP_neg]
  have he₃ : conj (℘[L] ((L.ω₁ + L.ω₂) / 2)) = ℘[L] ((L.ω₁ + L.ω₂) / 2) := by
    rw [hc, map_div₀, map_add, h₁, h₂, map_ofNat]
    convert L.weierstrassP_sub_coe ((L.ω₁ + L.ω₂) / 2) ⟨L.ω₂, L.ω₂_mem_lattice⟩ using 2
    ring
  -- So `p = (e₁ - e₂) (e₁ - e₃) (e₂ - e₃)` is real, and `Δ = 16 p² = 16 |p|²`.
  obtain ⟨hΔ, hpos⟩ := L.weierstrassCurve_Δ_eq_ofReal_mul_normSq (s := 1) <| by
    simp [halfPeriodsProd, he₁, he₂, he₃]
  rw [hΔ, zero_lt_real, one_mul]
  exact hpos

/-- **A rhombic lattice has negative discriminant**: if `ω₁` is real and `conj ω₂ = ω₁ - ω₂`, then
`Δ = g₂³ - 27 g₃²` is negative. -/
theorem weierstrassCurve_Δ_neg_of_conj_ω₂_eq_sub (h₁ : conj L.ω₁ = L.ω₁)
    (h₂ : conj L.ω₂ = L.ω₁ - L.ω₂) : L.weierstrassCurve.Δ < 0 := by
  have hc (z : ℂ) := (L.weierstrassP_conj_of_conj_mem (by rw [h₁]; exact L.ω₁_mem_lattice)
    (by rw [h₂]; exact sub_mem L.ω₁_mem_lattice L.ω₂_mem_lattice) z).symm
  have he₁ : conj (℘[L] (L.ω₁ / 2)) = ℘[L] (L.ω₁ / 2) := by
    rw [hc, map_div₀, h₁, map_ofNat]
  have he₂ : conj (℘[L] (L.ω₂ / 2)) = ℘[L] ((L.ω₁ + L.ω₂) / 2) := by
    rw [hc, map_div₀, h₂, map_ofNat]
    convert (L.weierstrassP_add_coe (-((L.ω₁ + L.ω₂) / 2)) ⟨L.ω₁, L.ω₁_mem_lattice⟩).trans
      (L.weierstrassP_neg _) using 2
    ring
  have he₃ : conj (℘[L] ((L.ω₁ + L.ω₂) / 2)) = ℘[L] (L.ω₂ / 2) := by
    rw [← he₂, conj_conj]
  -- So `p = (e₁ - e₂) (e₁ - e₃) (e₂ - e₃)` satisfies `conj p = -p`, and `Δ = 16 p² = -16 |p|²`.
  obtain ⟨hΔ, hpos⟩ := L.weierstrassCurve_Δ_eq_ofReal_mul_normSq (s := -1) <| by
    simp only [halfPeriodsProd, map_mul, map_sub, he₁, he₂, he₃, ofReal_neg, ofReal_one]
    ring
  rw [hΔ, ← ofReal_zero, real_lt_real, neg_one_mul, neg_neg_iff_pos]
  exact hpos

end PeriodPair

/-! ### `℘` on the real line -/

namespace PeriodPair

open Filter Topology

/-- `Re ℘(t)` tends to `+∞` as `t → 0⁺` along the real line, since `℘(t) - 1 / t²` is continuous
at `0`. -/
theorem tendsto_re_weierstrassP (L : PeriodPair) :
    Tendsto (fun t : ℝ ↦ (℘[L] t).re) (𝓝[>] 0) atTop := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (L.weierstrassPExcept 0 t).re) 0 :=
    continuous_re.continuousAt.comp ((L.analyticAt_weierstrassPExcept 0).continuousAt.comp_of_eq
      continuous_ofReal.continuousAt ofReal_zero)
  refine (((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).atTop_add
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)).congr fun t ↦ ?_
  -- `℘(t) = 1 / t² + (℘(t) - 1 / t²)`.
  rw [← L.weierstrassPExcept_add ⟨0, zero_mem _⟩ t]
  simp [← ofReal_pow, ← ofReal_inv, add_comm]

variable {L : PeriodPair}

variable (hL : ∀ z ∈ L.lattice, conj z ∈ L.lattice)
include hL

/-- For a conjugation-stable lattice, `℘` is real on the real line. -/
theorem ofReal_re_weierstrassP (t : ℝ) : ((℘[L] t).re : ℂ) = ℘[L] t :=
  conj_eq_iff_re.mp (by rw [← L.weierstrassP_conj hL, conj_ofReal])

/-- For a conjugation-stable lattice, `℘'` is real on the real line away from the lattice, as the
derivative of the real function `t ↦ ℘(t)`. -/
theorem ofReal_re_derivWeierstrassP {t : ℝ} (ht : (t : ℂ) ∉ L.lattice) :
    ((℘'[L] t).re : ℂ) = ℘'[L] t := by
  have h := (L.hasDerivAt_weierstrassP ht).real_of_complex.ofReal_comp
  simp_rw [ofReal_re_weierstrassP hL] at h
  exact h.unique (L.hasDerivAt_weierstrassP ht).comp_ofReal

/-- For a conjugation-stable lattice, the differential equation `℘'² = 4 ℘³ - g₂ ℘ - g₃` on the
real line, in terms of real parts. -/
theorem re_derivWeierstrassP_sq {t : ℝ} (ht : (t : ℂ) ∉ L.lattice) :
    (℘'[L] t).re ^ 2 = 4 * (℘[L] t).re ^ 3 - L.g₂.re * (℘[L] t).re - L.g₃.re := by
  have h := congrArg re (L.derivWeierstrassP_sq t ht)
  rw [← ofReal_re_derivWeierstrassP hL ht, ← ofReal_re_weierstrassP hL t] at h
  simpa [← ofReal_pow] using h

end PeriodPair

/-! ### The period lattice of an elliptic curve over `ℝ` -/

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℝ) [W.IsElliptic]

/-- **The least positive real period of an elliptic curve over `ℝ` is positive.** -/
theorem leastPositiveRealPeriod_pos :
    0 < (W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod :=
  Submodule.leastPositiveRealPeriod_pos_of_conj_mem IsZLattice.span_top fun _ hz ↦
    (conj_mem_periodLattice_map_algebraMap_iff W).mpr hz

/-- **The least positive real period of an elliptic curve over `ℝ` is a period.** -/
theorem ofReal_leastPositiveRealPeriod_mem :
    ((W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod : ℂ) ∈
      (W.map (algebraMap ℝ ℂ)).periodLattice :=
  Submodule.ofReal_leastPositiveRealPeriod_mem_of_conj_mem IsZLattice.span_top fun _ hz ↦
    (conj_mem_periodLattice_map_algebraMap_iff W).mpr hz

/-- The discriminant of the curve `W` over `ℂ`, a real number, is that of a period pair spanning its
period lattice. -/
private theorem ofReal_Δ_eq {L : PeriodPair}
    (hL : (W.map (algebraMap ℝ ℂ)).periodLattice = L.lattice) :
    (W.Δ : ℂ) = L.weierstrassCurve.Δ := by
  rw [PeriodPair.weierstrassCurve_Δ, ← Δ_eq_of_periodLattice_eq hL, map_Δ, Complex.coe_algebraMap]

/-- **The period lattice of a real elliptic curve with positive discriminant is rectangular**: with
`x` its least positive real period, there is `y > 0` with `Λ = ℤ x ⊕ ℤ y i`. -/
theorem periodLattice_rectangular_of_pos (h : 0 < W.Δ) :
    ∃ y : ℝ, 0 < y ∧ (W.map (algebraMap ℝ ℂ)).periodLattice =
      Submodule.span ℤ {((W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod : ℂ),
        (y : ℂ) * I} := by
  set Λ := (W.map (algebraMap ℝ ℂ)).periodLattice
  have hΛ (z : ℂ) (hz : z ∈ Λ) : conj z ∈ Λ := (conj_mem_periodLattice_map_algebraMap_iff W).mpr hz
  obtain ⟨y, hy, hrect | hrhomb⟩ := Submodule.exists_eq_span_rectangular_or_rhombic hΛ
  · exact ⟨y, hy, hrect⟩
  -- A rhombic period lattice would have negative discriminant.
  exfalso
  set L := PeriodPair.ofReal Λ.leastPositiveRealPeriod
    (((Λ.leastPositiveRealPeriod / 2 : ℝ) : ℂ) + (y : ℂ) * I) W.leastPositiveRealPeriod_pos.ne'
    (by simp [hy.ne'])
  have hneg := L.weierstrassCurve_Δ_neg_of_conj_ω₂_eq_sub (by simp [L]) <| by
    simp only [L, PeriodPair.ofReal_ω₁, PeriodPair.ofReal_ω₂, map_add, map_mul, conj_ofReal, conj_I]
    rw [ofReal_div, ofReal_ofNat]
    ring
  rw [← W.ofReal_Δ_eq (hrhomb.trans (PeriodPair.lattice_ofReal ..).symm), ← ofReal_zero,
    real_lt_real] at hneg
  exact hneg.not_gt h

/-- **The period lattice of a real elliptic curve with negative discriminant is rhombic**: with `x`
its least positive real period, there is `y > 0` with `Λ = ℤ x ⊕ ℤ (x / 2 + y i)`. -/
theorem periodLattice_rhombic_of_neg (h : W.Δ < 0) :
    ∃ y : ℝ, 0 < y ∧ (W.map (algebraMap ℝ ℂ)).periodLattice =
      Submodule.span ℤ {((W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod : ℂ),
        (((W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod / 2 : ℝ) : ℂ) +
          (y : ℂ) * I} := by
  set Λ := (W.map (algebraMap ℝ ℂ)).periodLattice
  have hΛ (z : ℂ) (hz : z ∈ Λ) : conj z ∈ Λ := (conj_mem_periodLattice_map_algebraMap_iff W).mpr hz
  obtain ⟨y, hy, hrect | hrhomb⟩ := Submodule.exists_eq_span_rectangular_or_rhombic hΛ
  swap
  · exact ⟨y, hy, hrhomb⟩
  -- A rectangular period lattice would have positive discriminant.
  exfalso
  set L := PeriodPair.ofReal Λ.leastPositiveRealPeriod ((y : ℂ) * I)
    W.leastPositiveRealPeriod_pos.ne' (by simp [hy.ne'])
  have hpos := L.weierstrassCurve_Δ_pos_of_conj_ω₂_eq_neg (by simp [L]) <| by
    simp [L]
  rw [← W.ofReal_Δ_eq (hrect.trans (PeriodPair.lattice_ofReal ..).symm), zero_lt_real] at hpos
  exact hpos.not_gt h

end WeierstrassCurve
