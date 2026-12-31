/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import TauCeti.Algebra.Module.ZLattice.Complex
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Series
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Covolume
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic

/-!
# The Legendre relation for the quasi-periods of `ζ`

For a pair of periods `(ω₁, ω₂)` with lattice `Λ`, the quasi-periods `η(l) = ζ(z + l) - ζ(z)` of
the Weierstrass `ζ` function satisfy **Legendre's relation**

  `η(ω₁) ω₂ - η(ω₂) ω₁ = 2π i`  when `Im(ω₂ / ω₁) > 0`,

and `-2π i` for the opposite orientation (`PeriodPair.quasiPeriod_legendre`,
`PeriodPair.quasiPeriod_legendre_of_im_neg`). It is the input that turns the quasi-periodicity of
the Weierstrass `σ` function into the explicit value `e^(-2π i / N)` of the Weil pairing on the
`N`-torsion of `ℂ / Λ`.

For the lattice `ℤ z + ℤ` of a point `z` of the upper half-plane, the quasi-period of `1` is the
Eisenstein series `G₂(z) = ∑_m ∑_n (m z + n)⁻²` (`UpperHalfPlane.quasiPeriod_ω₂_periodPair`): in
the expansion of `ζ(x; ℤ z + ℤ)` along the rows of the lattice,
`ζ(x) = ∑_m (π cot (π (x - m z)) + π cot (π m z) + x ∑_n (m z + n)⁻²)`, translating `x` by `1`
leaves the `π`-periodic cotangents unchanged. Under `z ↦ -1 / z` the lattice is rescaled by
`z⁻¹` and the quasi-periods by `z`, which carries the quasi-modularity
`G₂(-1 / z) = z² G₂(z) - 2π i z` of Mathlib's `EisensteinSeries.G2_S_transform` to the relation
`η(z) = z η(1) - 2π i` (`UpperHalfPlane.quasiPeriod_ω₁_periodPair`). Every lattice is a rescaling
of some `ℤ τ + ℤ`, and rescaling multiplies `ω₁`, `ω₂` by `c` and `η` by `c⁻¹`, which gives the
general relation.

Legendre's relation also determines the unique complex-linear correction `s₂` for which
`η(l) - s₂ l = (π/A) conj(l)`, where `A` is the Lebesgue covolume of the lattice.
The coefficient `PeriodPair.sigmaCorrection` depends only on the lattice. It supplies the
quadratic exponential correction used to construct the reduced sigma function in
`Weierstrass/ReducedSigma.lean`, without requiring the sigma product here.

## Main results

* `UpperHalfPlane.hasSum_quasiPeriod_ω₂_periodPair`: `η(1; ℤ z + ℤ) = ∑_m ∑_n (m z + n)⁻²`,
  absolutely convergent in `m`.
* `UpperHalfPlane.quasiPeriod_ω₂_periodPair`: `η(1; ℤ z + ℤ) = G₂(z)`.
* `UpperHalfPlane.quasiPeriod_ω₁_periodPair`: `η(z; ℤ z + ℤ) = z η(1; ℤ z + ℤ) - 2π i`.
* `PeriodPair.quasiPeriod_legendre_covolume`: the orientation-free relation using the lattice's
  Lebesgue covolume.
* `PeriodPair.quasiPeriod_legendre`: `η(ω₁) ω₂ - η(ω₂) ω₁ = 2π i` when `Im(ω₂ / ω₁) > 0`.
* `PeriodPair.quasiPeriod_legendre_of_im_neg`: `η(ω₁) ω₂ - η(ω₂) ω₁ = -2π i` when
  `Im(ω₂ / ω₁) < 0`.
* `PeriodPair.quasiPeriod_mul_sub_quasiPeriod_mul`: the Legendre form `η(l) m - η(m) l` is
  `a d - b c` times the Legendre determinant, and
  `PeriodPair.exp_quasiPeriod_mul_sub_quasiPeriod_mul`: its exponential is `1`.
* `PeriodPair.sigmaCorrection`: the complex-linear coefficient `s₂` of the quasi-period map.
* `PeriodPair.quasiPeriod_sub_sigmaCorrection_mul`: `η(l) - s₂ l = (π/A) conj(l)`.
* `PeriodPair.weierstrassZeta_eq_of_two_mul_mem`: `ζ(t) = s₂ t + (π/A) conj(t)` when `2 t ∈ Λ`.
* `PeriodPair.eq_sigmaCorrection_iff`: uniqueness of the correction coefficient.
* `PeriodPair.sigmaCorrection_eq_of_lattice_eq`: independence from the lattice generators.
* `PeriodPair.sigmaCorrection_smul`: `s₂(c • Λ) = c⁻² s₂(Λ)` for `c ∈ ℂˣ`.
* `PeriodPair.sigmaCorrection_eq_zero_of_lattice_smul_eq_self_of_sq_ne_one` gives `s₂ = 0`
  if some `c ∈ ℂˣ` satisfies `c • Λ = Λ` and `c² ≠ 1`.

## References

* *NIST Digital Library of Mathematical Functions*, §23.2, (23.2.14); its generators are the
  half-periods, so its `η` is half of the quasi-period here.
* N. Koblitz, *Introduction to elliptic curves and modular forms*, §III.2, which identifies
  `η(1)` with `G₂` and derives the relation from the quasi-modularity of `G₂`, as here.
-/

public section

noncomputable section

open Complex PeriodPair
open scoped Real UpperHalfPlane

namespace UpperHalfPlane

open TauCeti.UpperHalfPlane

variable (z : ℍ)

/-- **The quasi-period of `1` in `ℤ z + ℤ` as a sum over rows**:
`η(1; ℤ z + ℤ) = ∑_m ∑_n (m z + n)⁻²`, the outer sum over `m ∈ ℤ` converging absolutely. -/
theorem hasSum_quasiPeriod_ω₂_periodPair :
    HasSum (fun m : ℤ ↦ rowSum (m * z))
      (z.periodPair.quasiPeriod ⟨_, z.periodPair.ω₂_mem_lattice⟩) := by
  have hx := z.periodPair.ω₁_div_two_notMem_lattice
  have hx₁ : z.periodPair.ω₁ / 2 + z.periodPair.ω₂ ∉ z.periodPair.lattice := fun h ↦
    hx (by simpa using sub_mem h z.periodPair.ω₂_mem_lattice)
  have h := (hasSum_weierstrassZeta_periodPair_rows z hx₁).sub
    (hasSum_weierstrassZeta_periodPair_rows z hx)
  rw [weierstrassZeta_add_coe z.periodPair _ ⟨_, z.periodPair.ω₂_mem_lattice⟩,
    add_sub_cancel_left] at h
  refine h.congr_fun fun m ↦ ?_
  rw [periodPair_ω₂, show (π : ℂ) * (z.periodPair.ω₁ / 2 + 1 - m * z) =
    π * (z.periodPair.ω₁ / 2 - m * z) + π by ring, cot_add_pi]
  ring

/-- **The quasi-period of `1` in `ℤ z + ℤ` is the Eisenstein series `G₂(z)`** of Mathlib's
`EisensteinSeries.G2`. -/
theorem quasiPeriod_ω₂_periodPair :
    z.periodPair.quasiPeriod ⟨_, z.periodPair.ω₂_mem_lattice⟩ = EisensteinSeries.G2 z := by
  have h : HasSum (EisensteinSeries.e2Summand · z)
      (z.periodPair.quasiPeriod ⟨_, z.periodPair.ω₂_mem_lattice⟩) :=
    (hasSum_quasiPeriod_ω₂_periodPair z).congr_fun fun m ↦ by
      simp [EisensteinSeries.e2Summand, EisensteinSeries.eisSummand, rowSum_def, one_div]
  rw [EisensteinSeries.G2, tsum_eq_of_summable_unconditional h.summable, h.tsum_eq]

/-- **The Legendre relation for `ℤ z + ℤ`**: `η(z; ℤ z + ℤ) = z η(1; ℤ z + ℤ) - 2π i`. -/
theorem quasiPeriod_ω₁_periodPair :
    z.periodPair.quasiPeriod ⟨_, z.periodPair.ω₁_mem_lattice⟩ =
      z * z.periodPair.quasiPeriod ⟨_, z.periodPair.ω₂_mem_lattice⟩ - 2 * π * Complex.I := by
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  -- `z ↦ -1 / z` carries `ℤ z + ℤ` to `z⁻¹ (ℤ z + ℤ)`, sending the period `z` to `1`
  have h := quasiPeriod_periodPair_smul ModularGroup.S z ⟨_, z.periodPair.ω₁_mem_lattice⟩
  have e : (⟨z.periodPair.ω₁ / denom ModularGroup.S z,
      (div_denom_mem_lattice_periodPair_smul_iff _ z _).mpr z.periodPair.ω₁_mem_lattice⟩ :
        (ModularGroup.S • z).periodPair.lattice) =
      ⟨_, (ModularGroup.S • z).periodPair.ω₂_mem_lattice⟩ :=
    Subtype.ext (by simp [hz])
  rw [e, quasiPeriod_ω₂_periodPair, ModularGroup.denom_S] at h
  have hG := EisensteinSeries.G2_S_transform z
  rw [quasiPeriod_ω₂_periodPair]
  apply mul_left_cancel₀ hz
  field_simp at hG
  linear_combination -h - hG

end UpperHalfPlane

namespace PeriodPair

/-- The Legendre determinant `η(ω₁) ω₂ - η(ω₂) ω₁` is unchanged by rescaling the periods. -/
private theorem quasiPeriod_legendre_smul (L : PeriodPair) (c : ℂˣ) :
    (c • L).quasiPeriod ⟨_, (c • L).ω₁_mem_lattice⟩ * (c • L).ω₂ -
        (c • L).quasiPeriod ⟨_, (c • L).ω₂_mem_lattice⟩ * (c • L).ω₁ =
      L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ * L.ω₂ - L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ * L.ω₁ := by
  have h₁ : (⟨_, (c • L).ω₁_mem_lattice⟩ : (c • L).lattice) =
      L.latticeSMulEquiv c ⟨_, L.ω₁_mem_lattice⟩ := Subtype.ext (by simp)
  have h₂ : (⟨_, (c • L).ω₂_mem_lattice⟩ : (c • L).lattice) =
      L.latticeSMulEquiv c ⟨_, L.ω₂_mem_lattice⟩ := Subtype.ext (by simp)
  rw [h₁, h₂, quasiPeriod_smul, quasiPeriod_smul, smul_ω₁, smul_ω₂]
  field_simp

/-- **Legendre's relation**, negative orientation: if `Im(ω₂ / ω₁) < 0`, then
`η(ω₁) ω₂ - η(ω₂) ω₁ = -2π i`. -/
theorem quasiPeriod_legendre_of_im_neg (L : PeriodPair) (h : (L.ω₂ / L.ω₁).im < 0) :
    L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ * L.ω₂ - L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ * L.ω₁ =
      -(2 * π * I) := by
  have h' : 0 < (L.ω₁ / L.ω₂).im := by
    rw [← inv_div, inv_im]
    exact div_pos (neg_pos.mpr h) (normSq_pos.mpr (div_ne_zero L.ω₂_ne_zero L.ω₁_ne_zero))
  have hL : L = Units.mk0 L.ω₂ L.ω₂_ne_zero • (⟨_, h'⟩ : ℍ).periodPair := by
    ext
    · simp [mul_div_cancel₀ _ L.ω₂_ne_zero]
    · simp
  rw [hL, quasiPeriod_legendre_smul, UpperHalfPlane.quasiPeriod_ω₁_periodPair]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
  ring

/-- **Legendre's relation**: if `Im(ω₂ / ω₁) > 0`, then `η(ω₁) ω₂ - η(ω₂) ω₁ = 2π i`. -/
theorem quasiPeriod_legendre (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ * L.ω₂ - L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ * L.ω₁ =
      2 * π * I := by
  -- `L' = (ω₂, ω₁)` has the same lattice as `L` and the opposite orientation
  set L' := Units.mk0 L.ω₁ L.ω₁_ne_zero • (⟨_, h⟩ : ℍ).periodPair
  have hω₁ : L'.ω₁ = L.ω₂ := by simp [L', mul_div_cancel₀ _ L.ω₁_ne_zero]
  have hω₂ : L'.ω₂ = L.ω₁ := by simp [L']
  have hlat : L.lattice = L'.lattice := by
    simp only [lattice, hω₁, hω₂, Set.pair_comm]
  have h' : (L'.ω₂ / L'.ω₁).im < 0 := by
    rw [hω₁, hω₂, ← inv_div, inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos h)
      (normSq_pos.mpr (div_ne_zero L.ω₂_ne_zero L.ω₁_ne_zero))
  have key := L'.quasiPeriod_legendre_of_im_neg h'
  rw [quasiPeriod_eq_of_lattice_eq hlat ⟨_, L.ω₁_mem_lattice⟩,
    quasiPeriod_eq_of_lattice_eq hlat ⟨_, L.ω₂_mem_lattice⟩]
  have e₁ : (⟨L.ω₁, hlat ▸ L.ω₁_mem_lattice⟩ : L'.lattice) = ⟨_, L'.ω₂_mem_lattice⟩ :=
    Subtype.ext hω₂.symm
  have e₂ : (⟨L.ω₂, hlat ▸ L.ω₂_mem_lattice⟩ : L'.lattice) = ⟨_, L'.ω₁_mem_lattice⟩ :=
    Subtype.ext hω₁.symm
  rw [e₁, e₂, ← hω₁, ← hω₂]
  linear_combination -key

/-- **The Legendre form in coordinates**: if `l = a ω₁ + b ω₂` and `m = c ω₁ + d ω₂`, then
`η(l) m - η(m) l = (a d - b c) (η(ω₁) ω₂ - η(ω₂) ω₁)`. -/
theorem quasiPeriod_mul_sub_quasiPeriod_mul (L : PeriodPair) (l m : L.lattice) {a b c d : ℤ}
    (hl : a * L.ω₁ + b * L.ω₂ = l) (hm : c * L.ω₁ + d * L.ω₂ = m) :
    L.quasiPeriod l * m - L.quasiPeriod m * l =
      (a * d - b * c) * (L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ * L.ω₂ -
        L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ * L.ω₁) := by
  rw [L.quasiPeriod_eq_intCast_mul_add l hl, L.quasiPeriod_eq_intCast_mul_add m hm, ← hl, ← hm]
  ring

/-- **The Legendre form takes values in `2π i ℤ`**: `exp(η(l) m - η(m) l) = 1` for all
`l, m ∈ Λ`. -/
theorem exp_quasiPeriod_mul_sub_quasiPeriod_mul (L : PeriodPair) (l m : L.lattice) :
    cexp (L.quasiPeriod l * m - L.quasiPeriod m * l) = 1 := by
  obtain ⟨a, b, hl⟩ := mem_lattice.mp l.property
  obtain ⟨c, d, hm⟩ := mem_lattice.mp m.property
  rw [L.quasiPeriod_mul_sub_quasiPeriod_mul l m hl hm, exp_eq_one_iff]
  rcases L.im_ω₂_div_ω₁_ne_zero.lt_or_gt with h | h
  · exact ⟨-(a * d - b * c), by rw [L.quasiPeriod_legendre_of_im_neg h]; push_cast; ring⟩
  · exact ⟨a * d - b * c, by rw [L.quasiPeriod_legendre h]; push_cast; ring⟩

open scoped ComplexConjugate

/-- The orientation-free Legendre relation, with the area expressed as Lebesgue covolume. -/
theorem quasiPeriod_legendre_covolume (L : PeriodPair) :
    L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ * L.ω₂ -
        L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ * L.ω₁ =
      (Real.pi / ZLattice.covolume L.lattice : ℝ) *
        (conj L.ω₁ * L.ω₂ - conj L.ω₂ * L.ω₁) := by
  have hδ : (conj L.ω₁ * L.ω₂).im ≠ 0 := by
    have := ZLattice.covolume_pos L.lattice MeasureTheory.volume
    rw [L.covolume_lattice] at this
    exact abs_pos.mp this
  have hdiv : (L.ω₂ / L.ω₁).im = (conj L.ω₁ * L.ω₂).im / normSq L.ω₁ := by
    simpa [mul_comm] using Complex.div_im_eq_im_mul_conj_div_normSq L.ω₂ L.ω₁
  have hdiff : conj L.ω₁ * L.ω₂ - conj L.ω₂ * L.ω₁ =
      2 * ((conj L.ω₁ * L.ω₂).im : ℂ) * I := by
    simpa [map_mul, mul_comm] using Complex.sub_conj (conj L.ω₁ * L.ω₂)
  have hnorm := normSq_pos.mpr L.ω₁_ne_zero
  have hδc : ((conj L.ω₁ * L.ω₂).im : ℂ) ≠ 0 := by exact_mod_cast hδ
  rcases hδ.lt_or_gt with hδ | hδ
  · rw [L.quasiPeriod_legendre_of_im_neg (hdiv ▸ div_neg_of_neg_of_pos hδ hnorm),
      L.covolume_lattice, abs_of_neg hδ, hdiff]
    push_cast
    field_simp [hδc]
  · rw [L.quasiPeriod_legendre (hdiv ▸ div_pos hδ hnorm), L.covolume_lattice, abs_of_pos hδ]
    rw [hdiff]
    push_cast
    field_simp [hδc]

variable (L : PeriodPair)

/-- The complex-linear correction to the quasi-period map of a lattice. Subtracting `s₂ l`
from `η(l)` leaves `π conj(l) / area(ℂ/Λ)`. -/
def sigmaCorrection : ℂ :=
  (L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ -
    (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj L.ω₁) / L.ω₁

/-- The formula for the complex-linear sigma correction in a pair of periods. -/
theorem sigmaCorrection_def :
    L.sigmaCorrection = (L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ -
      (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj L.ω₁) / L.ω₁ := (rfl)

/-- The corrected quasi-period map is conjugate-linear, with coefficient `π / area(ℂ/Λ)`. -/
theorem quasiPeriod_sub_sigmaCorrection_mul (l : L.lattice) :
    L.quasiPeriod l - L.sigmaCorrection * l =
      (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj (l : ℂ) := by
  have h₁ : L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ - L.sigmaCorrection * L.ω₁ =
      (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj L.ω₁ := by
    rw [sigmaCorrection_def, div_mul_cancel₀ _ L.ω₁_ne_zero]
    ring
  have h₂ : L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ - L.sigmaCorrection * L.ω₂ =
      (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj L.ω₂ := by
    apply mul_right_cancel₀ L.ω₁_ne_zero
    linear_combination L.ω₂ * h₁ - L.quasiPeriod_legendre_covolume
  obtain ⟨m, n, h⟩ := mem_lattice.mp l.property
  rw [L.quasiPeriod_eq_intCast_mul_add l h, ← h, map_add, map_mul, map_mul]
  simp only [map_intCast]
  linear_combination (m : ℂ) * h₁ + (n : ℂ) * h₂

/-- **`ζ (t) = s₂ t + (π / A) conj(t)` at a half-period.** For `2 t ∈ Λ`, where `A` is the
area of `ℂ / Λ`. -/
theorem weierstrassZeta_eq_of_two_mul_mem {t : ℂ} (h2t : 2 * t ∈ L.lattice) :
    L.weierstrassZeta t = L.sigmaCorrection * t +
      (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj t := by
  -- `ζ (t) = η (2 t) / 2` by `quasiPeriod_eq_two_mul_weierstrassZeta`
  have h := L.quasiPeriod_sub_sigmaCorrection_mul ⟨2 * t, h2t⟩
  rw [L.quasiPeriod_eq_two_mul_weierstrassZeta, mul_div_cancel_left₀ _ two_ne_zero] at h
  simp only [map_mul, map_ofNat] at h
  linear_combination h / 2

/-- The sigma correction is the unique coefficient making the corrected quasi-period map
conjugate-linear with coefficient `π / area(ℂ/Λ)`. -/
theorem eq_sigmaCorrection_iff (c : ℂ) :
    c = L.sigmaCorrection ↔ ∀ l : L.lattice,
      L.quasiPeriod l - c * l =
        (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj (l : ℂ) := by
  constructor
  · rintro rfl
    exact L.quasiPeriod_sub_sigmaCorrection_mul
  · intro h
    have h₁ := h ⟨_, L.ω₁_mem_lattice⟩
    have h₂ := L.quasiPeriod_sub_sigmaCorrection_mul ⟨_, L.ω₁_mem_lattice⟩
    apply mul_right_cancel₀ L.ω₁_ne_zero
    linear_combination h₂ - h₁

/-- The sigma correction is independent of the generators of the lattice. -/
theorem sigmaCorrection_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.sigmaCorrection = L'.sigmaCorrection := by
  apply Eq.symm
  refine (L.eq_sigmaCorrection_iff _).mpr fun l ↦ ?_
  rw [quasiPeriod_eq_of_lattice_eq h l]
  simpa only [h] using L'.quasiPeriod_sub_sigmaCorrection_mul ⟨l, h ▸ l.property⟩

/-- Rescaling the lattice by `c ∈ ℂˣ` scales the sigma correction by `c⁻²`. -/
@[simp]
theorem sigmaCorrection_smul (c : ℂˣ) :
    (c • L).sigmaCorrection = (c : ℂ)⁻¹ ^ 2 * L.sigmaCorrection := by
  apply Eq.symm
  refine ((c • L).eq_sigmaCorrection_iff _).mpr fun l ↦ ?_
  set l' := (L.latticeSMulEquiv c).symm l
  have hl : l = L.latticeSMulEquiv c l' := ((L.latticeSMulEquiv c).apply_symm_apply l).symm
  have hcov_pos : (ZLattice.covolume L.lattice MeasureTheory.volume : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ZLattice.covolume_pos L.lattice MeasureTheory.volume).ne'
  have hc : (c : ℂ) ≠ 0 := c.ne_zero
  have hconj : conj (c : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc
  rw [hl, quasiPeriod_smul, coe_latticeSMulEquiv, map_mul, covolume_lattice_smul]
  have hL := L.quasiPeriod_sub_sigmaCorrection_mul l'
  push_cast at hL ⊢
  rw [← Complex.mul_conj']
  field_simp [hc, hconj, hcov_pos] at hL ⊢
  linear_combination hL

/-- A scaling symmetry whose square differs from `1` forces the sigma correction to vanish. -/
theorem sigmaCorrection_eq_zero_of_lattice_smul_eq_self_of_sq_ne_one {c : ℂˣ}
    (hL : (c • L).lattice = L.lattice) (hc : (c : ℂ) ^ 2 ≠ 1) :
    L.sigmaCorrection = 0 := by
  by_contra hne
  have hscale := (L.sigmaCorrection_smul c).symm.trans (sigmaCorrection_eq_of_lattice_eq hL)
  have hinv := (mul_eq_right₀ hne).mp hscale
  rw [inv_pow, inv_eq_one] at hinv
  exact hc hinv

end PeriodPair
