/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.Analysis.Contour.Residue.Quotient
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.NumberTheory.ModularForms.EllipticPoints
public import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# The level-one modular invariant

The classical modular invariant is the quotient `E₄³ / Δ`.  The denominator has no zeros in
the upper half-plane, so the quotient is holomorphic there.  Its weight is zero: the weight
factors of its numerator and denominator cancel under the modular group.  The identity
`j - 1728 = E₆² / Δ` identifies the fibres above `0` and `1728` with the zero loci of
`E₄` and `E₆`, respectively.

At the two elliptic points `ρ = e^{2πi/3}` and `i` the orders are exact: `E₄` vanishes at `ρ`
and `E₆` at `i`, both to order one, so `j` vanishes to order `3` at `ρ` and `j - 1728` to order
`2` at `i`.  These are the ramification data of `j` over the elliptic points.  Orders are read
in the coordinate of `ℂ`, as the analytic order of the composite with `ofComplex`.

At the cusp `j` has a simple pole.  In the coordinate `q = e^{2πiτ}` the product `q j` is
holomorphic, and its `q`-expansion is pinned down by `q j · Δ = q E₄³`; dividing by `q` gives
the `q`-expansion of `j`, which begins `j = q⁻¹ + 744 + 196884 q + ⋯`. The same coefficients
form the Laurent `q`-expansion of `j` at `i∞`, a Laurent series of order `-1`.

## Implementation notes

The vanishing comes from the stabilizers: `S` fixes `i` and `S * T` fixes `ρ`, with automorphy
factors `iᵏ` and `(ρ + 1)ᵏ` in weight `k`, so a form invariant under `S` vanishes at `i` unless
`4 ∣ k`, and one invariant under `S * T` vanishes at `ρ` unless `6 ∣ k`
(`TauCeti.NumberTheory.ModularForms.EllipticPoints`); in particular `E₆` vanishes at `i` and
`E₄` at `ρ`.  That the zeros are simple comes from Ramanujan's formulas
`D E₄ = (E₂ E₄ - E₆) / 3` and `D E₆ = (E₂ E₆ - E₄²) / 2`
(Mathlib's `Derivative.normalizedDerivOfComplex_E₄` and `Derivative.normalizedDerivOfComplex_E₆`):
at a zero of `E₄` the derivative is `-E₆ / 3`, and at a zero of `E₆` it is `-E₄² / 2`, neither
of which vanishes because `Δ = (E₄³ - E₆²) / 1728` has no zeros.

## Main results

* `TauCeti.ModularForm.j`, `TauCeti.ModularForm.j_smul`, `TauCeti.ModularForm.j_smul_SL2Z`,
  `TauCeti.ModularForm.j_sub_1728`: the invariant, its modular invariance, and the identity
  `j - 1728 = E₆² / Δ`.
* `TauCeti.ModularForm.E₄_ρ`, `TauCeti.ModularForm.E₆_I`: the elliptic zeros of `E₄` and `E₆`.
* `TauCeti.ModularForm.j_ρ`, `TauCeti.ModularForm.j_I`: `j ρ = 0` and `j i = 1728`.
* `TauCeti.ModularForm.analyticOrderAt_j_comp_ofComplex_ρ`: `j` vanishes to order `3` at `ρ`.
* `TauCeti.ModularForm.analyticOrderAt_j_sub_1728_comp_ofComplex_I`: `j - 1728` vanishes to
  order `2` at `i`.
* `TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty`,
  `TauCeti.ModularForm.analyticAt_cuspFunction_qParam_mul_j`: `q j → 1` at `i∞`, and `q j` is
  analytic in `q` at the cusp.
* `TauCeti.ModularForm.infinite_range_j`: `j` takes infinitely many values.
* `TauCeti.ModularForm.meromorphicAt_cuspFunction_j`,
  `TauCeti.ModularForm.meromorphicOrderAt_cuspFunction_j`: `j` is meromorphic in its width-one
  q-coordinate, with a simple pole at zero.
* `TauCeti.ModularForm.hasSum_j_sub_inv_qParam`: the `q`-expansion `j = q⁻¹ + ∑ₘ cₘ₊₁ qᵐ`, with
  `cₘ` the coefficients of `q j`.
* `TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_one`,
  `TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_two`: the coefficients `744` and `196884`.
* `TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast`,
  `TauCeti.ModularForm.exists_laurentQExpansion_j_coeff_eq_intCast`,
  `TauCeti.ModularForm.laurentQExpansion_j_mem_map_rangeS`: these coefficients are
  integers, so the Laurent `q`-expansion of `j` lifts along any ring homomorphism to `ℂ`.
* `TauCeti.ModularForm.mapRingHom_laurentQExpansion_j`: every complex ring endomorphism fixes the
  Laurent `q`-expansion of `j`, at every positive integer period.
* `TauCeti.ModularForm.j_J_smul`: `j (-conj τ) = conj (j τ)`, from the integrality of these
  coefficients; hence `j τ` is real whenever `2 * τ.re` is an integer
  (`TauCeti.ModularForm.im_j_eq_zero_of_two_mul_re_eq_intCast`).
* `TauCeti.ModularForm.laurentQExpansion_j`,
  `TauCeti.ModularForm.orderTop_laurentQExpansion_j` and
  `TauCeti.ModularForm.order_laurentQExpansion_j`: the Laurent `q`-expansion of `j`, of
  order `-1` and leading coefficient `1`
  (`TauCeti.ModularForm.leadingCoeff_laurentQExpansion_j`); its first coefficients are
  `TauCeti.ModularForm.laurentQExpansion_j_coeff_neg_one`,
  `TauCeti.ModularForm.laurentQExpansion_j_coeff_zero` and
  `TauCeti.ModularForm.laurentQExpansion_j_coeff_one`.

## References

* J.-P. Serre, *A Course in Arithmetic*, VII.3 — the normalization of `j` and the discriminant
  identity; the orders of `E₄`, `E₆` and `j` at the elliptic points; VII.4 — the expansion
  `j = q⁻¹ + 744 + 196884 q + ⋯`.
* D. Zagier, *Elliptic modular forms and their applications*, in *The 1-2-3 of Modular Forms*,
  §5.1, Proposition 15, (54) — Ramanujan's differential equations for `E₂`, `E₄`, `E₆`.
-/

public noncomputable section

open UpperHalfPlane MatrixGroups ModularForm Matrix.SpecialLinearGroup Filter Topology Function Set
open _root_.UpperHalfPlane (I)
open scoped Manifold MatrixGroups

namespace TauCeti.ModularForm

/-- The normalized modular invariant `j = E₄³ / Δ` on the upper half-plane. -/
def j (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z

-- A simp attribute here would make the `j_smul` and fibre simp lemmas fail `simpNF`.
theorem j_apply (z : ℍ) : j z = E₄ z ^ 3 / discriminant z := by rfl

/-- The modular invariant is holomorphic on the upper half-plane. -/
theorem j_mdifferentiable : MDiff j := by
  exact (ModularForm.holo' E₄).pow 3 |>.div (CuspForm.discriminant.holo') discriminant_ne_zero

/-- The modular invariant, read in the coordinate of `ℂ`, is analytic at every point of the upper
half-plane. -/
theorem analyticAt_j_comp_ofComplex (z : ℍ) : AnalyticAt ℂ (j ∘ ofComplex) z :=
  UpperHalfPlane.analyticAt_comp_ofComplex j_mdifferentiable z.im_pos

-- Not `@[simp]`: `ModularGroup.sl_moeb` simplifies its left side, so it fails `simpNF`.
/-- The weight factors cancel, so `j` is invariant under the action of `SL₂(ℤ)` on the upper
half-plane: `j (γ τ) = j τ`. -/
theorem j_smul_SL2Z (γ : SL(2, ℤ)) (z : ℍ) : j (γ • z) = j z := by
  have hγ : mapGL ℝ γ ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨γ, rfl⟩
  have hE : (⇑(E₄.pow 3) ∣[(12 : ℤ)] (mapGL ℝ γ)) = ⇑(E₄.pow 3) := by
    simpa using SlashInvariantForm.slash_action_eqn (E₄.pow 3) _ hγ
  have hΔ : (⇑CuspForm.discriminant ∣[(12 : ℤ)] (mapGL ℝ γ)) =
      ⇑CuspForm.discriminant := by
    simpa using SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ hγ
  have h : (⇑(E₄.pow 3) / ⇑CuspForm.discriminant) ∣[(12 : ℤ) - 12] γ =
      ⇑(E₄.pow 3) / ⇑CuspForm.discriminant := by
    rw [div_slash_SL2]
    -- The `SL₂` slash action uses `mapGL ℝ γ` definitionally, as in `hE` and `hΔ`.
    change (⇑(E₄.pow 3) ∣[(12 : ℤ)] (mapGL ℝ γ)) /
      (⇑CuspForm.discriminant ∣[(12 : ℤ)] (mapGL ℝ γ)) = _
    rw [hE, hΔ]
  have hpow (w : ℍ) : (E₄.pow 3) w = E₄ w ^ 3 := by
    exact congrFun (ModularForm.coe_pow E₄ 3) w
  simpa [SL_slash_apply, j, hpow] using congrFun h z

/-- The weight factors cancel, so `j` is invariant under `SL₂(ℤ)`, acting through
`SL₂(ℝ)`. -/
@[simp]
theorem j_smul (γ : SL(2, ℤ)) (z : ℍ) :
    j ((map (Int.castRingHom ℝ) γ) • z) = j z := by
  rw [map_intCastRingHom_smul]
  exact j_smul_SL2Z γ z

/-- The identity `j - 1728 = E₆² / Δ`. -/
theorem j_sub_1728 (z : ℍ) : j z - 1728 = E₆ z ^ 2 / discriminant z := by
  have hΔ : (1728 : ℂ) * discriminant z = E₄ z ^ 3 - E₆ z ^ 2 := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [j_apply]
  field_simp [discriminant_ne_zero z]
  linear_combination -hΔ

/-- The zero fibre of `j` is exactly the zero locus of `E₄`. -/
@[simp]
theorem j_eq_zero_iff (z : ℍ) : j z = 0 ↔ E₄ z = 0 := by
  simp [j_apply, discriminant_ne_zero z]

/-- The fibre of `j` above `1728` is exactly the zero locus of `E₆`. -/
@[simp]
theorem j_eq_1728_iff (z : ℍ) : j z = 1728 ↔ E₆ z = 0 := by
  rw [← sub_eq_zero, j_sub_1728]
  simp [discriminant_ne_zero z]

/-! ### The elliptic points -/

open _root_.ModularGroup

/-- `E₄` vanishes at `ρ`. -/
@[simp]
theorem E₄_ρ : E₄ ρ = 0 :=
  apply_ρ_eq_zero_of_not_dvd (Γ := 𝒮ℒ) ⟨S * T, rfl⟩ E₄ (by decide)

/-- `E₆` vanishes at `i`. -/
@[simp]
theorem E₆_I : E₆ I = 0 :=
  apply_I_eq_zero_of_not_dvd (Γ := 𝒮ℒ) ⟨S, rfl⟩ E₆ (by decide)

/-- `E₄` and `E₆` have no common zero, since `E₄³ - E₆² = 1728 Δ` and `Δ` has none: where `E₄`
vanishes, `E₆` does not. -/
theorem E₆_ne_zero_of_E₄_eq_zero {τ : ℍ} (h : E₄ τ = 0) : E₆ τ ≠ 0 := by
  intro h₆
  have hΔ := discriminant_eq_E₄_cube_sub_E₆_sq τ
  simp [h, h₆, discriminant_ne_zero] at hΔ

/-- `E₄` and `E₆` have no common zero, since `E₄³ - E₆² = 1728 Δ` and `Δ` has none: where `E₆`
vanishes, `E₄` does not. -/
theorem E₄_ne_zero_of_E₆_eq_zero {τ : ℍ} (h : E₆ τ = 0) : E₄ τ ≠ 0 :=
  fun h₄ ↦ E₆_ne_zero_of_E₄_eq_zero h₄ h

/-- `E₆` does not vanish at `ρ`. -/
theorem E₆_ρ_ne_zero : E₆ ρ ≠ 0 :=
  E₆_ne_zero_of_E₄_eq_zero E₄_ρ

/-- `E₄` does not vanish at `i`. -/
theorem E₄_I_ne_zero : E₄ I ≠ 0 :=
  E₄_ne_zero_of_E₆_eq_zero E₆_I

/-- The complex-coordinate derivative of `E₄` is nonzero at every upper-half-plane zero. -/
theorem deriv_E₄_comp_ofComplex_ne_zero_of_eq_zero {z : ℍ} (hz : E₄ z = 0) :
    deriv (E₄ ∘ ofComplex) (z : ℂ) ≠ 0 := by
  intro h
  apply E₆_ne_zero_of_E₄_eq_zero hz
  have hD := congrFun Derivative.normalizedDerivOfComplex_E₄ z
  rw [Derivative.normalizedDerivOfComplex, h, mul_zero] at hD
  simpa [hz] using hD

/-- The complex-coordinate derivative of `E₆` is nonzero at every upper-half-plane zero. -/
theorem deriv_E₆_comp_ofComplex_ne_zero_of_eq_zero {z : ℍ} (hz : E₆ z = 0) :
    deriv (E₆ ∘ ofComplex) (z : ℂ) ≠ 0 := by
  intro h
  apply E₄_ne_zero_of_E₆_eq_zero hz
  have hD := congrFun Derivative.normalizedDerivOfComplex_E₆ z
  rw [Derivative.normalizedDerivOfComplex, h, mul_zero] at hD
  simpa [hz] using hD

/-- The value `j ρ = 0`. -/
@[simp]
theorem j_ρ : j ρ = 0 := by
  simp

/-- The value `j i = 1728`. -/
@[simp]
theorem j_I : j I = 1728 := by
  simp

/-- Every zero of `E₄` in the upper half-plane is simple in the complex coordinate. -/
theorem analyticOrderAt_E₄_comp_ofComplex_of_eq_zero {z : ℍ} (hz : E₄ z = 0) :
    analyticOrderAt (E₄ ∘ ofComplex) (z : ℂ) = 1 := by
  refine (UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo E₄) z.im_pos)
    |>.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simpa only [Function.comp_apply, ofComplex_apply] using hz)
      (deriv_E₄_comp_ofComplex_ne_zero_of_eq_zero hz)

/-- `E₄` has a simple zero at `ρ`. -/
@[simp]
theorem analyticOrderAt_E₄_comp_ofComplex_ρ :
    analyticOrderAt (E₄ ∘ ofComplex) (ρ : ℂ) = 1 :=
  analyticOrderAt_E₄_comp_ofComplex_of_eq_zero E₄_ρ

/-- Every zero of `E₆` in the upper half-plane is simple in the complex coordinate. -/
theorem analyticOrderAt_E₆_comp_ofComplex_of_eq_zero {z : ℍ} (hz : E₆ z = 0) :
    analyticOrderAt (E₆ ∘ ofComplex) (z : ℂ) = 1 := by
  refine (UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo E₆) z.im_pos)
    |>.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simpa only [Function.comp_apply, ofComplex_apply] using hz)
      (deriv_E₆_comp_ofComplex_ne_zero_of_eq_zero hz)

/-- `E₆` has a simple zero at `i`. -/
@[simp]
theorem analyticOrderAt_E₆_comp_ofComplex_I :
    analyticOrderAt (E₆ ∘ ofComplex) Complex.I = 1 := by
  rw [← coe_I]
  exact analyticOrderAt_E₆_comp_ofComplex_of_eq_zero E₆_I

/-- The order of `fⁿ / Δ` is `n` times the order of `f`, as `Δ` has no zeros. -/
private lemma analyticOrderAt_pow_div_discriminant {f : ℍ → ℂ} (hf : MDiff f) (n : ℕ)
    (z : ℍ) :
    analyticOrderAt (fun w ↦ f (ofComplex w) ^ n / discriminant (ofComplex w)) z =
      n • analyticOrderAt (f ∘ ofComplex) z := by
  have hf' := UpperHalfPlane.analyticAt_comp_ofComplex hf z.im_pos
  have hΔ : (discriminant ∘ ofComplex) (z : ℂ) ≠ 0 := by
    simpa [ofComplex_apply] using discriminant_ne_zero z
  have hΔinv : AnalyticAt ℂ (discriminant ∘ ofComplex)⁻¹ z :=
    (UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo CuspForm.discriminant)
      z.im_pos).inv hΔ
  have heq : (fun w ↦ f (ofComplex w) ^ n / discriminant (ofComplex w)) =
      (f ∘ ofComplex) ^ n * (discriminant ∘ ofComplex)⁻¹ := by
    funext w
    simp [div_eq_mul_inv]
  rw [heq, analyticOrderAt_mul (hf'.pow n) hΔinv, analyticOrderAt_pow hf',
    hΔinv.analyticOrderAt_eq_zero.mpr (inv_ne_zero hΔ), add_zero]

/-- The modular invariant vanishes to order exactly `3` at the elliptic point `ρ`. -/
@[simp]
theorem analyticOrderAt_j_comp_ofComplex_ρ : analyticOrderAt (j ∘ ofComplex) (ρ : ℂ) = 3 := by
  have heq : j ∘ ofComplex = fun w ↦ E₄ (ofComplex w) ^ 3 / discriminant (ofComplex w) := by
    funext w
    simp [j_apply]
  rw [heq, analyticOrderAt_pow_div_discriminant (ModularFormClass.holo E₄),
    analyticOrderAt_E₄_comp_ofComplex_ρ]
  simp

/-- The function `j - 1728` vanishes to order exactly `2` at the elliptic point `i`. -/
@[simp]
theorem analyticOrderAt_j_sub_1728_comp_ofComplex_I :
    analyticOrderAt ((j - 1728) ∘ ofComplex) Complex.I = 2 := by
  have heq : (j - 1728) ∘ ofComplex =
      fun w ↦ E₆ (ofComplex w) ^ 2 / discriminant (ofComplex w) := by
    funext w
    simp [j_sub_1728]
  rw [heq, ← coe_I, analyticOrderAt_pow_div_discriminant (ModularFormClass.holo E₆), coe_I,
    analyticOrderAt_E₆_comp_ofComplex_I]
  simp

/-! ### The `q`-expansion

`j` has a simple pole at the cusp, so its expansion is that of the holomorphic function `q j`,
divided by `q`.  Writing `q = e^{2πiτ}`, the expansion begins `j = q⁻¹ + 744 + 196884 q + ⋯`. -/

local notation "𝕢" => Function.Periodic.qParam

/-- The modular invariant is `1`-periodic, read on `ℂ` through `ofComplex`. -/
theorem periodic_j_comp_ofComplex : Function.Periodic (j ∘ ofComplex) 1 :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    have hE := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₄ τ one_mem_strictPeriods_SL
    have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
      one_mem_strictPeriods_SL
    rw [CuspForm.coe_discriminant] at hΔ
    rw [j_apply, j_apply, hE, hΔ]

/-- The function `q j` is `1`-periodic, read on `ℂ` through `ofComplex`. -/
theorem periodic_qParam_mul_j_comp_ofComplex :
    Function.Periodic ((fun τ : ℍ ↦ 𝕢 1 τ * j τ) ∘ ofComplex) 1 := by
  simpa using (TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex).mul
    periodic_j_comp_ofComplex

/-- The function `q j` is holomorphic on the upper half-plane. -/
theorem mdifferentiable_qParam_mul_j : MDiff (fun τ : ℍ ↦ 𝕢 1 τ * j τ) :=
  (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).mul
    j_mdifferentiable

/-- The pole of `j` at the cusp is simple with leading coefficient `1`: `q j → 1` at `i∞`. -/
theorem tendsto_qParam_mul_j_atImInfty :
    Tendsto (fun τ : ℍ ↦ 𝕢 1 τ * j τ) atImInfty (𝓝 1) := by
  have h := ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).pow 3).div
    tendsto_discriminant_div_qParam_atImInfty one_ne_zero
  simp only [one_pow, div_one] at h
  refine h.congr fun τ ↦ ?_
  simp only [Pi.div_apply, j_apply]
  field_simp [Function.Periodic.qParam_ne_zero, discriminant_ne_zero]

/-- The function `q j` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_qParam_mul_j : IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 1 τ * j τ) :=
  tendsto_qParam_mul_j_atImInfty.isBigO_one ℝ

/-- The modular invariant takes infinitely many values: `q j → 1` at `i∞` while `q → 0`, so `j` is
unbounded. -/
theorem infinite_range_j : (Set.range j).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.isBounded.exists_norm_le
  have h0 : Tendsto (fun τ : ℍ ↦ 𝕢 1 τ * j τ) atImInfty (𝓝 0) :=
    squeeze_zero_norm (a := fun τ : ℍ ↦ ‖𝕢 1 τ‖ * B) (fun τ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _ ⟨τ, rfl⟩) (norm_nonneg _))
      (by simpa using (qParam_tendsto_atImInfty one_pos).norm.mul_const B)
  exact one_ne_zero (tendsto_nhds_unique tendsto_qParam_mul_j_atImInfty h0)

/-- The cusp function of `q j` is analytic at `q = 0`, so `j`, read in the coordinate `q`, is
meromorphic at the cusp. -/
theorem analyticAt_cuspFunction_qParam_mul_j :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)) 0 :=
  analyticAt_cuspFunction_zero one_pos periodic_qParam_mul_j_comp_ofComplex
    mdifferentiable_qParam_mul_j isBoundedAtImInfty_qParam_mul_j

/-- The `q`-expansion of `q j` converges to `q j` on the whole upper half-plane. -/
theorem hasSum_qExpansion_qParam_mul_j (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff m • 𝕢 1 τ ^ m)
      (𝕢 1 τ * j τ) :=
  hasSum_qExpansion one_pos periodic_qParam_mul_j_comp_ofComplex mdifferentiable_qParam_mul_j
    isBoundedAtImInfty_qParam_mul_j τ

/-- The `q`-expansion of `q j` is determined by `q j · Δ = q E₄³`: its product with the
expansion of `Δ` is `X` times the cube of the expansion of `E₄`. -/
theorem qExpansion_qParam_mul_j_mul_qExpansion_discriminant :
    qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ) * qExpansion 1 discriminant =
      PowerSeries.X * qExpansion 1 E₄ ^ 3 := by
  have hΔ : AnalyticAt ℂ (cuspFunction 1 CuspForm.discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant, Nat.cast_one] using
      TauCeti.ModularForm.analyticAt_cuspFunction_discriminant (N := 1)
  have hE := ModularFormClass.analyticAt_cuspFunction_zero (E₄.pow 3) one_pos
    one_mem_strictPeriods_SL
  have hq := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1
  have hfun : (fun τ : ℍ ↦ 𝕢 1 τ * j τ) * ⇑CuspForm.discriminant =
      (fun τ : ℍ ↦ 𝕢 1 τ) * ⇑(E₄.pow 3) := by
    rw [ModularForm.coe_pow]
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply, CuspForm.coe_discriminant, j_apply]
    field_simp [discriminant_ne_zero]
  rw [← CuspForm.coe_discriminant, ← qExpansion_mul analyticAt_cuspFunction_qParam_mul_j hΔ,
    hfun, qExpansion_mul hq hE, TauCeti.UpperHalfPlane.qExpansion_qParam one_pos,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

/-- The coefficient of `qⁿ⁺¹` in `q j · Δ = q E₄³`, as an identity of power-series
coefficients. -/
private lemma coeff_succ_qExpansion_qParam_mul_j_mul (n : ℕ) :
    (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ) * qExpansion 1 discriminant).coeff (n + 1) =
      (qExpansion 1 E₄ ^ 3).coeff n := by
  rw [qExpansion_qParam_mul_j_mul_qExpansion_discriminant, PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of `q j` is `1`: the leading term of `j` is `q⁻¹`. -/
theorem qExpansion_qParam_mul_j_coeff_zero :
    (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff 0 = 1 := by
  have h := coeff_succ_qExpansion_qParam_mul_j_mul 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  simpa [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, discriminant_qExpansion_coeff_zero,
    discriminant_qExpansion_coeff_one] using h

/-- The analytic cusp function of `q j` takes the value `1` at zero. -/
@[simp]
theorem cuspFunction_qParam_mul_j_zero :
    cuspFunction 1 (fun τ : ℍ ↦ Periodic.qParam 1 τ * j τ) 0 = 1 := by
  simpa [UpperHalfPlane.qExpansion_coeff] using qExpansion_qParam_mul_j_coeff_zero

/-- In a punctured neighbourhood of zero, `j` in its width-one q-coordinate is the
analytic cusp function of `q j` divided by `q`. -/
theorem cuspFunction_j_eventuallyEq :
    cuspFunction 1 j =ᶠ[𝓝[≠] 0]
      fun q ↦ cuspFunction 1 (fun τ : ℍ ↦ Periodic.qParam 1 τ * j τ) q / q := by
  filter_upwards [TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq one_pos 1 j,
    self_mem_nhdsWithin] with q h₁ hq
  simp only [pow_one] at h₁
  rw [h₁, mul_div_cancel_left₀ _ hq]

/-- The modular invariant is meromorphic at zero in its width-one q-coordinate. -/
theorem meromorphicAt_cuspFunction_j : _root_.MeromorphicAt (cuspFunction 1 j) 0 :=
  (analyticAt_cuspFunction_qParam_mul_j.meromorphicAt.div analyticAt_id.meromorphicAt).congr
    cuspFunction_j_eventuallyEq.symm

/-- The modular invariant has order exactly `-1` at zero in its width-one q-coordinate. -/
@[simp]
theorem meromorphicOrderAt_cuspFunction_j :
    _root_.meromorphicOrderAt (cuspFunction 1 j) 0 = -1 := by
  rw [_root_.meromorphicOrderAt_congr cuspFunction_j_eventuallyEq]
  exact TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one
    analyticAt_cuspFunction_qParam_mul_j
    (by rw [cuspFunction_qParam_mul_j_zero]; exact one_ne_zero)
    (h := id) analyticAt_id rfl (by simp)

/-- `qExpansion_qParam_mul_j_coeff_zero` in the `constantCoeff` form `simp` normalizes to. -/
private lemma constantCoeff_qExpansion_qParam_mul_j :
    PowerSeries.constantCoeff (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, qExpansion_qParam_mul_j_coeff_zero]

/-- The `q`-coefficient of `q j` is `744`, the constant term of `j`. -/
theorem qExpansion_qParam_mul_j_coeff_one :
    (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff 1 = 744 := by
  have h := coeff_succ_qExpansion_qParam_mul_j_mul 1
  simp [constantCoeff_qExpansion_qParam_mul_j, pow_succ, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_succ, discriminant_qExpansion_coeff_zero,
    discriminant_qExpansion_coeff_one, discriminant_qExpansion_coeff_two, E₄_qExpansion_coeff_one,
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  linear_combination h

/-- The `q²`-coefficient of `q j` is `196884`, the coefficient of `q` in `j`. -/
theorem qExpansion_qParam_mul_j_coeff_two :
    (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff 2 = 196884 := by
  have h := coeff_succ_qExpansion_qParam_mul_j_mul 2
  simp [constantCoeff_qExpansion_qParam_mul_j, qExpansion_qParam_mul_j_coeff_one, pow_succ,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, discriminant_qExpansion_coeff_zero,
    discriminant_qExpansion_coeff_one, discriminant_qExpansion_coeff_two,
    discriminant_qExpansion_coeff_three, E₄_qExpansion_coeff_one, E₄_qExpansion_coeff_two,
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  linear_combination h

/-- **The `q`-expansion of `j`.**  For every `τ` in the upper half-plane,
`j τ - q⁻¹ = ∑ₘ cₘ₊₁ qᵐ`, where `cₘ` are the `q`-expansion coefficients of `q j`; thus
`j = q⁻¹ + 744 + 196884 q + ⋯`. -/
theorem hasSum_j_sub_inv_qParam (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff (m + 1) • 𝕢 1 τ ^ m)
      (j τ - (𝕢 1 τ)⁻¹) := by
  have hq : 𝕢 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have h := ((hasSum_nat_add_iff' 1).mpr (hasSum_qExpansion_qParam_mul_j τ)).mul_left
    (𝕢 1 τ)⁻¹
  convert h using 1
  · funext m
    simp only [smul_eq_mul, pow_succ]
    field_simp
  · simp only [Finset.range_one, Finset.sum_singleton, qExpansion_qParam_mul_j_coeff_zero,
      pow_zero, smul_eq_mul, mul_one]
    field_simp

/-- The constant term of `j` is `744`: `j - q⁻¹ → 744` at `i∞`. -/
theorem tendsto_j_sub_inv_qParam_atImInfty :
    Tendsto (fun τ : ℍ ↦ j τ - (𝕢 1 τ)⁻¹) atImInfty (𝓝 744) := by
  simpa [qExpansion_qParam_mul_j_coeff_one] using
    tendsto_atImInfty_of_hasSum_qExpansion one_pos hasSum_j_sub_inv_qParam

/-- The Laurent `q`-expansion of `j` is `q⁻¹` times the `q`-expansion of `q j`. -/
theorem laurentQExpansion_j :
    UpperHalfPlane.laurentQExpansion 1 j =
      HahnSeries.single (-1) 1 * (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ) : LaurentSeries ℂ) := by
  simpa using UpperHalfPlane.laurentQExpansion_eq one_pos meromorphicAt_cuspFunction_j (k := 1)
    (by simp)

/-- The Laurent `q`-expansion of `j` has order `-1`: `j` has a simple pole at `i∞`. -/
@[simp]
theorem orderTop_laurentQExpansion_j : (UpperHalfPlane.laurentQExpansion 1 j).orderTop = -1 := by
  rw [UpperHalfPlane.orderTop_laurentQExpansion meromorphicAt_cuspFunction_j,
    meromorphicOrderAt_cuspFunction_j]

/-- The Laurent `q`-coefficients of `j` are those of `q j`, shifted down by one. -/
theorem laurentQExpansion_j_coeff_natCast_sub_one (n : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1 j).coeff ((n : ℤ) - 1) =
      (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff n := by
  simpa using UpperHalfPlane.laurentQExpansion_coeff_natCast_sub one_pos
    meromorphicAt_cuspFunction_j (k := 1) (by simp) n

/-- The leading Laurent `q`-coefficient of `j` is `1`, the coefficient of `q⁻¹`. -/
@[simp]
theorem laurentQExpansion_j_coeff_neg_one :
    (UpperHalfPlane.laurentQExpansion 1 j).coeff (-1) = 1 := by
  simpa [constantCoeff_qExpansion_qParam_mul_j] using laurentQExpansion_j_coeff_natCast_sub_one 0

/-- The Laurent `q`-expansion of `j` has order `-1`. -/
@[simp]
theorem order_laurentQExpansion_j : (UpperHalfPlane.laurentQExpansion 1 j).order = -1 := by
  have hne : UpperHalfPlane.laurentQExpansion 1 j ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, orderTop_laurentQExpansion_j]
    exact WithTop.coe_ne_top
  exact WithTop.coe_injective (by
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, orderTop_laurentQExpansion_j]
    norm_num)

/-- The Laurent `q`-expansion of `j` has leading coefficient `1`. -/
@[simp]
theorem leadingCoeff_laurentQExpansion_j :
    (UpperHalfPlane.laurentQExpansion 1 j).leadingCoeff = 1 := by
  rw [HahnSeries.leadingCoeff_eq, order_laurentQExpansion_j, laurentQExpansion_j_coeff_neg_one]

/-- The constant Laurent `q`-coefficient of `j` is `744`. -/
@[simp]
theorem laurentQExpansion_j_coeff_zero : (UpperHalfPlane.laurentQExpansion 1 j).coeff 0 = 744 := by
  simpa [qExpansion_qParam_mul_j_coeff_one] using laurentQExpansion_j_coeff_natCast_sub_one 1

/-- The Laurent `q`-coefficient of `q` in `j` is `196884`. -/
@[simp]
theorem laurentQExpansion_j_coeff_one :
    (UpperHalfPlane.laurentQExpansion 1 j).coeff 1 = 196884 := by
  simpa [qExpansion_qParam_mul_j_coeff_two] using laurentQExpansion_j_coeff_natCast_sub_one 2

/-- **The `q`-expansion of `q j` has integer coefficients.** It is the quotient of `q E₄³` by
`Δ = q + ⋯`, and both have integer coefficients. -/
theorem exists_qExpansion_qParam_mul_j_coeff_eq_intCast (n : ℕ) :
    ∃ m : ℤ, (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff n = m := by
  have hE : qExpansion 1 E₄ ∈ (PowerSeries.map (Int.castRingHom ℂ)).range :=
    (PowerSeries.mem_map_range _).mpr fun n ↦ by
      obtain ⟨m, hm⟩ := exists_E₄_qExpansion_coeff_eq_intCast n
      exact ⟨m, hm.symm⟩
  have hE₃ := (PowerSeries.mem_map_range _).mp (pow_mem hE 3)
  have h := PowerSeries.coeff_mem_of_coeff_mul_mem (R := (Int.castRingHom ℂ).range) (m := 1)
    (D := qExpansion 1 discriminant) (by simp [discriminant_qExpansion_coeff_zero])
    discriminant_qExpansion_coeff_one
    (fun i ↦ by
      obtain ⟨m, hm⟩ := exists_discriminant_qExpansion_coeff_eq_intCast i
      exact ⟨m, hm.symm⟩)
    (fun i ↦ by
      rw [qExpansion_qParam_mul_j_mul_qExpansion_discriminant]
      cases i with
      | zero => simp
      | succ i => simpa [PowerSeries.coeff_succ_X_mul] using hE₃ i) n
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.symm⟩

/-- **The Laurent `q`-expansion of `j` has integer coefficients.** -/
theorem exists_laurentQExpansion_j_coeff_eq_intCast (n : ℤ) :
    ∃ m : ℤ, (UpperHalfPlane.laurentQExpansion 1 j).coeff n = m := by
  rcases lt_or_ge n (-1) with hn | hn
  · refine ⟨0, ?_⟩
    have h : ((n : ℤ) : WithTop ℤ) < ((-1 : ℤ) : WithTop ℤ) := WithTop.coe_lt_coe.mpr hn
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (by simpa using h), Int.cast_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k - 1 := ⟨(n + 1).toNat, by omega⟩
    rw [laurentQExpansion_j_coeff_natCast_sub_one]
    exact exists_qExpansion_qParam_mul_j_coeff_eq_intCast k

/-- **The Laurent `q`-expansion of `j` lies in the image of `LaurentSeries R`** along any ring
homomorphism `R →+* ℂ`, as its coefficients are integers. -/
theorem laurentQExpansion_j_mem_map_rangeS {R : Type*} [NonAssocRing R] (f : R →+* ℂ) :
    UpperHalfPlane.laurentQExpansion 1 j ∈
      (HahnSeries.mapRingHom f : LaurentSeries R →+* LaurentSeries ℂ).rangeS :=
  HahnSeries.mem_map_rangeS.mpr fun n ↦ by
    obtain ⟨m, hm⟩ := exists_laurentQExpansion_j_coeff_eq_intCast n
    exact ⟨m, (map_intCast f m).trans hm.symm⟩

/-- The Laurent expansion of `j` at `∞`, at every positive integer period `N`, is fixed by every
ring endomorphism of `ℂ`: its coefficients are integers. -/
@[simp]
theorem mapRingHom_laurentQExpansion_j (φ : ℂ →+* ℂ) (N : ℕ+) :
    HahnSeries.mapRingHom φ (UpperHalfPlane.laurentQExpansion (N : ℕ) j) =
      UpperHalfPlane.laurentQExpansion (N : ℕ) j := by
  have h := UpperHalfPlane.laurentQExpansion_pnat_mul (mod_cast periodic_j_comp_ofComplex)
    meromorphicAt_cuspFunction_j N
  rw [mul_one] at h
  rw [h, LaurentSeries.mapRingHom_expand]
  congr 1
  ext n
  obtain ⟨m, hm⟩ := exists_laurentQExpansion_j_coeff_eq_intCast n
  simp [hm]

/-- **`j` commutes with complex conjugation**: `j (-conj τ) = conj (j τ)`, where
`J • τ = -conj τ` is the reflection in the imaginary axis. The `q`-parameter of `-conj τ` is the
conjugate of that of `τ`, and the `q`-expansion of `j` has integer coefficients. -/
@[simp]
theorem j_J_smul (τ : ℍ) : j (J • τ) = starRingEnd ℂ (j τ) := by
  have hq : 𝕢 1 ((J • τ : ℍ) : ℂ) = starRingEnd ℂ (𝕢 1 τ) := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, coe_J_smul, ← Complex.exp_conj]
    simp [map_ofNat]
  have hc (m : ℕ) : starRingEnd ℂ ((qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff (m + 1)) =
      (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff (m + 1) := by
    obtain ⟨k, hk⟩ := exists_qExpansion_qParam_mul_j_coeff_eq_intCast (m + 1)
    rw [hk, map_intCast]
  have h₁ := hasSum_j_sub_inv_qParam (J • τ)
  have h₂ := Complex.hasSum_conj'.2 (hasSum_j_sub_inv_qParam τ)
  rw [hq] at h₁
  simp only [smul_eq_mul, map_mul, map_pow, hc] at h₂
  have h := h₁.unique h₂
  rw [map_sub, map_inv₀] at h
  simpa using h

/-- **`j(τ)` is real whenever `2 * τ.re` is an integer**: if `2 * τ.re = k` (`k ∈ ℤ`), then
`-conj τ = τ - k = T ^ (-k) • τ`, so `conj (j τ) = j (J • τ) = j τ`. -/
theorem im_j_eq_zero_of_two_mul_re_eq_intCast {τ : ℍ} {k : ℤ} (h : 2 * τ.re = k) :
    (j τ).im = 0 := by
  have hJT : J • τ = _root_.ModularGroup.T ^ (-k) • τ := by
    apply UpperHalfPlane.ext
    rw [coe_J_smul, modular_T_zpow_smul, coe_vadd]
    apply Complex.ext <;> simp
    linarith
  exact Complex.conj_eq_iff_im.mp ((j_J_smul τ).symm.trans (by rw [hJT, j_smul_SL2Z]))

end TauCeti.ModularForm
