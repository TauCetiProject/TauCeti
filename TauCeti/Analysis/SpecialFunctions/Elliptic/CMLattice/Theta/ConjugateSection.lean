/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.GaloisConjugate
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.CubicSection

/-!
# Sections of a Galois conjugate normalised pointed lattice

Let `σ` be a field automorphism of `ℂ` and let `(L, t, a₁)`, `(L', t', σ a₁)` be normalised pointed
lattices. We use the following notation for `L`, and the same letters with a prime for `L'` (with
`t'` and `σ a₁` in place of `t` and `a₁`):

* `Λ = L.lattice`;
* `θ = L.translatedTheta t`, the translated theta function;
* `s = L.reducedSigma`, the reduced sigma function, so `s²` is the section `L.reducedSigma ^ 2`;
* `G = L.cubicSection t a₁`, the cubic section;
* `x = L.translatedX t` and `y = L.translatedY t a₁`, the translated Weierstrass coordinates.

For a power series `F` write `σ(F)` for `F` with `σ` applied to its coefficients
(`PowerSeries.map`), and let `Q = θ' · σ(θ)⁻¹` be the quotient of the Taylor series at `0` (the
series of `θ` has constant term `1`, so `σ(θ)` is invertible).

* `PeriodPair.IsNormalizedPointed.taylorSeries_monomialSection_eq_pow_mul_map`: the Taylor series
  of the monomial section `θ'^a (s'²)^b G'^c` of `L'` is `Q^(a + 2 b + 3 c)` times `σ` applied to
  that of `θ^a (s²)^b G^c`.
* `PeriodPair.IsNormalizedPointed.exists_conjugate_point`: for every `z` there are `u` and
  `μ ≠ 0`, with `u = t` when `θ'(z) = 0`, such that the values at `z` of `θ'`, `s'²` and `G'` are
  `μ`, `μ²`, `μ³` times the images under `σ` of the values at `u` of `θ`, `s²` and `G`.
* `PeriodPair.IsNormalizedPointed.exists_conjugate_section`: for the same `u` and `μ`, every theta
  function `f` of degree `m` of `L` has a theta function `g` of degree `m` of `L'` with Taylor
  series `Q^m σ(f)` and `g(z) = μ^m σ(f(u))`.

The point `u` comes from uniformisation: the point `(x'(z), y'(z))` of the curve
`Y² + σ(a₁) X Y = X³ + X` pulled back by `σ` lies on `Y² + a₁ X Y = X³ + X`, so it is
`(x(u), y(u))` for some `u`.

## References

* Ported from `New.taylorAtZero_monomialSection`, `New.exists_conjugate_factor_of_mem`,
  `New.exists_conjugate_point_of_notMem`, `New.exists_conjugate_point` and
  `New.exists_conjugate_section` in `src/Lib/CM/ConjugateCurve.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), stated for
  `PeriodPair.IsNormalizedPointed` with the uniformisation
  `PeriodPair.IsNormalizedPointed.weierstrassPointEquiv` in place of the source's
  `exists_weierstrassP_eq_of_cubic`.
-/

public section

open TauCeti WeierstrassCurve

/-- For `t ∉ L.lattice`, the Taylor series at `0` of `θ = L.translatedTheta t`, with a ring hom `σ`
applied to its coefficients, has constant term `1`, so it cancels against its inverse. -/
theorem PeriodPair.inv_map_taylorSeries_translatedTheta_mul_cancel (L : PeriodPair) {t : ℂ}
    (ht : t ∉ L.lattice) (σ : ℂ →+* ℂ) :
    (PowerSeries.map σ (taylorSeries (L.translatedTheta t) 0))⁻¹ *
      PowerSeries.map σ (taylorSeries (L.translatedTheta t) 0) = 1 :=
  PowerSeries.inv_mul_cancel _ (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries,
      L.translatedTheta_zero ht, map_one]
    exact one_ne_zero)

namespace PeriodPair.IsNormalizedPointed

variable {L L' : PeriodPair} {t t' a₁ : ℂ}

/-- **Conjugate monomial sections.** If `(L, t, a₁)` and `(L', t', σ a₁)` are normalised pointed
lattices, the Taylor series at `0` of the monomial section `θ'^a (s'²)^b G'^c` of `L'` is
`Q^(a + 2 b + 3 c)` times `σ` applied to the Taylor series of `θ^a (s²)^b G^c`, where
`Q = θ' · σ(θ)⁻¹` is the quotient of the Taylor series of the two translated theta functions.
Here `θ`, `s` and `G` are the translated theta function, the reduced sigma function and the cubic
section of `L`, and the primed letters are those of `L'`. -/
theorem taylorSeries_monomialSection_eq_pow_mul_map (h : L.IsNormalizedPointed t a₁) (σ : ℂ →+* ℂ)
    (h' : L'.IsNormalizedPointed t' (σ a₁)) (a b c : ℕ) :
    taylorSeries (L'.monomialSection t' (σ a₁) a b c) 0 =
      (taylorSeries (L'.translatedTheta t') 0 *
          (PowerSeries.map σ (taylorSeries (L.translatedTheta t) 0))⁻¹) ^ (a + 2 * b + 3 * c) *
        PowerSeries.map σ (taylorSeries (L.monomialSection t a₁ a b c) 0) := by
  rw [h'.taylorSeries_monomialSection, h.taylorSeries_monomialSection, map_mul, map_mul, map_pow,
    map_pow, map_pow, h.map_taylorSeries_translatedX σ h', h.map_taylorSeries_translatedY σ h',
    show ∀ (A B C D : PowerSeries ℂ) (n : ℕ), (A * B) ^ n * (C ^ n * D) = A ^ n * (B * C) ^ n * D
      from fun _ _ _ _ _ ↦ by ring,
    L.inv_map_taylorSeries_translatedTheta_mul_cancel h.notMem, one_pow, mul_one]

/-- The case `θ'(z) = 0` of `exists_conjugate_point`: the values at `z` of `θ'`, `s'²` and `G'`
(the translated theta function, the square of the reduced sigma function and the cubic section of
`L'`) are `μ`, `μ²`, `μ³` times the images under `σ` of the values at `t` of those of `L`. -/
theorem exists_conjugate_factor_of_add_mem (h : L.IsNormalizedPointed t a₁) (σ : ℂ →+* ℂ)
    (h' : L'.IsNormalizedPointed t' (σ a₁)) {z : ℂ} (hz : z + t' ∈ L'.lattice) :
    ∃ μ ≠ (0 : ℂ),
      L'.translatedTheta t' z = μ * σ (L.translatedTheta t t) ∧
      L'.reducedSigma z ^ 2 = μ ^ 2 * σ (L.reducedSigma t ^ 2) ∧
      L'.cubicSection t' (σ a₁) z = μ ^ 3 * σ (L.cubicSection t a₁ t) := by
  -- Both `θ'(z)` and `θ(t)` vanish, so the curve equation reads `G² = s⁶` at both points.
  have hθz : L'.translatedTheta t' z = 0 := (L'.translatedTheta_eq_zero_iff h'.notMem).2 hz
  have hθt : L.translatedTheta t t = 0 :=
    (L.translatedTheta_eq_zero_iff h.notMem).2 (by rw [← two_mul]; exact h.two_mul_mem)
  have h_z : L'.cubicSection t' (σ a₁) z ^ 2 = L'.reducedSigma z ^ 6 := by
    simpa [hθz] using h'.cubicSection_sq_add z
  have h_t : σ (L.cubicSection t a₁ t) ^ 2 = σ (L.reducedSigma t) ^ 6 := by
    simpa [hθt] using congrArg σ (h.cubicSection_sq_add t)
  have hσz : L'.reducedSigma z ≠ 0 := fun h0 ↦ h'.notMem (by
    simpa using sub_mem hz (L'.reducedSigma_eq_zero_iff.1 h0))
  have hσt : σ (L.reducedSigma t) ≠ 0 :=
    (map_ne_zero σ).2 (mt L.reducedSigma_eq_zero_iff.1 h.notMem)
  have hGt : σ (L.cubicSection t a₁ t) ≠ 0 := fun h0 ↦ hσt (by simpa [h0] using h_t.symm)
  -- With `r`, `q` the ratios of the values of `G` and of `s`, `r² = q⁶`; so `μ = r / q²` has
  -- `μ² = q²` and `μ³ = r`.
  set r := L'.cubicSection t' (σ a₁) z / σ (L.cubicSection t a₁ t) with hr
  set q := L'.reducedSigma z / σ (L.reducedSigma t) with hq
  have h_ratio : r ^ 2 = q ^ 6 := by rw [div_pow, div_pow, h_z, h_t]
  have hq₀ : q ≠ 0 := div_ne_zero hσz hσt
  have hμ₂ : (r / q ^ 2) ^ 2 = q ^ 2 := by
    rw [div_pow, h_ratio, ← pow_mul, show q ^ 6 = q ^ 2 * q ^ 4 by ring,
      mul_div_cancel_right₀ _ (pow_ne_zero 4 hq₀)]
  have hμ₃ : (r / q ^ 2) ^ 3 = r := by
    rw [pow_succ, hμ₂, mul_div_cancel₀ _ (pow_ne_zero 2 hq₀)]
  refine ⟨r / q ^ 2, fun h0 ↦ hq₀ (by simpa [h0] using hμ₂.symm), by rw [hθz, hθt, map_zero,
    mul_zero], ?_, by rw [hμ₃, hr, div_mul_cancel₀ _ hGt]⟩
  rw [hμ₂, map_pow, ← mul_pow, hq, div_mul_cancel₀ _ hσt]

/-- The case `θ'(z) ≠ 0` of `exists_conjugate_point`: the point `(x'(z), y'(z))` of translated
Weierstrass coordinates of `L'`, pulled back by `σ`, is the point `(x(u), y(u))` of translated
Weierstrass coordinates of `L` for some `u` with `u + t ∉ L.lattice`. -/
theorem exists_translatedX_translatedY_eq_symm (h : L.IsNormalizedPointed t a₁) (σ : ℂ ≃+* ℂ)
    (h' : L'.IsNormalizedPointed t' (σ a₁)) {z : ℂ} (hz : z + t' ∉ L'.lattice) :
    ∃ u : ℂ, u + t ∉ L.lattice ∧ L.translatedX t u = σ.symm (L'.translatedX t' z) ∧
      L.translatedY t a₁ u = σ.symm (L'.translatedY t' (σ a₁) z) := by
  have := h.isElliptic_orderTwoForm
  -- The pulled back point lies on `y² + a₁ x y = x³ + x`.
  have heq : (orderTwoForm a₁).toAffine.Equation (σ.symm (L'.translatedX t' z))
      (σ.symm (L'.translatedY t' (σ a₁) z)) := by
    have hz' := (orderTwoForm_equation_iff _ _ _).1 (h'.nonsingular_orderTwoForm hz).1
    rw [orderTwoForm_equation_iff]
    simpa using congrArg σ.symm hz'
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective
    (h.weierstrassPointEquiv.symm (.some _ _ (Affine.equation_iff_nonsingular.1 heq)))
  rw [eq_comm, AddEquiv.symm_apply_eq] at hw
  have hwt : w - t + t ∉ L.lattice := fun hmem ↦ by
    rw [sub_add_cancel] at hmem
    rw [(QuotientAddGroup.eq_zero_iff w).2 hmem, map_zero] at hw
    exact Affine.Point.some_ne_zero _ hw
  rw [← sub_add_cancel w t, h.weierstrassPointEquiv_mk_add hwt, Affine.Point.some.injEq] at hw
  exact ⟨w - t, hwt, hw.1.symm, hw.2.symm⟩

/-- **Conjugate points.** If `(L, t, a₁)` and `(L', t', σ a₁)` are normalised pointed lattices,
then for every `z` there are `u` and `μ ≠ 0` such that the values at `z` of `θ'`, `s'²` and `G'`
(the translated theta function, the square of the reduced sigma function and the cubic section of
`L'`) are `μ`, `μ²`, `μ³` times the images under `σ` of the values at `u` of those of `L`; if
`θ'(z) = 0`, then `u = t`. -/
theorem exists_conjugate_point (h : L.IsNormalizedPointed t a₁) (σ : ℂ ≃+* ℂ)
    (h' : L'.IsNormalizedPointed t' (σ a₁)) (z : ℂ) :
    ∃ u : ℂ, ∃ μ ≠ (0 : ℂ), (L'.translatedTheta t' z = 0 → u = t) ∧
      L'.translatedTheta t' z = μ * σ (L.translatedTheta t u) ∧
      L'.reducedSigma z ^ 2 = μ ^ 2 * σ (L.reducedSigma u ^ 2) ∧
      L'.cubicSection t' (σ a₁) z = μ ^ 3 * σ (L.cubicSection t a₁ u) := by
  by_cases hz : z + t' ∈ L'.lattice
  · obtain ⟨μ, hμ, hvals⟩ := h.exists_conjugate_factor_of_add_mem (σ : ℂ →+* ℂ) h' hz
    exact ⟨t, μ, hμ, fun _ ↦ rfl, hvals⟩
  obtain ⟨u, hu, hx, hy⟩ := h.exists_translatedX_translatedY_eq_symm σ h' hz
  -- Off the zeros of the theta functions, `s² = x θ²` and `G = y θ³` at both points, and `x`, `y`
  -- are conjugate there; take `μ = θ'(z) / σ(θ(u))`.
  have hθz : L'.translatedTheta t' z ≠ 0 := mt (L'.translatedTheta_eq_zero_iff h'.notMem).1 hz
  have hθu : σ (L.translatedTheta t u) ≠ 0 :=
    (map_ne_zero σ).2 (mt (L.translatedTheta_eq_zero_iff h.notMem).1 hu)
  have hx' : σ (L.translatedX t u) = L'.translatedX t' z := by rw [hx, σ.apply_symm_apply]
  have hy' : σ (L.translatedY t a₁ u) = L'.translatedY t' (σ a₁) z := by
    rw [hy, σ.apply_symm_apply]
  refine ⟨u, L'.translatedTheta t' z / σ (L.translatedTheta t u), div_ne_zero hθz hθu,
    fun h0 ↦ absurd h0 hθz, (div_mul_cancel₀ _ hθu).symm, ?_, ?_⟩
  · rw [h'.reducedSigma_sq_eq_mul_translatedTheta_sq hz, h.reducedSigma_sq_eq_mul_translatedTheta_sq
      hu, ← translatedX_apply, ← translatedX_apply, map_mul, map_pow, hx']
    field_simp
  · rw [h'.cubicSection_eq_mul_translatedTheta_cube hz, h.cubicSection_eq_mul_translatedTheta_cube
      hu, ← translatedX_apply, ← translatedX_apply, ← translatedY_apply, ← translatedY_apply,
      map_mul, map_pow, hy']
    field_simp

/-- **Conjugate sections.** If `(L, t, a₁)` and `(L', t', σ a₁)` are normalised pointed lattices,
then for every `z` there are `u` and `μ ≠ 0`, with `u = t` if `θ'(z) = 0`, such that every theta
function `f` of degree `m` of `θ` has a theta function `g` of degree `m` of `θ'` with Taylor series
`Q^m σ(f)` at `0`, where `Q = θ' · σ(θ)⁻¹` is the quotient of the Taylor series of the translated
theta functions, and with `g(z) = μ^m σ(f(u))`. -/
theorem exists_conjugate_section (h : L.IsNormalizedPointed t a₁) (σ : ℂ ≃+* ℂ)
    (h' : L'.IsNormalizedPointed t' (σ a₁)) (z : ℂ) :
    ∃ u : ℂ, ∃ μ ≠ (0 : ℂ), (L'.translatedTheta t' z = 0 → u = t) ∧
      ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ (m • (ZLattice.sigmaSignData L.lattice +
          AppellHumbertData.ofAddChar
            ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace →
        ∃ g ∈ (m • (ZLattice.sigmaSignData L'.lattice +
            AppellHumbertData.ofAddChar
              ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace,
          taylorSeries g 0 = (taylorSeries (L'.translatedTheta t') 0 *
              (PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (L.translatedTheta t) 0))⁻¹) ^ m *
            PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries f 0) ∧
          g z = μ ^ m * σ (f u) := by
  obtain ⟨u, μ, hμ, hu, hθ, hσ, hG⟩ := h.exists_conjugate_point σ h' z
  refine ⟨u, μ, hμ, hu, fun {m f} hf ↦ ?_⟩
  set Q := taylorSeries (L'.translatedTheta t') 0 *
    (PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (L.translatedTheta t) 0))⁻¹
  rw [h.thetaSpace_eq_span_monomialSection] at hf
  rw [h'.thetaSpace_eq_span_monomialSection]
  -- The sections are spanned by the monomials, and both conditions are linear in `f` and `g`.
  have hdiff {f : ℂ → ℂ} (hf : f ∈ Submodule.span ℂ {f | ∃ a b c : ℕ, c ≤ 1 ∧
      a + 2 * b + 3 * c = m ∧ L.monomialSection t a₁ a b c = f}) : AnalyticAt ℂ f 0 :=
    (AppellHumbertData.differentiable_of_mem_thetaSpace
      ((h.thetaSpace_eq_span_monomialSection m).ge hf)).analyticAt 0
  have hdiff' {g : ℂ → ℂ} (hg : g ∈ Submodule.span ℂ {g | ∃ a b c : ℕ, c ≤ 1 ∧
      a + 2 * b + 3 * c = m ∧ L'.monomialSection t' (σ a₁) a b c = g}) : AnalyticAt ℂ g 0 :=
    (AppellHumbertData.differentiable_of_mem_thetaSpace
      ((h'.thetaSpace_eq_span_monomialSection m).ge hg)).analyticAt 0
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, b, c, hc, rfl, rfl⟩ := hf
    refine ⟨L'.monomialSection t' (σ a₁) a b c, Submodule.subset_span ⟨a, b, c, hc, rfl, rfl⟩,
      h.taylorSeries_monomialSection_eq_pow_mul_map (σ : ℂ →+* ℂ) h' a b c, ?_⟩
    simp only [monomialSection_apply, hθ, hσ, hG, map_mul, map_pow]
    ring
  | zero => exact ⟨0, zero_mem _, by simp [taylorSeries_zero], by simp⟩
  | add f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    obtain ⟨g₁, hg₁, hs₁, hv₁⟩ := ih₁
    obtain ⟨g₂, hg₂, hs₂, hv₂⟩ := ih₂
    refine ⟨g₁ + g₂, add_mem hg₁ hg₂, ?_, by simp [hv₁, hv₂, mul_add]⟩
    rw [taylorSeries_add (hdiff' hg₁) (hdiff' hg₂), taylorSeries_add (hdiff hf₁) (hdiff hf₂),
      map_add, hs₁, hs₂, mul_add]
  | smul c f hf ih =>
    obtain ⟨g, hg, hs, hv⟩ := ih
    refine ⟨σ c • g, Submodule.smul_mem _ _ hg, ?_, by simp [hv, mul_left_comm]⟩
    rw [taylorSeries_const_smul _ (hdiff' hg), taylorSeries_const_smul _ (hdiff hf), map_mul,
      PowerSeries.map_C, hs, mul_left_comm, RingEquiv.coe_toRingHom]

end PeriodPair.IsNormalizedPointed
