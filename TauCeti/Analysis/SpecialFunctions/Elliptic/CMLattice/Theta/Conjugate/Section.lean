/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.GaloisConjugate
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.CubicSection
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Pullback
import TauCeti.RingTheory.PowerSeries.Basic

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

## Transport of isogenies

This part involves four lattices, so instead of the notation above we write `θ_P` for the
translated theta function of a pointed lattice `P` at its point and `s_P` for its reduced sigma
function. For CM lattices `(L, t, a₁)` and `(M, r, b₁)` for `d ≡ 7 mod 8`, an isogeny `z ↦ a z` of
degree `N` from `L` to `M`, and normalised pointed lattices `(L', t', σ a₁)` and `(M', r', σ b₁)`:

* `PeriodPair.IsCMLattice.exists_conjugate_isogeny_sections`: the transports `A`, `B` to `L'` of
  the theta functions `z ↦ s_M(a z)²` and `z ↦ θ_M(a z)` of `L` satisfy
  `A(z) θ_{M'}(σ(a) z)² = s_{M'}(σ(a) z)² B(z)²`.
* `PeriodPair.IsCMLattice.conjugate_mul_mem`: multiplication by `σ a` maps `L'.lattice` into
  `M'.lattice`.
* `PeriodPair.IsCMLattice.mul_mem_of_conjugate_mul_mem`: if `σ a * t' ∈ M'.lattice`, then
  `a * t ∈ M.lattice`.

## References

* Ported from `New.taylorAtZero_monomialSection`, `New.exists_conjugate_factor_of_mem`,
  `New.exists_conjugate_point_of_notMem`, `New.exists_conjugate_point`,
  `New.exists_conjugate_section`, `New.exists_conj_isogeny_sections`,
  `New.conj_isogeny_mul_mem_lattice` and `New.mul_t_mem_of_conj_isogeny_mul_t_mem` in
  `src/Lib/CM/ConjugateCurve.lean` of https://github.com/leanprover-community/riemann-hypothesis
  at `bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean), stated for
  `PeriodPair.IsNormalizedPointed` and `PeriodPair.IsCMLattice` with the uniformisation
  `PeriodPair.IsNormalizedPointed.weierstrassPointEquiv` in place of the source's
  `exists_weierstrassP_eq_of_cubic`, and for every field automorphism `σ` of `ℂ` rather than
  those fixing `ℚ(√-d)`.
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
  rw [L.thetaSpace_eq_span_monomialSection h.notMem h.two_mul_mem a₁] at hf
  rw [L'.thetaSpace_eq_span_monomialSection h'.notMem h'.two_mul_mem (σ a₁)]
  -- The sections are spanned by the monomials, and both conditions are linear in `f` and `g`.
  have hdiff {f : ℂ → ℂ} (hf : f ∈ Submodule.span ℂ {f | ∃ a b c : ℕ, c ≤ 1 ∧
      a + 2 * b + 3 * c = m ∧ L.monomialSection t a₁ a b c = f}) : AnalyticAt ℂ f 0 :=
    (AppellHumbertData.differentiable_of_mem_thetaSpace
      ((L.thetaSpace_eq_span_monomialSection h.notMem h.two_mul_mem a₁ m).ge hf)).analyticAt 0
  have hdiff' {g : ℂ → ℂ} (hg : g ∈ Submodule.span ℂ {g | ∃ a b c : ℕ, c ≤ 1 ∧
      a + 2 * b + 3 * c = m ∧ L'.monomialSection t' (σ a₁) a b c = g}) : AnalyticAt ℂ g 0 :=
    (AppellHumbertData.differentiable_of_mem_thetaSpace
      ((L'.thetaSpace_eq_span_monomialSection h'.notMem h'.two_mul_mem (σ a₁) m).ge hg)).analyticAt
        0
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
      PowerSeries.map_C, hs, mul_left_comm, RingHom.coe_coe]

end PeriodPair.IsNormalizedPointed

namespace PeriodPair.IsCMLattice

variable {L L' M M' : PeriodPair} {d N : ℕ} {t t' r r' a₁ b₁ a : ℂ}

/-- **Conjugate isogeny sections.** Let `(L, t, a₁)` and `(M, r, b₁)` be CM lattices for
`d ≡ 7 mod 8`, let `z ↦ a z` be an isogeny of degree `N` from `L` to `M`, and let `(L', t', σ a₁)`
and `(M', r', σ b₁)` be normalised pointed lattices. There are theta functions `A` of degree `2 N`
and `B` of degree `N` of `L'` (for its translated theta function `θ_{L'}`) with `A(0) = 0` and
`B(0) = 1`, with `A(t') = 0` only if `a t ∈ M.lattice`, with Taylor series of `B` at `0` equal to
`Q^N` times `σ` applied to that of `z ↦ θ_M(a z)` (where `Q = θ_{L'} · σ(θ_L)⁻¹` is the quotient of
the Taylor series of the translated theta functions), and with
`A(z) θ_{M'}(σ(a) z)² = s_{M'}(σ(a) z)² B(z)²`, where `s_{M'}` is the reduced sigma function. -/
theorem exists_conjugate_isogeny_sections (hC : L.IsCMLattice d t a₁) (hD : M.IsCMLattice d r b₁)
    (hd : d % 8 = 7) (ha : ZLattice.IsIsogeny L.lattice M.lattice a N) (σ : ℂ ≃+* ℂ)
    (hC' : L'.IsNormalizedPointed t' (σ a₁)) (hD' : M'.IsNormalizedPointed r' (σ b₁)) :
    ∃ A ∈ ((2 * N) • (ZLattice.sigmaSignData L'.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace,
    ∃ B ∈ (N • (ZLattice.sigmaSignData L'.lattice +
        AppellHumbertData.ofAddChar
          ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace,
      A 0 = 0 ∧ B 0 = 1 ∧ (A t' = 0 → a * t ∈ M.lattice) ∧
      taylorSeries B 0 = (taylorSeries (L'.translatedTheta t') 0 *
          (PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (L.translatedTheta t) 0))⁻¹) ^ N *
        PowerSeries.map (σ : ℂ →+* ℂ) (taylorSeries (fun z ↦ M.translatedTheta r (a * z)) 0) ∧
      ∀ z, A z * M'.translatedTheta r' (σ a * z) ^ 2 = M'.reducedSigma (σ a * z) ^ 2 * B z ^ 2 := by
  -- Transport the pullbacks along `z ↦ a z` of the monomial sections `s_M²` and `θ_M` of `M`;
  -- at `z = t'` the conjugate point is `t`, as `θ_{L'}(t') = 0`.
  obtain ⟨u, μ, hμ, hu, transport⟩ := hC.isNormalizedPointed.exists_conjugate_section σ hC' t'
  obtain rfl : t = u := Eq.symm <| hu ((L'.translatedTheta_eq_zero_iff hC'.notMem).2
    (by rw [← two_mul]; exact hC'.two_mul_mem))
  have h_transport (e₁ e₂ e₃ : ℕ) := transport (hC.isCMPoint.comp_mul_mem_thetaSpace_of_isIsogeny
    hD.isCMPoint hd ha (M.monomialSection_mem_thetaSpace hD.isCMPoint.two_mul_mem b₁ e₁ e₂ e₃))
  obtain ⟨A, hA, hA_ser, hA_t⟩ := h_transport 0 1 0
  obtain ⟨B, hB, hB_ser, -⟩ := h_transport 1 0 0
  simp only [zero_add, add_zero, mul_zero, mul_one, one_mul] at hA hA_ser hA_t hB hB_ser
  have hA_d := AppellHumbertData.differentiable_of_mem_thetaSpace hA
  have hB_d := AppellHumbertData.differentiable_of_mem_thetaSpace hB
  have hM (e₁ e₂ e₃ : ℕ) :
      Differentiable ℂ fun z ↦ M'.monomialSection r' (σ b₁) e₁ e₂ e₃ (σ a * z) :=
    (M'.differentiable_monomialSection _ _ _ _ _).comp (differentiable_id.const_mul _)
  -- Both sides of the quotient relation are entire, with equal Taylor series at `0`.
  have h_fun : (fun z ↦ A z * M'.monomialSection r' (σ b₁) 1 0 0 (σ a * z) ^ 2) =
      fun z ↦ M'.monomialSection r' (σ b₁) 0 1 0 (σ a * z) * B z ^ 2 := by
    refine AnalyticOnNhd.eq_of_taylorSeries_eq (a := 0)
      (fun z _ ↦ (hA_d.mul ((hM 1 0 0).pow 2)).analyticAt z)
      (fun z _ ↦ ((hM 0 1 0).mul (hB_d.pow 2)).analyticAt z) ?_
    have hcomp (P : PeriodPair) (x y c : ℂ) (e₁ e₂ e₃ : ℕ) :
        taylorSeries (fun z ↦ P.monomialSection x y e₁ e₂ e₃ (c * z)) 0 =
          PowerSeries.rescale c (taylorSeries (P.monomialSection x y e₁ e₂ e₃) 0) := by
      simpa using taylorSeries_comp_mul_left (a := 0)
        ((P.differentiable_monomialSection x y e₁ e₂ e₃).analyticAt (c * 0))
    -- Both sides are products of functions, written as products in `ℂ → ℂ`.
    change taylorSeries (A * (fun z ↦ M'.monomialSection r' (σ b₁) 1 0 0 (σ a * z)) ^ 2) 0 =
      taylorSeries ((fun z ↦ M'.monomialSection r' (σ b₁) 0 1 0 (σ a * z)) * B ^ 2) 0
    rw [taylorSeries_mul (hA_d.analyticAt 0) (((hM 1 0 0).analyticAt 0).pow 2),
      taylorSeries_mul ((hM 0 1 0).analyticAt 0) ((hB_d.analyticAt 0).pow 2),
      taylorSeries_pow ((hM 1 0 0).analyticAt 0), taylorSeries_pow (hB_d.analyticAt 0)]
    simp only [hA_ser, hB_ser, hcomp, ← RingHom.coe_coe σ]
    simp only [hD.isNormalizedPointed.taylorSeries_monomialSection_eq_pow_mul_map σ hD', map_mul,
      map_pow, PowerSeries.rescale_map]
    ring
  refine ⟨A, hA, B, hB, ?_, ?_, fun h_zero ↦ ?_, ?_, fun z ↦ ?_⟩
  · -- The values at `0` are the constant coefficients of the Taylor series, and
    -- `PowerSeries.constantCoeff_map` moves `σ` out of the constant coefficient.
    simpa [PowerSeries.constantCoeff_map, constantCoeff_taylorSeries, hC'.notMem,
      hC.isNormalizedPointed.notMem, M.reducedSigma_zero]
      using congrArg PowerSeries.constantCoeff hA_ser
  · simpa [PowerSeries.constantCoeff_map, constantCoeff_taylorSeries, hC'.notMem,
      hC.isNormalizedPointed.notMem, hD.isNormalizedPointed.notMem]
      using congrArg PowerSeries.constantCoeff hB_ser
  · -- Here `0 = μ^(2N) σ(s_M(a t)²)`, and `s_M` vanishes only on `M.lattice`.
    simpa [h_zero, hμ] using hA_t
  · simpa using hB_ser
  · simpa using congrFun h_fun z

/-- **Transport of isogenies.** Let `(L, t, a₁)` and `(M, r, b₁)` be CM lattices for `d ≡ 7 mod 8`,
let `z ↦ a z` be an isogeny of degree `N` from `L` to `M`, and let `(L', t', σ a₁)` and
`(M', r', σ b₁)` be normalised pointed lattices, for a field automorphism `σ` of `ℂ`. Then
multiplication by `σ a` maps `L'.lattice` into `M'.lattice`. -/
theorem conjugate_mul_mem (hC : L.IsCMLattice d t a₁) (hD : M.IsCMLattice d r b₁)
    (hd : d % 8 = 7) (ha : ZLattice.IsIsogeny L.lattice M.lattice a N) (σ : ℂ ≃+* ℂ)
    (hC' : L'.IsNormalizedPointed t' (σ a₁)) (hD' : M'.IsNormalizedPointed r' (σ b₁)) {l : ℂ}
    (hl : l ∈ L'.lattice) : σ a * l ∈ M'.lattice := by
  obtain ⟨A, hA, B, hB, hA0, hB0, -, -, h_quot⟩ :=
    hC.exists_conjugate_isogeny_sections hD hd ha σ hC' hD'
  -- On `L'.lattice` the theta function `A` vanishes and `B` does not.
  have hAl : A l = 0 := AppellHumbertData.apply_coe_eq_zero_of_mem_thetaSpace hA hA0 ⟨l, hl⟩
  have hBl : B l ≠ 0 := by
    have h := AppellHumbertData.apply_add_of_mem_thetaSpace hB ⟨l, hl⟩ 0
    simp only [zero_add, hB0, mul_one] at h
    rw [h]
    exact AppellHumbertData.factor_ne_zero _ _ _
  exact M'.reducedSigma_eq_zero_iff.1 (by simpa [hAl, hBl] using h_quot l)

/-- **Transport of isogenies at the point of order two.** Let `(L, t, a₁)` and `(M, r, b₁)` be CM
lattices for `d ≡ 7 mod 8`, let `z ↦ a z` be an isogeny of degree `N` from `L` to `M`, and let
`(L', t', σ a₁)` and `(M', r', σ b₁)` be normalised pointed lattices, for a field automorphism `σ`
of `ℂ`. If `σ a * t' ∈ M'.lattice`, then `a * t ∈ M.lattice`. -/
theorem mul_mem_of_conjugate_mul_mem (hC : L.IsCMLattice d t a₁) (hD : M.IsCMLattice d r b₁)
    (hd : d % 8 = 7) (ha : ZLattice.IsIsogeny L.lattice M.lattice a N) (σ : ℂ ≃+* ℂ)
    (hC' : L'.IsNormalizedPointed t' (σ a₁)) (hD' : M'.IsNormalizedPointed r' (σ b₁))
    (ht : σ a * t' ∈ M'.lattice) : a * t ∈ M.lattice := by
  obtain ⟨A, -, B, -, -, -, hA_t, -, h_quot⟩ :=
    hC.exists_conjugate_isogeny_sections hD hd ha σ hC' hD'
  -- At the lattice point `σ a * t'` the reduced sigma function of `M'` vanishes and its
  -- translated theta function does not.
  have hθ : M'.translatedTheta r' (σ a * t') ≠ 0 := by
    rw [Ne, M'.translatedTheta_eq_zero_iff hD'.notMem, add_mem_cancel_left ht]
    exact hD'.notMem
  exact hA_t (by simpa [hθ, M'.reducedSigma_eq_zero_iff.2 ht] using h_quot t')

end PeriodPair.IsCMLattice

