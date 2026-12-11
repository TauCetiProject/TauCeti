/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm
import TauCeti.Analysis.Polynomial.PairedInterpolation
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.NormalForm
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.TranslateCongruence

/-!
# Integral coefficients of theta functions with integral torsion values

Let `(Λ, t, a₁)` be a normalised pointed lattice (`PeriodPair.IsNormalizedPointed`) and
`ι : ℂ →+* K` a ring homomorphism into an ultrametric normed field with `‖ι a₁ ^ 4 - 64‖ = 1`.
Let `f = θ ^ m (P₀(x) + y P₁(x))` off `t + Λ`, where `θ` is the translated theta function and
`x`, `y` are the translated coordinates. If every torsion value of `f` in degree `m` is integral at
`ι`, then so is every coefficient of `P₀` and `P₁`. Hence, if `f` lies in the theta space of
degree `m` of `θ`, it is a combination, with coefficients integral at `ι`, of the monomial sections
`θ^a (σ²)^b G^c` with `c ≤ 1` and `a + 2 b + 3 c = m`.

## Main results

* `PeriodPair.IsNormalizedPointed.norm_coeff_le_one_of_eq_translatedTheta_pow_mul`: the
  coefficients of `P₀` and `P₁` are integral.
* `PeriodPair.IsNormalizedPointed.mem_span_monomialSection_of_norm_torsionValue_le_one`: for `f`
  in the theta space of degree `m` with integral torsion values, `f` lies in the span of the
  monomial sections over `(Subring.unitClosedBall K).comap ι`. It combines the normal form
  (`PeriodPair.IsNormalizedPointed.exists_eq_translatedTheta_pow_mul_eval`), the integrality of its
  coefficients, and the expansion over a subring
  (`PeriodPair.IsNormalizedPointed.mem_span_monomialSection_of_coeff_mem`).
* `PeriodPair.IsNormalizedPointed.exists_integral_expansion_of_even`: for even `f` the expansion
  is `f = ∑ᵢ Pᵢ θ ^ (m - 2 i) (σ²)ⁱ` with `P` integral at `ι`, and the Taylor series of `f` at `0`
  is `θ ^ m P(x)`.

## Implementation notes

At the halving points `vᵢ = t / 2 ^ (i + 1)` the theta torsion values are units, so the values of
`F = P₀(x) + y P₁(x)` at `±vᵢ` are integral. As `x` is even, these are the paired samples
`P₀(x(vᵢ)) + y(±vᵢ) P₁(x(vᵢ))`. The nodes `x(vᵢ)` are integral with pairwise differences of norm
`1`, `y(vᵢ)` is integral and `y(vᵢ) - y(-vᵢ) = x'(vᵢ)` is a unit (`TorsionNorm`), so paired
interpolation (`Polynomial.forall_norm_coeff_le_iff_norm_paired_eval_le`) makes the coefficients
integral.

## Provenance

Adapted from `New.CMLattice.norm_coeff_le_one_of_hasIntegralValues`,
`New.CMLattice.mem_span_monomialSection` and `New.CMLattice.exists_polynomial_of_even` (the source
of `PeriodPair.IsNormalizedPointed.exists_integral_expansion_of_even`) in
`grh/src/Lib/CM/Integrality/IntegralSections.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from CM lattices and `ℂ_[p]` to normalised pointed lattices with
`‖ι a₁ ^ 4 - 64‖ = 1` and any ultrametric normed field.
-/

public section

open scoped Polynomial
open TauCeti

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
/-- Where the theta torsion value at `u` is a unit, the factor `P₀(x) + y P₁(x)` of
`f = θ ^ m (P₀(x) + y P₁(x))` has an integral value at `u`. -/
private theorem norm_eval_add_mul_eval_le_one (ι : ℂ →+* K) {f : ℂ → ℂ} {m : ℕ} {P₀ P₁ : ℂ[X]}
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
      (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z)))
    (h_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((m • ZLattice.sigmaSignData L.lattice).torsionValue f u)‖ ≤ 1)
    {u : ℂ} {k : ℕ} (hk : k ≠ 0) (hku : (k : ℂ) * u ∈ L.lattice)
    (hθu : ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u
      (L.translatedTheta t) 0)‖ = 1) :
    ‖ι (P₀.eval (L.translatedX t u) + L.translatedY t a₁ u * P₁.eval (L.translatedX t u))‖ ≤ 1 := by
  -- `‖ι (twistedTranslate u θ 0)‖ = ‖ι (torsionValue 1 u)‖ * ‖ι (θ u)‖ = 1`.
  have hθu' : ‖ι ((ZLattice.sigmaSignData L.lattice).torsionValue 1 u)‖ *
      ‖ι (L.translatedTheta t u)‖ = 1 := by
    simpa [AppellHumbertData.torsionValue_eq] using hθu
  -- So `θ u ≠ 0`, which forces `t ∉ Λ` and then `u + t ∉ Λ`.
  have hθ0 : L.translatedTheta t u ≠ 0 := fun h0 ↦ by simp [h0] at hθu'
  have ht : t ∉ L.lattice := fun ht ↦ hθ0 (L.translatedTheta_eq_zero_of_mem ht u)
  have hu : u + t ∉ L.lattice := fun hu ↦ hθ0 ((L.translatedTheta_eq_zero_iff ht).2 hu)
  have hval := h_int u k hk hku
  rw [AppellHumbertData.torsionValue_nsmul, h_eq u hu] at hval
  simpa [← mul_assoc, ← mul_pow, hθu'] using hval

/-- **Integral coefficients.** Let `(Λ, t, a₁)` be normalised pointed and `ι : ℂ →+* K` an
ultrametric place with `‖ι a₁ ^ 4 - 64‖ = 1`. If `f = θ ^ m (P₀(x) + y P₁(x))` off `t + Λ`, with
`θ = L.translatedTheta t`, `x = L.translatedX t`, `y = L.translatedY t a₁`, and every torsion
value `f[u]` of `f` in degree `m` has `‖ι f[u]‖ ≤ 1`, then every coefficient of `P₀` and `P₁` has
image of norm at most `1`. -/
theorem norm_coeff_le_one_of_eq_translatedTheta_pow_mul (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {f : ℂ → ℂ} {m : ℕ} {P₀ P₁ : ℂ[X]}
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
      (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z)))
    (h_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((m • ZLattice.sigmaSignData L.lattice).torsionValue f u)‖ ≤ 1) (n : ℕ) :
    ‖ι (P₀.coeff n)‖ ≤ 1 ∧ ‖ι (P₁.coeff n)‖ ≤ 1 := by
  set D := ZLattice.sigmaSignData L.lattice
  set θ := L.translatedTheta t
  set x := L.translatedX t
  set y := L.translatedY t a₁
  set N := max P₀.natDegree P₁.natDegree + 1
  set v : Fin N → ℂ := fun i ↦ t / 2 ^ ((i : ℕ) + 1)
  have hθ (i : Fin N) : ‖ι (D.twistedTranslate (v i) θ 0)‖ = 1 :=
    h.norm_twistedTranslate_translatedTheta_div_two_pow_succ ι hdisc i
  -- `θ` is even, so its torsion values at `v` and `-v` agree.
  have hθneg (i : Fin N) : ‖ι (D.twistedTranslate (-v i) θ 0)‖ = 1 := by
    have he : (fun w ↦ θ (-w)) = θ := funext (L.translatedTheta_even h.two_mul_mem)
    have h2 := D.twistedTranslate_neg_comp_neg (v i) θ 0
    rw [he, neg_zero] at h2
    rw [h2, hθ]
  have htor (i : Fin N) := two_pow_succ_mul_div_two_pow_mem h.two_mul_mem ((i : ℕ) + 1)
  -- Where the theta torsion value is a unit, it is nonzero, so `u + t ∉ Λ`.
  have hnot {u : ℂ} (hθu : ‖ι (D.twistedTranslate u θ 0)‖ = 1) : u + t ∉ L.lattice := fun hu ↦ by
    have h0 : D.twistedTranslate u θ 0 = 0 :=
      (L.twistedTranslate_translatedTheta_apply_eq_zero_iff h.notMem 0).2 (by simpa using hu)
    simp [h0] at hθu
  have hpos : ∀ i : Fin N, 2 ^ ((i : ℕ) + 1 + 1) ≠ 0 := fun _ ↦ by positivity
  have hvt (i : Fin N) := hnot (hθ i)
  have hdeg (P : ℂ[X]) (hP : P.natDegree < N) : (P.map ι).degree < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact (Polynomial.degree_map_le).trans_lt
      ((Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hP))
  have key := (Polynomial.forall_norm_coeff_le_iff_norm_paired_eval_le (P₀.map ι) (P₁.map ι)
    (x := fun i ↦ ι (x (v i))) (y := fun i ↦ ι (y (v i))) (z := fun i ↦ ι (y (-v i)))
    (hdeg _ (by omega)) (hdeg _ (by omega))
    (fun i ↦ h.norm_translatedX_le_one ι hdisc (hpos i) (htor i) (hθ i))
    (fun i ↦ h.norm_translatedY_le_one ι hdisc (hpos i) (htor i) (hθ i))
    (fun i j hij ↦ (h.norm_translatedX_div_two_pow_succ_sub ι hdisc
      (Fin.val_injective.ne hij)).ge)
    (fun i ↦ by
      rw [← map_sub, L.translatedY_sub_translatedY_neg a₁ h.two_mul_mem (hvt i)]
      exact h.norm_deriv_translatedX_div_two_pow_succ ι hdisc i) 1).2 (fun i ↦ ?_) n
  · simpa only [Polynomial.coeff_map, NNReal.coe_one] using key
  simp only [Polynomial.eval_map, Polynomial.eval₂_hom, ← map_mul, ← map_add, NNReal.coe_one]
  refine ⟨norm_eval_add_mul_eval_le_one ι h_eq h_int (hpos i) (htor i) (hθ i), ?_⟩
  have h2 := norm_eval_add_mul_eval_le_one ι h_eq h_int (hpos i)
    (by simpa using neg_mem (htor i)) (hθneg i)
  -- `x` is even, so the sample at `-vᵢ` uses the same node `x(vᵢ)`.
  rwa [L.translatedX_neg h.two_mul_mem (v i)] at h2

/-- **Integral expansion in monomial sections.** Let `(Λ, t, a₁)` be normalised pointed and
`ι : ℂ →+* K` an ultrametric place with `‖ι a₁ ^ 4 - 64‖ = 1`. If `f` is a theta function of
degree `m` of `θ = L.translatedTheta t` and every torsion value `f[u]` of `f` in degree `m` has
`‖ι f[u]‖ ≤ 1`, then `f` is a combination, with coefficients `c` such that `‖ι c‖ ≤ 1`, of the
monomial sections `θ^a (σ²)^b G^c` with `c ≤ 1` and `a + 2 b + 3 c = m`. -/
theorem mem_span_monomialSection_of_norm_torsionValue_le_one (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {f : ℂ → ℂ} {m : ℕ}
    (hf : f ∈ (m • (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace)
    (h_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((m • ZLattice.sigmaSignData L.lattice).torsionValue f u)‖ ≤ 1) :
    f ∈ Submodule.span ((Subring.unitClosedBall K).comap ι) {g | ∃ a b c : ℕ, c ≤ 1 ∧
      a + 2 * b + 3 * c = m ∧ L.monomialSection t a₁ a b c = g} := by
  obtain ⟨P₀, P₁, hP₀, hP₁, h_eq⟩ := h.exists_eq_translatedTheta_pow_mul_eval hf
  have hc := h.norm_coeff_le_one_of_eq_translatedTheta_pow_mul ι hdisc h_eq h_int
  exact h.mem_span_monomialSection_of_coeff_mem
    (AppellHumbertData.differentiable_of_mem_thetaSpace hf).continuous hP₀ hP₁
    (fun i ↦ Subring.mem_comap.2 (Subring.mem_unitClosedBall.2 (hc i).1))
    (fun i ↦ Subring.mem_comap.2 (Subring.mem_unitClosedBall.2 (hc i).2)) h_eq

/-- **Integral expansion of even theta functions.** Let `(Λ, t, a₁)` be normalised pointed and
`ι : ℂ →+* K` an ultrametric place with `‖ι a₁ ^ 4 - 64‖ = 1`. If `f` is an even theta function of
degree `m` of `θ = L.translatedTheta t` whose torsion values `f[u]` all have `‖ι f[u]‖ ≤ 1`, then
there is a polynomial `P` with coefficients integral at `ι` and `2 i ≤ m` for every term `x ^ i`,
such that `f = ∑ᵢ Pᵢ θ ^ (m - 2 i) (σ²)ⁱ` and the Taylor series of `f` at `0` is `θ ^ m P(x)`. -/
theorem exists_integral_expansion_of_even (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* K)
    (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {f : ℂ → ℂ} {m : ℕ}
    (hf : f ∈ (m • (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace) (hfe : f.Even)
    (h_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((m • ZLattice.sigmaSignData L.lattice).torsionValue f u)‖ ≤ 1) :
    ∃ P : ℂ[X], (∀ i, ‖ι (P.coeff i)‖ ≤ 1) ∧ (∀ i, P.coeff i ≠ 0 → 2 * i ≤ m) ∧
      f = ∑ i ∈ Finset.range (m / 2 + 1), P.coeff i • L.monomialSection t a₁ (m - 2 * i) i 0 ∧
      taylorSeries f 0 = taylorSeries (L.translatedTheta t) 0 ^ m *
        Polynomial.aeval (taylorSeries (L.translatedX t) 0) P := by
  obtain ⟨P, hP, h_eq⟩ := h.exists_eq_translatedTheta_pow_mul_eval_of_even hf hfe
  -- The normal form with `P₁ = 0`.
  have h_eq' (z : ℂ) (hz : z + t ∉ L.lattice) : f z = L.translatedTheta t z ^ m *
      (P.eval (L.translatedX t z) +
        L.translatedY t a₁ z * (0 : ℂ[X]).eval (L.translatedX t z)) := by
    simpa using h_eq z hz
  refine ⟨P, fun i ↦ (h.norm_coeff_le_one_of_eq_translatedTheta_pow_mul ι hdisc h_eq' h_int i).1,
    hP, h.eq_sum_monomialSection_of_eq_translatedTheta_pow_mul_eval
      (AppellHumbertData.differentiable_of_mem_thetaSpace hf).continuous hP h_eq, ?_⟩
  simpa using L.taylorSeries_eq_translatedTheta_pow_mul_aeval_add a₁ h.notMem h_eq'

end PeriodPair.IsNormalizedPointed
