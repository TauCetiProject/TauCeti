/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Polynomial.PairedInterpolation
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.NormalForm

/-!
# Integral coefficients of theta functions with integral torsion values

Let `(Λ, t, a₁)` be a normalised pointed lattice (`PeriodPair.IsNormalizedPointed`) and
`ι : ℂ →+* K` a ring homomorphism into an ultrametric normed field with `‖ι a₁ ^ 4 - 64‖ = 1`.
Let `f = θ ^ m (P₀(x) + y P₁(x))` off `t + Λ`, where `θ` is the translated theta function and
`x`, `y` are the translated coordinates. If every torsion value of `f` in degree `m` is integral at
`ι`, then so is every coefficient of `P₀` and `P₁`. Hence `f` is a combination, with coefficients
integral at `ι`, of the monomial sections `θ^a (σ²)^b G^c` with `c ≤ 1` and `a + 2 b + 3 c = m`.
If `f = θ ^ m P(x)` off `t + Λ`, as for even `f`, then `f = ∑ᵢ Pᵢ θ ^ (m - 2 i) (σ²)ⁱ`, and the
Taylor series of `f` is `θ ^ m P(x)`.

## Main results

* `PeriodPair.IsNormalizedPointed.norm_coeff_le_one_of_eq_translatedTheta_pow_mul`: the
  coefficients of `P₀` and `P₁` are integral.
* `PeriodPair.IsNormalizedPointed.mem_span_monomialSection_of_coeff_mem`: if the coefficients of
  `P₀` and `P₁` lie in a subring `S` of `ℂ`, then `f` lies in the `S`-span of the monomial sections
  of degree `m` with `c ≤ 1`; with `S = (Subring.unitClosedBall K).comap ι` this gives
  `PeriodPair.IsNormalizedPointed.mem_span_monomialSection_of_norm_torsionValue_le_one`.
* `PeriodPair.IsNormalizedPointed.eq_sum_monomialSection_of_eq_translatedTheta_pow_mul_eval`: the
  expansion `f = ∑ᵢ Pᵢ θ ^ (m - 2 i) (σ²)ⁱ` of `f = θ ^ m P(x)`.
* `PeriodPair.IsNormalizedPointed.taylorSeries_eq_translatedTheta_pow_mul_aeval_add`: the Taylor
  series of `f = θ ^ m (P₀(x) + y P₁(x))` is `θ ^ m (P₀(x) + y P₁(x))`.

## Implementation notes

At the halving points `vᵢ = t / 2 ^ (i + 1)` the theta torsion values are units, so the values of
`F = P₀(x) + y P₁(x)` at `±vᵢ` are integral. As `x` is even, these are the paired samples
`P₀(x(vᵢ)) + y(±vᵢ) P₁(x(vᵢ))`. The nodes `x(vᵢ)` are integral with pairwise differences of norm
`1`, `y(vᵢ)` is integral and `y(vᵢ) - y(-vᵢ) = x'(vᵢ)` is a unit (`TorsionNorm`), so paired
interpolation (`Polynomial.forall_norm_coeff_le_iff_norm_paired_eval_le`) makes the coefficients
integral.

## Provenance

Adapted from `New.CMLattice.norm_coeff_le_one_of_hasIntegralValues`,
`New.CMLattice.mem_span_monomialSection`, `New.CMLattice.exists_polynomial_of_even` and
`New.CMLattice.taylorVia_eq_of_eq_theta_pow_mul_eval` in
`grh/src/Lib/CM/Integrality/IntegralSections.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from CM lattices and `ℂ_[p]` to normalised pointed lattices with
`‖ι a₁ ^ 4 - 64‖ = 1` and any ultrametric normed field; the expansion in monomial sections is
stated for coefficients in any subring of `ℂ`.
-/

public section

open scoped Polynomial
open TauCeti

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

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
    have h2 : D.twistedTranslate (-v i) θ 0 = D.twistedTranslate (v i) θ 0 := by
      simpa [θ] using L.translatedTheta_even h.two_mul_mem (v i)
    rw [h2, hθ]
  have htor (i : Fin N) := h.two_pow_succ_mul_div_two_pow_mem ((i : ℕ) + 1)
  have hpos : ∀ i : Fin N, 2 ^ ((i : ℕ) + 1 + 1) ≠ 0 := fun _ ↦ by positivity
  -- Where the theta torsion value is a unit, `F = P₀(x) + y P₁(x)` has an integral value.
  have hF {u : ℂ} {k : ℕ} (hk : k ≠ 0) (hku : (k : ℂ) * u ∈ L.lattice)
      (hθu : ‖ι (D.twistedTranslate u θ 0)‖ = 1) :
      ‖ι (P₀.eval (x u) + y u * P₁.eval (x u))‖ ≤ 1 := by
    have hval := h_int u k hk hku
    have hθ1 : D.twistedTranslate u θ 0 = D.torsionValue 1 u * θ u := by
      simp [AppellHumbertData.torsionValue_eq]
    rw [AppellHumbertData.torsionValue_nsmul,
      h_eq u (h.add_notMem_of_norm_twistedTranslate_translatedTheta_eq_one ι hθu)] at hval
    -- `‖ι (twistedTranslate u θ 0)‖ = ‖ι (torsionValue 1 u)‖ * ‖ι (θ u)‖ = 1`.
    have hθu' : ‖ι (D.torsionValue 1 u)‖ * ‖ι (θ u)‖ = 1 := by simpa [hθ1] using hθu
    simpa [← mul_assoc, ← mul_pow, hθu'] using hval
  have hvt (i : Fin N) := h.add_notMem_of_norm_twistedTranslate_translatedTheta_eq_one ι (hθ i)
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
  refine ⟨hF (hpos i) (htor i) (hθ i), ?_⟩
  have h2 := hF (hpos i) (by simpa using neg_mem (htor i)) (hθneg i)
  -- `x` is even, so the sample at `-vᵢ` uses the same node `x(vᵢ)`.
  have hx : x (-v i) = x (v i) := L.translatedX_neg h.two_mul_mem (v i)
  rwa [hx] at h2

/-- **Expansion in monomial sections over a subring.** Let `f` be continuous with
`f = θ ^ m (P₀(x) + y P₁(x))` off `t + Λ`, where every term `x ^ i` of `P₀` and `y x ^ i` of `P₁`
has `2 i ≤ m`, resp. `2 i + 3 ≤ m`. If the coefficients of `P₀` and `P₁` lie in a subring `S` of
`ℂ`, then `f` is an `S`-linear combination of the monomial sections `θ^a (σ²)^b G^c` with `c ≤ 1`
and `a + 2 b + 3 c = m`. -/
theorem mem_span_monomialSection_of_coeff_mem (h : L.IsNormalizedPointed t a₁) {m : ℕ}
    {f : ℂ → ℂ} (hf : Continuous f) {S : Subring ℂ} {P₀ P₁ : ℂ[X]}
    (hP₀ : ∀ i, P₀.coeff i ≠ 0 → 2 * i ≤ m) (hP₁ : ∀ i, P₁.coeff i ≠ 0 → 2 * i + 3 ≤ m)
    (hS₀ : ∀ i, P₀.coeff i ∈ S) (hS₁ : ∀ i, P₁.coeff i ∈ S)
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
      (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z))) :
    f ∈ Submodule.span S {g | ∃ a b c : ℕ, c ≤ 1 ∧ a + 2 * b + 3 * c = m ∧
      L.monomialSection t a₁ a b c = g} := by
  -- The sum over the coefficients of `P` of the monomials `θ ^ (m - 2 i - 3 e) (σ²)ⁱ Gᵉ`.
  let g (P : ℂ[X]) (e : ℕ) : ℂ → ℂ :=
    ∑ i ∈ P.support, P.coeff i • L.monomialSection t a₁ (m - 2 * i - 3 * e) i e
  have hg {P : ℂ[X]} {e : ℕ} (he : e ≤ 1) (hP : ∀ i, P.coeff i ≠ 0 → 2 * i + 3 * e ≤ m)
      (hS : ∀ i, P.coeff i ∈ S) :
      g P e ∈ Submodule.span S {g | ∃ a b c : ℕ, c ≤ 1 ∧ a + 2 * b + 3 * c = m ∧
        L.monomialSection t a₁ a b c = g} :=
    Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ (⟨P.coeff i, hS i⟩ : S)
      (Submodule.subset_span ⟨_, i, e, he, by grind, rfl⟩)
  have hgz {P : ℂ[X]} {e : ℕ} (hP : ∀ i, P.coeff i ≠ 0 → 2 * i + 3 * e ≤ m) {z : ℂ}
      (hz : z + t ∉ L.lattice) : g P e z =
        L.translatedTheta t z ^ m * (L.translatedY t a₁ z ^ e * P.eval (L.translatedX t z)) := by
    simpa [g] using (h.translatedTheta_pow_mul_translatedY_pow_mul_eval_eq_sum hP hz).symm
  have hcont (P : ℂ[X]) (e : ℕ) : Continuous (g P e) :=
    (Differentiable.sum fun _ _ ↦
      (L.differentiable_monomialSection t a₁ _ _ _).const_smul _).continuous
  have hfg : f = g P₀ 0 + g P₁ 1 := L.eq_of_eqOn_add_notMem_lattice t hf
      ((hcont _ _).add (hcont _ _)) fun z hz ↦ by
    rw [Pi.add_apply, hgz (by simpa using hP₀) hz, hgz (by simpa using hP₁) hz, h_eq z hz]
    ring
  exact hfg ▸ add_mem (hg zero_le_one (by simpa using hP₀) hS₀)
    (hg le_rfl (by simpa using hP₁) hS₁)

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

/-- **Expansion of theta functions without a `y` term.** If a continuous `f` is `θ ^ m P(x)` off
`t + Λ`, where `x = L.translatedX t` and every term `x ^ i` of `P` has `2 i ≤ m` (as for even
theta functions), then `f = ∑ᵢ Pᵢ θ ^ (m - 2 i) (σ²)ⁱ`, the sum being over `i ≤ m / 2`. -/
theorem eq_sum_monomialSection_of_eq_translatedTheta_pow_mul_eval
    (h : L.IsNormalizedPointed t a₁) {m : ℕ} {f : ℂ → ℂ} (hf : Continuous f) {P : ℂ[X]}
    (hP : ∀ i, P.coeff i ≠ 0 → 2 * i ≤ m)
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m * P.eval (L.translatedX t z)) :
    f = ∑ i ∈ Finset.range (m / 2 + 1), P.coeff i • L.monomialSection t a₁ (m - 2 * i) i 0 := by
  refine L.eq_of_eqOn_add_notMem_lattice t hf (Differentiable.sum fun _ _ ↦
    (L.differentiable_monomialSection t a₁ _ _ _).const_smul _).continuous fun z hz ↦ ?_
  have hsub : P.support ⊆ Finset.range (m / 2 + 1) := fun i hi ↦
    Finset.mem_range.2 (by have := hP i (Polynomial.mem_support_iff.1 hi); omega)
  have hsum := h.translatedTheta_pow_mul_translatedY_pow_mul_eval_eq_sum (e := 0) (a₁ := a₁)
    (by simpa using hP) hz
  simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero] at hsum
  rw [h_eq z hz, hsum, Finset.sum_apply, Finset.sum_subset hsub fun i _ hi ↦ by
    simp [Polynomial.notMem_support_iff.1 hi]]
  simp

/-- **Taylor series of the normal form.** If `f = θ ^ m (P₀(x) + y P₁(x))` off `t + Λ`, where
`θ = L.translatedTheta t`, `x = L.translatedX t` and `y = L.translatedY t a₁`, then the Taylor
series of `f` at `0` is `θ ^ m (P₀(x) + y P₁(x))`, computed from the Taylor series of `θ`, `x`
and `y` at `0`. -/
theorem taylorSeries_eq_translatedTheta_pow_mul_aeval_add (h : L.IsNormalizedPointed t a₁)
    {m : ℕ} {f : ℂ → ℂ} {P₀ P₁ : ℂ[X]}
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
      (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z))) :
    taylorSeries f 0 = taylorSeries (L.translatedTheta t) 0 ^ m *
      (Polynomial.aeval (taylorSeries (L.translatedX t) 0) P₀ +
        taylorSeries (L.translatedY t a₁) 0 *
          Polynomial.aeval (taylorSeries (L.translatedX t) 0) P₁) := by
  have h0 : (0 : ℂ) + t ∉ L.lattice := by simpa using h.notMem
  have hθ := (L.differentiable_translatedTheta t).analyticAt (0 : ℂ)
  have hx := L.analyticAt_translatedX h0
  have hy := L.analyticAt_translatedY a₁ h0
  have hP (P : ℂ[X]) : AnalyticAt ℂ (fun z ↦ P.eval (L.translatedX t z)) 0 := by
    simpa only [Polynomial.coe_aeval_eq_eval] using hx.aeval_polynomial P
  have heq : f =ᶠ[nhds 0] L.translatedTheta t ^ m * ((fun z ↦ P₀.eval (L.translatedX t z)) +
      L.translatedY t a₁ * fun z ↦ P₁.eval (L.translatedX t z)) :=
    Filter.Eventually.mono ((L.isOpen_setOf_add_notMem_lattice t).mem_nhds h0) h_eq
  rw [taylorSeries_congr heq, taylorSeries_mul (hθ.pow m) ((hP P₀).add (hy.mul (hP P₁))),
    taylorSeries_add (hP P₀) (hy.mul (hP P₁)), taylorSeries_mul hy (hP P₁), taylorSeries_pow hθ,
    hx.taylorSeries_eval, hx.taylorSeries_eval]

end PeriodPair.IsNormalizedPointed
