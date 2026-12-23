/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.HermitianAction
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.GoodReduction
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Expanding
import TauCeti.NumberTheory.NumberField.CMType.PeriodMap.Eigenvalue
import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.ScalarActionNorm
import TauCeti.NumberTheory.NumberField.ClassNumber.IdealNormBounds
import Mathlib.RingTheory.Valuation.Integral

/-!
# Good reduction of polarized period maps at good primes

Let `Y = (β_Y, Q, B)` be a polarized period map for PEL data `D` over a CM field `E`
(`TauCeti.PolarizedPeriodMap`), for example a theta torus, with period lattice `Λ_0`, level `r`
(`TauCeti.PELData.paddedNorm`) and Appell–Humbert datum `(B, χ_D)`
(`TauCeti.PolarizedPeriodMap.appellHumbertData`). Let `v` be a valuation of `ℂ` with valuation
ring `O_v` and `ρ : 𝓞_E → O_v` a ring homomorphism agreeing with `φ₀`, such that `D` is good at
the prime `ρ⁻¹ (𝔪_v)` (`TauCeti.PELData.IsGoodAt`). Then `(B, χ_D)` for `Λ_0` has good reduction
at `v` with level `r` (`TauCeti.AppellHumbertData.HasGoodReduction`), and `v (#T) = 1`
(`TauCeti.PolarizedPeriodMap.hasGoodReduction`).

The fields other than the multiplicative theta norm come from good reduction at the trivial
valuation (`TauCeti.PolarizedPeriodMap.hasGoodReduction_one`), from `#T Λ_T ⊆ Λ_0` with `Λ_T` the
dual of `Λ_0`, and from `r, #T ∉ ρ⁻¹ (𝔪_v)`. For the theta norm, `𝓞_E` acts on `V ⧸ Λ_0` by a
Hermitian action (`TauCeti.PolarizedPeriodMap.isHermitianAction`), and the criterion
`TauCeti.IsHermitianAction.hasMultiplicativeThetaNorm_of_expanding` applies to `c = conj a`, where
`a` generates a power of the second prime `w ≠ ρ⁻¹ (𝔪_v)` that goodness provides, containing `p`
and `β - b`, and has `‖φ (a)‖` large at every complex embedding
(`TauCeti.NumberField.exists_pow_eq_span_lt_norm`). The inverse of multiplication by `conj a` is
then small (`TauCeti.PolarizedPeriodMap.exists_norm_scalarAction_le`). Its determinant is a
product of the values `φ (a)`, `φ ∈ Φ`, and `conj φ₀ (a)`
(`TauCeti.CMType.IsPeriodMap.map_det_scalarAction_eq_one`), each a `v`-unit: `a` divides a
power of an element of `w` that is a `v`-unit there, namely some `t ∈ w ∖ ρ⁻¹ (𝔪_v)` at `φ₀`,
and `β - b` at the other embeddings, as `φ (β) = φ₀ (conj β)` for `φ ≠ φ₀` and `conj β - b` is a
`v`-unit, being coprime to `β - b ∈ ρ⁻¹ (𝔪_v)`.

## Main declarations

* `TauCeti.PolarizedPeriodMap.hasGoodReduction`: good reduction of a polarized period map at
  a good prime, and `v (#T) = 1`.

## Provenance

Adapted from `New.ThetaTori.ThetaTorus.hasGoodReduction_and_val_card_eq_one` and the private
`New.ThetaTori.exists_expanding_generator` in
`src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (lineage: grh-lean, https://github.com/lsernau/grh-lean, commit `72fead1`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
Here the determinant is computed from the eigenvalues of the action through the period map, rather
than in standard coordinates, and the generator is taken with large norms rather than small inverse
norms.
-/

public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing
open scoped NNReal NumberField.AdeleRing ComplexConjugate

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {x : PolarizedPeriodMap D g ℓ V}

omit [NumberField E] [IsCMField E] in
/-- An algebraic integer has valuation at most `1` through every embedding. -/
private theorem valuation_le_one (v : Valuation ℂ ℝ≥0) (σ : E →+* ℂ) (y : 𝓞 E) :
    v (σ (y : E)) ≤ 1 := by
  have hint : IsIntegral ℤ (σ (y : E)) := (RingOfIntegers.isIntegral_coe y).map σ.toIntAlgHom
  exact (Valuation.valuationSubring.integers v).mem_of_integral hint.tower_top

omit [NumberField E] [IsCMField E] in
/-- If an ideal `w` contains `y` with `v (σ y) = 1`, a generator `a` of a power of `w` has
`v (σ a) = 1`. -/
private theorem valuation_eq_one_of_pow_eq_span (v : Valuation ℂ ℝ≥0) (σ : E →+* ℂ)
    {w : Ideal (𝓞 E)} {a y : 𝓞 E} {k : ℕ} (hk : w ^ k = Ideal.span {a}) (hy : y ∈ w)
    (hvy : v (σ (y : E)) = 1) : v (σ (a : E)) = 1 := by
  obtain ⟨c, hc⟩ : a ∣ y ^ k := by
    rw [← Ideal.mem_span_singleton, ← hk]
    exact Ideal.pow_mem_pow hy k
  have h := congrArg (fun z : 𝓞 E ↦ v (σ (z : E))) hc
  simp only [map_pow, map_mul, hvy, one_pow] at h
  exact eq_one_of_one_le_mul_left (valuation_le_one v σ a) (valuation_le_one v σ c) h.le

omit [DecidableEq n] in
/-- **Large generators of powers of the second prime.** Let `w` be a nonzero prime of `𝓞_E`
containing `p` and `β - b`, with `β - b` coprime to `conj β - b`, and `v` a valuation of `ℂ` with
`v (conj φ₀ (β) - b) = 1` and `v (φ₀ (t)) = 1` for some `t ∈ w`. For every bound `B` some power
of `w` has a nonzero generator `a`, not a unit and coprime to `conj a`, with `conj a ∣ p ^ k`,
`B < ‖σ (a)‖` at every complex embedding `σ`, and `v (φ (a)) = 1` for `φ ∈ Φ` and for
`φ = conj φ₀`. -/
private theorem exists_generator {v : Valuation ℂ ℝ≥0} {w : HeightOneSpectrum (𝓞 E)} {p : ℕ}
    {b : ℤ} {t : 𝓞 E} (hpw : (p : 𝓞 E) ∈ w.asIdeal) (hbw : D.beta - b ∈ w.asIdeal)
    (hcop : IsCoprime (D.beta - b) (IsCMField.ringOfIntegersComplexConj E D.beta - b))
    (htw : t ∈ w.asIdeal) (hvt : v ((φ₀ : E →+* ℂ) t) = 1)
    (hvβ : v (conj ((φ₀ : E →+* ℂ) D.beta) - b) = 1) (B : ℝ) :
    ∃ (a : 𝓞 E) (k : ℕ), a ≠ 0 ∧ ¬IsUnit a ∧ IsCoprime a (star a) ∧
      star a ∣ (p : 𝓞 E) ^ k ∧ (∀ σ : E →+* ℂ, B < ‖σ a‖) ∧
      (∀ φ : Φ, v ((φ : E →+* ℂ) a) = 1) ∧ v (conj ((φ₀ : E →+* ℂ) a)) = 1 := by
  obtain ⟨a, ha0, ⟨k, -, hk⟩, hau, hBa⟩ := TauCeti.NumberField.exists_pow_eq_span_lt_norm
    (Ideal.one_lt_absNorm w.ne_bot w.isMaximal.ne_top) B
  have hdvd {y : 𝓞 E} (hy : y ∈ w.asIdeal) : a ∣ y ^ k := by
    rw [← Ideal.mem_span_singleton, ← hk]
    exact Ideal.pow_mem_pow hy k
  have hsdvd {y : 𝓞 E} (hy : y ∈ w.asIdeal) : star a ∣ star y ^ k := by
    simpa only [map_pow, starRingEnd_apply] using map_dvd (starRingEnd (𝓞 E)) (hdvd hy)
  have hcop' : IsCoprime a (star a) := by
    refine (hcop.pow (m := k) (n := k)).of_isCoprime_of_dvd_left (hdvd hbw)
      |>.of_isCoprime_of_dvd_right ?_
    simpa [IsCMField.star_eq_ringOfIntegersComplexConj] using hsdvd hbw
  refine ⟨a, k, ha0, hau, hcop', by simpa using hsdvd hpw, hBa, fun φ ↦ ?_, ?_⟩
  · by_cases hφ : φ = φ₀
    · subst hφ
      exact valuation_eq_one_of_pow_eq_span v _ hk htw hvt
    · refine valuation_eq_one_of_pow_eq_span v _ hk hbw ?_
      simpa [D.map_beta φ hφ] using hvβ
  · simpa using valuation_eq_one_of_pow_eq_span v ((starRingEnd ℂ).comp (φ₀ : E →+* ℂ)) hk hbw
      (by simpa using hvβ)

/-- **Small right inverses of expanding multiplications.** Under the hypotheses of the large
generators, arbitrarily close to `0` there are right inverses of multiplications by elements
`c = conj a` of `𝓞_E` that are not units, are coprime to `conj c`, divide a power of `p` and have
`v (det (conj c)) = 1`. -/
private theorem frequently_expanding {v : Valuation ℂ ℝ≥0} {w : HeightOneSpectrum (𝓞 E)}
    {p : ℕ} {b : ℤ} {t : 𝓞 E} (hpw : (p : 𝓞 E) ∈ w.asIdeal) (hbw : D.beta - b ∈ w.asIdeal)
    (hcop : IsCoprime (D.beta - b) (IsCMField.ringOfIntegersComplexConj E D.beta - b))
    (htw : t ∈ w.asIdeal) (hvt : v ((φ₀ : E →+* ℂ) t) = 1)
    (hvβ : v (conj ((φ₀ : E →+* ℂ) D.beta) - b) = 1) :
    ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ (c : 𝓞 E) (k : ℕ),
      (∀ u, (x.scalarAction.comp (algebraMap (𝓞 E) E)) c (e u) = u) ∧ ¬IsUnit c ∧
      IsCoprime c (star c) ∧ c ∣ (p : 𝓞 E) ^ k ∧
      v (LinearMap.det ((x.scalarAction.comp (algebraMap (𝓞 E) E)) (star c) : V →ₗ[ℂ] V)) =
        1 := by
  have := x.finiteDimensional
  obtain ⟨C, hC0, hC⟩ := x.exists_norm_scalarAction_le
  refine Metric.nhds_basis_ball.frequently_iff.mpr fun ε hε ↦ ?_
  have hB : 0 < (C + 1) / ε := div_pos (by linarith) hε
  obtain ⟨a, k, ha0, hau, hcop', hpk, hBa, hvΦ, hv₀⟩ :=
    exists_generator hpw hbw hcop htw hvt hvβ ((C + 1) / ε)
  have hsa0 : star (a : E) ≠ 0 := star_ne_zero.mpr (by exact_mod_cast ha0)
  refine ⟨x.scalarAction (star (a : E))⁻¹, ?_, star a, k, fun u ↦ ?_, by rwa [isUnit_star],
    by rwa [star_star, isCoprime_comm], hpk, ?_⟩
  · rw [mem_ball_zero_iff]
    refine (hC _ ((C + 1) / ε)⁻¹ fun φ ↦ ?_).trans_lt ?_
    · -- `star` on `E` is complex conjugation by definition
      rw [map_inv₀, norm_inv, show star (a : E) = IsCMField.complexConj E a from rfl,
        IsCMField.complexEmbedding_complexConj, Complex.norm_conj]
      exact inv_anti₀ hB (hBa φ).le
    · rw [inv_div, mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
  · rw [RingHom.comp_apply, ← mul_apply_eq_comp, ← map_mul, ← RingOfIntegers.coe_eq_algebraMap,
      IsCMField.coe_star_ringOfIntegers, mul_inv_cancel₀ hsa0, map_one,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  · rw [star_star, RingHom.comp_apply, coe_scalarAction]
    exact x.isPeriodMap.map_det_scalarAction_eq_one v hvΦ hv₀

variable (x) in
/-- **Good reduction at good primes.** Let `x` be a polarized period map for PEL data `D`, `v`
a valuation of `ℂ` with valuation ring `O_v`, and `ρ : 𝓞_E → O_v` a ring homomorphism agreeing
with `φ₀`, such that `D` is good at the prime `ρ⁻¹ (𝔪_v)`. Then `(B, χ_D)` for `Λ_0` has good
reduction at `v` with level `r`, and `v (#T) = 1`. -/
theorem hasGoodReduction {v : Valuation ℂ ℝ≥0}
    {ρ : 𝓞 E →+* v.valuationSubring} (hρ : ∀ c : 𝓞 E, (ρ c : ℂ) = (φ₀ : E →+* ℂ) c)
    (hgood : D.IsGoodAt ((maximalIdeal v.valuationSubring).comap ρ)) :
    (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).HasGoodReduction v
      D.paddedNorm ∧ v (Nat.card D.dualTorsion) = 1 := by
  set P := (maximalIdeal v.valuationSubring).comap ρ
  have hP : P ≠ ⊤ := hgood.ne_top
  obtain ⟨hr, hT, p, b, hp, hpP, hbP, hcop, -, w, hwP, hpw, hbw⟩ := hgood
  have v_eq_one {y : 𝓞 E} (hy : y ∉ P) : v ((φ₀ : E →+* ℂ) y) = 1 := by
    rw [← hρ]
    exact (Valuation.valuationSubring.integers v).one_of_isUnit (of_not_not hy)
  have hvT : v (Nat.card D.dualTorsion) = 1 := by simpa using v_eq_one hT
  have hvr : v D.paddedNorm = 1 := by simpa using v_eq_one hr
  have hvp : v p < 1 := by
    simpa [hρ] using (Valuation.mem_maximalIdeal_iff (v := v)).mp (Ideal.mem_comap.mp hpP)
  have hvβ : v (conj ((φ₀ : E →+* ℂ) D.beta) - b) = 1 := by
    have hnot : IsCMField.ringOfIntegersComplexConj E D.beta - b ∉ P := fun h ↦ hP <| by
      obtain ⟨u, u', huu⟩ := hcop
      rw [Ideal.eq_top_iff_one, ← huu]
      exact add_mem (Ideal.mul_mem_left _ _ hbP) (Ideal.mul_mem_left _ _ h)
    simpa using v_eq_one hnot
  obtain ⟨t, htw, htP⟩ : ∃ t ∈ w.asIdeal, t ∉ P :=
    Set.not_subset.mp fun h ↦ hwP (w.isMaximal.eq_of_le hP h)
  have h_tor : ∀ u ∈ x.form.riemannForm.dualSubmodule x.periodLattice,
      Nat.card D.dualTorsion • u ∈ x.periodLattice := fun u hu ↦
    x.natCard_nsmul_mem_periodLattice (x.dualSubmodule_periodLattice ▸ hu)
  refine ⟨{ x.hasGoodReduction_one with
      exists_val_eq_one_nsmul_mem := ⟨_, hvT, by rw [riemannForm_appellHumbertData]; exact h_tor⟩
      val_level_eq_one := hvr
      hasMultiplicativeThetaNorm := ?_ }, hvT⟩
  have h := x.isHermitianAction
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver bot_le
  have := x.isZLattice_latticeOver bot_le
  have hpT : ¬p ∣ Nat.card D.dualTorsion := fun ⟨m, hm⟩ ↦ hT <| by
    rw [hm, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hpP
  have hRF : h.appellHumbertData.riemannForm = x.form.riemannForm := by
    ext u u'
    rw [h.riemannForm_appellHumbertData_apply, ← ContinuousLinearMap.riemannForm_apply,
      AppellHumbertData.riemannForm_hermitianPart, riemannForm_appellHumbertData]
  refine h.hasMultiplicativeThetaNorm_of_expanding hpT (by rw [hRF]; exact h_tor) hp hvp ?_
  exact frequently_expanding hpw hbw hcop htw (v_eq_one htP) hvβ

end TauCeti.PolarizedPeriodMap
