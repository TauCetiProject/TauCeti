/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.RingTheory.PowerSeries.Witten.Genus

import TauCeti.NumberTheory.Bernoulli.Values
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.RingTheory.PowerSeries.GenusPolynomials

/-!
# Modularity of the Witten genus

The Witten genus of a closed oriented manifold `M` of dimension `4k` is the power series
`φ_W(M) = ⟨∏ⱼ Q(xⱼ, q), [M]⟩` in `q`, where `Q` is the characteristic series
`TauCeti.wittenSeries` and the `xⱼ` are the formal Pontryagin roots. It depends on `M` only through
its Pontryagin classes and the evaluation on the fundamental class, and in these terms it is
`TauCeti.wittenGenus`. This file proves that it is a modular form when the rational first
Pontryagin class vanishes.

The logarithm of `∏ⱼ Q(xⱼ, q)` is `∑ₖ 2 G₂ₖ(q) sₖ / (2k)!`, where `sₖ = ∑ⱼ xⱼ²ᵏ`. The series `G₂`
is not modular, but it is multiplied by `s₁ = p₁`. All the other `G₂ₖ` are level-one modular forms
of weight `2k`. So the coefficient of each monomial in `p₂, p₃, …` in the degree-`4k` part of the
class is the `q`-expansion of a modular form of weight `2k`, with rational coefficients.

In the weights `4`, `6`, `8`, `10` and `14` there are no cusp forms, so the genus is determined by
its constant term, the Â-genus: `φ_W(M) = Â(M) E₂ₖ`. In particular it vanishes when `Â(M) = 0`,
for example for the Cayley plane `𝕆P²`, whose total Pontryagin class is `1 + 6u + 39u²`.

The statements concern the characteristic number `TauCeti.wittenGenus`, for arbitrary elements `p`
of a commutative `ℚ`-algebra and an arbitrary linear functional `μ`. They say nothing about the
index of a Dirac operator, nor about the integrality of the coefficients.

## Main results

* `TauCeti.exists_qExpansion_eq_map_coeff_multiplicativeSequence`: the coefficient of every
  monomial not involving `p₁` in the `k`-th Witten polynomial is the `q`-expansion of a level-one
  modular form of weight `2k`.
* `TauCeti.exists_qExpansion_eq_wittenGenus`: if `p₁ = 0`, the Witten genus in degree `4k` is the
  `q`-expansion of a level-one modular form of weight `2k`.
* `TauCeti.wittenGenus_eq_C_mul_eisensteinQExpansionRat`: if `p₁ = 0` and `k < 6` or `k = 7`, the
  Witten genus is its constant term times `E₂ₖ`.
* `TauCeti.wittenGenus_eq_zero_of_constantCoeff_eq_zero`: in these degrees the Witten genus
  vanishes as soon as the Â-genus does.
* `TauCeti.wittenGenus_cayleyPlane_eq_zero`: the Witten genus vanishes on the Pontryagin classes of
  the Cayley plane.

## References

* E. Witten, *The index of the Dirac operator in loop space*, in *Elliptic Curves and Modular
  Forms in Algebraic Topology*, Lecture Notes in Math. 1326, Springer (1988), 161–181.
* D. Zagier, *Note on the Landweber–Stong elliptic genus*, ibid., 216–224.
* A. Borel, F. Hirzebruch, *Characteristic classes and homogeneous spaces I*, Amer. J. Math. 80
  (1958), 458–538, §19, for the Pontryagin classes of the Cayley plane.
-/

public section

open PowerSeries UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups

namespace TauCeti

/-- The rational power series that are `q`-expansions of level-one modular forms of weight `2k`. -/
private noncomputable def rationalQExpansion (k : ℕ) : Submodule ℚ ℚ⟦X⟧ :=
  ((LinearMap.range (ModularForm.qExpansionLinearMap one_pos one_mem_strictPeriods_SL
    ((2 * k : ℕ) : ℤ))).restrictScalars ℚ).comap
      (PowerSeries.mapAlgHom (Algebra.ofId ℚ ℂ)).toLinearMap

private theorem mem_rationalQExpansion {k : ℕ} {a : ℚ⟦X⟧} :
    a ∈ rationalQExpansion k ↔
      ∃ f : ModularForm 𝒮ℒ ((2 * k : ℕ) : ℤ), qExpansion 1 f = map (algebraMap ℚ ℂ) a := by
  simp [rationalQExpansion, PowerSeries.mapAlgHom_apply]

private instance : SetLike.GradedMonoid rationalQExpansion where
  one_mem := by
    refine mem_rationalQExpansion.2 ⟨ModularForm.mcast (by simp) (1 : ModularForm 𝒮ℒ 0), ?_⟩
    rw [ModularForm.qExpansion_mcast, map_one]
    exact ModularForm.qExpansion_one
  mul_mem i j a b ha hb := by
    obtain ⟨f, hf⟩ := mem_rationalQExpansion.1 ha
    obtain ⟨g, hg⟩ := mem_rationalQExpansion.1 hb
    refine mem_rationalQExpansion.2 ⟨ModularForm.mcast (by push_cast; ring) (f.mul g), ?_⟩
    rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      hf, hg, map_mul]

/-- **Modularity of the Witten polynomials**: let `W_k` be the `k`-th polynomial of the
multiplicative sequence of the characteristic series of the Witten genus, in the Pontryagin classes
`p₁, …, pₙ`. The coefficient in `W_k` of every monomial not involving `p₁` is the `q`-expansion of a
modular form of weight `2k` on `SL(2, ℤ)`. The coefficients of the monomials involving `p₁` need not
be modular: `W₁ = G₂ p₁`. -/
theorem exists_qExpansion_eq_map_coeff_multiplicativeSequence (n k : ℕ)
    {d : Fin n →₀ ℕ} (hd : ∀ j : Fin n, (j : ℕ) = 0 → d j = 0) :
    ∃ f : ModularForm 𝒮ℒ ((2 * k : ℕ) : ℤ), qExpansion 1 f = map (algebraMap ℚ ℂ)
      (((cartier ℚ⟦X⟧ 2 0 (wittenSeries ℚ)).multiplicativeSequence n k).coeff d) := by
  refine mem_rationalQExpansion.1 (coeff_multiplicativeSequence_mem rationalQExpansion
    (constantCoeff_cartier_wittenSeries ℚ) (fun b hb ↦ ?_) k hd)
  rw [coeff_logOf_cartier_wittenSeries ℚ (by omega)]
  exact Submodule.smul_mem _ _ (mem_rationalQExpansion.2
    ⟨_, ModularForm.qExpansion_smul_E_eq_map_eisensteinGSeries (by omega) (even_two_mul b)⟩)

section Genus

variable {S E : Type*} [CommRing S] [Algebra ℚ S] [CommRing E] [Algebra ℚ E] {n : ℕ}

omit [Algebra ℚ S] in
/-- When `p₁ = 0`, only the monomials not involving `p₁` have a nonzero value. -/
private theorem finsupp_apply_eq_zero {p : Fin (n + 1) → S} (hp : p 0 = 0) {d : Fin (n + 1) →₀ ℕ}
    (hd : ∏ j, p j ^ d j ≠ 0) (j : Fin (n + 1)) (hj : (j : ℕ) = 0) : d j = 0 := by
  obtain rfl : j = 0 := Fin.ext hj
  by_contra h
  exact hd (Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [hp, zero_pow h]))

/-- **Modularity of the Witten genus**: if the first Pontryagin class `p 0` vanishes, then the
Witten genus in degree `4k` is the `q`-expansion of a modular form of weight `2k` on `SL(2, ℤ)`.
For a manifold, `S` is the even rational cohomology, `p` are the Pontryagin classes, and `μ` is the
evaluation on the fundamental class. -/
theorem exists_qExpansion_eq_wittenGenus (μ : S →ₗ[ℚ] ℂ) {p : Fin (n + 1) → S}
    (hp : p 0 = 0) (k : ℕ) :
    ∃ f : ModularForm 𝒮ℒ ((2 * k : ℕ) : ℤ), qExpansion 1 f = wittenGenus μ p k := by
  suffices h : wittenGenus μ p k ∈ LinearMap.range (ModularForm.qExpansionLinearMap one_pos
      one_mem_strictPeriods_SL ((2 * k : ℕ) : ℤ)) by
    simpa using h
  rw [wittenGenus_eq_sum]
  refine sum_mem fun d _ ↦ ?_
  rw [← smul_eq_C_mul]
  by_cases hd : ∏ j, p j ^ d j = 0
  · simp [hd]
  · obtain ⟨f, hf⟩ := exists_qExpansion_eq_map_coeff_multiplicativeSequence (n + 1) k
      (finsupp_apply_eq_zero hp hd)
    exact Submodule.smul_mem _ _ ⟨f, by simpa using hf⟩

/-- In a weight without cusp forms, a rational `q`-expansion is its constant term times that of
the normalized Eisenstein series. -/
private theorem eq_C_mul_eisensteinQExpansionRat {k : ℕ} (hk2 : 2 ≤ k) (hk : k < 6 ∨ k = 7)
    {a : ℚ⟦X⟧} (ha : a ∈ rationalQExpansion k) :
    a = C (constantCoeff a) * ModularForm.eisensteinQExpansionRat (2 * k) := by
  have : Subsingleton (CuspForm 𝒮ℒ ((2 * k : ℕ) : ℤ)) := by
    rcases hk with hk | rfl
    · exact rank_zero_iff.1 (CuspForm.rank_eq_zero_of_weight_lt_twelve (by omega))
    · exact CuspForm.subsingleton_weight_fourteen
  obtain ⟨f, hf⟩ := mem_rationalQExpansion.1 ha
  have h := congrArg (fun g : ModularForm 𝒮ℒ ((2 * k : ℕ) : ℤ) ↦ qExpansion 1 g)
    (ModularForm.eq_smul_E (by omega) (even_two_mul k) f)
  simp only [FunLike.coe_smul] at h
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, hf,
    ← ModularForm.map_eisensteinQExpansionRat_eq_qExpansion_E (by omega) (even_two_mul k),
    coeff_map, coeff_zero_eq_constantCoeff_apply, smul_eq_C_mul, ← map_C] at h
  refine map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
  rw [h, map_mul, RingHom.ext_rat (algebraMap ℚ ℂ) (Rat.castHom ℂ)]

/-- **The Witten genus in low dimensions**: if the first Pontryagin class vanishes and `k < 6` or
`k = 7`, that is, in dimension `4k` at most `20` or equal to `28`, then the Witten genus is its
constant term, the Â-genus (`TauCeti.constantCoeff_wittenGenus`), times the normalized Eisenstein
series `E₂ₖ`. For `k = 1` both sides vanish. -/
theorem wittenGenus_eq_C_mul_eisensteinQExpansionRat (μ : S →ₗ[ℚ] E) {p : Fin (n + 1) → S}
    (hp : p 0 = 0) {k : ℕ} (hk : k < 6 ∨ k = 7) :
    wittenGenus μ p k = C (constantCoeff (wittenGenus μ p k)) *
      map (algebraMap ℚ E) (ModularForm.eisensteinQExpansionRat (2 * k)) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · simp [ModularForm.eisensteinQExpansionRat_def, ModularForm.eisensteinMultiplier_def]
    · simp [wittenGenus_one_right, hp]
  suffices h : ∃ c : E, wittenGenus μ p k =
      C c * map (algebraMap ℚ E) (ModularForm.eisensteinQExpansionRat (2 * k)) by
    obtain ⟨c, hc⟩ := h
    rw [hc]
    congr 2
    simp [← coeff_zero_eq_constantCoeff_apply]
  rw [wittenGenus_eq_sum]
  set W := (cartier ℚ⟦X⟧ 2 0 (wittenSeries ℚ)).multiplicativeSequence (n + 1) k
  refine ⟨∑ d ∈ W.support,
    μ (∏ j, p j ^ d j) * algebraMap ℚ E (constantCoeff (W.coeff d)), ?_⟩
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hd : ∏ j, p j ^ d j = 0
  · simp [hd]
  · have ha := eq_C_mul_eisensteinQExpansionRat hk2 hk (mem_rationalQExpansion.2
      (exists_qExpansion_eq_map_coeff_multiplicativeSequence (n + 1) k
        (finsupp_apply_eq_zero hp hd)))
    conv_lhs => rw [ha]
    rw [map_mul, map_mul, map_C, mul_assoc]

/-- **Vanishing in low dimensions**: if the first Pontryagin class and the Â-genus vanish, then the
Witten genus vanishes in dimension `4k` for `k < 6` and `k = 7`. -/
theorem wittenGenus_eq_zero_of_constantCoeff_eq_zero (μ : S →ₗ[ℚ] E) {p : Fin (n + 1) → S}
    (hp : p 0 = 0) {k : ℕ} (hk : k < 6 ∨ k = 7) (h : constantCoeff (wittenGenus μ p k) = 0) :
    wittenGenus μ p k = 0 := by
  rw [wittenGenus_eq_C_mul_eisensteinQExpansionRat μ hp hk, h, map_zero, zero_mul]

/-- The fourth polynomial of a multiplicative sequence when `e₁ = e₃ = 0`, in terms of the
coefficients of `log Q`. Then only the power sums `s₂ = -2e₂` and `s₄ = 2e₂² - 4e₄` contribute. -/
private theorem eval_multiplicativeSequence_four {Q : S⟦X⟧} (hQ : constantCoeff Q = 1)
    {p : Fin (n + 4) → S} (h₀ : p 0 = 0) (h₂ : p 2 = 0) :
    MvPolynomial.eval p (Q.multiplicativeSequence (n + 4) 4) =
      2 * coeff 2 (logOf Q) ^ 2 * p 1 ^ 2 + coeff 4 (logOf Q) * (2 * p 1 ^ 2 - 4 * p 3) := by
  have hs₂ : MvPolynomial.eval p (newtonMvPolynomial S (n + 4) 2) = -2 * p 1 := by
    have h := congrArg (MvPolynomial.eval p) (newtonMvPolynomial_two_right S (n + 2))
    simp only [map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X] at h
    linear_combination h + p 0 * h₀
  have hs₃ : MvPolynomial.eval p (newtonMvPolynomial S (n + 4) 3) = 0 := by
    have h := congrArg (MvPolynomial.eval p) (newtonMvPolynomial_three_right S (n + 1))
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X] at h
    linear_combination h + (p 0 ^ 2 - 3 * p 1) * h₀ + 3 * h₂
  have hs₄ : MvPolynomial.eval p (newtonMvPolynomial S (n + 4) 4) = 2 * p 1 ^ 2 - 4 * p 3 := by
    rw [newtonMvPolynomial_four_right]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, h₀]
    ring
  have hrec (m : ℕ) := congrArg (MvPolynomial.eval p)
    (natCast_mul_multiplicativeSequence_eq_sum_logOf (n := n + 4) hQ m)
  have hK₂ := hrec 2
  have hK₄ := hrec 4
  simp [Finset.Nat.antidiagonal_succ, hs₂, hs₃, hs₄, h₀, hQ] at hK₂ hK₄
  refine smul_right_injective S (by norm_num : (8 : ℚ) ≠ 0) ?_
  simp only [ofNat_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination 2 * hK₄ - 4 * coeff 2 (logOf Q) * p 1 * hK₂

/-- **The Witten genus of the Cayley plane vanishes**, as a characteristic number: the Pontryagin
classes of `𝕆P²` are `p₁ = p₃ = 0`, `p₂ = 6u` and `p₄ = 39u²` for a generator `u` of `H⁸(𝕆P²)`, and
for any classes of this form the Â-genus, hence the Witten genus, is zero. -/
theorem wittenGenus_cayleyPlane_eq_zero (μ : S →ₗ[ℚ] E) {p : Fin (n + 4) → S} {u : S}
    (h₀ : p 0 = 0) (h₁ : p 1 = 6 * u) (h₂ : p 2 = 0) (h₃ : p 3 = 39 * u ^ 2) :
    wittenGenus μ p 4 = 0 := by
  refine wittenGenus_eq_zero_of_constantCoeff_eq_zero (n := n + 3) μ h₀ (by simp) ?_
  have hP : constantCoeff (cartier S 2 0 (aHatSeries S)) = 1 := by simp
  have hl {j : ℕ} : coeff j (logOf (cartier S 2 0 (aHatSeries S))) =
      coeff (2 * j) (logOf (aHatSeries S)) := by
    conv_rhs => rw [← expand_cartier_aHatSeries S]
    rw [logOf_expand 2 two_ne_zero hP, coeff_expand_mul]
  rw [constantCoeff_wittenGenus, eval_multiplicativeSequence_four hP h₀ h₂, hl, hl,
    coeff_four_logOf_aHatSeries, coeff_logOf_aHatSeries S (by decide), h₁, h₃,
    bernoulli_eight]
  have h : 2 * algebraMap ℚ S (1 / 2880) ^ 2 * 36 +
      algebraMap ℚ S (-(-30⁻¹) / ((8 : ℕ) * (8 : ℕ).factorial)) * (2 * 36 - 4 * 39) = 0 := by
    simp only [← map_ofNat (algebraMap ℚ S), ← map_pow, ← map_mul, ← map_sub, ← map_add]
    norm_num [Nat.factorial]
  have h' := congrArg (· * u ^ 2) h
  simp only [zero_mul] at h'
  rw [← map_zero μ, ← h']
  congr 1
  ring

end Genus

end TauCeti
