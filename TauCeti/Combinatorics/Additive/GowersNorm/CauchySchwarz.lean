/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.GowersNorm.BoxNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The Gowers–Cauchy–Schwarz inequality for box norms

Let `X 0, …, X (k - 1)` carry probability measures `μ i`. For a family
`F : (Fin k → Bool) → (∀ i, X i) → ℂ` of functions in `L^(2 ^ k)` indexed by the vertices of the
cube, the **Gowers–Cauchy–Schwarz inequality** bounds the box inner product by the box norms of
the members of the family:

`‖boxInner μ F‖ ≤ ∏ ω, boxNorm μ (F ω)`.

This is the inequality from which the norm properties of box norms (the triangle inequality and
the control of the cut norm) are derived, and directional box norms and Gowers norms inherit it
by averaging.

The proof is by induction on the dimension, splitting off the first coordinate. For a family whose
two halves along the first coordinate are constant, equal to `f` on the half `ω 0 = false` and to
`g` on the half `ω 0 = true`, integrating out the first coordinate writes the box inner product as
an integral of `A * conj B`, where `A` and `B` are first-coordinate averages whose mean squares are
`boxNorm μ f ^ 2 ^ (k + 1)` and `boxNorm μ g ^ 2 ^ (k + 1)`; the Cauchy–Schwarz inequality then
gives `TauCeti.MeasureTheory.norm_boxInner_ite_le`. Read along the pairs `(a, a')` of first
coordinates instead, the same box inner product is the average of
`boxNorm (y ↦ f (a, y) * conj (g (a', y))) ^ 2 ^ k`
(`TauCeti.MeasureTheory.integral_boxNorm_mul_conj_pow_le`), which for `f = g` is the inductive
formula `TauCeti.MeasureTheory.boxNorm_pow_eq_integral_boxNorm_pow`. For a general family, the
inductive hypothesis applied for each pair `(a, a')` to the family
`y ↦ F (Fin.cons false ω) (a, y) * conj (F (Fin.cons true ω) (a', y))`, followed by Hölder's
inequality in `(a, a')` with `2 ^ k` exponents equal to `2 ^ k`, reduces the inequality to that
bound.

## Main results

* `TauCeti.MeasureTheory.norm_boxInner_ite_le`: the Gowers–Cauchy–Schwarz inequality for a family
  that is constant on each half of the cube along the first coordinate;
* `TauCeti.MeasureTheory.integral_boxNorm_mul_conj_pow_le`: the average over pairs `(a, a')` of
  first coordinates of `boxNorm (y ↦ f (a, y) * conj (g (a', y))) ^ 2 ^ k` is at most
  `boxNorm μ f ^ 2 ^ k * boxNorm μ g ^ 2 ^ k`;
* `TauCeti.MeasureTheory.norm_boxInner_le`: **the Gowers–Cauchy–Schwarz inequality**
  `‖boxInner μ F‖ ≤ ∏ ω, boxNorm μ (F ω)`.

## References

* W. T. Gowers, *Hypergraph regularity and the multidimensional Szemerédi theorem*, Ann. of Math.
  166 (2007) 897–946.
* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B, Lemma B.2.
-/

public section

open MeasureTheory Finset ComplexConjugate TauCeti.DiscreteCube
open scoped ENNReal

namespace TauCeti.MeasureTheory

section TwoHalves

/-! ### Families that are constant on each half of the cube -/

variable {k : ℕ} {X : Fin (k + 1) → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (μ i)]

/-- For `f` in `L^(2 ^ (k + 1))`, the average over the first coordinate `a` of
`∏ ω, conjPow ω (f (Fin.cons a (select ω y y')))` is square integrable in the box `(y, y')` of the
remaining coordinates. -/
private theorem memLp_integral_prod_conjPow_cons {f : (∀ i, X i) → ℂ}
    (hf : MemLp f (2 ^ (k + 1)) (Measure.pi μ)) :
    MemLp (fun y : (∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ) ↦
        ∫ a, ∏ ω : Fin k → Bool, conjPow ω (f (Fin.cons a (select ω y.1 y.2))) ∂μ 0) 2
      ((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))) := by
  -- Each vertex `(y, a) ↦ Fin.cons a (select ω y.1 y.2)` carries the product measure to
  -- `Measure.pi μ`, so by Hölder's inequality the product over the `2 ^ k` vertices is square
  -- integrable in `(y, a)`; integrating out `a` keeps it square integrable.
  have hv (ω : Fin k → Bool) : MeasurePreserving
      (fun z : ((∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ)) × X 0 ↦
        (Fin.cons z.2 (select ω z.1.1 z.1.2) : ∀ i, X i))
      (((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))).prod (μ 0)) (Measure.pi μ) :=
    (Measure.measurePreserving_finCons_succ μ).comp <| Measure.measurePreserving_swap.comp
      ((measurePreserving_select (Fin.tail μ) ω).prod (MeasurePreserving.id (μ 0)))
  have hcard : (2 : ℝ≥0∞) * ((univ : Finset (Fin k → Bool)).card : ℝ≥0∞) = 2 ^ (k + 1) := by
    simp [pow_succ, mul_comm]
  have hΦ : MemLp (fun z : ((∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ)) × X 0 ↦
      ∏ ω : Fin k → Bool, conjPow ω (f (Fin.cons z.2 (select ω z.1.1 z.1.2)))) 2
      (((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))).prod (μ 0)) := by
    refine memLp_fun_prod_of_memLp_mul_card univ_nonempty fun ω _ ↦ ?_
    rw [hcard]
    have h := hf.comp_measurePreserving (hv ω)
    exact h.congr_norm ((continuous_conjPow ω).comp_aestronglyMeasurable h.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (norm_conjPow ω _).symm)
  simpa only [mul_one] using memLp_integral_mul hΦ (memLp_const (1 : ℂ))

/-- **Gowers–Cauchy–Schwarz for a family constant on the halves of the cube.** For `f` and `g` in
`L^(2 ^ (k + 1))`, the box inner product of the family equal to `f` at the vertices with
`ω 0 = false` and to `g` at the vertices with `ω 0 = true` is bounded by
`boxNorm μ f ^ 2 ^ k * boxNorm μ g ^ 2 ^ k`. -/
theorem norm_boxInner_ite_le {f g : (∀ i, X i) → ℂ} (hf : MemLp f (2 ^ (k + 1)) (Measure.pi μ))
    (hg : MemLp g (2 ^ (k + 1)) (Measure.pi μ)) :
    ‖boxInner μ (fun ω ↦ if ω 0 then g else f)‖ ≤ boxNorm μ f ^ 2 ^ k * boxNorm μ g ^ 2 ^ k := by
  have hF (ω : Fin (k + 1) → Bool) :
      MemLp (if ω 0 then g else f) (2 ^ (k + 1)) (Measure.pi μ) := by
    split_ifs
    exacts [hg, hf]
  rw [boxInner_eq_integral_mul_conj μ _ hF]
  simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte]
  -- The mean square of the first-coordinate average of `h` is `boxNorm μ h ^ 2 ^ (k + 1)`.
  have hsq {h : (∀ i, X i) → ℂ} (hh : MemLp h (2 ^ (k + 1)) (Measure.pi μ)) :
      (∫ y : (∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ),
        ‖∫ a, ∏ ω : Fin k → Bool, conjPow ω (h (Fin.cons a (select ω y.1 y.2))) ∂μ 0‖ ^ (2 : ℝ)
        ∂((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ)))) ^ (1 / 2 : ℝ) =
        boxNorm μ h ^ 2 ^ k := by
    have h₁ := boxNorm_pow_eq_re_boxInner μ h
    rw [boxInner_const_eq_integral_norm_sq μ h hh, Complex.ofReal_re] at h₁
    simp_rw [Real.rpow_two, ← h₁, pow_succ, pow_mul, one_div]
    exact Real.pow_rpow_inv_natCast (pow_nonneg (boxNorm_nonneg μ k.succ_ne_zero h) _)
      two_ne_zero
  calc _ ≤ ∫ y, ‖∫ a, ∏ ω : Fin k → Bool, conjPow ω (f (Fin.cons a (select ω y.1 y.2))) ∂μ 0‖ *
        ‖∫ a, ∏ ω : Fin k → Bool, conjPow ω (g (Fin.cons a (select ω y.1 y.2))) ∂μ 0‖
        ∂((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))) :=
        (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul, Complex.norm_conj])
    _ ≤ _ := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using memLp_integral_prod_conjPow_cons μ hf)
        (by simpa using memLp_integral_prod_conjPow_cons μ hg)
    _ = _ := by rw [hsq hf, hsq hg]

/-- **The mixed inductive inequality.** For `f` and `g` in `L^(2 ^ (k + 1))`, the average over
pairs `(a, a')` of first coordinates of the `2 ^ k`-th power of the box norm in the remaining
coordinates of `y ↦ f (Fin.cons a y) * conj (g (Fin.cons a' y))` is at most
`boxNorm μ f ^ 2 ^ k * boxNorm μ g ^ 2 ^ k`. For `f = g` the two sides are
`boxNorm μ f ^ 2 ^ (k + 1)` (`TauCeti.MeasureTheory.boxNorm_pow_eq_integral_boxNorm_pow`). -/
theorem integral_boxNorm_mul_conj_pow_le {f g : (∀ i, X i) → ℂ}
    (hf : MemLp f (2 ^ (k + 1)) (Measure.pi μ)) (hg : MemLp g (2 ^ (k + 1)) (Measure.pi μ)) :
    ∫ a : X 0 × X 0,
        boxNorm (Fin.tail μ) (fun y ↦ f (Fin.cons a.1 y) * conj (g (Fin.cons a.2 y))) ^ 2 ^ k
        ∂((μ 0).prod (μ 0)) ≤
      boxNorm μ f ^ 2 ^ k * boxNorm μ g ^ 2 ^ k := by
  have hF (ω : Fin (k + 1) → Bool) :
      MemLp (if ω 0 then g else f) (2 ^ (k + 1)) (Measure.pi μ) := by
    split_ifs
    exacts [hg, hf]
  have h := boxInner_eq_integral_boxInner μ _ hF
  have hint := integrable_boxInner_cons μ _ hF
  simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte] at h hint
  simp_rw [boxNorm_pow_eq_re_boxInner]
  calc _ = (boxInner μ fun ω ↦ if ω 0 then g else f).re := by
        rw [h]
        exact integral_re hint
    _ ≤ _ := (Complex.re_le_norm _).trans (norm_boxInner_ite_le μ hf hg)

end TwoHalves

section GowersCauchySchwarz

/-! ### The Gowers–Cauchy–Schwarz inequality -/

/-- The case of dimension one: there every family is constant on the two halves of the cube. -/
private theorem norm_boxInner_le_of_dim_one {X : Fin 1 → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (F : (Fin 1 → Bool) → (∀ i, X i) → ℂ) (hF : ∀ ω, MemLp (F ω) (2 ^ 1) (Measure.pi μ)) :
    ‖boxInner μ F‖ ≤ ∏ ω, boxNorm μ (F ω) := by
  have hF' : F = fun ω ↦ if ω 0 then F (Fin.cons true 0) else F (Fin.cons false 0) := by
    funext ω
    obtain ⟨b, rfl⟩ : ∃ b, ω = Fin.cons b 0 :=
      ⟨ω 0, funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl⟩
    cases b <;> simp
  rw [DiscreteCube.prod_cons, Fintype.prod_subsingleton _ 0, Fintype.prod_subsingleton _ 0, hF']
  simpa using norm_boxInner_ite_le μ (hF _) (hF _)

variable {k : ℕ} {X : Fin (k + 1) → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (μ i)]

/-- For functions `f` and `g` in `L^(2 ^ (k + 1))`, for almost every pair `(a, a')` of first
coordinates the function `y ↦ f (Fin.cons a y) * conj (g (Fin.cons a' y))` of the remaining
coordinates lies in `L^(2 ^ k)`. -/
private theorem ae_memLp_mul_conj_cons {f g : (∀ i, X i) → ℂ}
    (hf : MemLp f (2 ^ (k + 1)) (Measure.pi μ)) (hg : MemLp g (2 ^ (k + 1)) (Measure.pi μ)) :
    ∀ᵐ a ∂(μ 0).prod (μ 0),
      MemLp (fun y ↦ f (Fin.cons a.1 y) * conj (g (Fin.cons a.2 y))) (2 ^ k)
        (Measure.pi (Fin.tail μ)) := by
  have hcons := Measure.measurePreserving_finCons_succ μ
  have hf' := (hf.comp_measurePreserving hcons).ae_memLp_prod_right
  have hg' := (hg.comp_measurePreserving hcons).ae_memLp_prod_right
  filter_upwards [Measure.ae_prod_fst_and_snd hf' hg'] with a ha
  -- Hölder's inequality with exponents `(2 ^ (k + 1))⁻¹ + (2 ^ (k + 1))⁻¹ = (2 ^ k)⁻¹`.
  have : ENNReal.HolderTriple (2 ^ (k + 1)) (2 ^ (k + 1)) (2 ^ k) := ⟨by
    rw [← two_mul, pow_succ, ENNReal.mul_inv (by simp) (by simp), mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]⟩
  exact ha.1.mul ha.2.star

/-- For `f` and `g` in `L^(2 ^ (k + 1))` and `k ≠ 0`, the box norm in the remaining coordinates of
`y ↦ f (Fin.cons a y) * conj (g (Fin.cons a' y))` lies in `L^(2 ^ k)` as a function of the pair
`(a, a')` of first coordinates: its `2 ^ k`-th power is an integrable box inner product. -/
private theorem memLp_boxNorm_mul_conj_cons (hk : k ≠ 0) {f g : (∀ i, X i) → ℂ}
    (hf : MemLp f (2 ^ (k + 1)) (Measure.pi μ)) (hg : MemLp g (2 ^ (k + 1)) (Measure.pi μ)) :
    MemLp (fun a : X 0 × X 0 ↦
        boxNorm (Fin.tail μ) fun y ↦ f (Fin.cons a.1 y) * conj (g (Fin.cons a.2 y))) (2 ^ k)
      ((μ 0).prod (μ 0)) := by
  have : ∀ i, IsProbabilityMeasure (Fin.tail μ i) := fun i ↦
    inferInstanceAs (IsProbabilityMeasure (μ i.succ))
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hint := integrable_boxInner_cons μ (fun ω ↦ if ω 0 then g else f) fun ω ↦ by
    split_ifs
    exacts [hg, hf]
  simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte] at hint
  have hR := hint.re
  have hmeas : AEStronglyMeasurable (fun a : X 0 × X 0 ↦
      boxNorm (Fin.tail μ) fun y ↦ f (Fin.cons a.1 y) * conj (g (Fin.cons a.2 y)))
      ((μ 0).prod (μ 0)) := by
    simp only [boxNorm_def]
    exact (hR.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
  rw [show (2 : ℝ≥0∞) ^ k = ENNReal.ofReal (2 ^ k) by simp [ENNReal.ofReal_pow],
    memLp_ofReal_iff_integrable_norm_rpow h2k hmeas]
  refine hR.congr (ae_of_all _ fun a ↦ ?_)
  simp only [Real.norm_of_nonneg (boxNorm_nonneg _ hk _)]
  simp only [boxNorm_def]
  rw [Real.rpow_inv_rpow (re_boxInner_const_nonneg _ hk _) h2k.ne']
  rfl

/-- For `f` and `g` in `L^(2 ^ (k + 1))` and `k ≠ 0`, the `L^(2 ^ k)` norm, in the pair `(a, a')`
of first coordinates, of the box norm in the remaining coordinates of
`y ↦ f (Fin.cons a y) * conj (g (Fin.cons a' y))` is at most `boxNorm μ f * boxNorm μ g`. -/
private theorem toReal_eLpNorm_boxNorm_mul_conj_cons_le (hk : k ≠ 0) {f g : (∀ i, X i) → ℂ}
    (hf : MemLp f (2 ^ (k + 1)) (Measure.pi μ)) (hg : MemLp g (2 ^ (k + 1)) (Measure.pi μ)) :
    (eLpNorm (fun a : X 0 × X 0 ↦
        boxNorm (Fin.tail μ) fun y ↦ f (Fin.cons a.1 y) * conj (g (Fin.cons a.2 y))) (2 ^ k)
      ((μ 0).prod (μ 0))).toReal ≤ boxNorm μ f * boxNorm μ g := by
  have : ∀ i, IsProbabilityMeasure (Fin.tail μ i) := fun i ↦
    inferInstanceAs (IsProbabilityMeasure (μ i.succ))
  have hN_nonneg (a : X 0 × X 0) :
      0 ≤ boxNorm (Fin.tail μ) fun y ↦ f (Fin.cons a.1 y) * conj (g (Fin.cons a.2 y)) :=
    boxNorm_nonneg _ hk _
  rw [(memLp_boxNorm_mul_conj_cons μ hk hf hg).eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  have hpow : ((2 : ℝ≥0∞) ^ k).toReal = ((2 ^ k : ℕ) : ℝ) := by simp
  simp only [hpow, Real.norm_of_nonneg (hN_nonneg _), Real.rpow_natCast]
  have hI : 0 ≤ ∫ a, (boxNorm (Fin.tail μ) fun y ↦
      f (Fin.cons a.1 y) * conj (g (Fin.cons a.2 y))) ^ 2 ^ k ∂((μ 0).prod (μ 0)) :=
    integral_nonneg fun a ↦ pow_nonneg (hN_nonneg a) _
  have hn : 2 ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _),
    ← pow_le_pow_iff_left₀ (Real.rpow_nonneg hI _)
      (mul_nonneg (boxNorm_nonneg μ k.succ_ne_zero _) (boxNorm_nonneg μ k.succ_ne_zero _)) hn,
    Real.rpow_inv_natCast_pow hI hn, mul_pow]
  exact integral_boxNorm_mul_conj_pow_le μ hf hg

/-- The induction step of the Gowers–Cauchy–Schwarz inequality: from dimension `k ≠ 0` (for the
remaining coordinates) to dimension `k + 1`. -/
private theorem norm_boxInner_le_succ (hk : k ≠ 0) (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : ∀ ω, MemLp (F ω) (2 ^ (k + 1)) (Measure.pi μ))
    (ih : ∀ G : (Fin k → Bool) → (∀ i : Fin k, X i.succ) → ℂ,
      (∀ ω, MemLp (G ω) (2 ^ k) (Measure.pi (Fin.tail μ))) →
        ‖boxInner (Fin.tail μ) G‖ ≤ ∏ ω, boxNorm (Fin.tail μ) (G ω)) :
    ‖boxInner μ F‖ ≤ ∏ ω, boxNorm μ (F ω) := by
  have : ∀ i, IsProbabilityMeasure (Fin.tail μ i) := fun i ↦
    inferInstanceAs (IsProbabilityMeasure (μ i.succ))
  -- `N ω (a, a')` is the box norm in the remaining coordinates of the function at `ω` of the
  -- family obtained by fixing the first coordinates `(a, a')`.
  set N : (Fin k → Bool) → X 0 × X 0 → ℝ := fun ω a ↦ boxNorm (Fin.tail μ) fun y ↦
    F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y))
  have hN (ω : Fin k → Bool) : MemLp (N ω) (2 ^ k) ((μ 0).prod (μ 0)) :=
    memLp_boxNorm_mul_conj_cons μ hk (hF _) (hF _)
  have hN_norm (ω : Fin k → Bool) (a : X 0 × X 0) : ‖N ω a‖ = N ω a :=
    Real.norm_of_nonneg (boxNorm_nonneg _ hk _)
  -- Hölder's inequality in `(a, a')` with `2 ^ k` exponents `2 ^ k`.
  have hsum : ∑ _ω : Fin k → Bool, ((2 : ℝ≥0∞) ^ k)⁻¹ = 1 := by
    simp [ENNReal.mul_inv_cancel]
  have hprod := integrable_fun_prod_of_memLp (s := univ) (fun ω _ ↦ hN ω) hsum
  have hHolder := integral_prod_norm_le_prod_eLpNorm (s := univ) (fun ω _ ↦ hN ω) hsum
  simp only [hN_norm] at hHolder
  -- The inductive hypothesis, for almost every pair of first coordinates.
  have hae : ∀ᵐ a ∂(μ 0).prod (μ 0), ‖boxInner (Fin.tail μ) (fun ω y ↦
      F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y)))‖ ≤
      ∏ ω, N ω a := by
    filter_upwards [ae_all_iff.2 fun ω ↦ ae_memLp_mul_conj_cons μ (hF (Fin.cons false ω))
      (hF (Fin.cons true ω))] with a ha
    exact ih _ ha
  calc ‖boxInner μ F‖ = ‖∫ a : X 0 × X 0, boxInner (Fin.tail μ) (fun ω y ↦
        F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y)))
        ∂((μ 0).prod (μ 0))‖ := by rw [boxInner_eq_integral_boxInner μ F hF]
    _ ≤ ∫ a : X 0 × X 0, ‖boxInner (Fin.tail μ) (fun ω y ↦
        F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y)))‖
        ∂((μ 0).prod (μ 0)) := norm_integral_le_integral_norm _
    _ ≤ ∫ a, ∏ ω, N ω a ∂((μ 0).prod (μ 0)) :=
        integral_mono_ae (integrable_boxInner_cons μ F hF).norm hprod hae
    _ ≤ ∏ ω, (eLpNorm (N ω) (2 ^ k) ((μ 0).prod (μ 0))).toReal := hHolder
    _ ≤ ∏ ω, (boxNorm μ (F (Fin.cons false ω)) * boxNorm μ (F (Fin.cons true ω))) :=
        prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun ω _ ↦
          toReal_eLpNorm_boxNorm_mul_conj_cons_le μ hk (hF _) (hF _)
    _ = ∏ ω, boxNorm μ (F ω) := by rw [prod_mul_distrib, DiscreteCube.prod_cons]

end GowersCauchySchwarz

/-- **The Gowers–Cauchy–Schwarz inequality for box norms.** In positive dimension, for a family of
functions in `L^(2 ^ k)` on a finite product of probability spaces, the norm of the box inner
product is at most the product of the box norms of the members of the family. -/
theorem norm_boxInner_le {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (hk : k ≠ 0)
    (F : (Fin k → Bool) → (∀ i, X i) → ℂ) (hF : ∀ ω, MemLp (F ω) (2 ^ k) (Measure.pi μ)) :
    ‖boxInner μ F‖ ≤ ∏ ω, boxNorm μ (F ω) := by
  induction k with
  | zero => exact absurd rfl hk
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact norm_boxInner_le_of_dim_one μ F hF
    have : ∀ i, IsProbabilityMeasure (Fin.tail μ i) := fun i ↦
      inferInstanceAs (IsProbabilityMeasure (μ i.succ))
    exact norm_boxInner_le_succ μ hk0 F hF fun G hG ↦ ih (Fin.tail μ) hk0 G hG

end TauCeti.MeasureTheory
