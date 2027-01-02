/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Multiset.Fintype
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonMaclaurin

/-!
# Mean inequalities

This file collects classical inequalities complementing `Mathlib.Analysis.MeanInequalities`.

For nonnegative weights `w i` summing to `1`, the weighted geometric mean
`G(a) = ∏ i, a i ^ w i` of a nonnegative family is superadditive:

`G(a) + G(b) ≤ G(a + b)`.

Since `G` is also positively homogeneous, this says that the weighted geometric mean is concave on
the nonnegative orthant. Applied to the eigenvalues of a positive semidefinite matrix `M` with
equal weights, it gives `1 + det M ^ (1 / n) ≤ det (1 + M) ^ (1 / n)`, the core of Minkowski's
determinant inequality (`Matrix.PosSemidef.det_rpow_add_det_rpow_le`).

The proof divides by `a i + b i` and applies the inequality of arithmetic and geometric means
`Real.geom_mean_le_arith_mean_weighted` to the two normalized families, whose weighted means add
up to at most `1`.

Minkowski's inequality also holds for unconditional sums of `ℝ≥0∞`-valued families over an
arbitrary index type, with no summability hypotheses: infinite sums and infinite terms are allowed.
Mathlib states it for finite sums (`ENNReal.Lp_add_le`) and for summable `ℝ≥0`-valued families
(`NNReal.Lp_add_le_tsum`); the `ℝ≥0∞` form follows from the finite one by taking the supremum over
finite partial sums. It is the counting-measure case of `ENNReal.lintegral_Lp_add_le`, stated
without measure theory. It gives the triangle inequality for gauges defined as `ℓᵖ` sums in `ℝ≥0∞`,
such as the Hilbert–Schmidt energy of an operator. Hölder's inequality holds for such sums in the
same way, extending `ENNReal.inner_le_Lp_mul_Lq` and `NNReal.inner_le_Lp_mul_Lq_tsum`. The `ℓᵖ`
norm of such a family is antitone in the exponent, which gives the inclusions between Schatten
classes of operators; over a finite set the comparison reverses at the cost of a power of the
number of terms (`Real.Lp_le_card_rpow_mul_Lq_of_nonneg`). A double sum of `a j * b k` over the
band `|j - k| < L` is bounded by
`2 L` times the `ℓ²` norms of `a` and `b`, the form of Cauchy–Schwarz used to pair almost
orthogonal Littlewood–Paley blocks.

Mathlib states the two-point weighted AM-GM inequality in `ℝ≥0∞` with `ℝ≥0` weights
(`ENNReal.geom_mean_le_arith_mean2_weighted`); it is restated here for the real weights `1 - θ`
and `θ`, as they appear in interpolation inequalities such as Prékopa–Leindler.

The two-point weighted AM-GM inequality is also restated after normalizing by positive scalars
`a` and `b`: `A ^ (1 - θ) * B ^ θ ≤ ((1 - θ) * (A / a) + θ * (B / b)) * (a ^ (1 - θ) * b ^ θ)`,
strictly when `0 < θ < 1` and `A / a ≠ B / b`. This is the form used to compare volumes of
hyperplane sections in the Kneser–Süss equality argument for Brunn–Minkowski.

The triangle inequality for the Euclidean norm on `ℝ²`, applied to finitely many coordinate pairs
`(a i, b i)`, reads `√((∑ a i) ^ 2 + (∑ b i) ^ 2) ≤ ∑ √(a i ^ 2 + b i ^ 2)`. It bounds a norm
defined as the Euclidean combination of two component norms, each subadditive, such as the norm
of a higher-order Sobolev space.

Maclaurin's inequalities `S_l^k ≤ S_k^l` between the elementary symmetric means
`S_j = σ_j(s) / binom(card s, j)` of a multiset `s` (`Multiset.esymm_div_choose_pow_le_pow`) take
over `ℝ` the equivalent root form `S_l^{1/l} ≤ S_k^{1/k}` for `1 ≤ k ≤ l`, on the cone
`σ_1, …, σ_l > 0` and for nonnegative reals. The closed nonnegative orthant lies in the closure of
the cone, and on its boundary part `σ_l` vanishes. At `k = 1` and `l = card s` this is the
inequality of arithmetic and geometric means.

## Main statements

* `Real.prod_rpow_add_prod_rpow_le_prod_add_rpow`: the weighted geometric mean is superadditive.
* `Real.rpow_mul_rpow_add_le`: its case of two weights, Hölder's inequality for two terms
  `a₁ ^ α b₁ ^ β + a₂ ^ α b₂ ^ β ≤ (a₁ + a₂) ^ α (b₁ + b₂) ^ β`, `α + β = 1`.
* `Real.prod_rpow_inv_card_add_le`: the same at equal weights `1 / n`, and
  `Real.multiset_prod_map_rpow_inv_card_add_le` for families indexed by a multiset.
* `Real.concaveOn_prod_rpow`: the geometric mean is concave on the nonnegative orthant.
* `Real.sq_add_sq_le_rpow_mul_rpow`: two interpolation bounds for nonnegative numbers combine
  into one for the Euclidean norms of the pairs.
* `Real.geom_mean_le_arith_mean2_weighted_div_mul`,
  `Real.geom_mean_lt_arith_mean2_weighted_div_mul`: two-point weighted AM-GM after normalizing
  by positive scalars, with the strict form.
* `Real.sqrt_sum_sq_add_sum_sq_le_sum_sqrt`: the triangle inequality in the plane for finite
  sums of coordinate pairs.
* `Real.sqrt_sum_le_sqrt_sum_add_sqrt_sum`: Minkowski's inequality for square roots of finite
  sums, `√(∑ c i) ≤ √(∑ a i) + √(∑ b i)` when `√(c i) ≤ √(a i) + √(b i)` termwise and `a`, `b`
  are nonnegative.
* `Real.le_div_add_rpow_mul_of_le_add_mul_rpow_mul_rpow`: absorption of a power `M^θ`, `θ < 1`,
  in a bound `M ≤ A + B M^θ N^(1 - θ)`.
* `Real.mul_rpow_mul_rpow_le_half_add`: Young's inequality
  `K X^θ F^(1 - θ) ≤ F / 2 + (2 K)^(1/θ) X`, which absorbs half of `F`.
* `Real.le_mul_add_mul_rpow_mul_of_le_rpow_mul_rpow`: its consequence for interpolation,
  `x ≤ z^(1 - τ) y^τ` and `y ≤ K g + x` give `x ≤ ε g + C ε^(-τ / (1 - τ)) z` for `0 < ε ≤ 1`.
* `Real.mul_rpow_sub_one_le_sub_one_mul_rpow_add_one`: Young's inequality with the conjugate
  exponent `p / (p - 1)`, in the form `p x^(p - 1) ≤ (p - 1) x^p + 1` for `1 < p` and `0 ≤ x`.
* `Real.sq_le_four_mul_mul_of_forall_le`: minimizing over `r > 0`, a bound
  `0 ≤ d ≤ a / r + r b` for every `r > 0` gives `d ^ 2 ≤ 4 a b`, as in pointwise interpolation
  inequalities.
* `NNReal.sq_le_mul_of_forall_two_mul_le`: the case `2 r ≤ q a + q⁻¹ b` in `ℝ≥0`, which gives
  `r ^ 2 ≤ a b`.
* `ENNReal.sq_le_four_mul_mul_of_forall_le`: the same in `ℝ≥0∞`, where `Y ≤ ε A + ε⁻¹ B` for
  every real `ε > 0`, with `A` and `B` finite, gives `Y ^ 2 ≤ 4 A B`.
* `Real.mul_rpow_one_add_le_mul_sq_add`: Young's inequality
  `x y^(1 + θ) ≤ ν y^2 + ν^(1 - q) x^q`, `q = 2 / (1 - θ)`, `-1 ≤ θ < 1`, which absorbs `ν y^2`.
* `Real.mul_le_mul_rpow_add_div_mul_rpow`: Young's inequality with a parameter,
  `a b ≤ ε a ^ p + (p ε) ^ (1 - q) / q * b ^ q` for conjugate exponents `p` and `q`.
* `ENNReal.geom_mean_le_arith_mean2_weighted_ofReal`: two-point weighted AM-GM in `ℝ≥0∞` with
  the real weights `1 - θ` and `θ`.
* `ENNReal.geom_mean_eq_arith_mean2_weighted_ofReal_iff`: its equality case, `a = b`, for
  `0 < θ < 1` and finite `a` and `b`.
* `ENNReal.Lp_add_le_tsum`: Minkowski's inequality for unconditional sums in `ℝ≥0∞`.
* `ENNReal.inner_le_Lp_mul_Lq_tsum`: Hölder's inequality for unconditional sums in `ℝ≥0∞`.
* `TauCeti.sq_tsum_le_tsum_inv_mul_tsum_mul_sq`: the weighted Cauchy–Schwarz inequality
  `(∑' i, a i) ^ 2 ≤ (∑' i, (w i)⁻¹) * ∑' i, w i * a i ^ 2` for weights `w i ≠ 0, ∞`.
* `ENNReal.Lq_le_Lp_tsum`: the `ℓᵖ` norm of an `ℝ≥0∞`-valued family is antitone in `p`.
* `ENNReal.sum_rpow_le_rpow_card_rpow_mul_sum`: conversely, for `0 < ρ ≤ 1`,
  `∑ i ∈ s, x i ^ ρ ≤ (#s ^ (1 / ρ - 1) * ∑ i ∈ s, x i) ^ ρ`.
* `ENNReal.tsum_sum_mul_le_of_card_le`: Cauchy–Schwarz for a banded double sum in `ℝ≥0∞`.
* `Real.Lp_le_mul_Lp_of_nonneg`: termwise domination `0 ≤ f i ≤ c * g i` bounds the finite
  `ℓᵖ` expression of `f` by `c` times that of `g`.
* `Real.Lp_const_of_nonneg`: the finite `ℓᵖ` expression of a constant `t ≥ 0` over `s` is
  `#s ^ (1 / p) * t`.
* `Real.sum_add_const_rpow_le`: Minkowski's inequality against a constant,
  `∑ i ∈ s, (b i + ε) ^ p ≤ ((∑ i ∈ s, b i ^ p) ^ (1 / p) + #s ^ (1 / p) * ε) ^ p`.
* `Real.inner_le_weight_mul_sq_mul_Lp_of_nonneg`: Hölder's inequality with the three exponents
  `p / (p - 1)`, `2 p` and `2 p`, bounding `∑ w f` by the first and second moments of the weight
  `w` and the `2 p`-th moment of `f`.
* `Real.prod_le_sqrt_sum_sq_div_sqrt_card_pow`: AM-GM comparing a product of real numbers
  with their root mean square, `∏ i ∈ s, σ i ≤ (√(∑ i ∈ s, σ i ^ 2) / √#s) ^ #s`, and its
  equality case for nonnegative numbers, `Real.prod_eq_sqrt_sum_sq_div_sqrt_card_pow_iff` (all
  `σ i` agree).
* `Real.prod_le_sum_div_card_pow`: AM-GM with natural powers,
  `∏ i ∈ s, a i ≤ ((∑ i ∈ s, a i) / #s) ^ #s` for nonnegative `a i`.
* `Finset.sum_div_card_pow_sum_le_prod_pow_self`: the exponential form, for natural
  numbers, of the entropy bound `Real.sum_negMulLog_le`: `(S / #s) ^ S ≤ ∏ i ∈ s, a i ^ a i` with
  `S = ∑ i ∈ s, a i`.
* `Multiset.esymm_div_choose_rpow_le_rpow`,
  `Multiset.esymm_div_choose_rpow_le_rpow_of_nonneg`: Maclaurin's inequalities in root form, on
  the cone `σ_1, …, σ_l > 0` and for nonnegative reals.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press
  1952, Chapter II (§2.22 for Maclaurin's inequalities).
-/

public section

namespace Real

/-- **Superadditivity of the weighted geometric mean.** For nonnegative weights `w i` summing to
`1` and nonnegative families `a` and `b`,
`∏ i ∈ s, a i ^ w i + ∏ i ∈ s, b i ^ w i ≤ ∏ i ∈ s, (a i + b i) ^ w i`. -/
theorem prod_rpow_add_prod_rpow_le_prod_add_rpow {ι : Type*} (s : Finset ι) {w a b : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∏ i ∈ s, a i ^ w i + ∏ i ∈ s, b i ^ w i ≤ ∏ i ∈ s, (a i + b i) ^ w i := by
  have hc (i) (hi : i ∈ s) : 0 ≤ a i + b i := add_nonneg (ha i hi) (hb i hi)
  -- Factor `a i = (a i / (a i + b i)) * (a i + b i)`, and likewise for `b`; this holds even when
  -- `a i + b i = 0`, since then `a i = b i = 0`.
  have hfactor {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfc : ∀ i ∈ s, f i ≤ a i + b i) :
      ∏ i ∈ s, f i ^ w i =
        (∏ i ∈ s, (f i / (a i + b i)) ^ w i) * ∏ i ∈ s, (a i + b i) ^ w i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← mul_rpow (div_nonneg (hf i hi) (hc i hi)) (hc i hi),
      div_mul_cancel_of_imp fun h => le_antisymm (h ▸ hfc i hi) (hf i hi)]
  rw [hfactor ha fun i hi => le_add_of_nonneg_right (hb i hi),
    hfactor hb fun i hi => le_add_of_nonneg_left (ha i hi), ← add_mul]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun i hi => rpow_nonneg (hc i hi) _) ?_
  -- The two normalized families have weighted arithmetic means adding up to at most `1`.
  calc ∏ i ∈ s, (a i / (a i + b i)) ^ w i + ∏ i ∈ s, (b i / (a i + b i)) ^ w i
      ≤ ∑ i ∈ s, w i * (a i / (a i + b i)) + ∑ i ∈ s, w i * (b i / (a i + b i)) :=
        add_le_add
          (geom_mean_le_arith_mean_weighted s w _ hw hw' fun i hi => div_nonneg (ha i hi) (hc i hi))
          (geom_mean_le_arith_mean_weighted s w _ hw hw' fun i hi => div_nonneg (hb i hi) (hc i hi))
    _ = ∑ i ∈ s, w i * ((a i + b i) / (a i + b i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [add_div, mul_add]
    _ ≤ ∑ i ∈ s, w i := Finset.sum_le_sum fun i hi =>
        mul_le_of_le_one_right (hw i hi) (div_self_le_one _)
    _ = 1 := hw'

/-- **Hölder's inequality for two terms.** For nonnegative `a₁, a₂, b₁, b₂` and nonnegative
exponents with `α + β = 1`, `a₁ ^ α * b₁ ^ β + a₂ ^ α * b₂ ^ β ≤ (a₁ + a₂) ^ α * (b₁ + b₂) ^ β`.
This is `Real.prod_rpow_add_prod_rpow_le_prod_add_rpow` for two weights. -/
theorem rpow_mul_rpow_add_le {a₁ a₂ b₁ b₂ α β : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    a₁ ^ α * b₁ ^ β + a₂ ^ α * b₂ ^ β ≤ (a₁ + a₂) ^ α * (b₁ + b₂) ^ β := by
  simpa using prod_rpow_add_prod_rpow_le_prod_add_rpow Finset.univ (w := ![α, β])
    (a := ![a₁, b₁]) (b := ![a₂, b₂]) (by simp [Fin.forall_fin_two, hα, hβ]) (by simpa using hαβ)
    (by simp [Fin.forall_fin_two, ha₁, hb₁]) (by simp [Fin.forall_fin_two, ha₂, hb₂])

/-- The geometric mean `(∏ i, μ i) ^ (1 / n)`, `n = card ι ≥ 1`, is positively homogeneous:
`(∏ i, t * μ i) ^ (1 / n) = t * (∏ i, μ i) ^ (1 / n)` for `t ≥ 0` and `μ ≥ 0`. -/
theorem prod_mul_rpow_inv_card {ι : Type*} [Fintype ι] [Nonempty ι] {t : ℝ} (ht : 0 ≤ t)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    (∏ i, t * μ i) ^ (Fintype.card ι : ℝ)⁻¹ = t * (∏ i, μ i) ^ (Fintype.card ι : ℝ)⁻¹ := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    mul_rpow (pow_nonneg ht _) (Finset.prod_nonneg fun i _ ↦ hμ i),
    pow_rpow_inv_natCast ht Fintype.card_ne_zero]

/-- **Superadditivity of the geometric mean.** For nonnegative families `a` and `b` indexed by a
nonempty finite type, `(∏ i, a i) ^ (1 / n) + (∏ i, b i) ^ (1 / n) ≤ (∏ i, (a i + b i)) ^ (1 / n)`,
where `n = card ι`. This is `Real.prod_rpow_add_prod_rpow_le_prod_add_rpow` at equal weights. -/
theorem prod_rpow_inv_card_add_le {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∏ i, a i) ^ (Fintype.card ι : ℝ)⁻¹ + (∏ i, b i) ^ (Fintype.card ι : ℝ)⁻¹ ≤
      (∏ i, (a i + b i)) ^ (Fintype.card ι : ℝ)⁻¹ := by
  rw [← finsetProd_rpow _ _ fun i _ ↦ ha i, ← finsetProd_rpow _ _ fun i _ ↦ hb i,
    ← finsetProd_rpow _ _ fun i _ ↦ add_nonneg (ha i) (hb i)]
  exact prod_rpow_add_prod_rpow_le_prod_add_rpow Finset.univ
    (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _))
    (by simp [Finset.card_univ, Fintype.card_ne_zero]) (fun i _ ↦ ha i) fun i _ ↦ hb i

/-- **Superadditivity of the geometric mean**, for families indexed by a nonempty multiset `s`:
for `a` and `b` nonnegative on `s`, `(∏ a)^{1/n} + (∏ b)^{1/n} ≤ (∏ (a + b))^{1/n}`, where
`n = card s`. -/
theorem multiset_prod_map_rpow_inv_card_add_le {ι : Type*} {s : Multiset ι} (hs : s ≠ 0)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (s.map a).prod ^ (Multiset.card s : ℝ)⁻¹ + (s.map b).prod ^ (Multiset.card s : ℝ)⁻¹ ≤
      (s.map fun i ↦ a i + b i).prod ^ (Multiset.card s : ℝ)⁻¹ := by
  classical
  have : Nonempty s := Fintype.card_pos_iff.1 (by simpa [Multiset.card_pos])
  simpa only [Finset.prod_eq_multiset_prod, Multiset.map_univ, Multiset.map_univ s
    fun i ↦ a i + b i, Multiset.card_coe] using prod_rpow_inv_card_add_le (ι := s)
      (a := fun i ↦ a i) (b := fun i ↦ b i) (fun i ↦ ha _ Multiset.coe_mem)
      fun i ↦ hb _ Multiset.coe_mem

/-- **Concavity of the geometric mean.** The geometric mean `μ ↦ (∏ i, μ i) ^ (1 / n)`,
`n = card ι`, is concave on the nonnegative orthant. -/
theorem concaveOn_prod_rpow {ι : Type*} [Fintype ι] :
    ConcaveOn ℝ {μ : ι → ℝ | ∀ i, 0 ≤ μ i}
      fun μ ↦ (∏ i, μ i) ^ (Fintype.card ι : ℝ)⁻¹ := by
  -- The nonnegative orthant is the product `Set.univ.pi fun _ ↦ Set.Ici 0` of half-lines.
  have hconv : Convex ℝ {μ : ι → ℝ | ∀ i, 0 ≤ μ i} := by
    simpa [Set.pi] using convex_pi (s := Set.univ) fun i _ ↦ convex_Ici (0 : ℝ)
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact (concaveOn_const 1 hconv).congr fun μ _ ↦ by simp
  refine ⟨hconv, fun μ hμ ν hν a b ha hb _ ↦ ?_⟩
  -- Superadditivity applied to `a • μ` and `b • ν`.
  have hsuper := prod_rpow_inv_card_add_le (fun i ↦ mul_nonneg ha (hμ i))
    (fun i ↦ mul_nonneg hb (hν i))
  rw [prod_mul_rpow_inv_card ha hμ, prod_mul_rpow_inv_card hb hν] at hsuper
  simpa using hsuper

/-- For `θ ∈ [0, 1]` and `a, b ≥ 0`, two interpolation bounds `a ≤ a₀ ^ (1 - θ) a₁ ^ θ` and
`b ≤ b₀ ^ (1 - θ) b₁ ^ θ` combine into the interpolation bound for the squared Euclidean norms of
the pairs `(a, b)`, `(a₀, b₀)` and `(a₁, b₁)`, by Hölder's inequality for two terms. No sign is
assumed on `a₀`, `a₁`, `b₀` and `b₁`. -/
theorem sq_add_sq_le_rpow_mul_rpow {a b a₀ a₁ b₀ b₁ θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hal : a ≤ a₀ ^ (1 - θ) * a₁ ^ θ) (hbl : b ≤ b₀ ^ (1 - θ) * b₁ ^ θ) :
    a ^ 2 + b ^ 2 ≤ (a₀ ^ 2 + b₀ ^ 2) ^ (1 - θ) * (a₁ ^ 2 + b₁ ^ 2) ^ θ := by
  have key := prod_rpow_add_prod_rpow_le_prod_add_rpow Finset.univ (w := ![1 - θ, θ])
    (a := ![a₀ ^ 2, a₁ ^ 2]) (b := ![b₀ ^ 2, b₁ ^ 2])
    (by simp [Fin.forall_fin_two, hθ.1, hθ.2]) (by simp [Fin.sum_univ_two])
    (by simp [Fin.forall_fin_two, sq_nonneg]) (by simp [Fin.forall_fin_two, sq_nonneg])
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at key
  -- Pass to absolute values, whose powers bound those of the numbers themselves.
  have hsq {x y z : ℝ} (hz : 0 ≤ z) (h : z ≤ x ^ (1 - θ) * y ^ θ) :
      z ^ 2 ≤ (x ^ 2) ^ (1 - θ) * (y ^ 2) ^ θ := by
    have h' : z ≤ |x| ^ (1 - θ) * |y| ^ θ :=
      h.trans <| (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
        mul_le_mul (abs_rpow_le_abs_rpow _ _) (abs_rpow_le_abs_rpow _ _) (abs_nonneg _)
          (rpow_nonneg (abs_nonneg _) _)
    calc z ^ 2 ≤ (|x| ^ (1 - θ) * |y| ^ θ) ^ 2 := pow_le_pow_left₀ hz h' 2
      _ = (x ^ 2) ^ (1 - θ) * (y ^ 2) ^ θ := by
        rw [mul_pow, rpow_pow_comm (abs_nonneg _), rpow_pow_comm (abs_nonneg _), sq_abs, sq_abs]
  exact (add_le_add (hsq ha hal) (hsq hb hbl)).trans key

/-- Splitting a weighted geometric mean through positive normalizers `a` and `b`:
`A ^ (1 - θ) * B ^ θ = (A / a) ^ (1 - θ) * (B / b) ^ θ * (a ^ (1 - θ) * b ^ θ)`. -/
theorem rpow_one_sub_mul_rpow_eq_div_mul {A B a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    A ^ (1 - θ) * B ^ θ = (A / a) ^ (1 - θ) * (B / b) ^ θ * (a ^ (1 - θ) * b ^ θ) := by
  rw [div_rpow_of_nonneg_right ha.le, div_rpow_of_nonneg_right hb.le]
  have := (rpow_pos_of_pos ha (1 - θ)).ne'
  have := (rpow_pos_of_pos hb θ).ne'
  field_simp

/-- **Normalized weighted AM-GM.** For positive normalizers `a` and `b`, the weighted geometric
mean of `A` and `B` is at most the weighted arithmetic mean of `A / a` and `B / b` times the
weighted geometric mean of `a` and `b`. -/
theorem geom_mean_le_arith_mean2_weighted_div_mul {A B a b θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    A ^ (1 - θ) * B ^ θ ≤ ((1 - θ) * (A / a) + θ * (B / b)) * (a ^ (1 - θ) * b ^ θ) := by
  rw [rpow_one_sub_mul_rpow_eq_div_mul ha hb]
  exact mul_le_mul_of_nonneg_right (geom_mean_le_arith_mean2_weighted (by linarith) hθ₀
    (div_nonneg hA ha.le) (div_nonneg hB hb.le) (by ring))
    (mul_nonneg (rpow_nonneg ha.le _) (rpow_nonneg hb.le _))

/-- The strict form of `Real.geom_mean_le_arith_mean2_weighted_div_mul` for `0 < θ < 1` and
`A / a ≠ B / b`. -/
theorem geom_mean_lt_arith_mean2_weighted_div_mul {A B a b θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 < b) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hne : A / a ≠ B / b) :
    A ^ (1 - θ) * B ^ θ < ((1 - θ) * (A / a) + θ * (B / b)) * (a ^ (1 - θ) * b ^ θ) := by
  rw [rpow_one_sub_mul_rpow_eq_div_mul ha hb]
  exact mul_lt_mul_of_pos_right ((geom_mean_lt_arith_mean2_weighted_iff_of_pos
    (by linarith) hθ₀ (div_nonneg hA ha.le) (div_nonneg hB hb.le) (by ring)).2 hne)
    (mul_pos (rpow_pos_of_pos ha _) (rpow_pos_of_pos hb _))

/-- **Triangle inequality in the plane.** For finite families `a` and `b`,
`√((∑ i ∈ s, a i) ^ 2 + (∑ i ∈ s, b i) ^ 2) ≤ ∑ i ∈ s, √(a i ^ 2 + b i ^ 2)`. -/
theorem sqrt_sum_sq_add_sum_sq_le_sum_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    √((∑ i ∈ s, a i) ^ 2 + (∑ i ∈ s, b i) ^ 2) ≤ ∑ i ∈ s, √(a i ^ 2 + b i ^ 2) := by
  have h (x y : ℝ) : √(x ^ 2 + y ^ 2) = ‖(⟨x, y⟩ : ℂ)‖ := by
    rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
  have hsum : (⟨∑ i ∈ s, a i, ∑ i ∈ s, b i⟩ : ℂ) = ∑ i ∈ s, ⟨a i, b i⟩ :=
    Complex.ext (by rw [Complex.re_sum]) (by rw [Complex.im_sum])
  simpa only [h, hsum] using norm_sum_le s fun i => (⟨a i, b i⟩ : ℂ)

/-- **Minkowski's inequality for square roots of finite sums.** If `a` and `b` are nonnegative on
a finite set `s` and `√(c i) ≤ √(a i) + √(b i)` for every `i ∈ s`, then
`√(∑ i ∈ s, c i) ≤ √(∑ i ∈ s, a i) + √(∑ i ∈ s, b i)`. -/
theorem sqrt_sum_le_sqrt_sum_add_sqrt_sum {ι : Type*} {s : Finset ι} {a b c : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, √(c i) ≤ √(a i) + √(b i)) :
    √(∑ i ∈ s, c i) ≤ √(∑ i ∈ s, a i) + √(∑ i ∈ s, b i) := by
  have hM := Lp_add_le_of_nonneg (s := s) (f := fun i ↦ √(a i)) (g := fun i ↦ √(b i))
    one_le_two (fun i _ ↦ sqrt_nonneg _) fun i _ ↦ sqrt_nonneg _
  simp only [rpow_two] at hM
  rw [← sqrt_eq_rpow, ← sqrt_eq_rpow, ← sqrt_eq_rpow,
    Finset.sum_congr rfl fun i hi ↦ sq_sqrt (ha i hi),
    Finset.sum_congr rfl fun i hi ↦ sq_sqrt (hb i hi)] at hM
  exact (sqrt_le_sqrt (Finset.sum_le_sum fun i hi ↦ (sqrt_le_iff.1 (h i hi)).2)).trans hM

/-- **Absorption.** If `M ≤ A + B M^θ N^(1 - θ)` with `0 ≤ θ < 1` and `M, B, N ≥ 0`, then
`M ≤ A / (1 - θ) + B^(1 / (1 - θ)) N`, by Young's inequality
`M^θ D^(1 - θ) ≤ θ M + (1 - θ) D` for `D = B^(1 / (1 - θ)) N`. -/
theorem le_div_add_rpow_mul_of_le_add_mul_rpow_mul_rpow {M A B N θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hM : 0 ≤ M) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (h : M ≤ A + B * M ^ θ * N ^ (1 - θ)) : M ≤ A / (1 - θ) + B ^ (1 / (1 - θ)) * N := by
  set D := B ^ (1 / (1 - θ)) * N
  have hD : 0 ≤ D := by positivity
  have hBN : B * N ^ (1 - θ) = D ^ (1 - θ) := by
    rw [mul_rpow (by positivity) hN, ← rpow_mul hB, one_div_mul_cancel (by linarith),
      rpow_one]
  have hY := geom_mean_le_arith_mean2_weighted hθ0 (by linarith : 0 ≤ 1 - θ) hM hD
    (by ring)
  have h' : M ≤ A + (θ * M + (1 - θ) * D) :=
    calc M ≤ A + B * M ^ θ * N ^ (1 - θ) := h
      _ = A + M ^ θ * D ^ (1 - θ) := by rw [← hBN]; ring
      _ ≤ _ := by gcongr
  rw [div_add' _ _ _ (by linarith), le_div_iff₀ (by linarith)]
  nlinarith

/-- **Young's inequality for absorption.**
`K X^θ F^(1-θ) ≤ F / 2 + (2 K)^(1/θ) X` for `K, X, F ≥ 0` and `0 < θ ≤ 1`. -/
theorem mul_rpow_mul_rpow_le_half_add {K X F θ : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X)
    (hF : 0 ≤ F) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    K * (X ^ θ * F ^ (1 - θ)) ≤ F / 2 + (2 * K) ^ θ⁻¹ * X := by
  have hp₁ : 0 ≤ (2 * K) ^ θ⁻¹ * X := by positivity
  have hp₂ : 0 ≤ F / 2 := by positivity
  have hAM := Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_nonneg.2 hθ1) hp₁ hp₂
    (by ring)
  have h1 : ((2 * K) ^ θ⁻¹ * X) ^ θ = 2 * K * X ^ θ := by
    rw [Real.mul_rpow (by positivity) hX, Real.rpow_inv_rpow (by positivity) hθ0.ne']
  have h2 : (F / 2) ^ (1 - θ) = F ^ (1 - θ) / 2 ^ (1 - θ) := Real.div_rpow hF (by norm_num) _
  have h3 : (2 : ℝ) ^ (1 - θ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 1 - θ ≤ 1)
  have h4 : (0 : ℝ) < 2 ^ (1 - θ) := by positivity
  calc K * (X ^ θ * F ^ (1 - θ)) ≤ 2 * K * X ^ θ * F ^ (1 - θ) / 2 ^ (1 - θ) := by
        rw [le_div_iff₀ h4]
        have : 0 ≤ K * X ^ θ * F ^ (1 - θ) := by positivity
        nlinarith
    _ = ((2 * K) ^ θ⁻¹ * X) ^ θ * (F / 2) ^ (1 - θ) := by rw [h1, h2]; ring
    _ ≤ θ * ((2 * K) ^ θ⁻¹ * X) + (1 - θ) * (F / 2) := hAM
    _ ≤ (2 * K) ^ θ⁻¹ * X + F / 2 := by
        gcongr ?_ + ?_
        · exact mul_le_of_le_one_left hp₁ hθ1
        · exact mul_le_of_le_one_left hp₂ (by linarith)
    _ = _ := by ring

/-- **Young's inequality for interpolation with a small parameter.** Let `0 ≤ τ < 1` and
`0 < ε ≤ 1`. If `x ≤ z ^ (1 - τ) * y ^ τ` and `y ≤ K g + x`, then `x` is at most `ε g` plus a
multiple of `z` that grows like the power `ε ^ (-(τ / (1 - τ)))`. This turns a multiplicative
interpolation inequality, whose stronger norm `y` is controlled by `g` and `x`, into an additive
one. -/
theorem le_mul_add_mul_rpow_mul_of_le_rpow_mul_rpow {x y z g K τ ε : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hg : 0 ≤ g) (hK : 0 ≤ K) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hxyz : x ≤ z ^ (1 - τ) * y ^ τ) (hyg : y ≤ K * g + x) :
    x ≤ ε * g + 4 * (2 * K + 2) ^ (τ / (1 - τ)) * ε ^ (-(τ / (1 - τ))) * z := by
  rcases le_total x 0 with hx | hx
  · exact hx.trans (by positivity)
  have hτ : 0 < 1 - τ := sub_pos.2 hτ1
  -- Young's inequality with the factor `(K + 1) / ε` absorbs `x / 2`, as `1 ≤ (K + 1) / ε`.
  have h := mul_rpow_mul_rpow_le_half_add (K := (K + 1) / ε) (by positivity) hz hy hτ
    (sub_le_self 1 hτ0)
  rw [sub_sub_cancel] at h
  have hP : (2 * ((K + 1) / ε)) ^ (1 - τ)⁻¹ =
      2 * ((K + 1) / ε) * ((2 * K + 2) ^ (τ / (1 - τ)) * ε ^ (-(τ / (1 - τ)))) := by
    have e : (1 - τ)⁻¹ = 1 + τ / (1 - τ) := by field_simp; ring
    have e' : 2 * ((K + 1) / ε) = (2 * K + 2) / ε := by ring
    rw [e, rpow_add (by positivity), rpow_one, e', div_rpow (by positivity) hε.le,
      rpow_neg hε.le, ← div_eq_mul_inv]
  rw [hP] at h
  set P := (2 * K + 2) ^ (τ / (1 - τ)) * ε ^ (-(τ / (1 - τ)))
  have hx' : ε * x ≤ x := mul_le_of_le_one_left hx hε1
  have h1 := (mul_le_mul_of_nonneg_left hxyz (by positivity : 0 ≤ (K + 1) / ε)).trans h
  have h2 : (K + 1) * x ≤ ε * (y / 2) + 2 * (K + 1) * P * z := by
    calc (K + 1) * x = ε * ((K + 1) / ε * x) := by field_simp
      _ ≤ ε * (y / 2 + 2 * ((K + 1) / ε) * P * z) := by gcongr
      _ = _ := by field_simp
  have h3 : (K + 1) * x ≤ (K + 1) * (ε * g + 4 * P * z) := by
    have : ε * y ≤ ε * (K * g + x) := by gcongr
    have : 0 ≤ K * x := by positivity
    have : 0 ≤ ε * g := by positivity
    have : 0 ≤ K * (ε * g) := by positivity
    linarith
  calc x ≤ ε * g + 4 * P * z := le_of_mul_le_mul_left h3 (by positivity)
    _ = _ := by ring

/-- Young's inequality `1 · y ≤ 1 / p + y ^ q / q` for `y = x ^ (p - 1)` and the conjugate
exponent `q = p / (p - 1)`, in the form `p x ^ (p - 1) ≤ (p - 1) x ^ p + 1`. -/
theorem mul_rpow_sub_one_le_sub_one_mul_rpow_add_one {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    p * x ^ (p - 1) ≤ (p - 1) * x ^ p + 1 := by
  have h := young_inequality_of_nonneg zero_le_one (rpow_nonneg hx (p - 1))
    (HolderConjugate.conjExponent hp)
  rw [one_rpow, one_mul, ← rpow_mul hx, conjExponent,
    mul_div_cancel₀ _ (sub_pos.2 hp).ne'] at h
  calc p * x ^ (p - 1) ≤ p * (1 / p + x ^ p / (p / (p - 1))) := by gcongr
    _ = (p - 1) * x ^ p + 1 := by field_simp; ring

/-- **Optimizing a scale.** Minimizing `a / r + r b` over `r > 0`: for `d ≥ 0`, a bound
`d ≤ a / r + r b` for every `r > 0` gives `d ^ 2 ≤ 4 a b`. No sign is assumed on `a` and `b`: the
bound forces both to be nonnegative. -/
theorem sq_le_four_mul_mul_of_forall_le {a b d : ℝ}
    (hd0 : 0 ≤ d) (h : ∀ r > 0, d ≤ a / r + r * b) : d ^ 2 ≤ 4 * a * b := by
  -- Multiply the bound by `r = √ε` and let `ε → 0`.
  have key {a b : ℝ} (h : ∀ r > 0, 0 ≤ a / r + r * b) : 0 ≤ a := by
    refine TauCeti.le_of_forall_pos_mul_le (C := b) fun ε hε ↦ ?_
    have hr : 0 < √ε := sqrt_pos.2 hε
    have := mul_nonneg hr.le (h _ hr)
    rwa [show √ε * (a / √ε + √ε * b) = a + √ε ^ 2 * b by field_simp, sq_sqrt hε.le] at this
  have ha : 0 ≤ a := key fun r hr ↦ hd0.trans (h r hr)
  have hb : 0 ≤ b := key (b := a) fun r hr ↦ by
    simpa [div_eq_mul_inv, add_comm, mul_comm] using hd0.trans (h r⁻¹ (inv_pos.2 hr))
  -- So `b x ^ 2 - d x + a` is nonnegative for every `x`, and its discriminant is nonpositive.
  have hdisc := discrim_le_zero (a := b) (b := -d) (c := a) fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · nlinarith [mul_nonneg hb (mul_self_nonneg x), mul_nonneg hd0 (neg_nonneg.2 hx)]
    · have := mul_nonneg hx.le (sub_nonneg.2 (h x hx))
      rwa [show x * (a / x + x * b - d) = b * (x * x) + -d * x + a by field_simp; ring] at this
  rw [discrim] at hdisc
  linarith

/-- **Young's inequality for absorbing a square.** For `-1 ≤ θ < 1`, `x, y ≥ 0`, `ν > 0` and
`q = 2 / (1 - θ)`, `x y ^ (1 + θ) ≤ ν y ^ 2 + ν ^ (1 - q) x ^ q`. This is Young's inequality with
the conjugate exponents `2 / (1 + θ)` and `q`, with the weight `ν` on the square. -/
theorem mul_rpow_one_add_le_mul_sq_add {θ x y ν : ℝ} (hθ : -1 ≤ θ) (hθ1 : θ < 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hν : 0 < ν) :
    x * y ^ (1 + θ) ≤ ν * y ^ 2 + ν ^ (1 - 2 / (1 - θ)) * x ^ (2 / (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have key := geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ (1 + θ) / 2)
    (div_nonneg h1θ.le zero_le_two) (by positivity : 0 ≤ ν * y ^ 2)
    (by positivity : 0 ≤ ν ^ (1 - 2 / (1 - θ)) * x ^ (2 / (1 - θ))) (by ring)
  -- The exponents of `y`, of `x` and of `ν` in the weighted geometric mean.
  have hy_exp : (2 : ℝ) * ((1 + θ) / 2) = 1 + θ := by ring
  have hx_exp : 2 / (1 - θ) * ((1 - θ) / 2) = 1 := by field_simp
  have hν_exp : (1 + θ) / 2 + (1 - 2 / (1 - θ)) * ((1 - θ) / 2) = 0 := by field_simp; ring
  -- The weighted geometric mean of the two terms is exactly `x y ^ (1 + θ)`: distribute the
  -- weights over the products, collect the exponents, and the powers of `ν` cancel.
  have hgeom : (ν * y ^ 2) ^ ((1 + θ) / 2) *
      (ν ^ (1 - 2 / (1 - θ)) * x ^ (2 / (1 - θ))) ^ ((1 - θ) / 2) = x * y ^ (1 + θ) := by
    rw [mul_rpow hν.le (by positivity), mul_rpow (by positivity) (by positivity),
      ← rpow_natCast, Nat.cast_ofNat, ← rpow_mul hy, ← rpow_mul hν.le, ← rpow_mul hx, hy_exp,
      hx_exp, rpow_one, mul_mul_mul_comm, ← rpow_add hν, hν_exp, rpow_zero, one_mul, mul_comm]
  rw [hgeom] at key
  refine key.trans (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_left (by positivity) (by linarith)
  · exact mul_le_of_le_one_left (by positivity) (by linarith)

/-- **Young's inequality with a parameter.** For conjugate exponents `p` and `q`, every `ε > 0`
and `a, b ≥ 0`, `a b ≤ ε a ^ p + (p ε) ^ (1 - q) / q * b ^ q`. At `ε = 1 / p` this is Young's
inequality `Real.young_inequality_of_nonneg`. -/
theorem mul_le_mul_rpow_add_div_mul_rpow {a b p q ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpq : p.HolderConjugate q) (hε : 0 < ε) :
    a * b ≤ ε * a ^ p + (p * ε) ^ (1 - q) / q * b ^ q := by
  have hpε : 0 < p * ε := mul_pos hpq.pos hε
  set c := (p * ε) ^ p⁻¹
  have hc : 0 < c := by positivity
  calc a * b = (c * a) * (b / c) := by field_simp
    _ ≤ (c * a) ^ p / p + (b / c) ^ q / q :=
        young_inequality_of_nonneg (by positivity) (by positivity) hpq
    _ = _ := by
        -- `(c a) ^ p = p ε a ^ p` and `c ^ q = (p ε) ^ (q / p) = (p ε) ^ (q - 1)`.
        have hca : (c * a) ^ p = p * ε * a ^ p := by
          rw [mul_rpow hc.le ha, ← rpow_mul hpε.le, inv_mul_cancel₀ hpq.ne_zero, rpow_one]
        have hcq : c ^ q = (p * ε) ^ (q - 1) := by
          rw [← rpow_mul hpε.le, inv_mul_eq_div, hpq.symm.div_conj_eq_sub_one]
        have hcb : (b / c) ^ q = (p * ε) ^ (1 - q) * b ^ q := by
          rw [div_rpow hb hc.le, hcq, ← neg_sub, rpow_neg hpε.le, div_inv_eq_mul, mul_comm]
        rw [hca, hcb]
        field_simp [hpq.ne_zero, hpq.symm.ne_zero]

end Real

namespace NNReal

open scoped NNReal

/-- If `2 r ≤ q a + q⁻¹ b` for all `q > 0`, then `r ^ 2 ≤ a b`. This is a converse of
`two_mul_le_add_of_sq_le_mul`. -/
theorem sq_le_mul_of_forall_two_mul_le {r a b : ℝ≥0}
    (h : ∀ q : ℝ≥0, q ≠ 0 → 2 * r ≤ q * a + q⁻¹ * b) : r ^ 2 ≤ a * b := by
  have key : (2 * r : ℝ) ^ 2 ≤ 4 * b * a := by
    refine Real.sq_le_four_mul_mul_of_forall_le (by positivity) fun q hq ↦ ?_
    lift q to ℝ≥0 using hq.le
    have hq' : (2 * r : ℝ) ≤ q * a + (q : ℝ)⁻¹ * b := mod_cast h q (mod_cast hq.ne')
    rwa [add_comm, div_eq_inv_mul]
  exact_mod_cast (by linarith : (r : ℝ) ^ 2 ≤ a * b)

end NNReal

namespace ENNReal

open scoped ENNReal

/-- **Optimizing a scale in `ℝ≥0∞`.** If `Y ≤ ε A + ε⁻¹ B` for every `ε > 0`, with `A` and `B`
finite, then `Y ^ 2 ≤ 4 A B`. This is `Real.sq_le_four_mul_mul_of_forall_le` read in `ℝ≥0∞`. The
finiteness assumptions exclude the case `∞ * 0`, in which `h` holds for every `Y`. -/
theorem sq_le_four_mul_mul_of_forall_le {Y A B : ℝ≥0∞} (hA : A ≠ ∞) (hB : B ≠ ∞)
    (h : ∀ ε : ℝ, 0 < ε → Y ≤ ENNReal.ofReal ε * A + ENNReal.ofReal ε⁻¹ * B) :
    Y ^ 2 ≤ 4 * A * B := by
  have hY : Y ≠ ∞ := ne_top_of_le_ne_top (by finiteness) (h 1 one_pos)
  lift Y to NNReal using hY
  lift A to NNReal using hA
  lift B to NNReal using hB
  have hreal : (Y : ℝ) ^ 2 ≤ 4 * A * B := by
    refine (Real.sq_le_four_mul_mul_of_forall_le (a := B) (b := A) Y.coe_nonneg
      fun ε hε ↦ ?_).trans_eq (by ring)
    have h' := toReal_mono (by finiteness) (h ε hε)
    simp (disch := finiteness) only [toReal_add, toReal_mul, coe_toReal, toReal_ofReal hε.le,
      toReal_ofReal (inv_nonneg.2 hε.le)] at h'
    exact h'.trans_eq (by ring)
  exact_mod_cast hreal

/-- The weighted AM-GM inequality in `ℝ≥0∞` for the real weights `1 - θ` and `θ`:
`a ^ (1 - θ) * b ^ θ ≤ ofReal (1 - θ) * a + ofReal θ * b` for `0 ≤ θ ≤ 1`. -/
theorem geom_mean_le_arith_mean2_weighted_ofReal {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (a b : ℝ≥0∞) : a ^ (1 - θ) * b ^ θ ≤ ENNReal.ofReal (1 - θ) * a + ENNReal.ofReal θ * b := by
  have h := geom_mean_le_arith_mean2_weighted (1 - θ).toNNReal θ.toNNReal a b <| by
    rw [← Real.toNNReal_add (sub_nonneg.2 hθ₁) hθ₀, sub_add_cancel, Real.toNNReal_one]
  rwa [Real.coe_toNNReal _ (sub_nonneg.2 hθ₁), Real.coe_toNNReal _ hθ₀] at h

/-- The equality case of `ENNReal.geom_mean_le_arith_mean2_weighted_ofReal`: for `0 < θ < 1` and
finite `a` and `b`, `a ^ (1 - θ) * b ^ θ = ofReal (1 - θ) * a + ofReal θ * b` exactly when
`a = b`. -/
theorem geom_mean_eq_arith_mean2_weighted_ofReal_iff {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    a ^ (1 - θ) * b ^ θ = ENNReal.ofReal (1 - θ) * a + ENNReal.ofReal θ * b ↔ a = b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' := congrArg ENNReal.toReal h
    simp only [toReal_add (mul_ne_top ofReal_ne_top ha) (mul_ne_top ofReal_ne_top hb),
      toReal_mul, ← toReal_rpow, toReal_ofReal (sub_pos.2 hθ₁).le,
      toReal_ofReal hθ₀.le] at h'
    exact (toReal_eq_toReal_iff' ha hb).mp
      ((Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos (sub_pos.2 hθ₁) hθ₀ toReal_nonneg
        toReal_nonneg (sub_add_cancel _ _)).mp h')
  · rintro rfl
    rw [← add_mul, ← ENNReal.ofReal_add (sub_pos.2 hθ₁).le hθ₀.le, sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_rpow_of_pos (sub_pos.2 hθ₁), zero_mul]
    · rw [← rpow_add _ _ ha0 ha, sub_add_cancel, rpow_one]

/-- **Minkowski's inequality** for unconditional sums in `ℝ≥0∞`: for `1 ≤ p`,
`(∑' i, (f i + g i) ^ p) ^ (1 / p) ≤ (∑' i, f i ^ p) ^ (1 / p) + (∑' i, g i ^ p) ^ (1 / p)`.
No summability hypotheses are needed; both sides may be infinite. -/
theorem Lp_add_le_tsum {ι : Type*} (f g : ι → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑' i, (f i + g i) ^ p) ^ (1 / p) ≤
      (∑' i, f i ^ p) ^ (1 / p) + (∑' i, g i ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  -- Bound each finite partial sum by the finite Minkowski inequality.
  rw [one_div, rpow_inv_le_iff hp0, _root_.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← rpow_inv_le_iff hp0, ← one_div]
  grw [Lp_add_le s f g hp, _root_.sum_le_tsum s, _root_.sum_le_tsum (f := fun i ↦ g i ^ p) s]

/-- **Hölder's inequality** for unconditional sums in `ℝ≥0∞`: for conjugate exponents `p` and `q`,
`∑' i, f i * g i ≤ (∑' i, f i ^ p) ^ (1 / p) * (∑' i, g i ^ q) ^ (1 / q)`.
No summability hypotheses are needed; both sides may be infinite. -/
theorem inner_le_Lp_mul_Lq_tsum {ι : Type*} (f g : ι → ℝ≥0∞) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    ∑' i, f i * g i ≤ (∑' i, f i ^ p) ^ (1 / p) * (∑' i, g i ^ q) ^ (1 / q) := by
  -- Bound each finite partial sum by the finite Hölder inequality.
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (inner_le_Lp_mul_Lq s f g hpq).trans ?_
  gcongr
  · exact one_div_nonneg.2 hpq.nonneg
  · exact _root_.sum_le_tsum s
  · exact one_div_nonneg.2 hpq.symm.nonneg
  · exact _root_.sum_le_tsum s

end ENNReal

namespace TauCeti

/-- A uniform lower bound on a finite family gives a lower bound on its power sum
raised to any nonnegative power. -/
theorem mul_card_rpow_le_sum_rpow {ι : Type*} {s : Finset ι} {u : ι → ℝ} {m p q : ℝ}
    (hm : 0 ≤ m) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : ∀ i ∈ s, m ≤ u i) :
    m ^ (p * q) * (s.card : ℝ) ^ q ≤ (∑ i ∈ s, u i ^ p) ^ q := by
  rw [Real.rpow_mul hm, ← Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  rw [mul_comm, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun i hi ↦ Real.rpow_le_rpow hm (hu i hi) hp

open scoped ENNReal

/-- Bound a finite sum of powers of norms by the full sum when the latter is finite. -/
theorem sum_norm_rpow_le_of_ne_top {ι F : Type*} [SeminormedAddGroup F] {τ : ℝ}
    {a : ι → F} (hτ : 0 ≤ τ) (hf : ∑' i, ‖a i‖ₑ ^ τ ≠ ⊤) (A : Finset ι) :
    ∑ i ∈ A, ‖a i‖ ^ τ ≤ (∑' i, ‖a i‖ₑ ^ τ).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hf,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hτ, ofReal_norm]
  exact _root_.sum_le_tsum A

open ENNReal

/-- **The weighted Cauchy–Schwarz inequality** for unconditional sums in `ℝ≥0∞`: for weights
`w i` that are neither `0` nor `∞`,
`(∑' i, a i) ^ 2 ≤ (∑' i, (w i)⁻¹) * ∑' i, w i * a i ^ 2`.
The sum of `a` is finite when both the weighted sum of squares and the sum of reciprocal
weights are finite.
No summability hypotheses are needed; both sides may be infinite. -/
theorem sq_tsum_le_tsum_inv_mul_tsum_mul_sq {ι : Type*} (a w : ι → ℝ≥0∞) (hw0 : ∀ i, w i ≠ 0)
    (hw : ∀ i, w i ≠ ∞) :
    (∑' i, a i) ^ 2 ≤ (∑' i, (w i)⁻¹) * ∑' i, w i * a i ^ 2 := by
  -- Hölder's inequality for the factors `w i ^ (-1 / 2)` and `w i ^ (1 / 2) * a i`.
  have h := inner_le_Lp_mul_Lq_tsum (fun i ↦ (w i) ^ (-(1 / 2 : ℝ)))
    (fun i ↦ (w i) ^ (1 / 2 : ℝ) * a i) Real.HolderConjugate.two_two
  have h1 (i : ι) : (w i) ^ (-(1 / 2 : ℝ)) * ((w i) ^ (1 / 2 : ℝ) * a i) = a i := by
    rw [← mul_assoc, ← rpow_add _ _ (hw0 i) (hw i)]
    simp
  have h2 (i : ι) : ((w i) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) = (w i)⁻¹ := by
    rw [← rpow_mul]
    norm_num [rpow_neg_one]
  have hhalf (v : ℝ≥0∞) : (v ^ (1 / 2 : ℝ)) ^ 2 = v := by
    simpa only [one_div, Nat.cast_ofNat] using rpow_inv_natCast_pow (by decide : 2 ≠ 0) v
  have h3 (i : ι) : ((w i) ^ (1 / 2 : ℝ) * a i) ^ (2 : ℝ) = w i * a i ^ 2 := by
    rw [mul_rpow_of_nonneg _ _ zero_le_two, rpow_two, rpow_two]
    rw [hhalf]
  simp only [h1, h2, h3] at h
  rw [← rpow_two, ← le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2),
    mul_rpow_of_nonneg _ _ (by positivity)]
  simpa only [one_div] using h

end TauCeti

namespace ENNReal

/-- The `ℓᵖ` norms of an `ℝ≥0∞`-valued family decrease as the exponent grows: for `0 < p ≤ q`,
`(∑' i, f i ^ q) ^ (1 / q) ≤ (∑' i, f i ^ p) ^ (1 / p)`. No summability hypotheses are needed;
both sides may be infinite. This is the unconditional-sum form of `ENNReal.rpow_add_rpow_le`. -/
theorem Lq_le_Lp_tsum {ι : Type*} (f : ι → ℝ≥0∞) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑' i, f i ^ q) ^ (1 / q) ≤ (∑' i, f i ^ p) ^ (1 / p) := by
  set S := (∑' i, f i ^ p) ^ (1 / p) with hS
  have hpq' : 0 ≤ q - p := sub_nonneg.2 hpq
  -- Each term is at most the `ℓᵖ` norm `S`, so `f i ^ q ≤ f i ^ p * S ^ (q - p)`.
  have hfS (i : ι) : f i ≤ S := by
    rw [hS, one_div, le_rpow_inv_iff hp]
    exact _root_.le_tsum (f := fun i ↦ f i ^ p) i
  have hSp : S ^ p = ∑' i, f i ^ p := by rw [hS, one_div, rpow_inv_rpow hp.ne']
  rw [one_div, rpow_inv_le_iff (hp.trans_le hpq)]
  calc ∑' i, f i ^ q = ∑' i, f i ^ p * f i ^ (q - p) := by
        simp_rw [← rpow_add_of_nonneg _ _ hp.le hpq', add_sub_cancel]
    _ ≤ ∑' i, f i ^ p * S ^ (q - p) := by gcongr with i; exact hfS i
    _ = S ^ q := by
        rw [ENNReal.tsum_mul_right, ← hSp, ← rpow_add_of_nonneg _ _ hp.le hpq', add_sub_cancel]

/-- The reverse comparison for finite sums costs a power of the number of terms: for
`0 < ρ ≤ 1`, `∑ i ∈ s, x i ^ ρ ≤ (#s ^ (1 / ρ - 1) * ∑ i ∈ s, x i) ^ ρ`. This is Hölder's
inequality `ENNReal.rpow_sum_le_const_mul_sum_rpow` for the numbers `x i ^ ρ` and the exponent
`1 / ρ ≥ 1`, raised to the power `ρ`. -/
theorem sum_rpow_le_rpow_card_rpow_mul_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∑ i ∈ s, x i ^ ρ ≤ ((s.card : ℝ≥0∞) ^ (ρ⁻¹ - 1) * ∑ i ∈ s, x i) ^ ρ := by
  have h := rpow_sum_le_const_mul_sum_rpow s (fun i ↦ x i ^ ρ) ((one_le_inv₀ hρ).2 hρ1)
  simp only [← rpow_mul, mul_inv_cancel₀ hρ.ne', rpow_one] at h
  calc _ = ((∑ i ∈ s, x i ^ ρ) ^ ρ⁻¹) ^ ρ := by
        rw [← rpow_mul, inv_mul_cancel₀ hρ.ne', rpow_one]
    _ ≤ _ := rpow_le_rpow h hρ.le


/-- **Cauchy–Schwarz for a banded double sum.** Let `W i` be finite sets of indices, each with at
most `L` elements, such that every index `k` lies in at most `L` of them. Summing `a i * b k` over
the pairs with `k ∈ W i` gives at most `L (∑ a²)^{1/2} (∑ b²)^{1/2}`. No summability hypotheses
are needed; both sides may be infinite. -/
theorem tsum_sum_mul_le_of_card_le {ι : Type*} [DecidableEq ι] (W : ι → Finset ι) {L : ℕ}
    (hW : ∀ i, (W i).card ≤ L) (hW' : ∀ (s : Finset ι) (k : ι), (s.filter (k ∈ W ·)).card ≤ L)
    (a b : ι → ℝ≥0∞) :
    ∑' i, ∑ k ∈ W i, a i * b k ≤
      L * ((∑' i, a i ^ 2) ^ (2⁻¹ : ℝ) * (∑' k, b k ^ 2) ^ (2⁻¹ : ℝ)) := by
  rw [_root_.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  -- Cauchy–Schwarz over the finite set `T` of pairs `(i, k)` with `i ∈ s` and `k ∈ W i`, in which
  -- each first index `i` and each second index `k` occurs at most `L` times.
  set T := s.sigma W
  have ha : ∑ x ∈ T, a x.1 ^ (2 : ℝ) ≤ L * ∑' i, a i ^ 2 := by
    rw [Finset.sum_sigma]
    simp only [rpow_two, Finset.sum_const, nsmul_eq_mul]
    calc ∑ i ∈ s, ((W i).card : ℝ≥0∞) * a i ^ 2 ≤ ∑ i ∈ s, (L : ℝ≥0∞) * a i ^ 2 := by
          gcongr with i
          exact_mod_cast hW i
      _ ≤ L * ∑' i, a i ^ 2 := by
          rw [← Finset.mul_sum]
          gcongr
          exact _root_.sum_le_tsum _
  have hb : ∑ x ∈ T, b x.2 ^ (2 : ℝ) ≤ L * ∑' k, b k ^ 2 := by
    rw [Finset.sum_sigma, Finset.sum_comm' (t' := s.biUnion W)
      (s' := fun k ↦ s.filter (k ∈ W ·))]
    · simp only [rpow_two, Finset.sum_const, nsmul_eq_mul]
      calc ∑ k ∈ s.biUnion W, ((s.filter (k ∈ W ·)).card : ℝ≥0∞) * b k ^ 2
          ≤ ∑ k ∈ s.biUnion W, (L : ℝ≥0∞) * b k ^ 2 := by
            gcongr with k
            exact_mod_cast hW' s k
        _ ≤ L * ∑' k, b k ^ 2 := by
            rw [← Finset.mul_sum]
            gcongr
            exact _root_.sum_le_tsum _
    · intro i k
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2⟩, i, h.1, h.2⟩, fun h ↦ h.1⟩
  have hL : ((L : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (L : ℝ≥0∞) ^ (2⁻¹ : ℝ) = L := by
    rw [← rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  calc ∑ i ∈ s, ∑ k ∈ W i, a i * b k = ∑ x ∈ T, a x.1 * b x.2 := by
        rw [Finset.sum_sigma]
    _ ≤ (∑ x ∈ T, a x.1 ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∑ x ∈ T, b x.2 ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        inner_le_Lp_mul_Lq T (fun x ↦ a x.1) (fun x ↦ b x.2) Real.HolderConjugate.two_two
    _ ≤ (L * ∑' i, a i ^ 2) ^ (2⁻¹ : ℝ) * (L * ∑' k, b k ^ 2) ^ (2⁻¹ : ℝ) := by
        rw [one_div]
        gcongr
    _ = (L : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (L : ℝ≥0∞) ^ (2⁻¹ : ℝ) *
          ((∑' i, a i ^ 2) ^ (2⁻¹ : ℝ) * (∑' k, b k ^ 2) ^ (2⁻¹ : ℝ)) := by
        rw [mul_rpow_of_nonneg _ _ (by norm_num), mul_rpow_of_nonneg (L : ℝ≥0∞) _ (by norm_num)]
        ring
    _ = L * ((∑' i, a i ^ 2) ^ (2⁻¹ : ℝ) * (∑' k, b k ^ 2) ^ (2⁻¹ : ℝ)) := by rw [hL]

end ENNReal

namespace Real

/-- For `0 < p ≤ q`, the finite `ℓᵖ` expression of a nonnegative family is at most
`#s ^ (1 / p - 1 / q)` times its `ℓ^q` expression, by weighted Hölder. -/
theorem Lp_le_card_rpow_mul_Lq_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, f i ^ p) ^ (1 / p) ≤ (s.card : ℝ) ^ (1 / p - 1 / q) *
      (∑ i ∈ s, f i ^ q) ^ (1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hratio : 1 ≤ q / p := (one_le_div hp).2 hpq
  have hpower (i : s) : (f i ^ p) ^ (q / p) = f i ^ q := by
    rw [← rpow_mul (hf i i.property), ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  have hsum : ∑ i ∈ s, f i ^ p ≤
      (s.card : ℝ) ^ (1 - p / q) * (∑ i ∈ s, f i ^ q) ^ (p / q) := by
    rw [← Finset.sum_coe_sort s, ← Finset.sum_coe_sort s, ← Fintype.card_coe]
    simpa only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hpower,
      inv_div] using
      inner_le_weight_mul_Lp_of_nonneg Finset.univ hratio (fun _ : s ↦ 1)
        (fun i ↦ f i ^ p) (fun _ ↦ zero_le_one) (fun i ↦ rpow_nonneg (hf i i.property) _)
  have hnonneg (r : ℝ) : 0 ≤ ∑ i ∈ s, f i ^ r :=
    Finset.sum_nonneg fun i hi ↦ rpow_nonneg (hf i hi) _
  have he₁ : (1 - p / q) * (1 / p) = 1 / p - 1 / q := by field_simp
  have he₂ : (p / q) * (1 / p) = 1 / q := by field_simp
  have hcard : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  refine (rpow_le_rpow (hnonneg _) hsum (one_div_nonneg.2 hp.le)).trans_eq ?_
  rw [mul_rpow (rpow_nonneg hcard _) (rpow_nonneg (hnonneg _) _),
    ← rpow_mul hcard, ← rpow_mul (hnonneg _), he₁, he₂]

/-- The `ℓᵖ` expression of a finite nonnegative family dominated termwise by `c` times another is
at most `c` times the other's: if `0 ≤ f i ≤ c * g i`, then
`(∑ i ∈ s, f i ^ p) ^ (1 / p) ≤ c * (∑ i ∈ s, g i ^ p) ^ (1 / p)`. -/
theorem Lp_le_mul_Lp_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ} {p c : ℝ} (hp : 0 < p)
    (hc : 0 ≤ c) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ c * g i) :
    (∑ i ∈ s, f i ^ p) ^ (1 / p) ≤ c * (∑ i ∈ s, g i ^ p) ^ (1 / p) := by
  calc (∑ i ∈ s, f i ^ p) ^ (1 / p) ≤ (∑ i ∈ s, (c * g i) ^ p) ^ (1 / p) := by
        gcongr with i hi
        · exact Finset.sum_nonneg fun i hi ↦ rpow_nonneg (hf i hi) p
        · exact hf i hi
        · exact hfg i hi
    _ = c * (∑ i ∈ s, g i ^ p) ^ (1 / p) := by
        simp only [mul_rpow_of_nonneg_left hc]
        rw [← Finset.mul_sum, mul_rpow_of_nonneg_left (rpow_nonneg hc p), one_div,
          rpow_rpow_inv hc hp.ne']

/-- The finite `ℓᵖ` expression of a constant `t ≥ 0` over `s` is `#s ^ (1 / p) * t`. -/
theorem Lp_const_of_nonneg {ι : Type*} (s : Finset ι) {t p : ℝ} (ht : 0 ≤ t) (hp : p ≠ 0) :
    (∑ _i ∈ s, t ^ p) ^ (1 / p) = (s.card : ℝ) ^ (1 / p) * t := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_rpow s.card.cast_nonneg (rpow_nonneg ht p), one_div,
    rpow_rpow_inv ht hp]

/-- **Minkowski's inequality against a constant.** For `p ≥ 1`, a nonnegative family `b` and
`ε ≥ 0`, `∑ i ∈ s, (b i + ε) ^ p ≤ ((∑ i ∈ s, b i ^ p) ^ (1 / p) + #s ^ (1 / p) * ε) ^ p`. -/
theorem sum_add_const_rpow_le {ι : Type*} (s : Finset ι) {b : ι → ℝ} {p ε : ℝ} (hp : 1 ≤ p)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hε : 0 ≤ ε) :
    ∑ i ∈ s, (b i + ε) ^ p ≤
      ((∑ i ∈ s, b i ^ p) ^ (1 / p) + (s.card : ℝ) ^ (1 / p) * ε) ^ p := by
  have h := Lp_add_le_of_nonneg s (g := fun _ ↦ ε) hp hb fun _ _ ↦ hε
  rw [Lp_const_of_nonneg s hε (by linarith)] at h
  have hS : 0 ≤ ∑ i ∈ s, (b i + ε) ^ p :=
    Finset.sum_nonneg fun i hi ↦ rpow_nonneg (by linarith [hb i hi]) _
  have hB : 0 ≤ ∑ i ∈ s, b i ^ p := Finset.sum_nonneg fun i hi ↦ rpow_nonneg (hb i hi) _
  rw [one_div] at h ⊢
  exact (rpow_inv_le_iff_of_pos hS (by positivity) (by linarith)).1 h

/-- **Hölder's inequality with three factors.** For nonnegative `w`, `f` and `p ≥ 1`,
`∑ w f ≤ (∑ w) ^ (1 - 1 / p) * (∑ w ^ 2) ^ (1 / (2 p)) * (∑ f ^ (2 p)) ^ (1 / (2 p))`: the
weighted Hölder inequality `∑ w f ≤ (∑ w) ^ (1 - 1 / p) * (∑ w f ^ p) ^ (1 / p)` followed by
Cauchy–Schwarz for `w` and `f ^ p`. This is the form in which Burgess's method separates the
multiplicity of a residue, through the first two moments of the count `w`, from the moment of the
short character sums `f`. -/
theorem inner_le_weight_mul_sq_mul_Lp_of_nonneg {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, w i * f i ≤ (∑ i ∈ s, w i) ^ (1 - p⁻¹) * (∑ i ∈ s, w i ^ 2) ^ (2 * p)⁻¹ *
      (∑ i ∈ s, f i ^ (2 * p)) ^ (2 * p)⁻¹ := by
  have hX : 0 ≤ ∑ i ∈ s, w i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hY : 0 ≤ ∑ i ∈ s, f i ^ (2 * p) := Finset.sum_nonneg fun i _ ↦ rpow_nonneg (hf i) _
  have hcs : ∑ i ∈ s, w i * f i ^ p ≤
      (∑ i ∈ s, w i ^ 2) ^ (2⁻¹ : ℝ) * (∑ i ∈ s, f i ^ (2 * p)) ^ (2⁻¹ : ℝ) := by
    have hsq (i : ι) : (f i ^ p) ^ 2 = f i ^ (2 * p) := by
      rw [← rpow_natCast, ← rpow_mul (hf i), Nat.cast_ofNat, mul_comm]
    simpa only [hsq, sqrt_eq_rpow, one_div] using sum_mul_le_sqrt_mul_sqrt s w fun i ↦ f i ^ p
  calc ∑ i ∈ s, w i * f i ≤ (∑ i ∈ s, w i) ^ (1 - p⁻¹) * (∑ i ∈ s, w i * f i ^ p) ^ p⁻¹ :=
        inner_le_weight_mul_Lp_of_nonneg s hp w f hw hf
    _ ≤ (∑ i ∈ s, w i) ^ (1 - p⁻¹) *
          ((∑ i ∈ s, w i ^ 2) ^ (2⁻¹ : ℝ) * (∑ i ∈ s, f i ^ (2 * p)) ^ (2⁻¹ : ℝ)) ^ p⁻¹ := by
        gcongr
        · exact rpow_nonneg (Finset.sum_nonneg fun i _ ↦ hw i) _
        · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (rpow_nonneg (hf i) _)
    _ = (∑ i ∈ s, w i) ^ (1 - p⁻¹) * (∑ i ∈ s, w i ^ 2) ^ (2 * p)⁻¹ *
          (∑ i ∈ s, f i ^ (2 * p)) ^ (2 * p)⁻¹ := by
        rw [mul_rpow (rpow_nonneg hX _) (rpow_nonneg hY _), ← rpow_mul hX, ← rpow_mul hY,
          ← mul_inv, mul_assoc]

/-- **Arithmetic and geometric means** for real numbers of any sign, comparing the product with
the root mean square: `∏ i ∈ s, σ i ≤ (√(∑ i ∈ s, σ i ^ 2) / √#s) ^ #s`. -/
theorem prod_le_sqrt_sum_sq_div_sqrt_card_pow {ι : Type*} (s : Finset ι) (σ : ι → ℝ) :
    ∏ i ∈ s, σ i ≤ (√(∑ i ∈ s, σ i ^ 2) / √(s.card : ℝ)) ^ s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hS : 0 ≤ ∑ i ∈ s, σ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hnR : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  -- AM-GM for the squares `σᵢ²`, with unit weights.
  have hamgm := geom_mean_le_arith_mean s (fun _ ↦ (1 : ℝ)) (fun i ↦ σ i ^ 2)
    (fun _ _ ↦ zero_le_one) (by simpa using hnR) (fun i _ ↦ sq_nonneg _)
  simp only [rpow_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hamgm
  rw [rpow_inv_le_iff_of_pos (Finset.prod_nonneg fun i _ ↦ sq_nonneg _)
    (div_nonneg hS hnR.le) hnR, rpow_natCast, Finset.prod_pow] at hamgm
  have hrhs : (∑ i ∈ s, σ i ^ 2) / s.card = (√(∑ i ∈ s, σ i ^ 2) / √(s.card : ℝ)) ^ 2 := by
    rw [div_pow, sq_sqrt hS, sq_sqrt hnR.le]
  rw [hrhs, ← pow_mul, pow_mul'] at hamgm
  exact le_of_sq_le_sq hamgm (by positivity)

/-- **Equality case of the arithmetic and geometric means** for nonnegative numbers, compared with
the root mean square: `∏ i ∈ s, σ i = (√(∑ i ∈ s, σ i ^ 2) / √#s) ^ #s` exactly when all the
`σ i` agree. -/
theorem prod_eq_sqrt_sum_sq_div_sqrt_card_pow_iff {ι : Type*} (s : Finset ι) (σ : ι → ℝ)
    (hσ : ∀ i ∈ s, 0 ≤ σ i) :
    ∏ i ∈ s, σ i = (√(∑ i ∈ s, σ i ^ 2) / √(s.card : ℝ)) ^ s.card ↔
      ∀ j ∈ s, ∀ k ∈ s, σ j = σ k := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : s.card ≠ 0 := hs.card_pos.ne'
  have hNR : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hS : 0 ≤ ∑ i ∈ s, σ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hP : 0 ≤ ∏ i ∈ s, σ i := Finset.prod_nonneg hσ
  have hr : 0 ≤ √(∑ i ∈ s, σ i ^ 2) / √(s.card : ℝ) := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  -- AM-GM with equal weights `1 / #s` for the squares `σᵢ²`.
  have hamgm := geom_mean_eq_arith_mean_weighted_iff_of_pos s (fun _ ↦ ((s.card : ℝ))⁻¹)
    (fun i ↦ σ i ^ 2) (fun _ _ ↦ inv_pos.mpr hNR)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hNR.ne']) (fun i _ ↦ sq_nonneg _)
  have hl : ∏ i ∈ s, (σ i ^ 2) ^ ((s.card : ℝ))⁻¹ = ((∏ i ∈ s, σ i) ^ ((s.card : ℝ))⁻¹) ^ 2 := by
    rw [← Real.finsetProd_rpow s σ hσ, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (hσ i hi), ← rpow_mul (hσ i hi), mul_comm]
  have hrr : ∑ i ∈ s, ((s.card : ℝ))⁻¹ * σ i ^ 2 =
      (√(∑ i ∈ s, σ i ^ 2) / √(s.card : ℝ)) ^ 2 := by
    rw [← Finset.mul_sum, div_pow, sq_sqrt hS, sq_sqrt hNR.le, inv_mul_eq_div]
  rw [hl, hrr, pow_left_inj₀ (rpow_nonneg hP _) hr two_ne_zero] at hamgm
  have hroot : ∏ i ∈ s, σ i = (√(∑ i ∈ s, σ i ^ 2) / √(s.card : ℝ)) ^ s.card ↔
      (∏ i ∈ s, σ i) ^ ((s.card : ℝ))⁻¹ = √(∑ i ∈ s, σ i ^ 2) / √(s.card : ℝ) := by
    constructor <;> intro h
    · rw [h, pow_rpow_inv_natCast hr hN]
    · rw [← h, rpow_inv_natCast_pow hP hN]
  rw [hroot, hamgm]
  exact forall₂_congr fun j hj ↦ forall₂_congr fun k hk ↦
    pow_left_inj₀ (hσ j hj) (hσ k hk) two_ne_zero

/-- **Arithmetic and geometric means** for nonnegative numbers, with natural powers:
`∏ i ∈ s, a i ≤ ((∑ i ∈ s, a i) / #s) ^ #s`. -/
theorem prod_le_sum_div_card_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : ∏ i ∈ s, a i ≤ ((∑ i ∈ s, a i) / s.card) ^ s.card := by
  have h1 := prod_le_sqrt_sum_sq_div_sqrt_card_pow s (fun i ↦ √(a i))
  calc ∏ i ∈ s, a i = (∏ i ∈ s, √(a i)) ^ 2 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i hi ↦ (sq_sqrt (ha i hi)).symm
    _ ≤ ((√(∑ i ∈ s, √(a i) ^ 2) / √(s.card : ℝ)) ^ s.card) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ sqrt_nonneg _) h1 2
    _ = ((∑ i ∈ s, a i) / s.card) ^ s.card := by
        rw [Finset.sum_congr rfl fun i hi ↦ sq_sqrt (ha i hi), ← pow_mul, mul_comm, pow_mul,
          div_pow, sq_sqrt (Finset.sum_nonneg ha), sq_sqrt (Nat.cast_nonneg _)]

end Real

namespace Finset

open Real

/-- By convexity of `x log x`, a product `∏ i ∈ s, a i ^ a i` of natural numbers is at least its
value at the balanced point: `(S / #s) ^ S ≤ ∏ i ∈ s, a i ^ a i` with `S = ∑ i ∈ s, a i`. -/
theorem sum_div_card_pow_sum_le_prod_pow_self {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ((∑ i ∈ s, a i : ℕ) / #s : ℝ) ^ (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (a i : ℝ) ^ a i := by
  rcases Nat.eq_zero_or_pos (∑ i ∈ s, a i) with hS | hS
  · rw [hS, pow_zero]
    exact (prod_eq_one fun i hi ↦ by rw [sum_eq_zero_iff.1 hS i hi, pow_zero]).ge
  have hS' : (0 : ℝ) < (∑ i ∈ s, a i : ℕ) := mod_cast hS
  have hcard : (0 : ℝ) < #s := mod_cast (nonempty_of_sum_ne_zero hS.ne').card_pos
  have hpos : 0 < ∏ i ∈ s, (a i : ℝ) ^ a i := prod_pos fun i _ ↦ mod_cast Nat.pow_self_pos
  -- The logarithm of the claim is the entropy bound `∑ negMulLog (a i) ≤ negMulLog S + S * log #s`.
  have h := sum_negMulLog_le (s := s) (x := fun i ↦ (a i : ℝ)) fun _ _ ↦ Nat.cast_nonneg _
  simp only [negMulLog, neg_mul, sum_neg_distrib] at h
  rw [← log_le_log_iff (pow_pos (div_pos hS' hcard) _) hpos, log_pow, log_div hS'.ne' hcard.ne',
    log_prod fun i _ ↦ (mod_cast Nat.pow_self_pos.ne' : (a i : ℝ) ^ a i ≠ 0),
    sum_congr rfl fun i _ ↦ log_pow (a i : ℝ) (a i), Nat.cast_sum]
  linarith

end Finset

namespace Multiset

variable (s : Multiset ℝ)

/-- **Maclaurin's inequalities**: if `σ_1(s), …, σ_l(s) > 0`, then the elementary symmetric means
`S_j = σ_j(s) / binom(card s, j)` satisfy `S_l^{1/l} ≤ S_k^{1/k}` for `1 ≤ k ≤ l`. -/
theorem esymm_div_choose_rpow_le_rpow {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    (hpos : ∀ j ∈ Finset.Icc 1 l, 0 < s.esymm j) :
    (s.esymm l / (card s).choose l) ^ (1 / (l : ℝ)) ≤
      (s.esymm k / (card s).choose k) ^ (1 / (k : ℝ)) := by
  have hk₀ := s.esymm_div_choose_pos (hpos k (Finset.mem_Icc.mpr ⟨hk, hkl⟩))
  have hl₀ := s.esymm_div_choose_pos (hpos l (Finset.mem_Icc.mpr ⟨hk.trans hkl, le_rfl⟩))
  have hpow := s.esymm_div_choose_pow_le_pow hkl hpos
  have hlR : (0 : ℝ) < l := by exact_mod_cast hk.trans hkl
  -- Take the `(k l)`-th root of `S_l^k ≤ S_k^l`.
  have hroot := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / ((k : ℝ) * l))
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hl₀.le,
    ← Real.rpow_mul hk₀.le] at hroot
  convert hroot using 2 <;> field_simp

/-- **Maclaurin's inequalities** for nonnegative reals: if every element of `s` is nonnegative,
then the elementary symmetric means `S_j = σ_j(s) / binom(card s, j)` satisfy
`S_l^{1/l} ≤ S_k^{1/k}` for `1 ≤ k ≤ l`. At `k = 1` and `l = card s` this is the inequality of
arithmetic and geometric means. -/
theorem esymm_div_choose_rpow_le_rpow_of_nonneg {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    (hs : ∀ a ∈ s, 0 ≤ a) :
    (s.esymm l / (card s).choose l) ^ (1 / (l : ℝ)) ≤
      (s.esymm k / (card s).choose k) ^ (1 / (k : ℝ)) := by
  have hk₀ := div_nonneg (esymm_nonneg hs k) (Nat.cast_nonneg ((card s).choose k))
  have hl₀ := div_nonneg (esymm_nonneg hs l) (Nat.cast_nonneg ((card s).choose l))
  have hlR : (0 : ℝ) < l := by exact_mod_cast hk.trans hkl
  -- Take the `(k l)`-th root of `S_l^k ≤ S_k^l`.
  have hroot := Real.rpow_le_rpow (pow_nonneg hl₀ k)
    (s.esymm_div_choose_pow_le_pow_of_nonneg hkl hs) (by positivity : 0 ≤ 1 / ((k : ℝ) * l))
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hl₀,
    ← Real.rpow_mul hk₀] at hroot
  convert hroot using 2 <;> field_simp

end Multiset
