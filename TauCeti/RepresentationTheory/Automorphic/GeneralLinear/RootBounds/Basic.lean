/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Adelic.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import Mathlib.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.Global.Adeles.PontryaginDual

/-!
# Decay of a function on `GLₙ(𝔸)` along the frequencies of root subgroups

Let `K` be a number field with adele ring `𝔸`, let `F` be a function on `GLₙ(𝔸)`, and let
`e_{ab}(t)` be the elementary matrix `1 + t E_{ab}` for `a ≠ b`. Suppose that at the point `g` the
function `F` transforms under a conjugate of this root subgroup by a character of frequency `c ∈ K`:

`F (g k e_{ab}(t) k⁻¹) = ψ(t c) F(g)` for all `t ∈ 𝔸`,

where `ψ` is a nontrivial continuous character of `𝔸 / K`. This file proves that `F(g)` is then small if `c` is
large: `‖F(g)‖ H(c)ᴺ` is at most a constant times `‖k‖ᴬ ‖g‖ᴹ`, for every `N`, with an exponent
`M` of `‖g‖` that does not depend on `N`. Here `H(c)` is the relative height of `c` and `‖g‖` the
dual-augmented height of an adelic matrix. This is the estimate behind the absolute convergence of
Fourier expansions of smooth automorphic functions along unipotent subgroups.

The hypothesis on `F` is `TauCeti.GlobalNumberFields.HasRootBounds F M`. It collects what the
argument uses of a smooth function of uniform moderate growth: a bound for `F`, bounds for its
iterated differences along the root subgroups at the infinite places, and its invariance under small
elements of the root subgroups at the finite places. It involves no derivatives, and so makes sense
for functions, such as Whittaker coefficients, obtained from a smooth function by integration.

The proof separates the places, and writes `ψ` as the standard character scaled by some `a₀ ∈ Kˣ`.
At an infinite place `w` there is `t` of norm at most `|a₀ c|_w⁻¹` with `ψ(t c) = -1`, so the
alternating `N`-th difference of `F` in the direction `t` is `2ᴺ F(g)`, and its bound gives the
decay in `|a₀ c|_w`. At the finite places the invariance forces `ψ(t c) = 1` for
all `t` in an ideal, which bounds the denominator of `c`.

## Main definitions

* `TauCeti.GlobalNumberFields.HasRootBounds`: the bounds along root subgroups.

## Main results

* `TauCeti.GlobalNumberFields.HasRootBounds.exists_norm_mul_pow_le`: the decay in the absolute value
  of `c` at every infinite place.
* `TauCeti.GlobalNumberFields.HasRootBounds.exists_mulHeight₁_le`: a bound for the height of `c` in
  terms of its infinite absolute values.
* `TauCeti.GlobalNumberFields.HasRootBounds.exists_norm_mul_mulHeight₁_pow_le`: the decay in the
  height of `c`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4, §1.
* C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge Tracts
  in Mathematics 113 (1995), §I.2.10, for the same argument with derivatives.
-/

public section

open Height IsDedekindDomain Matrix Matrix.GeneralLinearGroup NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bounds along root subgroups** for a function `F` on `GLₙ(𝔸)`, with exponent `M`. For all
`a ≠ b`, all `g, k ∈ GLₙ(𝔸)` and `u(t) = k e_{ab}(t) k⁻¹`:

* `F(g)` is bounded by a multiple of `‖g‖ᴹ`;
* if `t` is supported at the infinite places, with all components of norm at most `r ≤ 1`, then the
  alternating `N`-th difference `∑ⱼ (-1)ʲ (N choose j) F(g u(t)ʲ)` is bounded by a multiple of
  `rᴺ ‖k‖ᴬ ‖g‖ᴹ`, where the constant and `A` may depend on `N`, but `M` does not;
* `F(g u(t)) = F(g)` if `t` is supported at the finite places and lies there in `d D² Ô`, where
  `d ∈ Kˣ` depends only on `F`, and `D` is any common denominator of the entries of `k` and `k⁻¹`.

Smooth functions of uniform moderate growth have this property. -/
structure HasRootBounds (F : GL ι 𝔸[K] → ℂ) (M : ℕ) : Prop where
  /-- `F` is bounded by a multiple of `‖g‖ᴹ`. -/
  exists_norm_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖F g‖ ≤ C * dualAugmentedHeight g ^ M
  /-- The iterated differences of `F` along root subgroups at the infinite places are small. -/
  exists_norm_sum_le : ∀ N : ℕ, ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧
    ∀ (g k : GL ι 𝔸[K]) {a b : ι} (hab : a ≠ b) (t : 𝔸[K]) (r : ℝ), t.2 = 0 → r ≤ 1 →
      (∀ w, ‖t.1 w‖ ≤ r) →
      ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j *
          F (g * (k * transvectionUnit hab t * k⁻¹) ^ j)‖ ≤
        C * r ^ N * dualAugmentedHeight k ^ A * dualAugmentedHeight g ^ M
  /-- `F` is invariant under small elements of the root subgroups at the finite places. -/
  exists_apply_mul_eq : ∃ d : K, d ≠ 0 ∧
    ∀ (g k : GL ι 𝔸[K]) {a b : ι} (hab : a ≠ b) (D : ℕ),
      (∀ s, (D : 𝔸ᶠ[K]) * (k.entriesAndInv s).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K) →
      ∀ t : 𝔸[K], t.1 = 0 → (∃ u ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K,
        t.2 = algebraMap K 𝔸ᶠ[K] (d * D ^ 2) * u) →
      F (g * (k * transvectionUnit hab t * k⁻¹)) = F g

variable {F : GL ι 𝔸[K] → ℂ} {M : ℕ} {ψ : AddChar 𝔸[K] Circle}

/-- A function transforming by a character under a conjugate of a root subgroup, evaluated at the
powers of an element of that subgroup. -/
private theorem apply_mul_conj_pow {g k : GL ι 𝔸[K]} {a b : ι} {hab : a ≠ b} {c : 𝔸[K]}
    (hF : ∀ t, F (g * (k * transvectionUnit hab t * k⁻¹)) = ψ (t * c) * F g) (t : 𝔸[K]) (j : ℕ) :
    F (g * (k * transvectionUnit hab t * k⁻¹) ^ j) = (ψ (t * c) : ℂ) ^ j * F g := by
  rw [conj_pow, transvectionUnit_pow, hF, mul_assoc, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
    Circle.coe_pow]

/-- **Decay at the infinite places.** Let `F` have root bounds with exponent `M`, and let `ψ` be the
standard character of `𝔸` scaled by `a₀ ∈ K`. If `F` transforms at `g` under `k e_{ab}(t) k⁻¹` by
`ψ(t c)`, with `c ∈ K`, then `‖F(g)‖` decays faster than any power of `|a₀ c|_w` at every infinite
place `w`, up to powers of the heights of `k` and `g`. -/
theorem HasRootBounds.exists_norm_mul_pow_le (hF : HasRootBounds F M) {a₀ : K}
    (hψ : ψ = (adeleAddChar K).mulShift (algebraMap K 𝔸[K] a₀)) (N : ℕ) :
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ (g k : GL ι 𝔸[K]) {a b : ι} (hab : a ≠ b) (c : K),
      (∀ t, F (g * (k * transvectionUnit hab t * k⁻¹)) = ψ (t * algebraMap K 𝔸[K] c) * F g) →
      ∀ w : InfinitePlace K, ‖F g‖ * max 1 (w (a₀ * c)) ^ N ≤
        C * dualAugmentedHeight k ^ A * dualAugmentedHeight g ^ M := by
  obtain ⟨C₀, hC₀, h₀⟩ := hF.exists_norm_le
  obtain ⟨C, A, hC, hN⟩ := hF.exists_norm_sum_le N
  refine ⟨C₀ + C, A, add_nonneg hC₀ hC, fun g k a b hab c hlaw w ↦ ?_⟩
  have hk := one_le_dualAugmentedHeight k
  have hg := (dualAugmentedHeight_pos g).le
  rcases le_or_gt (w (a₀ * c)) 1 with hw | hw
  · rw [max_eq_left hw, one_pow, mul_one]
    refine (h₀ g).trans ?_
    gcongr
    exact (le_add_of_nonneg_right hC).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk))
  · -- choose `t` with `ψ(t c) = -1`; then the alternating difference is `2 ^ N * F g`
    have hc : a₀ * c ≠ 0 := InfinitePlace.pos_iff.1 (one_pos.trans hw)
    obtain ⟨t, ht2, ht1, ht⟩ := exists_adeleAddChar_mulShift_eq_neg_one hψ hc w
    have hsum : ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j *
        F (g * (k * transvectionUnit hab t * k⁻¹) ^ j) = 2 ^ N * F g := by
      have h2 : ∑ j ∈ Finset.range (N + 1), (N.choose j : ℂ) = 2 ^ N := by
        exact_mod_cast Nat.sum_range_choose N
      rw [← h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by simp [← mul_pow]
      rw [apply_mul_conj_pow hlaw, ht, Circle.coe_neg, Circle.coe_one]
      linear_combination (N.choose j * F g) * h1
    have h := hN g k hab t _ ht2 (inv_le_one_of_one_le₀ hw.le) ht1
    rw [hsum, norm_mul, norm_pow, Complex.norm_ofNat, inv_pow] at h
    have _ : 0 < w (a₀ * c) := one_pos.trans hw
    rw [max_eq_right hw.le]
    calc ‖F g‖ * w (a₀ * c) ^ N ≤ 2 ^ N * ‖F g‖ * w (a₀ * c) ^ N := by
          gcongr
          exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
      _ ≤ C * (w (a₀ * c) ^ N)⁻¹ * dualAugmentedHeight k ^ A * dualAugmentedHeight g ^ M *
          w (a₀ * c) ^ N := by gcongr
      _ = C * dualAugmentedHeight k ^ A * dualAugmentedHeight g ^ M := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC₀

/-- **The denominator of a frequency.** Let `F` have root bounds, and let `ψ` be the standard
character of `𝔸` scaled by `a₀ ∈ Kˣ`. If `F` transforms at `g` under `k e_{ab}(t) k⁻¹` by `ψ(t c)`,
with `c ∈ K`, and `F(g) ≠ 0`, then the height of `c` is bounded in terms of the height of `k` and of
a bound `B` for the infinite absolute values of `a₀ c`. -/
theorem HasRootBounds.exists_mulHeight₁_le (hF : HasRootBounds F M) {a₀ : K} (ha₀ : a₀ ≠ 0)
    (hψ : ψ = (adeleAddChar K).mulShift (algebraMap K 𝔸[K] a₀)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g k : GL ι 𝔸[K]) {a b : ι} (hab : a ≠ b) (c : K), F g ≠ 0 →
      (∀ t, F (g * (k * transvectionUnit hab t * k⁻¹)) = ψ (t * algebraMap K 𝔸[K] c) * F g) →
      ∀ B, 1 ≤ B → (∀ w : InfinitePlace K, w (a₀ * c) ≤ B) → mulHeight₁ c ≤
        C * dualAugmentedHeight k ^ (4 * Module.finrank ℚ K) * B ^ Module.finrank ℚ K := by
  obtain ⟨d, hd, hlev⟩ := hF.exists_apply_mul_eq
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))
  have hm0' : (m : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hm0
  set e := Module.finrank ℚ K
  obtain ⟨C₀, hC₀⟩ := Finite.bddAbove_range fun w : InfinitePlace K ↦ w (m * d)
  set C₁ : ℝ := max 1 C₀
  have hC₁ (w : InfinitePlace K) : w (m * d) ≤ C₁ := (hC₀ ⟨w, rfl⟩).trans (le_max_right _ _)
  have hC₁1 : 1 ≤ C₁ := le_max_left _ _
  refine ⟨mulHeight₁ (m * (a₀ * d)) * C₁ ^ e, one_le_mul_of_one_le_of_one_le (one_le_mulHeight₁ _)
    (one_le_pow₀ hC₁1), fun g k a b hab c h0 hlaw B hB hcB ↦ ?_⟩
  -- a common denominator `D` of the entries of `k` and `k⁻¹` at the finite places
  obtain ⟨D, hD0, hDle, hD⟩ := exists_nat_le_adelicTupleHeight k.entriesAndInv
  rw [← dualAugmentedHeight_def] at hDle
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hD0
  have : NeZero D := ⟨hD0⟩
  -- the invariance of `F` makes a multiple of `c` integral
  have hint : IsIntegral ℤ (m * (a₀ * (d * D ^ 2) * c)) :=
    isIntegral_mul_of_forall_adeleAddChar_mulShift_eq_one hψ hm fun t ht1 ht2 ↦ by
      have h := hlaw t
      rw [hlev g k hab D hD t ht1 ht2] at h
      exact Circle.ext (by simpa [h0] using h.symm)
  have hy := mulHeight₁_le_pow_finrank_of_isIntegral hint (c := C₁ * D ^ 2 * B)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₁1 (one_le_pow₀ hD1)) hB)
    fun w ↦ by
      have hwD : w (D : K) = D := by
        rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      rw [show (m : K) * (a₀ * (d * D ^ 2) * c) = m * d * D ^ 2 * (a₀ * c) by ring, map_mul,
        map_mul, map_pow, hwD]
      gcongr
      exacts [hC₁ w, hcB w]
  have hcy : c = m * (a₀ * (d * D ^ 2) * c) * ((m * (a₀ * d))⁻¹ * ((D : K) ^ 2)⁻¹) := by
    have : (D : K) ≠ 0 := NeZero.ne _
    field_simp
  calc mulHeight₁ c ≤ mulHeight₁ (m * (a₀ * (d * D ^ 2) * c)) *
        (mulHeight₁ (m * (a₀ * d)) * mulHeight₁ (D : K) ^ 2) := by
        conv_lhs => rw [hcy]
        refine (mulHeight₁_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (mulHeight₁_nonneg _))
        refine (mulHeight₁_mul_le _ _).trans_eq ?_
        rw [mulHeight₁_inv, mulHeight₁_inv, mulHeight₁_pow]
    _ ≤ (C₁ * D ^ 2 * B) ^ e * (mulHeight₁ (m * (a₀ * d)) * (D ^ e) ^ 2) := by
        rw [mulHeight₁_natCast]
        gcongr
    _ = mulHeight₁ (m * (a₀ * d)) * C₁ ^ e * D ^ (4 * e) * B ^ e := by ring
    _ ≤ _ := by gcongr

/-- **Decay in the height of a frequency.** Let `F` have root bounds with exponent `M`, and let `ψ`
be a nontrivial continuous character of `𝔸` trivial on `K`. If `F` transforms at `g` under
`k e_{ab}(t) k⁻¹` by `ψ(t c)`, with `c ∈ K`, then `‖F(g)‖ H(c)ᴺ` is at most a constant times
`‖k‖ᴬ ‖g‖ᴹ`. The constant and `A` depend only on `F`, `ψ` and `N`. -/
theorem HasRootBounds.exists_norm_mul_mulHeight₁_pow_le (hF : HasRootBounds F M)
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (N : ℕ) :
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ (g k : GL ι 𝔸[K]) {a b : ι} (hab : a ≠ b) (c : K),
      (∀ t, F (g * (k * transvectionUnit hab t * k⁻¹)) = ψ (t * algebraMap K 𝔸[K] c) * F g) →
      ‖F g‖ * mulHeight₁ c ^ N ≤ C * dualAugmentedHeight k ^ A * dualAugmentedHeight g ^ M := by
  obtain ⟨a₀, ha₀, hψa⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hψ h1 hK
  set e := Module.finrank ℚ K
  obtain ⟨C₂, hC₂, h₂⟩ := hF.exists_mulHeight₁_le ha₀ hψa
  obtain ⟨C, A, hC, h₁⟩ := hF.exists_norm_mul_pow_le hψa (e * N)
  refine ⟨C₂ ^ N * C, 4 * e * N + A, by positivity, fun g k a b hab c hlaw ↦ ?_⟩
  have hk := (dualAugmentedHeight_pos k).le
  have hg := (dualAugmentedHeight_pos g).le
  rcases eq_or_ne (F g) 0 with h0 | h0
  · rw [h0, norm_zero, zero_mul]
    positivity
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : InfinitePlace K ↦ w (a₀ * c)
  calc ‖F g‖ * mulHeight₁ c ^ N
      ≤ ‖F g‖ * (C₂ * dualAugmentedHeight k ^ (4 * e) * max 1 (w (a₀ * c)) ^ e) ^ N := by
        gcongr
        exact h₂ g k hab c h0 hlaw _ (le_max_left _ _) fun w' ↦ (hw w').trans (le_max_right _ _)
    _ = C₂ ^ N * dualAugmentedHeight k ^ (4 * e * N) * (‖F g‖ * max 1 (w (a₀ * c)) ^ (e * N)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        ring
    _ ≤ C₂ ^ N * dualAugmentedHeight k ^ (4 * e * N) *
        (C * dualAugmentedHeight k ^ A * dualAugmentedHeight g ^ M) :=
        mul_le_mul_of_nonneg_left (h₁ g k hab c hlaw w) (by positivity)
    _ = _ := by ring

end TauCeti.GlobalNumberFields
