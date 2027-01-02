/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.Additive.GowersNorm.DiscreteCube
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The `U²` Gowers norm on finite abelian groups

This file defines the multiplicative derivative `TauCeti.mulDeriv`, the Gowers inner product
`TauCeti.MeasureTheory.gowersInner`, and the Gowers `U^k` uniformity norm
`TauCeti.MeasureTheory.gowersNorm`, and develops the Fourier analysis of `U²` on a finite abelian
group `G` with the uniform probability measure `ProbabilityTheory.uniformOn Set.univ`.

For `f : G → ℂ` and `ψ : AddChar G ℂ`, the autocorrelation `h ↦ 𝔼 x, mulDeriv f h x` has
normalized Fourier coefficient `‖f̂(-ψ)‖²` (`TauCeti.expect_expect_mulDeriv_mul_conj`). Combining
the finite-group inductive formula `‖f‖_{U²}⁴ = 𝔼 h, ‖𝔼 x, mulDeriv f h x‖²` with Parseval's
identity `∑ ψ, ‖f̂ ψ‖² = 𝔼 x, ‖f x‖²` (`TauCeti.sum_norm_expect_mul_conj_sq`) yields the exact
`ℓ⁴` Fourier identity (`TauCeti.MeasureTheory.gowersNorm_two_pow_four_finite`):

`gowersNorm μ 2 f ^ 4 = ∑ ψ : AddChar G ℂ, ‖𝔼 x : G, f x * conj (ψ x)‖ ^ 4`.

From this identity we deduce:
* the converse bound `‖f̂ ψ‖ ≤ gowersNorm μ 2 f` and the `U²` inverse theorem
  (`exists_gowersNorm_two_sq_le`, `exists_gowersNorm_two_sq_le_of_expect_norm_sq_le_one`,
  `exists_gowersNorm_two_sq_le_of_norm_le_one`,
  `exists_sq_le_norm_expect_mul_conj_of_le_gowersNorm_two`);
* nesting `gowersNorm μ k f ≤ gowersNorm μ (k + 1) f` for `1 ≤ k`, definiteness
  `gowersNorm μ k f = 0 ↔ f = 0` for `2 ≤ k`, and the derivative Fourier bound
  `(𝔼 h, ‖𝔼 x, mulDeriv f h x * conj (ψ h x)‖) ^ 2 ^ k ≤ gowersNorm μ (k + 1) f ^ 2 ^ (k + 1)`
  for `2 ≤ k` (`expect_norm_expect_mulDeriv_mul_conj_pow_le`);
* character modulation invariance, values on characters and constants, the additive-energy formula
  `gowersNorm μ 2 ((A : Set G).indicator 1) ^ 4 = Finset.addEnergy A A / |G|³`
  (`gowersNorm_uniformOn_two_indicator_pow_four`), and the quadratic phase `TauCeti.quadPhase n`
  on `ZMod n` for odd `n`, satisfying `‖q̂ ψ‖ = 1 / √n` for every `ψ`, `‖q‖_{U²}⁴ = 1 / n`, and
  `‖q‖_{U³} = 1`, which separates `U²` from `U³` and witnesses sharpness of the `δ²` inverse bound.

## References

* W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11 (2001) 465–588.
* B. Green and T. Tao, *An inverse theorem for the Gowers `U³(G)` norm*, Proc. Edinb. Math. Soc.
  51 (2008) 73–153, Section 2 (identity (2.4) and Proposition 2.2).
* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B.
-/

public section

open MeasureTheory ProbabilityTheory Finset ComplexConjugate TauCeti.DiscreteCube
open scoped BigOperators

namespace TauCeti

/-! ### Multiplicative derivatives and finite-group Fourier identities -/

/-- The multiplicative derivative `Δ_h f x = f x * conj (f (x + h))`. -/
def mulDeriv {G : Type*} [Add G] (f : G → ℂ) (h : G) : G → ℂ :=
  fun x ↦ f x * conj (f (x + h))

@[simp]
theorem mulDeriv_apply {G : Type*} [Add G] (f : G → ℂ) (h x : G) :
    mulDeriv f h x = f x * conj (f (x + h)) := by
  rfl

@[simp]
theorem mulDeriv_const {G : Type*} [Add G] (c : ℂ) (h : G) :
    mulDeriv (fun _ : G ↦ c) h = fun _ ↦ ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  funext x
  simp [mulDeriv_apply, Complex.mul_conj']

section FiniteFourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Orthogonality of complex additive characters in normalized expectation:
`𝔼 x, ψ₀ x * conj (ψ x)` is `1` if `ψ = ψ₀` and `0` otherwise. -/
theorem expect_addChar_mul_conj [DecidableEq (AddChar G ℂ)] (ψ₀ ψ : AddChar G ℂ) :
    𝔼 x : G, ψ₀ x * conj (ψ x) = if ψ = ψ₀ then 1 else 0 := by
  have h (x : G) : ψ₀ x * conj (ψ x) = (ψ₀ - ψ) x := by
    rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply, AddChar.map_neg_eq_conj]
  simp_rw [h, AddChar.expect_eq_ite, sub_eq_zero, eq_comm]

/-- **Parseval's identity** on a finite abelian group: the sum of squared moduli of normalized
Fourier coefficients equals the mean square of the function. -/
theorem sum_norm_expect_mul_conj_sq (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖𝔼 x : G, f x * conj (ψ x)‖ ^ 2 = 𝔼 x : G, ‖f x‖ ^ 2 := by
  classical
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_sum, ← Complex.coe_algebraMap, map_expect (algebraMap ℝ ℂ)]
  simp only [Complex.coe_algebraMap]
  have hterm (ψ : AddChar G ℂ) :
      ((‖𝔼 x : G, f x * conj (ψ x)‖ ^ 2 : ℝ) : ℂ) =
        𝔼 x : G, 𝔼 y : G, f x * conj (f y) * ψ (y - x) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_expect, Fintype.expect_mul_expect]
    refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
    rw [map_mul, Complex.conj_conj, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj]
    ring
  simp_rw [hterm, ← Finset.expect_sum_comm, ← Finset.mul_sum, AddChar.sum_apply_eq_ite,
    sub_eq_zero]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_div_cancel_right₀ _ hcard, Complex.mul_conj', Complex.ofReal_pow]

/-- **Autocorrelation Fourier identity**: the normalized Fourier coefficient at `ψ` of the
autocorrelation `h ↦ 𝔼 x, mulDeriv f h x` equals `‖f̂(-ψ)‖²`. -/
theorem expect_expect_mulDeriv_mul_conj (f : G → ℂ) (ψ : AddChar G ℂ) :
    𝔼 h : G, (𝔼 x : G, mulDeriv f h x) * conj (ψ h) =
      ((‖𝔼 x : G, f x * conj ((-ψ) x)‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [Finset.expect_mul]
  rw [Finset.expect_comm]
  have hshift (x : G) :
      𝔼 h : G, mulDeriv f h x * conj (ψ h) =
        𝔼 y : G, (f x * conj ((-ψ) x)) * conj (f y * conj ((-ψ) y)) := by
    refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun h ↦ ?_
    simp only [Equiv.coe_addLeft, mulDeriv_apply, map_mul, Complex.conj_conj, AddChar.neg_apply,
      AddChar.map_neg_eq_conj, AddChar.map_add_eq_mul]
    have hunit : conj (ψ x) * ψ x = 1 := by
      rw [mul_comm, Complex.mul_conj', AddChar.norm_apply, Complex.ofReal_one, one_pow]
    calc f x * conj (f (x + h)) * conj (ψ h)
        = f x * conj (f (x + h)) * conj (ψ h) * (conj (ψ x) * ψ x) := by rw [hunit, mul_one]
      _ = f x * ψ x * (conj (f (x + h)) * (conj (ψ x) * conj (ψ h))) := by ring
  simp_rw [hshift, ← Fintype.expect_mul_expect, ← map_expect, Complex.mul_conj',
    Complex.ofReal_pow]

/-- A finite-type Jensen inequality for nonnegative real powers: `(𝔼 x, a x) ^ n ≤ 𝔼 x, a x ^ n`.
-/
private theorem pow_expect_le_expect_pow {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    (𝔼 i : ι, a i) ^ n ≤ 𝔼 i : ι, a i ^ n := by
  have hw : ∀ i ∈ (univ : Finset ι), (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw1 : ∑ _i ∈ (univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have h := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) a
    hw hw1 (fun i _ ↦ ha i) n
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum] using h

end FiniteFourier

end TauCeti

namespace TauCeti.MeasureTheory

section Defs

variable {G : Type*} [AddCommMonoid G] [MeasurableSpace G]

/-- The **Gowers inner product** of a family `f` indexed by the vertices of the discrete cube
`Fin k → Bool`: the integral, over `(x, h)` drawn from `μ ⊗ μ^k`, of
`∏ ω, conjPow ω (f ω (x + shift ω h))`. -/
noncomputable def gowersInner (μ : Measure G) (k : ℕ) (f : (Fin k → Bool) → G → ℂ) : ℂ :=
  ∫ p : G × (Fin k → G), ∏ ω, conjPow ω (f ω (p.fst + shift ω p.snd))
    ∂(μ.prod (Measure.pi fun _ ↦ μ))

/-- The **Gowers `U^k` uniformity norm** of `f : G → ℂ`: the `2 ^ k`-th root of the real part of
the Gowers inner product of the constant family `fun _ ↦ f`. -/
noncomputable def gowersNorm (μ : Measure G) (k : ℕ) (f : G → ℂ) : ℝ :=
  (gowersInner μ k fun _ ↦ f).re ^ ((2 ^ k : ℝ)⁻¹)

theorem gowersInner_def (μ : Measure G) (k : ℕ) (f : (Fin k → Bool) → G → ℂ) :
    gowersInner μ k f = ∫ p : G × (Fin k → G), ∏ ω, conjPow ω (f ω (p.fst + shift ω p.snd))
      ∂(μ.prod (Measure.pi fun _ ↦ μ)) := by
  rfl

theorem gowersNorm_def (μ : Measure G) (k : ℕ) (f : G → ℂ) :
    gowersNorm μ k f = (gowersInner μ k fun _ ↦ f).re ^ ((2 ^ k : ℝ)⁻¹) := by
  rfl

end Defs

section FiniteBasics

/-- In dimension `1`, the cube product at `(x, h)` is `f x * conj (f (x + h 0))`. -/
private theorem prod_conjPow_shift_fin_one {G : Type*} [AddCommMonoid G] (f : G → ℂ) (x : G)
    (h : Fin 1 → G) :
    ∏ ω : Fin 1 → Bool, conjPow ω (f (x + shift ω h)) = f x * conj (f (x + h 0)) := by
  rw [DiscreteCube.prod_cons, Fintype.prod_subsingleton _ (0 : Fin 0 → Bool),
    Fintype.prod_subsingleton _ (0 : Fin 0 → Bool)]
  have hcons : h = Fin.cons (h 0) (fun i : Fin 0 ↦ Fin.elim0 i) := by
    ext i; rw [Fin.fin_one_eq_zero i, Fin.cons_zero]
  rw [hcons, conjPow_cons, conjPow_cons, shift_cons, shift_cons]
  simp only [Bool.false_eq_true, ↓reduceIte, conjPow_zero, shift_zero, add_zero, Fin.cons_zero]

/-- Splitting the cube product along the first direction turns a `(k + 1)`-cube product of `f` into
a `k`-cube product of the multiplicative derivative `mulDeriv f h₀`. -/
private theorem prod_conjPow_shift_cons {G : Type*} [AddCommMonoid G] {k : ℕ} (f : G → ℂ)
    (x h₀ : G) (h : Fin k → G) :
    ∏ ω : Fin (k + 1) → Bool, conjPow ω (f (x + shift ω (Fin.cons h₀ h))) =
      ∏ ω : Fin k → Bool, conjPow ω (TauCeti.mulDeriv f h₀ (x + shift ω h)) := by
  rw [DiscreteCube.prod_cons, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ ↦ ?_
  rw [conjPow_cons, conjPow_cons, shift_cons, shift_cons]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, TauCeti.mulDeriv_apply, map_mul,
    conjPow_conj]
  congr 3
  rw [← add_assoc, add_right_comm]

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- On a finite abelian group with the uniform probability measure, the Gowers inner product is
the iterated average over base points `x` and step tuples `h : Fin k → G`. -/
theorem gowersInner_uniformOn_eq_expect [Fintype G] (k : ℕ) (f : (Fin k → Bool) → G → ℂ) :
    gowersInner (uniformOn (Set.univ : Set G)) k f =
      𝔼 x : G, 𝔼 h : Fin k → G, ∏ ω, conjPow ω (f ω (x + shift ω h)) := by
  rw [gowersInner_def, ← TauCeti.Probability.uniformOn_univ_pi,
    ← TauCeti.Probability.uniformOn_univ_prod,
    TauCeti.Probability.integral_uniformOn_univ_eq_expect, ← Finset.univ_product_univ,
    Finset.expect_product]

/-- In dimension `1`, the Gowers inner product of a constant family on a finite abelian group is
the squared modulus of the mean of `f`. -/
theorem gowersInner_uniformOn_one [Fintype G] (f : G → ℂ) :
    gowersInner (uniformOn (Set.univ : Set G)) 1 (fun _ ↦ f) = ((‖𝔼 x : G, f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [gowersInner_uniformOn_eq_expect]
  have hinner (x : G) :
      (𝔼 h : Fin 1 → G, ∏ ω : Fin 1 → Bool, conjPow ω (f (x + shift ω h))) =
        𝔼 y : G, f x * conj (f y) := by
    calc (𝔼 h : Fin 1 → G, ∏ ω : Fin 1 → Bool, conjPow ω (f (x + shift ω h)))
        = 𝔼 h : Fin 1 → G, f x * conj (f (x + h 0)) :=
          Finset.expect_congr rfl fun h _ ↦ prod_conjPow_shift_fin_one f x h
      _ = 𝔼 h₀ : G, f x * conj (f (x + h₀)) :=
          Fintype.expect_equiv (Equiv.funUnique (Fin 1) G) _ _ fun _ ↦ rfl
      _ = 𝔼 y : G, f x * conj (f y) :=
          Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
  simp_rw [hinner, ← Fintype.expect_mul_expect, ← map_expect, Complex.mul_conj',
    Complex.ofReal_pow]

/-- **Inductive formula for the Gowers inner product** on a finite abelian group: the `(k + 1)`-cube
average of `f` is the average over `h` of the `k`-cube average of `mulDeriv f h`. -/
theorem gowersInner_uniformOn_succ [Fintype G] (k : ℕ) (f : G → ℂ) :
    gowersInner (uniformOn (Set.univ : Set G)) (k + 1) (fun _ ↦ f) =
      𝔼 h : G, gowersInner (uniformOn (Set.univ : Set G)) k (fun _ ↦ TauCeti.mulDeriv f h) := by
  simp_rw [gowersInner_uniformOn_eq_expect]
  have hsplit (x : G) :
      (𝔼 h : Fin (k + 1) → G, ∏ ω, conjPow ω (f (x + shift ω h))) =
        𝔼 h₀ : G, 𝔼 h' : Fin k → G,
          ∏ ω : Fin k → Bool, conjPow ω (TauCeti.mulDeriv f h₀ (x + shift ω h')) := by
    rw [← Finset.expect_product', Finset.univ_product_univ]
    refine Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (k + 1) ↦ G)).symm _ _ fun h ↦ ?_
    have hcons : h = Fin.cons (h 0) (Fin.tail h) := (Fin.cons_self_tail h).symm
    conv_lhs => rw [hcons]
    exact prod_conjPow_shift_cons f x (h 0) (Fin.tail h)
  simp_rw [hsplit]
  exact Finset.expect_comm _ _ _

/-- In positive dimension on a finite abelian group, the Gowers inner product of a constant family
is a nonnegative real number cast to `ℂ`. -/
private theorem exists_nonneg_gowersInner_uniformOn [Finite G] {k : ℕ} (hk : k ≠ 0) (f : G → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ gowersInner (uniformOn (Set.univ : Set G)) k (fun _ ↦ f) = r := by
  cases nonempty_fintype G
  induction k generalizing f with
  | zero => exact absurd rfl hk
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨‖𝔼 x : G, f x‖ ^ 2, sq_nonneg _, gowersInner_uniformOn_one f⟩
    · choose r hr hreq using fun h : G ↦ ih hk0 (TauCeti.mulDeriv f h)
      refine ⟨𝔼 h : G, r h, Finset.expect_nonneg fun h _ ↦ hr h, ?_⟩
      rw [gowersInner_uniformOn_succ, ← Complex.coe_algebraMap, map_expect (algebraMap ℝ ℂ)]
      exact Finset.expect_congr rfl fun h _ ↦ hreq h

/-- In positive dimension on a finite abelian group, the Gowers inner product of a constant family
has nonnegative real part. -/
theorem re_gowersInner_uniformOn_nonneg [Finite G] {k : ℕ} (hk : k ≠ 0) (f : G → ℂ) :
    0 ≤ (gowersInner (uniformOn (Set.univ : Set G)) k fun _ ↦ f).re := by
  obtain ⟨r, hr, h⟩ := exists_nonneg_gowersInner_uniformOn hk f
  rwa [h, Complex.ofReal_re]

/-- In positive dimension on a finite abelian group, the Gowers inner product of a constant family
is real. -/
theorem im_gowersInner_uniformOn [Finite G] {k : ℕ} (hk : k ≠ 0) (f : G → ℂ) :
    (gowersInner (uniformOn (Set.univ : Set G)) k fun _ ↦ f).im = 0 := by
  obtain ⟨r, -, h⟩ := exists_nonneg_gowersInner_uniformOn hk f
  rw [h, Complex.ofReal_im]

/-- In positive dimension on a finite abelian group, the Gowers norm is nonnegative. -/
theorem gowersNorm_uniformOn_nonneg [Finite G] {k : ℕ} (hk : k ≠ 0) (f : G → ℂ) :
    0 ≤ gowersNorm (uniformOn (Set.univ : Set G)) k f :=
  Real.rpow_nonneg (re_gowersInner_uniformOn_nonneg hk f) _

/-- The `2 ^ k`-th power of the Gowers norm on a finite abelian group is the real part of the
Gowers inner product. -/
theorem gowersNorm_uniformOn_pow [Finite G] (k : ℕ) (f : G → ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) k f ^ 2 ^ k =
      (gowersInner (uniformOn (Set.univ : Set G)) k fun _ ↦ f).re := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [gowersNorm]
  rw [gowersNorm, ← Real.rpow_mul_natCast (re_gowersInner_uniformOn_nonneg hk f)]
  simp

/-- In positive dimension on a finite abelian group, the `2 ^ k`-th power of the Gowers norm is
the Gowers inner product itself. -/
theorem ofReal_gowersNorm_uniformOn_pow [Finite G] {k : ℕ} (hk : k ≠ 0) (f : G → ℂ) :
    ((gowersNorm (uniformOn (Set.univ : Set G)) k f ^ 2 ^ k : ℝ) : ℂ) =
      gowersInner (uniformOn (Set.univ : Set G)) k fun _ ↦ f := by
  rw [gowersNorm_uniformOn_pow, Complex.ext_iff]
  simp [im_gowersInner_uniformOn hk f]

/-- In dimension `1`, the Gowers norm on a finite abelian group is `‖𝔼 x, f x‖`. -/
theorem gowersNorm_uniformOn_one [Fintype G] (f : G → ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) 1 f = ‖𝔼 x : G, f x‖ := by
  rw [gowersNorm, gowersInner_uniformOn_one, Complex.ofReal_re,
    show ((2 : ℝ) ^ 1)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (norm_nonneg _) two_ne_zero

/-- **Inductive formula for Gowers norms on finite abelian groups**:
`‖f‖_{U^{k+1}}^{2^{k+1}} = 𝔼 h, ‖Δ_h f‖_{U^k}^{2^k}`. -/
theorem gowersNorm_uniformOn_succ_pow [Fintype G] (k : ℕ) (f : G → ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) (k + 1) f ^ 2 ^ (k + 1) =
      𝔼 h : G, gowersNorm (uniformOn (Set.univ : Set G)) k (TauCeti.mulDeriv f h) ^ 2 ^ k := by
  simp_rw [gowersNorm_uniformOn_pow]
  rw [gowersInner_uniformOn_succ]
  exact map_expect (Complex.reLm.restrictScalars ℚ≥0) _ _

/-- On a finite abelian group, `‖f‖_{U²}⁴` equals the mean square of the autocorrelation
`h ↦ 𝔼 x, mulDeriv f h x`. -/
theorem gowersNorm_uniformOn_two_pow_four_eq_expect [Fintype G] (f : G → ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) 2 f ^ 4 =
      𝔼 h : G, ‖𝔼 x : G, TauCeti.mulDeriv f h x‖ ^ 2 := by
  simpa [gowersNorm_uniformOn_one] using gowersNorm_uniformOn_succ_pow 1 f

end FiniteBasics

section U2Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- **Exact `ℓ⁴` Fourier identity for the `U²` Gowers norm on a finite abelian group**
(Green–Tao 2008, identity (2.4)):
`gowersNorm μ 2 f ^ 4 = ∑ ψ : AddChar G ℂ, ‖𝔼 x, f x * conj (ψ x)‖ ^ 4`. -/
theorem gowersNorm_two_pow_four_finite (f : G → ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) 2 f ^ 4 =
      ∑ ψ : AddChar G ℂ, ‖𝔼 x : G, f x * conj (ψ x)‖ ^ 4 := by
  rw [gowersNorm_uniformOn_two_pow_four_eq_expect,
    ← TauCeti.sum_norm_expect_mul_conj_sq (fun h ↦ 𝔼 x : G, TauCeti.mulDeriv f h x)]
  simp_rw [TauCeti.expect_expect_mulDeriv_mul_conj, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), ← pow_mul]
  exact Fintype.sum_equiv (Equiv.neg (AddChar G ℂ)) _ _ fun _ ↦ rfl

/-- Every normalized Fourier coefficient is bounded above by the `U²` Gowers norm. -/
theorem norm_expect_mul_conj_le_gowersNorm_two (f : G → ℂ) (ψ : AddChar G ℂ) :
    ‖𝔼 x : G, f x * conj (ψ x)‖ ≤ gowersNorm (uniformOn (Set.univ : Set G)) 2 f := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0)
    (gowersNorm_uniformOn_nonneg (by norm_num) f) ?_
  rw [gowersNorm_two_pow_four_finite]
  exact Finset.single_le_sum (f := fun χ : AddChar G ℂ ↦ ‖𝔼 x : G, f x * conj (χ x)‖ ^ 4)
    (fun _ _ ↦ by positivity) (Finset.mem_univ ψ)

/-- Converse of the `U²` inverse theorem: correlation `δ` with some character forces
`δ ≤ gowersNorm μ 2 f`. -/
theorem le_gowersNorm_two_of_exists_norm_expect_mul_conj (f : G → ℂ) {δ : ℝ}
    (h : ∃ ψ : AddChar G ℂ, δ ≤ ‖𝔼 x : G, f x * conj (ψ x)‖) :
    δ ≤ gowersNorm (uniformOn (Set.univ : Set G)) 2 f := by
  obtain ⟨ψ, hψ⟩ := h
  exact hψ.trans (norm_expect_mul_conj_le_gowersNorm_two f ψ)

/-- **`U²` inverse theorem (fourth-power form)**: some character `ψ` satisfies
`‖f‖_{U²}⁴ ≤ ‖f̂ ψ‖² · 𝔼 x, ‖f x‖²`. -/
theorem exists_gowersNorm_two_pow_four_le (f : G → ℂ) :
    ∃ ψ : AddChar G ℂ,
      gowersNorm (uniformOn (Set.univ : Set G)) 2 f ^ 4 ≤
        ‖𝔼 x : G, f x * conj (ψ x)‖ ^ 2 * 𝔼 x : G, ‖f x‖ ^ 2 := by
  have hne : (Finset.univ : Finset (AddChar G ℂ)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ψ, -, hψ⟩ := Finset.exists_max_image Finset.univ
    (fun χ : AddChar G ℂ ↦ ‖𝔼 x : G, f x * conj (χ x)‖) hne
  refine ⟨ψ, ?_⟩
  rw [gowersNorm_two_pow_four_finite, ← TauCeti.sum_norm_expect_mul_conj_sq f, Finset.mul_sum]
  refine Finset.sum_le_sum fun χ _ ↦ ?_
  have hχ : ‖𝔼 x : G, f x * conj (χ x)‖ ^ 2 ≤ ‖𝔼 x : G, f x * conj (ψ x)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hψ χ (Finset.mem_univ χ)) 2
  calc ‖𝔼 x : G, f x * conj (χ x)‖ ^ 4
      = ‖𝔼 x : G, f x * conj (χ x)‖ ^ 2 * ‖𝔼 x : G, f x * conj (χ x)‖ ^ 2 := by ring
    _ ≤ ‖𝔼 x : G, f x * conj (ψ x)‖ ^ 2 * ‖𝔼 x : G, f x * conj (χ x)‖ ^ 2 := by gcongr

/-- **`U²` inverse theorem (`L²` form)**: some character `ψ` satisfies
`‖f‖_{U²}² ≤ ‖f̂ ψ‖ · √(𝔼 x, ‖f x‖²)`. -/
theorem exists_gowersNorm_two_sq_le (f : G → ℂ) :
    ∃ ψ : AddChar G ℂ,
      gowersNorm (uniformOn (Set.univ : Set G)) 2 f ^ 2 ≤
        ‖𝔼 x : G, f x * conj (ψ x)‖ * Real.sqrt (𝔼 x : G, ‖f x‖ ^ 2) := by
  obtain ⟨ψ, hψ⟩ := exists_gowersNorm_two_pow_four_le f
  refine ⟨ψ, ?_⟩
  have hnonneg : 0 ≤ 𝔼 x : G, ‖f x‖ ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hnonneg, ← pow_mul]
  exact hψ

/-- **`U²` inverse theorem for `L²`-normalized functions**: if `𝔼 x, ‖f x‖² ≤ 1`, then some
character `ψ` satisfies `‖f‖_{U²}² ≤ ‖f̂ ψ‖`. -/
theorem exists_gowersNorm_two_sq_le_of_expect_norm_sq_le_one {f : G → ℂ}
    (hf : 𝔼 x : G, ‖f x‖ ^ 2 ≤ 1) :
    ∃ ψ : AddChar G ℂ,
      gowersNorm (uniformOn (Set.univ : Set G)) 2 f ^ 2 ≤ ‖𝔼 x : G, f x * conj (ψ x)‖ := by
  obtain ⟨ψ, hψ⟩ := exists_gowersNorm_two_sq_le f
  refine ⟨ψ, hψ.trans ?_⟩
  have hsqrt : Real.sqrt (𝔼 x : G, ‖f x‖ ^ 2) ≤ 1 := by
    calc Real.sqrt (𝔼 x : G, ‖f x‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hf
      _ = 1 := Real.sqrt_one
  simpa using mul_le_mul_of_nonneg_left hsqrt (norm_nonneg _)

/-- **`U²` inverse theorem for 1-bounded functions** (Green–Tao 2008, Proposition 2.2): if
`‖f x‖ ≤ 1` for all `x`, then some character `ψ` satisfies `‖f‖_{U²}² ≤ ‖f̂ ψ‖`. -/
theorem exists_gowersNorm_two_sq_le_of_norm_le_one {f : G → ℂ} (hf : ∀ x : G, ‖f x‖ ≤ 1) :
    ∃ ψ : AddChar G ℂ,
      gowersNorm (uniformOn (Set.univ : Set G)) 2 f ^ 2 ≤ ‖𝔼 x : G, f x * conj (ψ x)‖ := by
  refine exists_gowersNorm_two_sq_le_of_expect_norm_sq_le_one ?_
  calc 𝔼 x : G, ‖f x‖ ^ 2
      ≤ 𝔼 _x : G, (1 : ℝ) := Finset.expect_le_expect fun x _ ↦ by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    _ = 1 := Fintype.expect_one

/-- **`U²` inverse theorem (`δ²` threshold form)**: if `𝔼 x, ‖f x‖² ≤ 1` and
`0 ≤ δ ≤ gowersNorm μ 2 f`, then some character `ψ` satisfies `δ² ≤ ‖f̂ ψ‖`. -/
theorem exists_sq_le_norm_expect_mul_conj_of_le_gowersNorm_two {f : G → ℂ}
    (hf : 𝔼 x : G, ‖f x‖ ^ 2 ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ gowersNorm (uniformOn (Set.univ : Set G)) 2 f) :
    ∃ ψ : AddChar G ℂ, δ ^ 2 ≤ ‖𝔼 x : G, f x * conj (ψ x)‖ := by
  obtain ⟨ψ, hψ⟩ := exists_gowersNorm_two_sq_le_of_expect_norm_sq_le_one hf
  exact ⟨ψ, (pow_le_pow_left₀ hδ0 hδ 2).trans hψ⟩

end U2Fourier

section NestingAndDerivatives

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- **Nesting of finite-group Gowers norms**: `‖f‖_{U^k} ≤ ‖f‖_{U^{k+1}}` for every `1 ≤ k`. -/
theorem gowersNorm_uniformOn_le_succ [Finite G] {k : ℕ} (hk : 1 ≤ k) (f : G → ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) k f ≤
      gowersNorm (uniformOn (Set.univ : Set G)) (k + 1) f := by
  cases nonempty_fintype G
  induction k generalizing f with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [gowersNorm_uniformOn_one]
      simpa using norm_expect_mul_conj_le_gowersNorm_two f (0 : AddChar G ℂ)
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      refine le_of_pow_le_pow_left₀ (pow_ne_zero (k + 2) two_ne_zero)
        (gowersNorm_uniformOn_nonneg (Nat.succ_ne_zero _) f) ?_
      calc gowersNorm (uniformOn (Set.univ : Set G)) (k + 1) f ^ 2 ^ (k + 2)
          = (gowersNorm (uniformOn (Set.univ : Set G)) (k + 1) f ^ 2 ^ (k + 1)) ^ 2 := by
            rw [← pow_mul, ← pow_succ]
        _ = (𝔼 h : G, gowersNorm (uniformOn (Set.univ : Set G)) k
              (TauCeti.mulDeriv f h) ^ 2 ^ k) ^ 2 := by
            rw [gowersNorm_uniformOn_succ_pow]
        _ ≤ 𝔼 h : G, (gowersNorm (uniformOn (Set.univ : Set G)) k
              (TauCeti.mulDeriv f h) ^ 2 ^ k) ^ 2 :=
            TauCeti.pow_expect_le_expect_pow
              (fun h ↦ pow_nonneg (gowersNorm_uniformOn_nonneg hk0 _) _) 2
        _ = 𝔼 h : G, gowersNorm (uniformOn (Set.univ : Set G)) k
              (TauCeti.mulDeriv f h) ^ 2 ^ (k + 1) := by
            simp_rw [← pow_mul, ← pow_succ]
        _ ≤ 𝔼 h : G, gowersNorm (uniformOn (Set.univ : Set G)) (k + 1)
              (TauCeti.mulDeriv f h) ^ 2 ^ (k + 1) :=
            Finset.expect_le_expect fun h _ ↦
              pow_le_pow_left₀ (gowersNorm_uniformOn_nonneg hk0 _) (ih hk1 _) _
        _ = gowersNorm (uniformOn (Set.univ : Set G)) (k + 2) f ^ 2 ^ (k + 2) :=
            (gowersNorm_uniformOn_succ_pow (k + 1) f).symm

/-- Monotonicity of finite-group Gowers norms: `‖f‖_{U^k} ≤ ‖f‖_{U^m}` for `1 ≤ k ≤ m`. -/
theorem gowersNorm_uniformOn_mono [Finite G] {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (f : G → ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) k f ≤
      gowersNorm (uniformOn (Set.univ : Set G)) m f := by
  induction hkm with
  | refl => exact le_rfl
  | step hle ih => exact ih.trans (gowersNorm_uniformOn_le_succ (hk.trans hle) f)

/-- **Definiteness of finite-group Gowers norms of order at least `2`**:
`gowersNorm μ k f = 0 ↔ f = 0` for `2 ≤ k`. -/
theorem gowersNorm_uniformOn_eq_zero_iff [Finite G] {k : ℕ} (hk : 2 ≤ k) (f : G → ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) k f = 0 ↔ f = 0 := by
  cases nonempty_fintype G
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hu2 : gowersNorm (uniformOn (Set.univ : Set G)) 2 f = 0 :=
      le_antisymm ((gowersNorm_uniformOn_mono (by decide) hk f).trans_eq h)
        (gowersNorm_uniformOn_nonneg (by decide) f)
    have hsum4 : ∑ ψ : AddChar G ℂ, ‖𝔼 x : G, f x * conj (ψ x)‖ ^ 4 = 0 := by
      rw [← gowersNorm_two_pow_four_finite, hu2]; norm_num
    have hcoeff (ψ : AddChar G ℂ) : ‖𝔼 x : G, f x * conj (ψ x)‖ = 0 :=
      eq_zero_of_pow_eq_zero <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
        hsum4 ψ (Finset.mem_univ ψ)
    have hl2 : 𝔼 x : G, ‖f x‖ ^ 2 = 0 := by
      rw [← TauCeti.sum_norm_expect_mul_conj_sq]
      exact Finset.sum_eq_zero fun ψ _ ↦ by simp [hcoeff ψ]
    rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hl2
    have hsum0 : ∑ x : G, ‖f x‖ ^ 2 = 0 :=
      hl2.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    funext x
    exact norm_eq_zero.mp <| eq_zero_of_pow_eq_zero <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 x (Finset.mem_univ x)
  · subst h
    have hinner : gowersInner (uniformOn (Set.univ : Set G)) k (fun _ ↦ (0 : G → ℂ)) = 0 := by
      rw [gowersInner_uniformOn_eq_expect]
      refine Finset.expect_eq_zero fun _ _ ↦ Finset.expect_eq_zero fun _ _ ↦
        Finset.prod_eq_zero (Finset.mem_univ (0 : Fin k → Bool)) (by simp)
    rw [gowersNorm_def, hinner, Complex.zero_re, Real.zero_rpow (by positivity)]

/-- **Fourier coefficients of multiplicative derivatives**: for `k ≥ 2` and any family of
characters `ψ : G → AddChar G ℂ`,
`(𝔼 h, ‖𝔼 x, mulDeriv f h x * conj (ψ h x)‖) ^ 2 ^ k ≤ gowersNorm μ (k + 1) f ^ 2 ^ (k + 1)`. -/
theorem expect_norm_expect_mulDeriv_mul_conj_pow_le [Fintype G] {k : ℕ} (hk : 2 ≤ k)
    (f : G → ℂ) (ψ : G → AddChar G ℂ) :
    (𝔼 h : G, ‖𝔼 x : G, TauCeti.mulDeriv f h x * conj (ψ h x)‖) ^ 2 ^ k ≤
      gowersNorm (uniformOn (Set.univ : Set G)) (k + 1) f ^ 2 ^ (k + 1) := by
  calc (𝔼 h : G, ‖𝔼 x : G, TauCeti.mulDeriv f h x * conj (ψ h x)‖) ^ 2 ^ k
      ≤ 𝔼 h : G, ‖𝔼 x : G, TauCeti.mulDeriv f h x * conj (ψ h x)‖ ^ 2 ^ k :=
        TauCeti.pow_expect_le_expect_pow (fun _ ↦ norm_nonneg _) _
    _ ≤ 𝔼 h : G, gowersNorm (uniformOn (Set.univ : Set G)) k (TauCeti.mulDeriv f h) ^ 2 ^ k := by
        refine Finset.expect_le_expect fun h _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ _
        exact (norm_expect_mul_conj_le_gowersNorm_two _ (ψ h)).trans
          (gowersNorm_uniformOn_mono (by decide) hk _)
    _ = gowersNorm (uniformOn (Set.univ : Set G)) (k + 1) f ^ 2 ^ (k + 1) :=
        (gowersNorm_uniformOn_succ_pow k f).symm

end NestingAndDerivatives

section InvarianceAndChecks

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Homogeneity of the `U²` Gowers norm on a finite abelian group:
`gowersNorm μ 2 (fun x ↦ c * f x) = ‖c‖ * gowersNorm μ 2 f`. -/
theorem gowersNorm_uniformOn_two_smul [Finite G] (c : ℂ) (f : G → ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) 2 (fun x ↦ c * f x) =
      ‖c‖ * gowersNorm (uniformOn (Set.univ : Set G)) 2 f := by
  cases nonempty_fintype G
  refine (pow_left_inj₀ (gowersNorm_uniformOn_nonneg (by decide) _)
    (mul_nonneg (norm_nonneg _) (gowersNorm_uniformOn_nonneg (by decide) _))
    (by norm_num : 4 ≠ 0)).mp ?_
  rw [mul_pow, gowersNorm_two_pow_four_finite, gowersNorm_two_pow_four_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  have h : (𝔼 x : G, c * f x * conj (ψ x)) = c * 𝔼 x : G, f x * conj (ψ x) := by
    simp_rw [mul_assoc, ← Finset.mul_expect]
  rw [h, norm_mul, mul_pow]

/-- **Character modulation invariance of `U²`**: multiplying `f` by an additive character `ψ₀`
leaves `gowersNorm μ 2 f` unchanged. -/
theorem gowersNorm_uniformOn_two_mul_addChar [Finite G] (ψ₀ : AddChar G ℂ) (f : G → ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) 2 (fun x ↦ ψ₀ x * f x) =
      gowersNorm (uniformOn (Set.univ : Set G)) 2 f := by
  cases nonempty_fintype G
  refine (pow_left_inj₀ (gowersNorm_uniformOn_nonneg (by decide) _)
    (gowersNorm_uniformOn_nonneg (by decide) _) (by norm_num : 4 ≠ 0)).mp ?_
  rw [gowersNorm_two_pow_four_finite, gowersNorm_two_pow_four_finite]
  refine Fintype.sum_equiv (Equiv.subRight ψ₀) _ _ fun ψ ↦ ?_
  congr 2
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [Equiv.subRight_apply, sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply,
    AddChar.map_neg_eq_conj, map_mul, Complex.conj_conj]
  ring

/-- Constant functions have `U^k` Gowers norm equal to `‖c‖` for all `k ≥ 1`. -/
theorem gowersNorm_uniformOn_const [Finite G] {k : ℕ} (hk : 1 ≤ k) (c : ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) k (fun _ ↦ c) = ‖c‖ := by
  cases nonempty_fintype G
  induction k generalizing c with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [gowersNorm_uniformOn_one, Fintype.expect_const]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      refine (pow_left_inj₀ (gowersNorm_uniformOn_nonneg (Nat.succ_ne_zero _) _) (norm_nonneg c)
        (pow_ne_zero (k + 1) two_ne_zero)).mp ?_
      rw [gowersNorm_uniformOn_succ_pow]
      simp_rw [TauCeti.mulDeriv_const, ih hk1, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), Fintype.expect_const, ← pow_mul,
        mul_comm 2, ← pow_succ]

/-- Every additive character `ψ : AddChar G ℂ` has `U²` Gowers norm equal to `1`. -/
theorem gowersNorm_uniformOn_two_addChar [Finite G] (ψ : AddChar G ℂ) :
    gowersNorm (uniformOn (Set.univ : Set G)) 2 (fun x ↦ ψ x) = 1 := by
  have h := gowersNorm_uniformOn_two_mul_addChar ψ (fun _ ↦ (1 : ℂ))
  simpa [gowersNorm_uniformOn_const (by decide : 1 ≤ 2) (1 : ℂ)] using h

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- The count of shifted pairs `(x, y)` in `A` with common step `h`, summed over `h`, equals
Mathlib's additive energy `Finset.addEnergy A A`. -/
private theorem sum_card_filter_add_mem_sq [Fintype G] [DecidableEq G] (A : Finset G) :
    ∑ h : G, (#{x : G | x ∈ A ∧ x + h ∈ A}) ^ 2 = Finset.addEnergy A A := by
  have hsq (h : G) : (#{x : G | x ∈ A ∧ x + h ∈ A}) ^ 2 =
      #{p : G × G | p.fst ∈ A ∧ p.fst + h ∈ A ∧ p.snd ∈ A ∧ p.snd + h ∈ A} := by
    rw [sq, ← Finset.card_product]
    congr 1; ext p; simp [and_assoc]
  simp_rw [hsq]
  rw [← Finset.card_sigma, Finset.addEnergy_eq_card_filter]
  refine Finset.card_bij
    (fun q _ ↦ ((q.snd.fst, q.snd.snd + q.fst), (q.snd.snd, q.snd.fst + q.fst)))
    (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_) (fun t ht ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
    rcases hq with ⟨h1, h2, h3, h4⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨h1, h4⟩, ⟨h3, h2⟩⟩, by abel⟩
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
    have hf : q₁.fst = q₂.fst := add_left_cancel (show q₁.snd.snd + q₁.fst = _ from h3 ▸ h2)
    rcases q₁ with ⟨_, ⟨_, _⟩⟩; rcases q₂ with ⟨_, ⟨_, _⟩⟩
    simp only at hf h1 h3; subst hf h1 h3; rfl
  · simp only [Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, heq⟩
    have h1 : t.fst.fst + (t.snd.snd - t.fst.fst) = t.snd.snd := add_sub_cancel _ _
    have h2 : t.snd.fst + (t.snd.snd - t.fst.fst) = t.fst.snd := by
      rw [add_sub_assoc', ← heq, add_sub_cancel_left]
    refine ⟨⟨t.snd.snd - t.fst.fst, (t.fst.fst, t.snd.fst)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨ha1, h1.symm ▸ hb2, hb1, h2.symm ▸ ha2⟩
    · ext <;> dsimp
      · exact h2
      · exact h1

/-- **Additive-energy formula for `U²`**: for a finite subset `A` of a finite abelian group `G`,
`gowersNorm μ 2 ((A : Set G).indicator 1) ^ 4 = Finset.addEnergy A A / |G|³`. -/
theorem gowersNorm_uniformOn_two_indicator_pow_four [Fintype G] [DecidableEq G] (A : Finset G) :
    gowersNorm (uniformOn (Set.univ : Set G)) 2 ((A : Set G).indicator 1) ^ 4 =
      (Finset.addEnergy A A : ℝ) / (Fintype.card G : ℝ) ^ 3 := by
  rw [gowersNorm_uniformOn_two_pow_four_eq_expect]
  have hinner (h : G) :
      ‖𝔼 x : G, TauCeti.mulDeriv ((A : Set G).indicator 1) h x‖ ^ 2 =
        ((#{x : G | x ∈ A ∧ x + h ∈ A} : ℝ) / Fintype.card G) ^ 2 := by
    have heq : (𝔼 x : G, TauCeti.mulDeriv ((A : Set G).indicator 1) h x) =
        (((#{x : G | x ∈ A ∧ x + h ∈ A} : ℝ) / Fintype.card G : ℝ) : ℂ) := by
      rw [Fintype.expect_eq_sum_div_card]
      have hsum : ∑ x : G, TauCeti.mulDeriv ((A : Set G).indicator 1) h x =
          (#{x : G | x ∈ A ∧ x + h ∈ A} : ℂ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ A <;> by_cases hxh : x + h ∈ A <;>
          simp [TauCeti.mulDeriv_apply, Set.indicator, hx, hxh]
      rw [hsum, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp_rw [hinner, div_pow]
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div, ← pow_succ,
    ← sum_card_filter_add_mem_sq A]
  push_cast
  rfl

/-- For the indicator of `{0}` in `ZMod N`, `gowersNorm μ 2 (indicator {0} 1) ^ 4 = 1 / N³`. -/
theorem gowersNorm_uniformOn_two_indicator_zero_pow_four (N : ℕ) [NeZero N]
    [MeasurableSpace (ZMod N)] [DiscreteMeasurableSpace (ZMod N)] :
    gowersNorm (uniformOn (Set.univ : Set (ZMod N))) 2 (({0} : Set (ZMod N)).indicator 1) ^ 4 =
      1 / (N : ℝ) ^ 3 := by
  have h := gowersNorm_uniformOn_two_indicator_pow_four ({0} : Finset (ZMod N))
  have he : Finset.addEnergy ({0} : Finset (ZMod N)) {0} = 1 := by
    simp [Finset.addEnergy, Finset.filter_singleton]
  simpa [he, ZMod.card] using h

end InvarianceAndChecks

end TauCeti.MeasureTheory

namespace TauCeti

section QuadraticPhase

/-! ### Quadratic phases on `ZMod n`: separation of `U²` and `U³`, and sharpness of `δ²` -/

/-- The quadratic phase `q(x) = e(x² / n)` on `ZMod n`, defined through `AddChar.zmod`. -/
noncomputable def quadPhase (n : ℕ) [NeZero n] (x : ZMod n) : ℂ :=
  (AddChar.zmod n x x : ℂ)

@[simp]
theorem norm_quadPhase (n : ℕ) [NeZero n] (x : ZMod n) : ‖quadPhase n x‖ = 1 :=
  Circle.norm_coe _

@[simp]
theorem quadPhase_zero (n : ℕ) [NeZero n] : quadPhase n 0 = 1 := by
  simp [quadPhase]

private theorem zmod_comm {n : ℕ} [NeZero n] (x y : ZMod n) :
    AddChar.zmod n x y = AddChar.zmod n y x := by
  simp [AddChar.zmod, mul_comm]

/-- The multiplicative derivative of the quadratic phase `x ↦ e(x² / n)` is a constant of modulus
`1` times a linear additive character. -/
theorem mulDeriv_quadPhase (n : ℕ) [NeZero n] (h x : ZMod n) :
    mulDeriv (quadPhase n) h x =
      conj (quadPhase n h) * (AddChar.zmodAddEquiv (-2 * h) : AddChar (ZMod n) ℂ) x := by
  have hstep : AddChar.zmod n (x + h) (x + h) =
      AddChar.zmod n x x * AddChar.zmod n (2 * h) x * AddChar.zmod n h h := by
    rw [AddChar.zmod_add, mul_apply, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, zmod_comm x h,
      two_mul, AddChar.zmod_add, mul_apply]
    simp only [mul_assoc]
  have hunit : quadPhase n x * conj (quadPhase n x) = 1 := by
    rw [Complex.mul_conj', norm_quadPhase, Complex.ofReal_one, one_pow]
  have hlin : conj ((AddChar.zmod n (2 * h) x : Circle) : ℂ) =
      (AddChar.zmodAddEquiv (-2 * h) : AddChar (ZMod n) ℂ) x := by
    rw [show (-2 * h : ZMod n) = -(2 * h) by ring, map_neg, AddChar.neg_apply,
      AddChar.map_neg_eq_conj, AddChar.zmodAddEquiv_apply]
    rfl
  simp only [mulDeriv_apply, quadPhase]
  rw [hstep, Circle.coe_mul, Circle.coe_mul, map_mul, map_mul, hlin]
  change quadPhase n x * (conj (quadPhase n x) *
      (AddChar.zmodAddEquiv (-2 * h) : AddChar (ZMod n) ℂ) x * conj (quadPhase n h)) =
      conj (quadPhase n h) * (AddChar.zmodAddEquiv (-2 * h) : AddChar (ZMod n) ℂ) x
  rw [← mul_assoc, ← mul_assoc, hunit, one_mul, mul_comm]

/-- For odd `n`, the autocorrelation of `quadPhase n` vanishes at every nonzero step `h`. -/
theorem expect_mulDeriv_quadPhase {n : ℕ} [NeZero n] (hn : Odd n) (h : ZMod n) :
    𝔼 x : ZMod n, mulDeriv (quadPhase n) h x = if h = 0 then 1 else 0 := by
  simp_rw [mulDeriv_quadPhase, ← Finset.mul_expect, AddChar.expect_eq_ite]
  have h2unit : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hn)
  have hiff : (AddChar.zmodAddEquiv (-2 * h) : AddChar (ZMod n) ℂ) = 0 ↔ h = 0 := by
    rw [map_eq_zero_iff _ (AddChar.zmodAddEquiv (n := n)).injective, neg_mul, neg_eq_zero,
      h2unit.mul_right_eq_zero]
  by_cases h0 : h = 0
  · subst h0
    rw [mul_zero, map_zero, ite_eq_left rfl, quadPhase_zero, map_one, mul_one, ite_eq_left rfl]
  · have hne : (AddChar.zmodAddEquiv (-2 * h) : AddChar (ZMod n) ℂ) ≠ 0 := mt hiff.mp h0
    rw [ite_eq_right hne, ite_eq_right h0, mul_zero]

/-- **Gauss-sum magnitude via autocorrelation**: for odd `n`, every normalized Fourier coefficient
of `quadPhase n` has modulus `1 / √n`. -/
theorem norm_expect_quadPhase_mul_conj {n : ℕ} [NeZero n] (hn : Odd n)
    (ψ : AddChar (ZMod n) ℂ) :
    ‖𝔼 x : ZMod n, quadPhase n x * conj (ψ x)‖ = (Real.sqrt n)⁻¹ := by
  have hauto := expect_expect_mulDeriv_mul_conj (quadPhase n) (-ψ)
  rw [neg_neg, Fintype.expect_eq_sum_div_card] at hauto
  simp_rw [expect_mulDeriv_quadPhase hn, ite_mul, one_mul, zero_mul] at hauto
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, AddChar.map_zero_eq_one, map_one,
    ZMod.card, one_div] at hauto
  have hsq : ‖𝔼 x : ZMod n, quadPhase n x * conj (ψ x)‖ ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv] at hauto
    exact Complex.ofReal_injective hauto.symm
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [hsq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

end QuadraticPhase

end TauCeti

namespace TauCeti.MeasureTheory

section QuadraticPhaseNorms

variable {n : ℕ} [NeZero n] [MeasurableSpace (ZMod n)] [DiscreteMeasurableSpace (ZMod n)]

/-- For odd `n`, the quadratic phase `quadPhase n` satisfies `‖q‖_{U²}⁴ = 1 / n`. -/
theorem gowersNorm_uniformOn_two_quadPhase_pow_four (hn : Odd n) :
    gowersNorm (uniformOn (Set.univ : Set (ZMod n))) 2 (TauCeti.quadPhase n) ^ 4 = (n : ℝ)⁻¹ := by
  rw [gowersNorm_two_pow_four_finite]
  simp_rw [TauCeti.norm_expect_quadPhase_mul_conj hn]
  rw [Finset.sum_const, Finset.card_univ, AddChar.card_eq, ZMod.card, nsmul_eq_mul, inv_pow,
    show (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (Nat.cast_nonneg n), sq, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul]

/-- For odd `n`, the quadratic phase `quadPhase n` achieves exact equality in the `U²` inverse
theorem: `‖q‖_{U²}² = (√n)⁻¹ = ‖q̂ ψ‖` for every character `ψ`. -/
theorem gowersNorm_uniformOn_two_quadPhase_sq (hn : Odd n) :
    gowersNorm (uniformOn (Set.univ : Set (ZMod n))) 2 (TauCeti.quadPhase n) ^ 2 =
      (Real.sqrt n)⁻¹ := by
  refine (pow_left_inj₀ (sq_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [← pow_mul, gowersNorm_uniformOn_two_quadPhase_pow_four hn, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]

/-- For every `n ≥ 1`, the quadratic phase `quadPhase n` has `U³` Gowers norm equal to `1`. -/
theorem gowersNorm_uniformOn_three_quadPhase :
    gowersNorm (uniformOn (Set.univ : Set (ZMod n))) 3 (TauCeti.quadPhase n) = 1 := by
  refine (pow_left_inj₀ (gowersNorm_uniformOn_nonneg (by decide) _) zero_le_one
    (by norm_num : 8 ≠ 0)).mp ?_
  rw [show (8 : ℕ) = 2 ^ (2 + 1) by norm_num, gowersNorm_uniformOn_succ_pow 2, one_pow]
  have hterm (h : ZMod n) :
      gowersNorm (uniformOn (Set.univ : Set (ZMod n))) 2
        (TauCeti.mulDeriv (TauCeti.quadPhase n) h) = 1 := by
    have hfun : TauCeti.mulDeriv (TauCeti.quadPhase n) h = fun x ↦
        conj (TauCeti.quadPhase n h) *
          (AddChar.zmodAddEquiv (-2 * h) : AddChar (ZMod n) ℂ) x :=
      funext (TauCeti.mulDeriv_quadPhase n h)
    rw [hfun, gowersNorm_uniformOn_two_smul, Complex.norm_conj, TauCeti.norm_quadPhase, one_mul,
      gowersNorm_uniformOn_two_addChar]
  simp_rw [hterm, one_pow, Fintype.expect_one]

end QuadraticPhaseNorms

section SharpnessExamples

/-! ### Sharpness and separation examples -/

/-- On `ZMod 3`, `quadPhase 3` separates `U²` from `U³` and attains equality `‖q‖_{U²}² = ‖q̂ ψ‖`
for every character `ψ`. -/
example [MeasurableSpace (ZMod 3)] [DiscreteMeasurableSpace (ZMod 3)] :
    gowersNorm (uniformOn (Set.univ : Set (ZMod 3))) 2 (TauCeti.quadPhase 3) <
      gowersNorm (uniformOn (Set.univ : Set (ZMod 3))) 3 (TauCeti.quadPhase 3) ∧
    ∀ ψ : AddChar (ZMod 3) ℂ,
      gowersNorm (uniformOn (Set.univ : Set (ZMod 3))) 2 (TauCeti.quadPhase 3) ^ 2 =
        ‖𝔼 x : ZMod 3, TauCeti.quadPhase 3 x * conj (ψ x)‖ := by
  have hodd : Odd 3 := ⟨1, rfl⟩
  refine ⟨?_, fun ψ ↦ by
    rw [gowersNorm_uniformOn_two_quadPhase_sq hodd, TauCeti.norm_expect_quadPhase_mul_conj hodd]⟩
  rw [gowersNorm_uniformOn_three_quadPhase]
  refine lt_of_pow_lt_pow_left₀ 4 zero_le_one ?_
  rw [gowersNorm_uniformOn_two_quadPhase_pow_four hodd]
  norm_num

/-- Necessity of `𝔼 x, ‖f x‖² ≤ 1` in the unscaled `U²` inverse theorem (`f ≡ 2` on `ZMod 1`). -/
example [MeasurableSpace (ZMod 1)] [DiscreteMeasurableSpace (ZMod 1)] :
    ∀ ψ : AddChar (ZMod 1) ℂ,
      ‖𝔼 x : ZMod 1, (2 : ℂ) * conj (ψ x)‖ <
        gowersNorm (uniformOn (Set.univ : Set (ZMod 1))) 2 (fun _ ↦ (2 : ℂ)) ^ 2 := by
  intro ψ
  have hψ : ψ = 0 := by ext x; rw [Subsingleton.elim x (0 : ZMod 1)]; simp
  rw [gowersNorm_uniformOn_const (by decide : 1 ≤ 2) (2 : ℂ), hψ]
  simp only [AddChar.zero_apply, map_one, mul_one, Fintype.expect_const]
  norm_num

/-- Necessity of `0 ≤ δ` in the `δ²` threshold inverse theorem (`f = 0`, `δ = -1` on `ZMod 1`). -/
example [MeasurableSpace (ZMod 1)] [DiscreteMeasurableSpace (ZMod 1)] :
    (𝔼 x : ZMod 1, ‖(0 : ℂ)‖ ^ 2 ≤ 1) ∧
    (-1 : ℝ) ≤ gowersNorm (uniformOn (Set.univ : Set (ZMod 1))) 2 (0 : ZMod 1 → ℂ) ∧
    ∀ ψ : AddChar (ZMod 1) ℂ,
      ‖𝔼 x : ZMod 1, (0 : ZMod 1 → ℂ) x * conj (ψ x)‖ < (-1 : ℝ) ^ 2 := by
  have hu2 : gowersNorm (uniformOn (Set.univ : Set (ZMod 1))) 2 (0 : ZMod 1 → ℂ) = 0 :=
    (gowersNorm_uniformOn_eq_zero_iff (by decide : 2 ≤ 2) 0).mpr rfl
  exact ⟨by simp, by rw [hu2]; norm_num, fun _ ↦ by simp⟩

/-- Necessity of `2 ≤ k` in definiteness: the sign character on `ZMod 2` has `‖ψ‖_{U¹} = 0` and
`‖ψ‖_{U²} = 1`. -/
example [MeasurableSpace (ZMod 2)] [DiscreteMeasurableSpace (ZMod 2)] :
    let ψ : AddChar (ZMod 2) ℂ := AddChar.zmodAddEquiv 1
    (fun x ↦ ψ x) ≠ 0 ∧
      gowersNorm (uniformOn (Set.univ : Set (ZMod 2))) 1 (fun x ↦ ψ x) = 0 ∧
      gowersNorm (uniformOn (Set.univ : Set (ZMod 2))) 2 (fun x ↦ ψ x) = 1 := by
  intro ψ
  have hψ0 : ψ ≠ 0 := fun h ↦ one_ne_zero <|
    (AddChar.zmodAddEquiv (n := 2)).injective (h.trans (map_zero _).symm)
  refine ⟨fun h ↦ by simpa using congrFun h 0, ?_, gowersNorm_uniformOn_two_addChar ψ⟩
  rw [gowersNorm_uniformOn_one, AddChar.expect_eq_ite, ite_eq_right hψ0, norm_zero]

/-- Necessity of `k ≠ 0` in nonnegativity: at `k = 0`, `f ≡ -1` has `gowersNorm μ 0 f = -1 < 0`. -/
example [MeasurableSpace (ZMod 1)] [DiscreteMeasurableSpace (ZMod 1)] :
    gowersNorm (uniformOn (Set.univ : Set (ZMod 1))) 0 (fun _ ↦ (-1 : ℂ)) < 0 := by
  have h := gowersNorm_uniformOn_pow 0 (fun _ : ZMod 1 ↦ (-1 : ℂ))
  rw [pow_zero, pow_one, gowersInner_uniformOn_eq_expect] at h
  simp only [Fintype.expect_const, Fintype.prod_subsingleton _ (0 : Fin 0 → Bool), conjPow_zero,
    Complex.neg_re, Complex.one_re] at h
  linarith

/-- Necessity of `2 ≤ k` in `expect_norm_expect_mulDeriv_mul_conj_pow_le`: at `k = 1`,
`quadPhase 3` with `ψ h = AddChar.zmodAddEquiv (-2 * h)` violates the bound (`1 > 1 / 3`). -/
example [MeasurableSpace (ZMod 3)] [DiscreteMeasurableSpace (ZMod 3)] :
    let ψ : ZMod 3 → AddChar (ZMod 3) ℂ := fun h ↦ AddChar.zmodAddEquiv (-2 * h)
    gowersNorm (uniformOn (Set.univ : Set (ZMod 3))) (1 + 1) (TauCeti.quadPhase 3) ^ 2 ^ (1 + 1) <
      (𝔼 h : ZMod 3, ‖𝔼 x : ZMod 3,
        TauCeti.mulDeriv (TauCeti.quadPhase 3) h x * conj (ψ h x)‖) ^ 2 ^ 1 := by
  intro ψ
  have hinner (h : ZMod 3) :
      ‖𝔼 x : ZMod 3, TauCeti.mulDeriv (TauCeti.quadPhase 3) h x * conj (ψ h x)‖ = 1 := by
    have heq (x : ZMod 3) :
        TauCeti.mulDeriv (TauCeti.quadPhase 3) h x * conj (ψ h x) =
          conj (TauCeti.quadPhase 3 h) := by
      rw [TauCeti.mulDeriv_quadPhase, mul_assoc, Complex.mul_conj', AddChar.norm_apply,
        Complex.ofReal_one, one_pow, mul_one]
    simp_rw [heq, Fintype.expect_const, Complex.norm_conj, TauCeti.norm_quadPhase]
  simp_rw [hinner, Fintype.expect_one]
  rw [show (1 + 1 : ℕ) = 2 by rfl, show (2 ^ 2 : ℕ) = 4 by rfl,
    gowersNorm_uniformOn_two_quadPhase_pow_four (⟨1, rfl⟩ : Odd 3)]
  norm_num

end SharpnessExamples

end TauCeti.MeasureTheory
