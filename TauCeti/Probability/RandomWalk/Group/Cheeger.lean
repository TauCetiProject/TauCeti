/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.DirichletForm
public import TauCeti.Probability.RandomWalk.Group.OperatorNorm

/-!
# Expansion and the spectral radius of a symmetric walk

For a symmetric step measure `μ` on a group `G` (nonnegative, of total mass `1`, with
`μ g⁻¹ = μ g`), the expansion constant `Φ(μ)`, the infimum over finite nonempty `K` of
`∑ₛ μ(s) |sK \ K| / |K|`, and the spectral radius `ρ(μ) = limsup p_n^(1/n)` of the walk satisfy
the discrete Cheeger inequalities

`1 - √(1 - Φ(μ)²) ≤ 1 - ρ(μ) ≤ Φ(μ)`.

No generation of `G` by the support of `μ` and no infinitude of `G` are assumed. As `ρ(μ) ≤ 1`,
the inequalities imply that `ρ(μ) = 1` exactly when `Φ(μ) = 0`, which the comparison of `Φ(μ)`
with Følner sets relates to amenability.

The right inequality tests the Rayleigh quotient on indicators: `⟨μ ⋆ᵣ 1_K, 1_K⟩ ≤ ρ(μ) |K|`, and
`|K| - ⟨μ ⋆ᵣ 1_K, 1_K⟩` is the Dirichlet form of `1_K`, which is the edge boundary of `K`.

The left inequality bounds the quadratic form of the walk operator. For a finitely supported `f`,
the coarea inequality applied to `g = f²`, for `μ` and for its reflection `s ↦ μ s⁻¹`, gives
`Φ(μ) ‖f‖₂² ≤ (1/2) ∑ₛ μ(s) ∑ₓ |f(sx)² - f(x)²|`; factoring
`f(sx)² - f(x)² = (f(sx) - f(x)) (f(sx) + f(x))` and applying Cauchy–Schwarz bounds the right side
by `√(‖f‖₂² - ⟨μ ⋆ᵣ f, f⟩) √(‖f‖₂² + ⟨μ ⋆ᵣ f, f⟩)`, so that
`|⟨μ ⋆ᵣ f, f⟩| ≤ √(1 - Φ(μ)²) ‖f‖₂²`. For the symmetric operator `f ↦ μ ⋆ᵣ f` this bounds the
operator norm, and with it `ρ(μ)`.

## Main results

* `TauCeti.expansionConst_mul_tsum_le`: the **coarea inequality**: for summable `μ` and a
  nonnegative finitely supported `g`, `Φ(μ) ∑ₓ g(x) ≤ ∑ₛ μ(s) ∑ₓ (g(x) - g(sx))⁺`.
* `TauCeti.abs_tsum_ringConvolution_mul_le_sqrt_sq_sub_expansionConst_sq_mul`: for nonnegative
  `μ` with sum `m` and a finitely supported `f`, `|⟨μ ⋆ᵣ f, f⟩| ≤ √(m² - Φ(μ)²) ‖f‖₂²`.
* `TauCeti.walkSpectralRadius_expansion_bounds`: `1 - √(1 - Φ(μ)²) ≤ 1 - ρ(μ) ≤ Φ(μ)`.

## Implementation notes

The coarea inequality is proved by induction on the support: with `t` the least value of `g` on a
finite set `K` outside which `g` vanishes, `g = t 1_K + g'` where `g' ≥ 0` vanishes outside `K`
and at a point of `K`, and the drop `(g(x) - g(sx))⁺` along an edge is `t 1[x ∈ K, sx ∉ K]` plus
the drop of `g'`. Summing, the right side of the inequality for `g` is `t · edgeBoundary μ K` plus
the right side for `g'`, and `Φ(μ) |K| ≤ edgeBoundary μ K`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 6.7 and Lemma 6.8 with their proofs, pp. 186–187.
-/

public section

open Finset DiscreteConvolution
open scoped Pointwise

namespace TauCeti

variable {G : Type*} [Group G] {μ : G → ℝ}

/-! ### The coarea inequality -/

/-- If `g = t 1_K + g'` with `t ≥ 0` and `g' ≥ 0` vanishing outside `K`, the drop
`(g(x) - g(sx))⁺` of `g` along the edge `{x, sx}` is `t 1[x ∈ K, sx ∉ K]` plus the drop of `g'`. -/
private theorem max_sub_eq_ite_add_max_sub [DecidableEq G] (K : Finset G) {t : ℝ} (ht : 0 ≤ t)
    {g g' : G → ℝ} (hg'0 : ∀ x, 0 ≤ g' x) (hg'K : ∀ x ∉ K, g' x = 0)
    (hg : ∀ x, g x = (if x ∈ K then t else 0) + g' x) (s x : G) :
    max (g x - g (s * x)) 0 =
      (if x ∈ K \ s⁻¹ • K then t else 0) + max (g' x - g' (s * x)) 0 := by
  have hmem : s * x ∈ K ↔ x ∈ s⁻¹ • K := by
    rw [← Finset.inv_smul_mem_iff, inv_inv, smul_eq_mul]
  have hx := hg'0 x
  have hsx := hg'0 (s * x)
  rw [hg x, hg (s * x)]
  simp only [Finset.mem_sdiff, ← hmem]
  by_cases h1 : x ∈ K <;> by_cases h2 : s * x ∈ K
  · simp [h1, h2, add_sub_add_left_eq_sub]
  · simp only [h1, h2, ite_true, ite_false, not_false_eq_true, and_self, hg'K _ h2, zero_add,
      sub_zero]
    rw [max_eq_left (by linarith), max_eq_left hx]
  · simp only [h1, h2, ite_true, ite_false, false_and, hg'K _ h1, zero_add]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  · simp [h1, h2, hg'K _ h1, hg'K _ h2]

/-- The translate `s • K` has as many points outside `K` as `K` has points `x` with `sx ∉ K`. -/
private theorem card_sdiff_inv_smul_finset [DecidableEq G] (s : G) (K : Finset G) :
    #(K \ s⁻¹ • K) = #((s • K) \ K) := by
  rw [← card_smul_finset s (K \ s⁻¹ • K), smul_finset_sdiff, smul_inv_smul]

/-- One step of the induction behind `TauCeti.expansionConst_mul_tsum_le`: subtracting `t 1_K`
from `g`, the total drop of `g` is `t · edgeBoundary μ K` plus the total drop of the remainder. -/
private theorem tsum_mul_tsum_max_sub_eq (hμ : Summable μ) (K : Finset G) {t : ℝ} (ht : 0 ≤ t)
    {g g' : G → ℝ} (hg'0 : ∀ x, 0 ≤ g' x) (hg'K : ∀ x ∉ K, g' x = 0)
    (hgK : ∀ x, g x = (K : Set G).indicator (fun _ ↦ t) x + g' x) :
    ∑' s, μ s * ∑' x, max (g x - g (s * x)) 0 =
      t * edgeBoundary μ K + ∑' s, μ s * ∑' x, max (g' x - g' (s * x)) 0 := by
  classical
  have hg (x : G) : g x = (if x ∈ K then t else 0) + g' x := by
    simp only [hgK x, Set.indicator_apply, mem_coe]
  -- the drops of `g'` vanish outside `K` and are at most `g'`
  have hzero (s x : G) (hx : x ∉ K) : max (g' x - g' (s * x)) 0 = 0 := by
    rw [hg'K x hx, max_eq_right (by linarith [hg'0 (s * x)])]
  have hle (s : G) : ∑' x, max (g' x - g' (s * x)) 0 ≤ ∑ x ∈ K, g' x := by
    rw [tsum_eq_sum fun x hx ↦ hzero s x hx]
    exact sum_le_sum fun x _ ↦ max_le (by linarith [hg'0 (s * x)]) (hg'0 x)
  have hsum' : Summable fun s ↦ μ s * ∑' x, max (g' x - g' (s * x)) 0 := by
    refine (hμ.abs.mul_right (∑ x ∈ K, g' x)).of_norm_bounded fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ ∑' x, max (g' x - g' (s * x)) 0 from
      tsum_nonneg fun _ ↦ le_max_right _ _)]
    exact mul_le_mul_of_nonneg_left (hle s) (abs_nonneg _)
  -- for each step `s`, the inner sum splits
  have hinner (s : G) : ∑' x, max (g x - g (s * x)) 0 =
      t * #((s • K) \ K) + ∑' x, max (g' x - g' (s * x)) 0 := by
    simp_rw [max_sub_eq_ite_add_max_sub K ht hg'0 hg'K hg s]
    have hite (x : G) (hx : x ∉ K \ s⁻¹ • K) : (if x ∈ K \ s⁻¹ • K then t else 0) = 0 := by
      simp [hx]
    rw [(summable_of_ne_finset_zero hite).tsum_add
      (summable_of_ne_finset_zero (s := K) fun x hx ↦ hzero s x hx), tsum_eq_sum hite,
      sum_congr rfl fun x hx ↦ show (if x ∈ K \ s⁻¹ • K then t else 0) = t by simp [hx],
      sum_const, nsmul_eq_mul, card_sdiff_inv_smul_finset, mul_comm]
  calc ∑' s, μ s * ∑' x, max (g x - g (s * x)) 0
      = ∑' s, (t * (μ s * #((s • K) \ K)) + μ s * ∑' x, max (g' x - g' (s * x)) 0) :=
        tsum_congr fun s ↦ by rw [hinner]; ring
    _ = t * edgeBoundary μ K + ∑' s, μ s * ∑' x, max (g' x - g' (s * x)) 0 := by
        rw [((summable_mul_card_smul_finset_sdiff hμ K).mul_left t).tsum_add hsum', tsum_mul_left,
          edgeBoundary_def]

/-- The coarea inequality for a function vanishing outside a finite set `K`, by induction on
`|K|`. -/
private theorem expansionConst_mul_sum_le (hμ : Summable μ) (n : ℕ) :
    ∀ K : Finset G, #K ≤ n → ∀ g : G → ℝ, (∀ x, 0 ≤ g x) → (∀ x ∉ K, g x = 0) →
      expansionConst μ * ∑ x ∈ K, g x ≤ ∑' s, μ s * ∑' x, max (g x - g (s * x)) 0 := by
  -- the empty set: `g = 0`, and both sides vanish
  have hempty (g : G → ℝ) (hg : ∀ x, g x = 0) :
      expansionConst μ * ∑ x ∈ (∅ : Finset G), g x ≤
        ∑' s, μ s * ∑' x, max (g x - g (s * x)) 0 := by
    simp [hg]
  induction n with
  | zero =>
    intro K hK g _ hgK
    obtain rfl : K = ∅ := card_eq_zero.1 (Nat.le_zero.1 hK)
    exact hempty g fun x ↦ hgK x (notMem_empty x)
  | succ n ih =>
    intro K hK g hg0 hgK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact hempty g fun x ↦ hgK x (notMem_empty x)
    classical
    -- subtract `t 1_K`, where `t = g x₀` is the least value of `g` on `K`
    obtain ⟨x₀, hx₀, ht⟩ := K.exists_mem_eq_inf' hne g
    set t := K.inf' hne g
    have ht0 : 0 ≤ t := ht ▸ hg0 x₀
    set g' : G → ℝ := fun x ↦ if x ∈ K then g x - t else 0
    have hg'0 (x : G) : 0 ≤ g' x := by
      by_cases hx : x ∈ K
      · simpa [g', hx] using K.inf'_le g hx
      · simp [g', hx]
    have hg'K (x : G) (hx : x ∉ K) : g' x = 0 := by simp [g', hx]
    have hg (x : G) : g x = (K : Set G).indicator (fun _ ↦ t) x + g' x := by
      by_cases hx : x ∈ K <;> simp [g', hx, hgK]
    have hg'K₀ (x : G) (hx : x ∉ K.erase x₀) : g' x = 0 := by
      rcases eq_or_ne x x₀ with rfl | hne'
      · simp [g', hx₀, ht]
      · exact hg'K x fun h ↦ hx (mem_erase.2 ⟨hne', h⟩)
    have hIH := ih (K.erase x₀) (by rw [card_erase_of_mem hx₀]; omega) g' hg'0 hg'K₀
    have hsum : ∑ x ∈ K, g x = t * #K + ∑ x ∈ K.erase x₀, g' x := by
      rw [sum_erase K (by simp [g', hx₀, ht])]
      calc ∑ x ∈ K, g x = ∑ x ∈ K, (t + g' x) := sum_congr rfl fun x hx ↦ by simp [g', hx]
        _ = t * #K + ∑ x ∈ K, g' x := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]
    have hΦ : expansionConst μ * #K ≤ edgeBoundary μ K :=
      (le_div_iff₀ (by exact_mod_cast hne.card_pos)).1 (expansionConst_le_edgeBoundary_div μ hne)
    rw [hsum, tsum_mul_tsum_max_sub_eq hμ K ht0 hg'0 hg'K hg]
    calc expansionConst μ * (t * #K + ∑ x ∈ K.erase x₀, g' x)
        = t * (expansionConst μ * #K) + expansionConst μ * ∑ x ∈ K.erase x₀, g' x := by ring
      _ ≤ t * edgeBoundary μ K + ∑' s, μ s * ∑' x, max (g' x - g' (s * x)) 0 :=
          add_le_add (mul_le_mul_of_nonneg_left hΦ ht0) hIH

/-- **The coarea inequality** (Lyons–Peres, Lemma 6.8). For summable `μ` on a group and a
nonnegative function `g` with finite support,
`Φ(μ) ∑ₓ g(x) ≤ ∑ₛ μ(s) ∑ₓ (g(x) - g(sx))⁺`: the drops of `g` along the edges `{x, sx}`,
weighted by the conductances `μ(s)`, add up to at least `Φ(μ)` times the mass of `g`. -/
theorem expansionConst_mul_tsum_le (hμ : Summable μ) {g : G → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg : (Function.support g).Finite) :
    expansionConst μ * ∑' x, g x ≤ ∑' s, μ s * ∑' x, max (g x - g (s * x)) 0 := by
  have hK (x : G) (hx : x ∉ hg.toFinset) : g x = 0 := by
    simpa using hx
  rw [tsum_eq_sum hK]
  exact expansionConst_mul_sum_le hμ _ _ le_rfl g hg0 hK

/-! ### Rayleigh quotients -/

/-- The drops of `g` measured in the other direction along the edges are the drops for the
reflected `s ↦ μ s⁻¹`: `∑ₛ μ(s) ∑ₓ (g(sx) - g(x))⁺ = ∑ₛ μ(s⁻¹) ∑ₓ (g(x) - g(sx))⁺`. -/
private theorem tsum_mul_tsum_max_sub_swap (g : G → ℝ) :
    ∑' s, μ s * ∑' x, max (g (s * x) - g x) 0 = ∑' s, μ s⁻¹ * ∑' x, max (g x - g (s * x)) 0 := by
  -- substitute `x ↦ s⁻¹ x` in the inner sum, then `s ↦ s⁻¹` in the outer one
  have h1 (s : G) : ∑' x, max (g (s * x) - g x) 0 = ∑' x, max (g x - g (s⁻¹ * x)) 0 := by
    have h := (Equiv.mulLeft s).tsum_eq fun y ↦ max (g y - g (s⁻¹ * y)) 0
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left] at h
    exact h
  have h2 := (Equiv.inv G).tsum_eq fun s ↦ μ s⁻¹ * ∑' x, max (g x - g (s * x)) 0
  simp only [Equiv.inv_apply, inv_inv] at h2
  simp_rw [h1]
  exact h2

/-- For summable `μ`, square-summable `f` and `w` with `w(s, x)² ≤ 2 f(sx)² + 2 f(x)²`, the sums
`∑ₓ w(s, x)²` and `∑ₛ μ(s) ∑ₓ w(s, x)²` converge. -/
private theorem summable_mul_tsum_sq (hμ : Summable μ) {f : G → ℝ}
    (hf : Summable fun x ↦ f x ^ 2) {w : G → G → ℝ}
    (hw : ∀ s x, w s x ^ 2 ≤ 2 * f (s * x) ^ 2 + 2 * f x ^ 2) :
    (∀ s, Summable fun x ↦ w s x ^ 2) ∧ Summable fun s ↦ μ s * ∑' x, w s x ^ 2 := by
  have hfs (s : G) : Summable fun x ↦ f (s * x) ^ 2 := hf.comp_injective (mul_right_injective s)
  have hb (s : G) : Summable fun x ↦ 2 * f (s * x) ^ 2 + 2 * f x ^ 2 :=
    ((hfs s).mul_left 2).add (hf.mul_left 2)
  have hin (s : G) : Summable fun x ↦ w s x ^ 2 :=
    (hb s).of_nonneg_of_le (fun _ ↦ sq_nonneg _) (hw s)
  refine ⟨hin, (hμ.abs.mul_right (4 * ∑' x, f x ^ 2)).of_norm_bounded fun s ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ ∑' x, w s x ^ 2 from tsum_nonneg fun _ ↦ sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have he : ∑' x, f (s * x) ^ 2 = ∑' x, f x ^ 2 := (Equiv.mulLeft s).tsum_eq fun x ↦ f x ^ 2
  calc ∑' x, w s x ^ 2 ≤ ∑' x, (2 * f (s * x) ^ 2 + 2 * f x ^ 2) :=
        (hin s).tsum_le_tsum (hw s) (hb s)
    _ = 4 * ∑' x, f x ^ 2 := by
        rw [((hfs s).mul_left 2).tsum_add (hf.mul_left 2), tsum_mul_left, tsum_mul_left, he]
        ring

omit [Group G] in
/-- **Cauchy–Schwarz inequality** for sums over the edges `(s, x)` weighted by a nonnegative `μ`:
`(∑ₛ μ(s) ∑ₓ |u(s, x)| |v(s, x)|)² ≤ (∑ₛ μ(s) ∑ₓ u(s, x)²) (∑ₛ μ(s) ∑ₓ v(s, x)²)`. -/
private theorem sq_tsum_mul_tsum_abs_mul_abs_le (h0 : ∀ g, 0 ≤ μ g) {u v : G → G → ℝ}
    (hu : ∀ s, Summable fun x ↦ u s x ^ 2) (hv : ∀ s, Summable fun x ↦ v s x ^ 2)
    (hU : Summable fun s ↦ μ s * ∑' x, u s x ^ 2) (hV : Summable fun s ↦ μ s * ∑' x, v s x ^ 2) :
    (∑' s, μ s * ∑' x, |u s x| * |v s x|) ^ 2 ≤
      (∑' s, μ s * ∑' x, u s x ^ 2) * ∑' s, μ s * ∑' x, v s x ^ 2 := by
  -- inner Cauchy–Schwarz: `∑ₓ |u(s, x)| |v(s, x)| ≤ ‖u(s, ·)‖₂ ‖v(s, ·)‖₂`
  have hin (s : G) : ∑' x, |u s x| * |v s x| ≤ l2Norm (u s) * l2Norm (v s) := by
    have hu' : Summable fun x ↦ |u s x| ^ 2 := by simpa only [sq_abs] using hu s
    have hv' : Summable fun x ↦ |v s x| ^ 2 := by simpa only [sq_abs] using hv s
    have h := (le_abs_self _).trans (abs_tsum_mul_le_l2Norm_mul_l2Norm hu' hv')
    simpa only [l2Norm_def, sq_abs] using h
  -- outer Cauchy–Schwarz for `a(s) = √μ(s) ‖u(s, ·)‖₂` and `b(s) = √μ(s) ‖v(s, ·)‖₂`
  set a : G → ℝ := fun s ↦ √(μ s) * l2Norm (u s)
  set b : G → ℝ := fun s ↦ √(μ s) * l2Norm (v s)
  have ha (s : G) : a s ^ 2 = μ s * ∑' x, u s x ^ 2 := by
    simp only [a, mul_pow, Real.sq_sqrt (h0 s), sq_l2Norm]
  have hb (s : G) : b s ^ 2 = μ s * ∑' x, v s x ^ 2 := by
    simp only [b, mul_pow, Real.sq_sqrt (h0 s), sq_l2Norm]
  have haS : Summable fun s ↦ a s ^ 2 := by simpa only [ha] using hU
  have hbS : Summable fun s ↦ b s ^ 2 := by simpa only [hb] using hV
  have hab (s : G) : a s * b s = μ s * (l2Norm (u s) * l2Norm (v s)) := by
    simp only [a, b]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (h0 s)]
  have hle (s : G) : μ s * ∑' x, |u s x| * |v s x| ≤ a s * b s :=
    (hab s).symm ▸ mul_le_mul_of_nonneg_left (hin s) (h0 s)
  have hnn (s : G) : 0 ≤ μ s * ∑' x, |u s x| * |v s x| :=
    mul_nonneg (h0 s) (tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsab := summable_mul_of_summable_sq haS hbS
  have h1 : ∑' s, μ s * ∑' x, |u s x| * |v s x| ≤ l2Norm a * l2Norm b :=
    ((hsab.of_nonneg_of_le hnn hle).tsum_le_tsum hle hsab).trans
      ((le_abs_self _).trans (abs_tsum_mul_le_l2Norm_mul_l2Norm haS hbS))
  calc (∑' s, μ s * ∑' x, |u s x| * |v s x|) ^ 2 ≤ (l2Norm a * l2Norm b) ^ 2 :=
        pow_le_pow_left₀ (tsum_nonneg hnn) h1 2
    _ = (∑' s, μ s * ∑' x, u s x ^ 2) * ∑' s, μ s * ∑' x, v s x ^ 2 := by
        rw [mul_pow, sq_l2Norm, sq_l2Norm]
        simp only [ha, hb]

/-- For nonnegative summable `μ` and square-summable `f`, the drops of `f²` in the two directions
along the edges add up to `∑ₛ μ(s) ∑ₓ |f(sx) - f(x)| |f(sx) + f(x)|`. -/
private theorem tsum_mul_tsum_max_sq_sub_add_eq (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    {f : G → ℝ} (hf : Summable fun x ↦ f x ^ 2) :
    ∑' s, μ s * ∑' x, max (f x ^ 2 - f (s * x) ^ 2) 0 +
        ∑' s, μ s * ∑' x, max (f (s * x) ^ 2 - f x ^ 2) 0 =
      ∑' s, μ s * ∑' x, |f (s * x) - f x| * |f (s * x) + f x| := by
  have hfs (s : G) : Summable fun x ↦ f (s * x) ^ 2 := hf.comp_injective (mul_right_injective s)
  have hA (s : G) : Summable fun x ↦ max (f x ^ 2 - f (s * x) ^ 2) 0 :=
    hf.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      fun x ↦ max_le (by linarith [sq_nonneg (f (s * x))]) (sq_nonneg _)
  have hB (s : G) : Summable fun x ↦ max (f (s * x) ^ 2 - f x ^ 2) 0 :=
    (hfs s).of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      fun x ↦ max_le (by linarith [sq_nonneg (f x)]) (sq_nonneg _)
  -- both outer sums are dominated by `μ(s) ‖f‖₂²`
  have hout {F : G → G → ℝ} (hF0 : ∀ s x, 0 ≤ F s x) (hF : ∀ s, ∑' x, F s x ≤ ∑' x, f x ^ 2) :
      Summable fun s ↦ μ s * ∑' x, F s x :=
    (hμ.mul_right (∑' x, f x ^ 2)).of_nonneg_of_le
      (fun s ↦ mul_nonneg (h0 s) (tsum_nonneg (hF0 s)))
      fun s ↦ mul_le_mul_of_nonneg_left (hF s) (h0 s)
  have hA' := hout (fun _ _ ↦ le_max_right _ _) fun s ↦ (hA s).tsum_le_tsum
    (fun x ↦ max_le (by linarith [sq_nonneg (f (s * x))]) (sq_nonneg _)) hf
  have hB' := hout (fun _ _ ↦ le_max_right _ _) fun s ↦ ((hB s).tsum_le_tsum
    (fun x ↦ max_le (by linarith [sq_nonneg (f x)]) (sq_nonneg _)) (hfs s)).trans_eq
      ((Equiv.mulLeft s).tsum_eq fun x ↦ f x ^ 2)
  have hpt (s x : G) : max (f x ^ 2 - f (s * x) ^ 2) 0 + max (f (s * x) ^ 2 - f x ^ 2) 0 =
      |f (s * x) - f x| * |f (s * x) + f x| := by
    rw [← abs_mul, show (f (s * x) - f x) * (f (s * x) + f x) = f (s * x) ^ 2 - f x ^ 2 by ring]
    rcases le_total (f x ^ 2) (f (s * x) ^ 2) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith),
        zero_add]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith),
        add_zero, neg_sub]
  rw [← hA'.tsum_add hB']
  refine tsum_congr fun s ↦ ?_
  rw [← mul_add, ← (hA s).tsum_add (hB s)]
  exact congrArg (μ s * ·) (tsum_congr (hpt s))

/-- **Rayleigh quotients and expansion** (Lyons–Peres, proof of Theorem 6.7). For nonnegative `μ`
with sum `m` on a group and a finitely supported `f`,
`|⟨μ ⋆ᵣ f, f⟩| ≤ √(m² - Φ(μ)²) ‖f‖₂²`. -/
theorem abs_tsum_ringConvolution_mul_le_sqrt_sq_sub_expansionConst_sq_mul (h0 : ∀ g, 0 ≤ μ g)
    {m : ℝ} (hμ : HasSum μ m) (f : G →₀ ℝ) :
    |∑' x, (μ ⋆ᵣ ⇑f) x * f x| ≤ √(m ^ 2 - expansionConst μ ^ 2) * l2Norm ⇑f ^ 2 := by
  set Φ := expansionConst μ
  set N := l2Norm ⇑f ^ 2
  set Q := ∑' x, (μ ⋆ᵣ ⇑f) x * f x
  have hf : Summable fun x ↦ f x ^ 2 := summable_of_ne_finset_zero (s := f.support) fun x hx ↦ by
    simp [Finsupp.notMem_support_iff.1 hx]
  have hN0 : 0 ≤ N := sq_nonneg _
  -- the two quadratic forms `∑ₛ μ(s) ∑ₓ (f(sx) ∓ f(x))² = 2 (m ‖f‖₂² ∓ ⟨μ ⋆ᵣ f, f⟩)`
  obtain ⟨hu, hU⟩ := summable_mul_tsum_sq hμ.summable hf (w := fun s x ↦ f (s * x) - f x)
    fun s x ↦ by nlinarith [sq_nonneg (f (s * x) + f x)]
  obtain ⟨hv, hV⟩ := summable_mul_tsum_sq hμ.summable hf (w := fun s x ↦ f (s * x) + f x)
    fun s x ↦ by nlinarith [sq_nonneg (f (s * x) - f x)]
  have hE : ∑' s, μ s * ∑' x, (f (s * x) - f x) ^ 2 = 2 * (m * N - Q) := by
    have h := dirichletForm_eq_mul_sq_l2Norm_sub_tsum hμ hf
    rw [dirichletForm_def] at h
    linarith
  have hE' : ∑' s, μ s * ∑' x, (f (s * x) + f x) ^ 2 = 2 * (m * N + Q) := by
    have h := tsum_mul_tsum_add_sq_div_two_eq_mul_sq_l2Norm_add_tsum hμ hf
    linarith
  -- the coarea inequality for `f²`, for `μ` and for its reflection, bounds the drops of `f²` in
  -- both directions along the edges
  have hsupp : (Function.support fun x ↦ f x ^ 2).Finite :=
    f.support.finite_toSet.subset fun x hx ↦ by simpa using hx
  have hN : N = ∑' x, f x ^ 2 := sq_l2Norm _
  have hc1 : Φ * N ≤ ∑' s, μ s * ∑' x, max (f x ^ 2 - f (s * x) ^ 2) 0 :=
    hN ▸ expansionConst_mul_tsum_le hμ.summable (fun x ↦ sq_nonneg _) hsupp
  have hc2 : Φ * N ≤ ∑' s, μ s * ∑' x, max (f (s * x) ^ 2 - f x ^ 2) 0 := by
    rw [tsum_mul_tsum_max_sub_swap fun x ↦ f x ^ 2,
      show Φ = expansionConst fun s ↦ μ s⁻¹ from (expansionConst_comp_inv μ).symm, hN]
    exact expansionConst_mul_tsum_le (hμ.summable.comp_injective inv_injective)
      (fun x ↦ sq_nonneg _) hsupp
  -- Cauchy–Schwarz for `|f(sx)² - f(x)²| = |f(sx) - f(x)| |f(sx) + f(x)|`
  have hCS := sq_tsum_mul_tsum_abs_mul_abs_le h0 hu hv hU hV
  rw [hE, hE', ← tsum_mul_tsum_max_sq_sub_add_eq h0 hμ.summable hf] at hCS
  -- so `(Φ N)² ≤ (m N - Q) (m N + Q)`, that is `Q² ≤ (m² - Φ²) N²`
  have hΦN : 0 ≤ Φ * N := mul_nonneg (expansionConst_nonneg h0) hN0
  have hsq : Q ^ 2 ≤ (m ^ 2 - Φ ^ 2) * N ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by linarith) (add_le_add hc1 hc2) 2]
  calc |Q| = √(Q ^ 2) := (Real.sqrt_sq_eq_abs Q).symm
    _ ≤ √((m ^ 2 - Φ ^ 2) * N ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(m ^ 2 - Φ ^ 2) * N := by rw [Real.sqrt_mul' _ (sq_nonneg N), Real.sqrt_sq hN0]

/-! ### The expansion inequalities -/

/-- **Expansion and spectral radius** (Lyons–Peres, Theorem 6.7). For a symmetric step measure
`μ` on a group, the expansion constant `Φ(μ)` and the spectral radius `ρ(μ)` of the walk satisfy
`1 - √(1 - Φ(μ)²) ≤ 1 - ρ(μ) ≤ Φ(μ)`. -/
theorem walkSpectralRadius_expansion_bounds (μ : G → ℝ) (hμ : IsSymmetricStep μ) :
    1 - √(1 - expansionConst μ ^ 2) ≤ 1 - walkSpectralRadius μ ∧
      1 - walkSpectralRadius μ ≤ expansionConst μ := by
  -- `ρ(μ) ≤ √(1 - Φ(μ)²)`, as a bound on the quadratic form of the symmetric operator `μ ⋆ᵣ ·`
  refine ⟨sub_le_sub_left (walkSpectralRadius_le_of_forall_finsupp hμ.summable fun f ↦
    l2Norm_ringConvolution_le_of_forall_abs_tsum_mul_le hμ.summable hμ.apply_inv
      (by simpa only [one_pow] using
        abs_tsum_ringConvolution_mul_le_sqrt_sq_sub_expansionConst_sq_mul hμ.nonneg hμ.hasSum)
      (summable_of_ne_finset_zero (s := f.support) fun x hx ↦ by
        simp [Finsupp.notMem_support_iff.1 hx])) 1,
    le_expansionConst fun K hK ↦ ?_⟩
  -- `|K| - edgeBoundary μ K = ⟨μ ⋆ᵣ 1_K, 1_K⟩ ≤ ρ(μ) |K|`
  classical
  set φ : G → ℝ := (K : Set G).indicator 1
  have hφK (x : G) (hx : x ∉ K) : φ x ^ 2 = 0 := by simp [φ, hx]
  have hφ : Summable fun x ↦ φ x ^ 2 := summable_of_ne_finset_zero hφK
  have hN : l2Norm φ ^ 2 = #K := by
    rw [sq_l2Norm, tsum_eq_sum hφK, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_congr rfl fun x hx ↦ by simp [φ, hx]
  have hE := dirichletForm_eq_mul_sq_l2Norm_sub_tsum hμ.hasSum hφ
  rw [dirichletForm_indicator_one, one_mul, hN] at hE
  have hQ := (le_abs_self _).trans
    (abs_tsum_ringConvolution_mul_le_walkSpectralRadius_mul hμ.nonneg hμ.summable hμ.apply_inv hφ)
  rw [hN] at hQ
  rw [le_div_iff₀ (by exact_mod_cast hK.card_pos)]
  linarith

end TauCeti
