/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.PhragmenLindelof
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.Complex.VerticalStrip.Log
import TauCeti.Analysis.Convex.Midpoint.Basic

/-!
# The Phragmén–Lindelöf principle with products of powers on the edges

Let `f` be holomorphic on the open vertical strip `a < re s < b` and continuous on its closure,
with `f s = O(exp (B exp (c |im s|)))` as `|im s| → ∞` inside the open strip, for some `B` and some
`c < π / (b - a)`. Suppose that on the two boundary lines `f` is bounded by products of real powers
of functions `G i` that are holomorphic on the open strip and continuous and nowhere zero on the
closed strip,

`‖f (a + it)‖ ≤ ∏ i, ‖G i (a + it)‖ ^ α i`   and   `‖f (b + it)‖ ≤ ∏ i, ‖G i (b + it)‖ ^ β i`.

If `σ ↦ ‖G i (σ + it)‖` is increasing on `[a, b]` whenever `α i > β i` and decreasing whenever
`α i < β i`, then the exponents interpolate linearly across the strip:

`‖f (σ + it)‖ ≤ ∏ i, ‖G i (σ + it)‖ ^ ((α i (b - σ) + β i (σ - a)) / (b - a))`   for `a ≤ σ ≤ b`.

This is the explicit form of the convexity principle used for pointwise bounds of the Riemann zeta
function and of `L`-functions inside the critical strip: the factors `G i` are typically positive
constants (such as a power of the conductor), linear functions `Q + s`, or holomorphic versions of
`log t`, and the conclusion carries no implicit constant. Unlike the version with polynomial edge
bounds (`TauCeti.PhragmenLindelof.exists_norm_le_interp_mul_one_add_abs_im_rpow`), nothing is lost
in passing from the edges to the interior. The factors satisfy asymptotic bounds of the same kind,
each with its own exponent strictly below `π / (b - a)`: as `|im s| → ∞` inside the open strip,
`(G i s)⁻¹ = O(exp (B' exp (c' |im s|)))` when `α i > 0` or `β i > 0`, and
`G i s = O(exp (B' exp (c' |im s|)))` when `α i < 0` or `β i < 0`.

The monotonicity hypothesis cannot be dropped when the exponents differ: on `[0, 1]` the constant
`f = 1` satisfies both edge bounds for the single factor `G s = exp (-s)` with `α = 1`, `β = 0`, but
at `σ = 1 / 2` the interpolated bound is `exp (-1 / 4) < 1`.

The proof first treats the midpoint `σ = (a + b) / 2`. There the function
`F (s) = f s * conj (f (a + b - conj s))` is holomorphic, has the same modulus
`‖f (a + it)‖ ‖f (b + it)‖` on both boundary lines and equals `‖f‖ ^ 2` on the middle line.
Choose logarithms `L i` of the `G i` that are holomorphic in the open strip and continuous up to
its edges (`DiffContOnCl.exists_eqOn_exp_comp_verticalClosedStrip`), and divide `F` by the
exponential of the weighted sum `∑ i ((α i + β i) / 2) (L i s + conj (L i (a + b - conj s)))`,
whose modulus is `∏ i (‖G i s‖ ‖G i (a + b - conj s)‖) ^ ((α i + β i) / 2)`. The monotonicity
hypothesis makes the modulus of the quotient at most `1` on both boundary lines, and Mathlib's
`PhragmenLindelof.vertical_strip` bounds it by `1` inside. Applied to substrips, the midpoint case
shows that the set of `σ ∈ [a, b]` for which the bound holds contains the midpoint of any two of
its points; it is closed by continuity in `σ`, hence convex (`IsClosed.convex_of_midpoint_mem`),
so it is all of `[a, b]`.

## Main results

* `TauCeti.PhragmenLindelof.norm_le_prod_rpow_interp`: the interpolation bound above.

## References

* A. Fiori, *A Note on the Phragmen-Lindelof Theorem*, 2025, arXiv:2502.13282, Theorem 1 with
  Remark 2 (negative exponents) and Lemma 5. Its proof (the midpoint case for the symmetrised
  function, then bisection) is followed here; the reflection symmetry `G i (conj s) = conj (G i s)`
  assumed there is not needed.
* E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., §5.65.
-/

public section

open Complex Filter Set
open scoped Real ComplexConjugate
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)

namespace TauCeti.PhragmenLindelof

variable {ι : Type*} {a b : ℝ}

/-! ### Growth along the strip -/

/-- Mathlib's growth hypothesis of `PhragmenLindelof.vertical_strip`:
`g z = O(exp (B exp (c |im z|)))` as `|im z| → ∞` in the open strip `a < re z < b`, for some `B`
and some `c < π / (b - a)`. -/
private def StripGrowth {E : Type*} [Norm E] (a b : ℝ) (g : ℂ → E) : Prop :=
  ∃ c < π / (b - a), ∃ B, g =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
    fun z ↦ Real.exp (B * Real.exp (c * |z.im|))

private theorem stripGrowth_iff {E : Type*} [Norm E] {g : ℂ → E} :
    StripGrowth a b g ↔ ∃ c < π / (b - a), ∃ B,
      g =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) :=
  Iff.rfl

/-- On a degenerate strip the filter is trivial, so every function grows admissibly. -/
private theorem stripGrowth_of_le {E : Type*} [Norm E] (hba : b ≤ a) (g : ℂ → E) :
    StripGrowth a b g := by
  refine ⟨π / (b - a) - 1, by linarith, 0, ?_⟩
  rw [Ioo_eq_empty hba.not_gt, preimage_empty, principal_empty, inf_bot_eq]
  exact Asymptotics.isBigO_bot g _

private theorem StripGrowth.of_isBigO {E : Type*} [Norm E] {g : ℂ → E} {u : ℂ → ℝ}
    (hu : StripGrowth a b u)
    (hgu : g =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)] u) : StripGrowth a b g := by
  obtain ⟨c, hc, B, hO⟩ := hu
  exact ⟨c, hc, B, hgu.trans hO⟩

private theorem StripGrowth.norm {g : ℂ → ℂ} (hg : StripGrowth a b g) :
    StripGrowth a b fun z ↦ ‖g z‖ := by
  obtain ⟨c, hc, B, hO⟩ := hg
  exact ⟨c, hc, B, hO.norm_left⟩

/-- On a nondegenerate strip the growth exponents may be taken nonnegative. -/
private theorem StripGrowth.exists_nonneg (hab : a < b) {u : ℂ → ℝ} (hu : StripGrowth a b u) :
    ∃ c, 0 ≤ c ∧ c < π / (b - a) ∧ ∃ B, 0 ≤ B ∧
      u =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
  obtain ⟨c, hc, B, hO⟩ := hu
  refine ⟨max c 0, le_max_right _ _, max_lt hc (div_pos Real.pi_pos (sub_pos.2 hab)), |B|,
    abs_nonneg B, hO.trans (Asymptotics.IsBigO.of_bound' (Eventually.of_forall fun z ↦ ?_))⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr Real.exp ?_
  calc B * Real.exp (c * |z.im|) ≤ |B| * Real.exp (c * |z.im|) := by gcongr; exact le_abs_self B
    _ ≤ |B| * Real.exp (max c 0 * |z.im|) := by gcongr; exact le_max_left _ _

private theorem stripGrowth_one : StripGrowth a b fun _ ↦ (1 : ℝ) := by
  rcases le_or_gt b a with hba | hab
  · exact stripGrowth_of_le hba _
  exact ⟨0, div_pos Real.pi_pos (sub_pos.2 hab), 0, by
    simpa using Asymptotics.isBigO_refl (fun _ : ℂ ↦ (1 : ℝ)) _⟩

private theorem StripGrowth.mul {u v : ℂ → ℝ} (hu : StripGrowth a b u) (hv : StripGrowth a b v) :
    StripGrowth a b fun z ↦ u z * v z := by
  rcases le_or_gt b a with hba | hab
  · exact stripGrowth_of_le hba _
  obtain ⟨c₁, -, hcπ₁, B₁, hB₁, hu⟩ := hu.exists_nonneg hab
  obtain ⟨c₂, -, hcπ₂, B₂, hB₂, hv⟩ := hv.exists_nonneg hab
  refine ⟨max c₁ c₂, max_lt hcπ₁ hcπ₂, B₁ + B₂,
    (hu.mul hv).trans (Asymptotics.IsBigO.of_bound' (Eventually.of_forall fun z ↦ ?_))⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add, add_mul]
  gcongr
  exacts [le_max_left _ _, le_max_right _ _]

private theorem StripGrowth.prod {s : Finset ι} {u : ι → ℂ → ℝ}
    (hu : ∀ i ∈ s, StripGrowth a b (u i)) : StripGrowth a b fun z ↦ ∏ i ∈ s, u i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stripGrowth_one
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hu j (s.mem_insert_self j)).mul (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private theorem StripGrowth.rpow {u : ℂ → ℝ} (hu : StripGrowth a b u) {γ : ℝ} (hγ : 0 ≤ γ) :
    StripGrowth a b fun z ↦ u z ^ γ := by
  obtain ⟨c, hc, B, hO⟩ := hu
  refine ⟨c, hc, γ * B, (hO.rpow hγ (Eventually.of_forall fun z ↦ (Real.exp_pos _).le)).congr_right
    fun z ↦ ?_⟩
  rw [← Real.exp_mul]
  ring_nf

private theorem StripGrowth.mono {E : Type*} [Norm E] {u v : ℝ} {g : ℂ → E}
    (hg : StripGrowth a b g) (hau : a ≤ u) (hvb : v ≤ b) : StripGrowth u v g := by
  rcases le_or_gt v u with hvu | huv
  · exact stripGrowth_of_le hvu _
  obtain ⟨c, hc, B, hO⟩ := hg
  refine ⟨c, hc.trans_le ?_, B,
    hO.mono (inf_le_inf_left _ (principal_mono.2 (preimage_mono (Ioo_subset_Ioo hau hvb))))⟩
  exact div_le_div_of_nonneg_left Real.pi_pos.le (sub_pos.2 huv) (by linarith)

/-- The power `‖g z‖ ^ (-γ)` grows admissibly when `(g z)⁻¹` does, if `γ > 0`, and when `g z`
does, if `γ < 0`. -/
private theorem stripGrowth_norm_rpow_neg {g : ℂ → ℂ} {γ : ℝ}
    (hlow : 0 < γ → StripGrowth a b fun z ↦ (g z)⁻¹) (hup : γ < 0 → StripGrowth a b g) :
    StripGrowth a b fun z ↦ ‖g z‖ ^ (-γ) := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · exact (hup hγ).norm.rpow (by linarith)
  · simpa using stripGrowth_one
  · have h : (fun z ↦ ‖g z‖ ^ (-γ)) = fun z ↦ ‖(g z)⁻¹‖ ^ γ := funext fun z ↦ by
      rw [norm_inv, Real.rpow_neg (norm_nonneg _), Real.inv_rpow (norm_nonneg _)]
    rw [h]
    exact (hlow hγ).norm.rpow hγ.le

/-- The reflection `z ↦ a + b - conj z` in the middle line `re z = (a + b) / 2` of the strip. -/
private def reflect (a b : ℝ) (z : ℂ) : ℂ := ((a + b : ℝ) : ℂ) - conj z

private theorem reflect_def (z : ℂ) : reflect a b z = ((a + b : ℝ) : ℂ) - conj z := rfl

private theorem reflect_re (z : ℂ) : (reflect a b z).re = a + b - z.re := by simp [reflect]

private theorem reflect_im (z : ℂ) : (reflect a b z).im = z.im := by simp [reflect]

private theorem reflect_reflect (z : ℂ) : reflect a b (reflect a b z) = z := by simp [reflect]

private theorem reflect_ofReal_add_mul_I (σ t : ℝ) :
    reflect a b (σ + t * I) = ((a + b - σ : ℝ) : ℂ) + t * I := by
  apply Complex.ext <;> simp [reflect_re, reflect_im]

private theorem reflect_mem_Ioo {z : ℂ} (hz : z ∈ re ⁻¹' Ioo a b) :
    reflect a b z ∈ re ⁻¹' Ioo a b := by
  simp only [mem_preimage, reflect_re, mem_Ioo] at hz ⊢
  constructor <;> linarith [hz.1, hz.2]

private theorem reflect_mem_Icc {z : ℂ} (hz : z ∈ re ⁻¹' Icc a b) :
    reflect a b z ∈ re ⁻¹' Icc a b := by
  simp only [mem_preimage, reflect_re, mem_Icc] at hz ⊢
  constructor <;> linarith [hz.1, hz.2]

private theorem StripGrowth.comp_reflect {u : ℂ → ℝ} (hu : StripGrowth a b u) :
    StripGrowth a b fun z ↦ u (reflect a b z) := by
  obtain ⟨c, hc, B, hO⟩ := hu
  have him : (_root_.abs ∘ im) ∘ reflect a b = _root_.abs ∘ im :=
    funext fun z ↦ by simp only [Function.comp_apply, reflect_im]
  have ht : Tendsto (reflect a b) (comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b))
      (comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)) :=
    (tendsto_comap_iff.2 (by rw [him]; exact tendsto_comap)).inf
      (tendsto_principal_principal.2 fun _ ↦ reflect_mem_Ioo)
  exact ⟨c, hc, B, (hO.comp_tendsto ht).congr_right fun z ↦ by
    simp only [Function.comp_apply, reflect_im]⟩

/-- The point `σ + t i` lies on the closed strip when `σ ∈ [a, b]`. -/
private theorem ofReal_add_mul_I_mem {σ : ℝ} (hσ : σ ∈ Icc a b) (t : ℝ) :
    (σ : ℂ) + t * I ∈ re ⁻¹' Icc a b := by
  rwa [mem_preimage, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]

/-! ### Holomorphic ingredients -/

/-- `z ↦ conj (g (a + b - conj z))` is holomorphic on the strip when `g` is. -/
private theorem diffContOnCl_conj_comp_reflect {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (re ⁻¹' Ioo a b)) :
    DiffContOnCl ℂ (fun z ↦ conj (g (reflect a b z))) (re ⁻¹' Ioo a b) := by
  rw [← verticalStrip] at hg ⊢
  simp only [reflect_def]
  exact hg.conj_comp_sub_conj_verticalStrip

/-! ### The midpoint case -/

/-- The scalar heart of the boundary estimate: with `‖x‖ ^ p ≤ ‖y‖ ^ p` for `p = (α - β) / 2`, the
edge bounds `‖x‖ ^ α` and `‖y‖ ^ β` divided by the interpolating weight `(‖x‖ ‖y‖) ^ ((α + β) / 2)`
give at most `1`. -/
private theorem rpow_mul_rpow_mul_rpow_neg_le_one {x y : ℂ} {α β : ℝ}
    (h : ‖x‖ ^ ((α - β) / 2) ≤ ‖y‖ ^ ((α - β) / 2)) :
    ‖x‖ ^ α * ‖y‖ ^ β * (‖x‖ ^ (-((α + β) / 2)) * ‖y‖ ^ (-((α + β) / 2))) ≤ 1 := by
  -- If `x = 0` or `y = 0`, a factor `0 ^ e` with `e ≠ 0` vanishes unless `α = β = 0`.
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne α 0 with rfl | hα
    · rcases eq_or_ne β 0 with rfl | hβ
      · simp
      · simp [Real.zero_rpow (neg_ne_zero.2 (div_ne_zero hβ two_ne_zero))]
    · simp [Real.zero_rpow hα]
  rcases eq_or_ne y 0 with rfl | hy
  · rcases eq_or_ne β 0 with rfl | hβ
    · rcases eq_or_ne α 0 with rfl | hα
      · simp
      · simp [Real.zero_rpow (neg_ne_zero.2 (div_ne_zero hα two_ne_zero))]
    · simp [Real.zero_rpow hβ]
  have hx' := norm_pos_iff.2 hx
  have hy' := norm_pos_iff.2 hy
  have e₁ : ‖x‖ ^ α * ‖x‖ ^ (-((α + β) / 2)) = ‖x‖ ^ ((α - β) / 2) := by
    rw [← Real.rpow_add hx']; ring_nf
  have e₂ : ‖y‖ ^ β * ‖y‖ ^ (-((α + β) / 2)) = (‖y‖ ^ ((α - β) / 2))⁻¹ := by
    rw [← Real.rpow_add hy', ← Real.rpow_neg hy'.le]; ring_nf
  calc ‖x‖ ^ α * ‖y‖ ^ β * (‖x‖ ^ (-((α + β) / 2)) * ‖y‖ ^ (-((α + β) / 2)))
      = ‖x‖ ^ ((α - β) / 2) * (‖y‖ ^ ((α - β) / 2))⁻¹ := by rw [← e₁, ← e₂]; ring
    _ ≤ ‖y‖ ^ ((α - β) / 2) * (‖y‖ ^ ((α - β) / 2))⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hy' _).ne'

/-- The holomorphic weight `∑ i, γ i (L i z + conj (L i (a + b - conj z)))` whose exponential has
modulus `∏ i, (‖G i z‖ ‖G i (a + b - conj z)‖) ^ γ i` when `L i` is a logarithm of `G i`. -/
private def weight (s : Finset ι) (a b : ℝ) (γ : ι → ℝ) (L : ι → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, (γ i : ℂ) * (L i z + conj (L i (reflect a b z)))

private theorem norm_exp_neg_weight {s : Finset ι} {γ : ι → ℝ} {G L : ι → ℂ → ℂ}
    (hLG : ∀ i ∈ s, ∀ z ∈ re ⁻¹' Icc a b, exp (L i z) = G i z) {z : ℂ}
    (hz : z ∈ re ⁻¹' Icc a b) :
    ‖exp (-weight s a b γ L z)‖ =
      ∏ i ∈ s, ‖G i z‖ ^ (-γ i) * ‖G i (reflect a b z)‖ ^ (-γ i) := by
  rw [weight, ← Finset.sum_neg_distrib, exp_sum, norm_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← hLG i hi z hz, ← hLG i hi _ (reflect_mem_Icc hz)]
  simp only [norm_exp, ← Real.exp_mul, ← Real.exp_add]
  simp only [neg_re, mul_re, ofReal_re, add_re, conj_re, ofReal_im, add_im, conj_im, zero_mul,
    sub_zero, mul_neg, Real.exp_eq_exp]
  ring

private theorem diffContOnCl_weight {s : Finset ι} {γ : ι → ℝ} {L : ι → ℂ → ℂ}
    (hL : ∀ i ∈ s, DiffContOnCl ℂ (L i) (re ⁻¹' Ioo a b)) :
    DiffContOnCl ℂ (weight s a b γ L) (re ⁻¹' Ioo a b) := by
  have hi : ∀ i ∈ s, DiffContOnCl ℂ
      (fun z ↦ (γ i : ℂ) * (L i z + conj (L i (reflect a b z)))) (re ⁻¹' Ioo a b) :=
    fun i hi ↦ ((hL i hi).add (diffContOnCl_conj_comp_reflect (hL i hi))).const_smul (γ i : ℂ)
  exact ⟨DifferentiableOn.fun_sum fun i h ↦ (hi i h).differentiableOn,
    continuousOn_finsetSum _ fun i h ↦ (hi i h).continuousOn⟩

/-- The boundary estimate of the midpoint case: the product of the edge values of `f` divided by
the interpolating weight is at most `1`. -/
private theorem norm_mul_norm_mul_prod_rpow_neg_le_one {s : Finset ι} {f : ℂ → ℂ}
    {G : ι → ℂ → ℂ} {α β : ι → ℝ}
    (hcmp : ∀ i ∈ s, ∀ t : ℝ,
      ‖G i (a + t * I)‖ ^ ((α i - β i) / 2) ≤ ‖G i (b + t * I)‖ ^ ((α i - β i) / 2))
    (ha : ∀ t : ℝ, ‖f (a + t * I)‖ ≤ ∏ i ∈ s, ‖G i (a + t * I)‖ ^ α i)
    (hb : ∀ t : ℝ, ‖f (b + t * I)‖ ≤ ∏ i ∈ s, ‖G i (b + t * I)‖ ^ β i) (t : ℝ) :
    ‖f (a + t * I)‖ * ‖f (b + t * I)‖ * ∏ i ∈ s, ‖G i (a + t * I)‖ ^ (-((α i + β i) / 2)) *
      ‖G i (b + t * I)‖ ^ (-((α i + β i) / 2)) ≤ 1 := by
  calc _ ≤ (∏ i ∈ s, ‖G i (a + t * I)‖ ^ α i) * (∏ i ∈ s, ‖G i (b + t * I)‖ ^ β i) *
        ∏ i ∈ s, ‖G i (a + t * I)‖ ^ (-((α i + β i) / 2)) *
          ‖G i (b + t * I)‖ ^ (-((α i + β i) / 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ by positivity)
        exact mul_le_mul (ha t) (hb t) (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ by positivity)
    _ = ∏ i ∈ s, ‖G i (a + t * I)‖ ^ α i * ‖G i (b + t * I)‖ ^ β i *
        (‖G i (a + t * I)‖ ^ (-((α i + β i) / 2)) * ‖G i (b + t * I)‖ ^ (-((α i + β i) / 2))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ by positivity) fun i hi ↦
        rpow_mul_rpow_mul_rpow_neg_le_one (hcmp i hi t)

/-- From `x ^ 2 ∏ (y i ^ γ i) ^ (-2) ≤ 1` to `x ≤ ∏ y i ^ γ i`, for `y i > 0`. -/
private theorem le_prod_rpow_of_mul_self_mul_prod_le_one {s : Finset ι} {x : ℝ} {y γ : ι → ℝ}
    (hy : ∀ i ∈ s, 0 < y i)
    (h : x * x * ∏ i ∈ s, y i ^ (-γ i) * y i ^ (-γ i) ≤ 1) : x ≤ ∏ i ∈ s, y i ^ γ i := by
  have hM : 0 < ∏ i ∈ s, y i ^ γ i := Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (hy i hi) _
  have hprod : ∏ i ∈ s, y i ^ (-γ i) * y i ^ (-γ i) =
      (∏ i ∈ s, y i ^ γ i)⁻¹ * (∏ i ∈ s, y i ^ γ i)⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Real.rpow_neg (hy i hi).le]
  rw [hprod, ← mul_inv, mul_inv_le_iff₀ (by positivity), one_mul] at h
  nlinarith

/-- **The midpoint case.** Under the hypotheses of the main theorem, with the monotonicity replaced
by the comparison of the two edges that it implies, the bound holds on the middle line with the
average exponents `(α i + β i) / 2`. -/
private theorem norm_le_prod_rpow_midpoint {s : Finset ι} (hab : a < b) {f : ℂ → ℂ}
    {G L : ι → ℂ → ℂ} {α β : ι → ℝ}
    (hf : DiffContOnCl ℂ f (re ⁻¹' Ioo a b)) (hfB : StripGrowth a b f)
    (hL : ∀ i ∈ s, DiffContOnCl ℂ (L i) (re ⁻¹' Ioo a b))
    (hLG : ∀ i ∈ s, ∀ z ∈ re ⁻¹' Icc a b, exp (L i z) = G i z)
    (hGB : ∀ i ∈ s, StripGrowth a b fun z ↦ ‖G i z‖ ^ (-((α i + β i) / 2)))
    (hcmp : ∀ i ∈ s, ∀ t : ℝ,
      ‖G i (a + t * I)‖ ^ ((α i - β i) / 2) ≤ ‖G i (b + t * I)‖ ^ ((α i - β i) / 2))
    (ha : ∀ t : ℝ, ‖f (a + t * I)‖ ≤ ∏ i ∈ s, ‖G i (a + t * I)‖ ^ α i)
    (hb : ∀ t : ℝ, ‖f (b + t * I)‖ ≤ ∏ i ∈ s, ‖G i (b + t * I)‖ ^ β i) (t : ℝ) :
    ‖f (((a + b) / 2 : ℝ) + t * I)‖ ≤
      ∏ i ∈ s, ‖G i (((a + b) / 2 : ℝ) + t * I)‖ ^ ((α i + β i) / 2) := by
  set γ : ι → ℝ := fun i ↦ (α i + β i) / 2
  -- `Q z = f z * conj (f (a + b - conj z)) * exp (-weight z)` is holomorphic on the strip.
  set Q : ℂ → ℂ := fun z ↦ f z * conj (f (reflect a b z)) * exp (-weight s a b γ L z)
  have hQd : DiffContOnCl ℂ Q (re ⁻¹' Ioo a b) := by
    have hw := diffContOnCl_weight (γ := γ) hL
    have hF := diffContOnCl_conj_comp_reflect hf
    exact ⟨(hf.differentiableOn.mul hF.differentiableOn).mul hw.differentiableOn.neg.cexp,
      (hf.continuousOn.mul hF.continuousOn).mul hw.continuousOn.neg.cexp⟩
  have hnorm : ∀ z ∈ re ⁻¹' Icc a b, ‖Q z‖ = ‖f z‖ * ‖f (reflect a b z)‖ *
      ∏ i ∈ s, ‖G i z‖ ^ (-γ i) * ‖G i (reflect a b z)‖ ^ (-γ i) := fun z hz ↦ by
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_exp_neg_weight hLG hz]
  -- Its growth is admissible.
  have hQB : StripGrowth a b Q := by
    refine ((hfB.norm.mul hfB.norm.comp_reflect).mul
      (StripGrowth.prod fun i hi ↦ (hGB i hi).mul (hGB i hi).comp_reflect)).of_isBigO
      (Asymptotics.IsBigO.of_bound' (eventually_inf_principal.2 (Eventually.of_forall
        fun z hz ↦ ?_)))
    rw [hnorm z (Ioo_subset_Icc_self hz)]
    exact Real.le_norm_self _
  -- `‖Q‖` is symmetric under the reflection, and at most `1` on the line `re z = a` by the edge
  -- bounds and the comparison of the edges; so it is at most `1` on both boundary lines.
  have hsymm : ∀ z ∈ re ⁻¹' Icc a b, ‖Q (reflect a b z)‖ = ‖Q z‖ := fun z hz ↦ by
    rw [hnorm _ (reflect_mem_Icc hz), hnorm z hz, reflect_reflect, mul_comm ‖f (reflect a b z)‖]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ mul_comm _ _)
  have hedge_a : ∀ t : ℝ, ‖Q (a + t * I)‖ ≤ 1 := fun t ↦ by
    rw [hnorm _ (ofReal_add_mul_I_mem (left_mem_Icc.2 hab.le) t), reflect_ofReal_add_mul_I,
      add_sub_cancel_left]
    exact norm_mul_norm_mul_prod_rpow_neg_le_one hcmp ha hb t
  have hedge : ∀ z : ℂ, z.re = a ∨ z.re = b → ‖Q z‖ ≤ 1 := by
    rintro z (h | h) <;> rw [← re_add_im z, h]
    · exact hedge_a z.im
    · rw [← hsymm _ (ofReal_add_mul_I_mem (right_mem_Icc.2 hab.le) _), reflect_ofReal_add_mul_I,
        add_sub_cancel_right]
      exact hedge_a z.im
  -- The Phragmén–Lindelöf principle bounds `Q` on the middle line, where it is `‖f‖ ^ 2` divided
  -- by the square of the interpolating product.
  have hz₀ := ofReal_add_mul_I_mem (a := a) (b := b) (σ := (a + b) / 2) ⟨by linarith, by linarith⟩ t
  have hRz₀ : reflect a b (((a + b) / 2 : ℝ) + t * I) = ((a + b) / 2 : ℝ) + t * I := by
    rw [reflect_ofReal_add_mul_I, show a + b - (a + b) / 2 = (a + b) / 2 by ring]
  have hQz₀ : ‖Q (((a + b) / 2 : ℝ) + t * I)‖ ≤ 1 := PhragmenLindelof.vertical_strip hQd
    (stripGrowth_iff.1 hQB) (fun z hz ↦ hedge z (Or.inl hz)) (fun z hz ↦ hedge z (Or.inr hz))
    hz₀.1 hz₀.2
  rw [hnorm _ hz₀, hRz₀] at hQz₀
  exact le_prod_rpow_of_mul_self_mul_prod_le_one
    (fun i hi ↦ by rw [← hLG i hi _ hz₀]; exact norm_pos_iff.2 (exp_ne_zero _)) hQz₀

/-! ### The interpolation bound -/

/-- The interpolated exponent `(α (b - σ) + β (σ - a)) / (b - a)` at `σ = (u + v) / 2` is the
average of its values at `σ = u` and `σ = v`. -/
private theorem interp_mid (α β u v : ℝ) :
    (α * (b - (u + v) / 2) + β * ((u + v) / 2 - a)) / (b - a) =
      ((α * (b - u) + β * (u - a)) / (b - a) + (α * (b - v) + β * (v - a)) / (b - a)) / 2 := by
  ring

/-- The interpolated exponent `(α (b - σ) + β (σ - a)) / (b - a)` at a point `σ` of `[a, b]` lies
between `α` and `β`. -/
private theorem interp_mem_Icc (hab : a < b) (α β : ℝ) {σ : ℝ} (hσ : σ ∈ Icc a b) :
    (α * (b - σ) + β * (σ - a)) / (b - a) ∈ Icc (min α β) (max α β) := by
  have h₁ := sub_nonneg.2 hσ.2
  have h₂ := sub_nonneg.2 hσ.1
  constructor
  · rw [le_div_iff₀ (sub_pos.2 hab)]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left α β) h₁,
      mul_le_mul_of_nonneg_right (min_le_right α β) h₂]
  · rw [div_le_iff₀ (sub_pos.2 hab)]
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left α β) h₁,
      mul_le_mul_of_nonneg_right (le_max_right α β) h₂]

/-- One bisection step: the bound on two lines `re z = u` and `re z = v` of the strip gives it on
the line `re z = (u + v) / 2`, by the midpoint case on the strip `u ≤ re z ≤ v`. -/
private theorem norm_le_prod_rpow_interp_midpoint {s : Finset ι} {f : ℂ → ℂ} {G L : ι → ℂ → ℂ}
    {α β : ι → ℝ} (hf : DiffContOnCl ℂ f (re ⁻¹' Ioo a b)) (hfB : StripGrowth a b f)
    (hL : ∀ i ∈ s, DiffContOnCl ℂ (L i) (re ⁻¹' Ioo a b))
    (hLG : ∀ i ∈ s, ∀ z ∈ re ⁻¹' Icc a b, exp (L i z) = G i z)
    (hGlow : ∀ i ∈ s, 0 < α i ∨ 0 < β i → StripGrowth a b fun z ↦ (G i z)⁻¹)
    (hGup : ∀ i ∈ s, α i < 0 ∨ β i < 0 → StripGrowth a b (G i))
    (hmono : ∀ i ∈ s, β i < α i → ∀ t : ℝ, MonotoneOn (fun σ : ℝ ↦ ‖G i (σ + t * I)‖) (Icc a b))
    (hanti : ∀ i ∈ s, α i < β i → ∀ t : ℝ, AntitoneOn (fun σ : ℝ ↦ ‖G i (σ + t * I)‖) (Icc a b))
    {u v : ℝ} (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b)
    (hu : ∀ t : ℝ, ‖f (u + t * I)‖ ≤
      ∏ i ∈ s, ‖G i (u + t * I)‖ ^ ((α i * (b - u) + β i * (u - a)) / (b - a)))
    (hv : ∀ t : ℝ, ‖f (v + t * I)‖ ≤
      ∏ i ∈ s, ‖G i (v + t * I)‖ ^ ((α i * (b - v) + β i * (v - a)) / (b - a))) (t : ℝ) :
    ‖f (((u + v) / 2 : ℝ) + t * I)‖ ≤ ∏ i ∈ s, ‖G i (((u + v) / 2 : ℝ) + t * I)‖ ^
      ((α i * (b - (u + v) / 2) + β i * ((u + v) / 2 - a)) / (b - a)) := by
  have hab : a < b := (hau.trans_lt huv).trans_le hvb
  set e : ι → ℝ → ℝ := fun i σ ↦ (α i * (b - σ) + β i * (σ - a)) / (b - a)
  have hsub : re ⁻¹' Ioo u v ⊆ re ⁻¹' Ioo a b := preimage_mono (Ioo_subset_Ioo hau hvb)
  have hsubc : re ⁻¹' Icc u v ⊆ re ⁻¹' Icc a b := preimage_mono (Icc_subset_Icc hau hvb)
  have hua : u ∈ Icc a b := ⟨hau, huv.le.trans hvb⟩
  have hva : v ∈ Icc a b := ⟨hau.trans huv.le, hvb⟩
  simp only [interp_mid]
  refine norm_le_prod_rpow_midpoint (α := fun i ↦ e i u) (β := fun i ↦ e i v) huv
    (hf.mono hsub) (hfB.mono hau hvb) (fun i hi ↦ (hL i hi).mono hsub)
    (fun i hi z hz ↦ hLG i hi z (hsubc hz)) (fun i hi ↦ ?_) (fun i hi t ↦ ?_) hu hv t
  · -- The growth of the weight: its exponent is positive only if `α i` or `β i` is, and negative
    -- only if `α i` or `β i` is, since the interpolated exponents lie between `α i` and `β i`.
    have heu : e i u ∈ Icc (min (α i) (β i)) (max (α i) (β i)) := interp_mem_Icc hab _ _ hua
    have hev : e i v ∈ Icc (min (α i) (β i)) (max (α i) (β i)) := interp_mem_Icc hab _ _ hva
    refine (stripGrowth_norm_rpow_neg (fun h ↦ hGlow i hi ?_) (fun h ↦ hGup i hi ?_)).mono hau hvb
    · by_contra! h'
      linarith [heu.2, hev.2, max_le h'.1 h'.2]
    · by_contra! h'
      linarith [heu.1, hev.1, le_min h'.1 h'.2]
  · -- The comparison of the two edges, from the monotonicity of `‖G i‖` in `σ`.
    have hd : (e i u - e i v) / 2 = (α i - β i) * ((v - u) / (2 * (b - a))) := by
      simp only [e]; field_simp; ring
    have hpos : 0 < (v - u) / (2 * (b - a)) := by positivity
    have hv₀ : 0 < ‖G i (v + t * I)‖ := by
      rw [← hLG i hi _ (ofReal_add_mul_I_mem hva t)]; exact norm_pos_iff.2 (exp_ne_zero _)
    rw [hd]
    rcases lt_trichotomy (β i) (α i) with h | h | h
    · exact Real.rpow_le_rpow (norm_nonneg _) (hmono i hi h t hua hva huv.le)
        (mul_nonneg (by linarith) hpos.le)
    · simp [h]
    · exact Real.rpow_le_rpow_of_nonpos hv₀ (hanti i hi h t hua hva huv.le)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)

/-- The lines `re z = σ`, `σ ∈ [a, b]`, on which the interpolation bound holds form a closed set,
by continuity in `σ`. -/
private theorem isClosed_setOf_norm_le_prod_rpow {s : Finset ι} {f : ℂ → ℂ}
    {G : ι → ℂ → ℂ} {α β : ι → ℝ} (hf : DiffContOnCl ℂ f (re ⁻¹' Ioo a b))
    (hG : ∀ i ∈ s, DiffContOnCl ℂ (G i) (re ⁻¹' Ioo a b))
    (hG₀ : ∀ i ∈ s, ∀ z ∈ re ⁻¹' Icc a b, G i z ≠ 0) :
    IsClosed {σ | σ ∈ Icc a b ∧ ∀ t : ℝ, ‖f (σ + t * I)‖ ≤
      ∏ i ∈ s, ‖G i (σ + t * I)‖ ^ ((α i * (b - σ) + β i * (σ - a)) / (b - a))} := by
  rcases le_or_gt b a with hba | hab
  · -- A subset of the degenerate interval `[a, b]` has at most one point.
    refine Subsingleton.isClosed ((subsingleton_Icc_of_ge hba).anti ?_)
    exact fun _ hσ ↦ hσ.1
  have hcont : ∀ t : ℝ, ContinuousOn (fun σ : ℝ ↦ (σ : ℂ) + t * I) (Icc a b) := fun t ↦ by
    fun_prop
  have hmaps : ∀ t : ℝ, MapsTo (fun σ : ℝ ↦ (σ : ℂ) + t * I) (Icc a b) (verticalClosedStrip a b) :=
    fun t _ hσ ↦ by rw [verticalClosedStrip]; exact ofReal_add_mul_I_mem hσ t
  have hf' : DiffContOnCl ℂ f (verticalStrip a b) := by rwa [verticalStrip]
  have hG' : ∀ i ∈ s, DiffContOnCl ℂ (G i) (verticalStrip a b) := by rwa [verticalStrip]
  have : {σ | σ ∈ Icc a b ∧ ∀ t : ℝ, ‖f (σ + t * I)‖ ≤
      ∏ i ∈ s, ‖G i (σ + t * I)‖ ^ ((α i * (b - σ) + β i * (σ - a)) / (b - a))} =
      ⋂ t : ℝ, {σ ∈ Icc a b | ‖f (σ + t * I)‖ ≤
        ∏ i ∈ s, ‖G i (σ + t * I)‖ ^ ((α i * (b - σ) + β i * (σ - a)) / (b - a))} := by
    ext σ
    simp only [mem_ofPred_eq, mem_iInter, forall_and, forall_const]
  rw [this]
  refine isClosed_iInter fun t ↦ isClosed_Icc.isClosed_le
    (((hf'.continuousOn_verticalClosedStrip hab).comp (hcont t) (hmaps t)).norm)
    (continuousOn_finsetProd _ fun i hi ↦ ContinuousOn.rpow
      (((hG' i hi).continuousOn_verticalClosedStrip hab).comp (hcont t) (hmaps t)).norm
      (by fun_prop) fun σ hσ ↦ Or.inl (norm_ne_zero_iff.2 (hG₀ i hi _ (ofReal_add_mul_I_mem hσ t))))

/-- **The Phragmén–Lindelöf principle with products of powers on the edges** (Fiori). Let `f` be
holomorphic on the open strip `a < re s < b`, continuous on its closure, with
`f s = O(exp (B exp (c |im s|)))` as `|im s| → ∞` inside the open strip, for some `B` and some
`c < π / (b - a)`. Let `G i`, `i ∈ s`, be holomorphic on the open strip, continuous and nowhere
zero on its closure. If `α i > 0` or `β i > 0`, suppose `(G i s)⁻¹ = O(exp (B' exp (c' |im s|)))`,
and if `α i < 0` or `β i < 0`, suppose `G i s = O(exp (B' exp (c' |im s|)))`, in both cases as
`|im s| → ∞` inside the open strip, for some `B'` and some `c' < π / (b - a)` that may depend on
`i`. Suppose that
`σ ↦ ‖G i (σ + it)‖` is monotone on `[a, b]` when `β i < α i` and antitone when `α i < β i`. If
`‖f (a + it)‖ ≤ ∏ i ∈ s, ‖G i (a + it)‖ ^ α i` and `‖f (b + it)‖ ≤ ∏ i ∈ s, ‖G i (b + it)‖ ^ β i`
for all real `t`, then for `a ≤ re z ≤ b`,
`‖f z‖ ≤ ∏ i ∈ s, ‖G i z‖ ^ ((α i (b - re z) + β i (re z - a)) / (b - a))`. -/
theorem norm_le_prod_rpow_interp {s : Finset ι} (hab : a < b) {f : ℂ → ℂ} {G : ι → ℂ → ℂ}
    {α β : ι → ℝ} (hf : DiffContOnCl ℂ f (re ⁻¹' Ioo a b))
    (hfB : ∃ c < π / (b - a), ∃ B, f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
      fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))
    (hG : ∀ i ∈ s, DiffContOnCl ℂ (G i) (re ⁻¹' Ioo a b))
    (hG₀ : ∀ i ∈ s, ∀ z ∈ re ⁻¹' Icc a b, G i z ≠ 0)
    (hGlow : ∀ i ∈ s, 0 < α i ∨ 0 < β i → ∃ c < π / (b - a), ∃ B,
      (fun z ↦ (G i z)⁻¹) =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))
    (hGup : ∀ i ∈ s, α i < 0 ∨ β i < 0 → ∃ c < π / (b - a), ∃ B,
      G i =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))
    (hmono : ∀ i ∈ s, β i < α i → ∀ t : ℝ, MonotoneOn (fun σ : ℝ ↦ ‖G i (σ + t * I)‖) (Icc a b))
    (hanti : ∀ i ∈ s, α i < β i → ∀ t : ℝ, AntitoneOn (fun σ : ℝ ↦ ‖G i (σ + t * I)‖) (Icc a b))
    (ha : ∀ t : ℝ, ‖f (a + t * I)‖ ≤ ∏ i ∈ s, ‖G i (a + t * I)‖ ^ α i)
    (hb : ∀ t : ℝ, ‖f (b + t * I)‖ ≤ ∏ i ∈ s, ‖G i (b + t * I)‖ ^ β i)
    {z : ℂ} (hza : a ≤ z.re) (hzb : z.re ≤ b) :
    ‖f z‖ ≤ ∏ i ∈ s, ‖G i z‖ ^ ((α i * (b - z.re) + β i * (z.re - a)) / (b - a)) := by
  classical
  -- Name the growth hypotheses and choose logarithms of the factors.
  have hGlow' : ∀ i ∈ s, 0 < α i ∨ 0 < β i → StripGrowth a b fun z ↦ (G i z)⁻¹ :=
    fun i hi h ↦ stripGrowth_iff.2 (hGlow i hi h)
  have hGup' : ∀ i ∈ s, α i < 0 ∨ β i < 0 → StripGrowth a b (G i) :=
    fun i hi h ↦ stripGrowth_iff.2 (hGup i hi h)
  have hlog : ∀ i, ∃ L : ℂ → ℂ, i ∈ s → DiffContOnCl ℂ L (re ⁻¹' Ioo a b) ∧
      ∀ z ∈ re ⁻¹' Icc a b, exp (L z) = G i z := fun i ↦ by
    by_cases hi : i ∈ s
    · have hGi : DiffContOnCl ℂ (G i) (verticalStrip a b) := by rw [verticalStrip]; exact hG i hi
      have hGi₀ : ∀ z ∈ verticalClosedStrip a b, G i z ≠ 0 := by
        rw [verticalClosedStrip]; exact hG₀ i hi
      obtain ⟨L, hLd, hLe⟩ := hGi.exists_eqOn_exp_comp_verticalClosedStrip hGi₀
      rw [verticalStrip] at hLd
      rw [verticalClosedStrip] at hLe
      exact ⟨L, fun _ ↦ ⟨hLd, fun z hz ↦ hLe hz⟩⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose L hL using hlog
  -- The set of lines `re z = σ` of the strip on which the bound holds is closed, contains both
  -- boundary lines and is closed under midpoints, so it is all of `[a, b]`.
  set P : ℝ → Prop := fun σ ↦ ∀ t : ℝ, ‖f (σ + t * I)‖ ≤
    ∏ i ∈ s, ‖G i (σ + t * I)‖ ^ ((α i * (b - σ) + β i * (σ - a)) / (b - a))
  have hclosed : IsClosed {σ | σ ∈ Icc a b ∧ P σ} := isClosed_setOf_norm_le_prod_rpow hf hG hG₀
  -- At the two ends the interpolated exponents are `α i` and `β i`.
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hea : ∀ i, (α i * (b - a) + β i * (a - a)) / (b - a) = α i := fun i ↦ by
    field_simp; ring
  have heb : ∀ i, (α i * (b - b) + β i * (b - a)) / (b - a) = β i := fun i ↦ by
    field_simp; ring
  have hend_a : a ∈ {σ | σ ∈ Icc a b ∧ P σ} :=
    ⟨left_mem_Icc.2 hab.le, fun t ↦ by simpa only [hea] using ha t⟩
  have hend_b : b ∈ {σ | σ ∈ Icc a b ∧ P σ} :=
    ⟨right_mem_Icc.2 hab.le, fun t ↦ by simpa only [heb] using hb t⟩
  have hstep : ∀ u ∈ {σ | σ ∈ Icc a b ∧ P σ}, ∀ v ∈ {σ | σ ∈ Icc a b ∧ P σ}, u < v →
      (u + v) / 2 ∈ {σ | σ ∈ Icc a b ∧ P σ} := fun u hu v hv huv ↦
    ⟨⟨by linarith [hu.1.1], by linarith [hv.1.2]⟩, norm_le_prod_rpow_interp_midpoint hf
      (stripGrowth_iff.2 hfB) (fun i hi ↦ (hL i hi).1) (fun i hi ↦ (hL i hi).2) hGlow' hGup' hmono
      hanti hu.1.1 huv hv.1.2 hu.2 hv.2⟩
  have hconv : Convex ℝ {σ | σ ∈ Icc a b ∧ P σ} := hclosed.convex_of_midpoint_mem fun u hu v hv ↦ by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [midpoint_eq_add_div_two]; exact hstep u hu v hv huv
    · rwa [midpoint_self]
    · rw [midpoint_eq_add_div_two, add_comm]; exact hstep v hv u hu hvu
  have hall := hconv.segment_subset hend_a hend_b
  rw [segment_eq_Icc hab.le] at hall
  simpa only [re_add_im] using (hall ⟨hza, hzb⟩).2 z.im

end TauCeti.PhragmenLindelof
