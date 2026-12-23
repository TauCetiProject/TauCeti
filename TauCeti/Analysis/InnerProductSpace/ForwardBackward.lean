/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Resolvent
import TauCeti.Analysis.InnerProductSpace.KrasnoselskiiMann

/-!
# Forward–backward splitting

Let `Γ ⊆ E × E` be a maximal monotone set in a real Hilbert space and let `C : E → E` be
`β`-cocoercive, `β * ‖C u - C v‖ ^ 2 ≤ ⟪u - v, C u - C v⟫`. A zero of `Γ + C` is a point `z` with
`(z, -C z) ∈ Γ`. The relaxed forward–backward algorithm with step `γ` and relaxation parameters
`θ n` takes a forward (explicit) step along `-C` and a backward (implicit) resolvent step for `Γ`:

  `x (n + 1) = x n + θ n • (J_{γΓ} (x n - γ • C (x n)) - x n)`.

For `0 < γ < 2β`, `δ = 2 - γ / (2β)`, `θ n ∈ [0, δ]` and `∑ θ n * (δ - θ n)` divergent, the
iterates converge weakly to a zero of `Γ + C`, and `C (x n) → C z` in norm for every zero `z`
(`Maximal.forwardBackward_weakTendsto`). Weak convergence is convergence of
`toWeakSpace ℝ E ∘ x` in Mathlib's weak topology `WeakSpace ℝ E`. For `Γ` the subdifferential of
a convex function and `C` the gradient of a smooth convex function this is proximal gradient
descent.

## Main results

* `norm_sub_smul_sub_sq_add_le`: a forward step along a `β`-cocoercive pair contracts squared
  distances by `γ * (2β - γ) * ‖C x - C y‖ ^ 2`.
* `FirmlyNonexpansiveOn.norm_sub_sq_add_mul_norm_sub_sq_le`: the composition of a firmly
  nonexpansive map with a forward step `x ↦ x - γ • C x` is averaged, with the constant
  `1 - γ / (2β)`; by `TauCeti.lipschitzOnWith_add_smul_sub` its relaxation by `2 - γ / (2β)` is
  nonexpansive.
* `Maximal.resolvent_sub_smul_eq_self_iff`: the fixed points of the forward–backward map are the
  zeros of `Γ + C`.
* `Maximal.forwardBackward_weakTendsto`: weak convergence of the forward–backward iterates to a
  zero of `Γ + C`, and strong convergence of `C (x n)`.

## Proof

The forward–backward map `T x = J_{γΓ} (x - γ • C x)` is averaged, so its relaxation
`R = id + δ • (T - id)` is nonexpansive and the iteration is the Krasnosel'skii–Mann iteration of
`R` with parameters `θ n / δ` (`TauCeti.krasnoselskiiMann`). The fixed points of `R` are those of
`T`, which are the zeros of `Γ + C`. For a zero `z`, the forward step and nonexpansiveness of the
resolvent give `γ * (2β - γ) * ‖C x - C z‖ ^ 2 ≤ ‖x - z‖ ^ 2 - ‖T x - z‖ ^ 2`, and the right side
tends to zero along the iterates because they are bounded and `T (x n) - x n → 0`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017: Propositions 4.35, 4.39 and 4.44
  (averaged operators), Proposition 26.1(iv) and Theorem 26.14(i)–(ii), p. 478.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A forward step along a cocoercive pair contracts squared distances: if
`β * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫` and `0 ≤ γ`, then
`‖(x - γ • u) - (y - γ • v)‖ ^ 2 + γ * (2 * β - γ) * ‖u - v‖ ^ 2 ≤ ‖x - y‖ ^ 2`. With `u = C x`
and `v = C y` for a `β`-cocoercive `C`, this is Bauschke–Combettes, Proposition 4.39, in the form
used for forward steps. -/
theorem norm_sub_smul_sub_sq_add_le {β γ : ℝ} {x y u v : E}
    (hC : β * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫) (hγ : 0 ≤ γ) :
    ‖(x - γ • u) - (y - γ • v)‖ ^ 2 + γ * (2 * β - γ) * ‖u - v‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have h : (x - γ • u) - (y - γ • v) = (x - y) - γ • (u - v) := by module
  rw [h, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hC hγ]

/-- **Forward–backward maps are averaged** (Bauschke–Combettes, Propositions 4.39 and 4.44). Let
`J` be firmly nonexpansive on `s`, let `β * ‖C x - C y‖ ^ 2 ≤ ⟪x - y, C x - C y⟫` with `0 < β`,
and let `0 ≤ γ`. If the forward steps `x - γ • C x` and `y - γ • C y` lie in `s`, then the map
`T z = J (z - γ • C z)` satisfies
`‖T x - T y‖ ^ 2 + (1 - γ / (2β)) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2`.
For `γ < 2β` this says that `T` is `1 / (2 - γ / (2β))`-averaged. -/
theorem FirmlyNonexpansiveOn.norm_sub_sq_add_mul_norm_sub_sq_le {J C : E → E} {s : Set E}
    (hJ : FirmlyNonexpansiveOn J s) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) {x y : E}
    (hx : x - γ • C x ∈ s) (hy : y - γ • C y ∈ s)
    (hC : β * ‖C x - C y‖ ^ 2 ≤ ⟪x - y, C x - C y⟫) :
    ‖J (x - γ • C x) - J (y - γ • C y)‖ ^ 2 +
        (1 - γ / (2 * β)) * ‖(x - J (x - γ • C x)) - (y - J (y - γ • C y))‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
  have hfirm := FirmlyNonexpansiveOn.iff_norm_sub_sq_add_le.1 hJ _ hx _ hy
  set a := x - y
  set b := J (x - γ • C x) - J (y - γ • C y)
  set c := C x - C y
  have hres : (x - J (x - γ • C x)) - (y - J (y - γ • C y)) = a - b := by
    simp only [a, b]; abel
  have hres' : (x - γ • C x - J (x - γ • C x)) - (y - γ • C y - J (y - γ • C y)) =
      (a - b) - γ • c := by
    simp only [a, b, c]; module
  have hin : (x - γ • C x) - (y - γ • C y) = a - γ • c := by
    simp only [a, c]; module
  rw [hres', hin] at hfirm
  rw [hres]
  have h2β : (0 : ℝ) < 2 * β := by positivity
  -- Firm nonexpansiveness, cocoercivity scaled by `4βγ`, and `γ • hsq` combine linearly.
  have key : 2 * β * ‖b‖ ^ 2 + (2 * β - γ) * ‖a - b‖ ^ 2 ≤ 2 * β * ‖a‖ ^ 2 := by
    have hsq : 0 ≤ ‖(a - b) - (2 * β) • c‖ ^ 2 := sq_nonneg _
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm a b, real_inner_comm a c,
      real_inner_comm b c] at hfirm hsq hC ⊢
    nlinarith [mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ 4 * β * γ),
      mul_nonneg hγ hsq, mul_le_mul_of_nonneg_left hfirm h2β.le]
  rw [one_sub_div h2β.ne', div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ h2β]
  linarith

variable [CompleteSpace E] {Γ : Set (E × E)}

/-- **Fixed points of forward–backward maps** (Bauschke–Combettes, Proposition 26.1(iv)): for a
maximal monotone `Γ` in a real Hilbert space and `γ > 0`, `J_{γΓ} (z - γ • u) = z` exactly when
`(z, -u) ∈ Γ`. With `u = C z` the fixed points of `x ↦ J_{γΓ} (x - γ • C x)` are the zeros of
`Γ + C`. -/
theorem _root_.Maximal.resolvent_sub_smul_eq_self_iff
    (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ) {γ : ℝ} (hγ : 0 < γ) {z u : E} :
    resolvent Γ γ (z - γ • u) = z ↔ (z, -u) ∈ Γ := by
  have hstep : γ⁻¹ • (z - γ • u - z) = -u := by
    rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ hΓ.prop.resolvent_eq hγ (by rwa [hstep])⟩
  have hmem := resolvent_mem ((resolvent_spec hΓ hγ).1 (z - γ • u))
  rwa [h, hstep] at hmem

/-- Along a sequence that stays within `M` of a zero `p` of `Γ + C` and whose forward–backward
residuals `J_{γΓ} (x n - γ • C (x n)) - x n` tend to zero, `C (x n) → C p`. The forward step and
nonexpansiveness of the resolvent bound `γ * (2β - γ) * ‖C (x n) - C p‖ ^ 2` by
`‖x n - p‖ ^ 2 - ‖J_{γΓ} (x n - γ • C (x n)) - p‖ ^ 2 ≤ 2 * M * ‖J_{γΓ} (x n - γ • C (x n)) - x n‖`.
-/
private theorem _root_.Maximal.tendsto_apply_of_forwardBackward
    (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ) {C : E → E} {β γ : ℝ}
    (hC : ∀ u v, β * ‖C u - C v‖ ^ 2 ≤ ⟪u - v, C u - C v⟫) (hγ : 0 < γ) (hγβ : γ < 2 * β)
    {p : E} (hp : (p, -C p) ∈ Γ) {x : ℕ → E} {M : ℝ} (hbdd : ∀ n, ‖x n - p‖ ≤ M)
    (hres : Tendsto (fun n ↦ resolvent Γ γ (x n - γ • C (x n)) - x n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ C (x n)) atTop (𝓝 (C p)) := by
  set T : E → E := fun w ↦ resolvent Γ γ (w - γ • C w)
  have hpos : 0 < γ * (2 * β - γ) := mul_pos hγ (by linarith)
  have hle (n : ℕ) : ‖C (x n) - C p‖ ^ 2 ≤ 2 * M / (γ * (2 * β - γ)) * ‖T (x n) - x n‖ := by
    -- The resolvent is nonexpansive and fixes `p - γ • C p ↦ p`.
    have hJ := (resolvent_spec hΓ hγ).2.lipschitzOnWith_one.norm_sub_le
      (mem_univ (x n - γ • C (x n))) (mem_univ (p - γ • C p))
    rw [(hΓ.resolvent_sub_smul_eq_self_iff hγ).2 hp, NNReal.coe_one, one_mul] at hJ
    have h : ‖T (x n) - p‖ ^ 2 + γ * (2 * β - γ) * ‖C (x n) - C p‖ ^ 2 ≤ ‖x n - p‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hJ 2,
        norm_sub_smul_sub_sq_add_le (hC (x n) p) hγ.le]
    have htri : ‖x n - p‖ - ‖T (x n) - p‖ ≤ ‖T (x n) - x n‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (x n - p) (T (x n) - p)
    have hTp : ‖T (x n) - p‖ ≤ ‖x n - p‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by nlinarith [mul_nonneg hpos.le (sq_nonneg ‖C (x n) - C p‖)])
    -- `‖x n - p‖ ^ 2 - ‖T (x n) - p‖ ^ 2` factors as a difference times a sum of norms.
    have hfac : ‖x n - p‖ ^ 2 - ‖T (x n) - p‖ ^ 2 ≤ ‖T (x n) - x n‖ * (2 * M) := by
      rw [sq_sub_sq, mul_comm]
      exact mul_le_mul htri (by linarith [hbdd n]) (by linarith [norm_nonneg (T (x n) - p)])
        (norm_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  have hsq : Tendsto (fun n ↦ ‖C (x n) - C p‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sq_nonneg _) hle
      (by simpa using (tendsto_norm_zero.comp hres).const_mul (2 * M / (γ * (2 * β - γ))))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- **Forward–backward splitting** (Bauschke–Combettes, Theorem 26.14(i)–(ii)). Let `Γ` be a
maximal monotone set in a real Hilbert space, `C` a `β`-cocoercive map, and `0 < γ < 2β`.
Put `δ = 2 - γ / (2β)` and let `θ n ∈ [0, δ]` with `∑ θ n * (δ - θ n)` divergent. If `Γ + C`
has a zero, then the iterates
`x (n + 1) = x n + θ n • (J_{γΓ} (x n - γ • C (x n)) - x n)` converge weakly to a zero `z` of
`Γ + C`, that is `(z, -C z) ∈ Γ`, and `C (x n) → C z` in norm for every zero `z`. -/
theorem _root_.Maximal.forwardBackward_weakTendsto (hΓ : Maximal (IsMonotoneSet (innerₗ E)) Γ)
    {C : E → E} {β : ℝ} (hC : ∀ u v, β * ‖C u - C v‖ ^ 2 ≤ ⟪u - v, C u - C v⟫)
    {γ : ℝ} (hγ : 0 < γ) (hγβ : γ < 2 * β) {θ : ℕ → ℝ}
    (hθ : ∀ n, θ n ∈ Icc (0 : ℝ) (2 - γ / (2 * β)))
    (hdiv : ¬ Summable fun n ↦ θ n * (2 - γ / (2 * β) - θ n)) (hzer : ∃ z, (z, -C z) ∈ Γ)
    {x : ℕ → E} (hx : ∀ n, x (n + 1) = x n + θ n • (resolvent Γ γ (x n - γ • C (x n)) - x n)) :
    (∃ z, (z, -C z) ∈ Γ ∧
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E z))) ∧
      ∀ z, (z, -C z) ∈ Γ → Tendsto (fun n ↦ C (x n)) atTop (𝓝 (C z)) := by
  set δ := 2 - γ / (2 * β)
  set T : E → E := fun w ↦ resolvent Γ γ (w - γ • C w)
  have hβ : 0 < β := by linarith
  have hκ : γ / (2 * β) < 1 := (div_lt_one (by positivity)).2 hγβ
  have hδ : 0 < δ := by linarith [div_pos hγ (by positivity : (0 : ℝ) < 2 * β)]
  have hfixT {z : E} : T z = z ↔ (z, -C z) ∈ Γ := hΓ.resolvent_sub_smul_eq_self_iff hγ
  -- The relaxation `R` of `T` by `δ` is nonexpansive, and the algorithm is the
  -- Krasnosel'skii–Mann iteration of `R` with parameters `θ n / δ`.
  have hR : LipschitzOnWith 1 (fun w ↦ w + δ • (T w - w)) univ := by
    refine lipschitzOnWith_add_smul_sub hδ.le fun u _ v _ ↦ ?_
    have h := (resolvent_spec hΓ hγ).2.norm_sub_sq_add_mul_norm_sub_sq_le hβ hγ.le
      (mem_univ (u - γ • C u)) (mem_univ (v - γ • C v)) (hC u v)
    rwa [show 1 - γ / (2 * β) = δ - 1 by ring] at h
  have hfixR {z : E} : z + δ • (T z - z) = z ↔ T z = z := by
    rw [add_eq_left, smul_eq_zero, or_iff_right hδ.ne', sub_eq_zero]
  obtain ⟨z₀, hz₀⟩ := hzer
  have hθ' (n : ℕ) : θ n / δ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hθ n).1 hδ.le, (div_le_one hδ).2 (hθ n).2⟩
  have hdiv' : ¬ Summable fun n ↦ θ n / δ * (1 - θ n / δ) := by
    have heq : (fun n ↦ θ n / δ * (1 - θ n / δ)) = fun n ↦ θ n * (δ - θ n) * (δ ^ 2)⁻¹ := by
      funext n; field_simp
    rwa [heq, summable_mul_right_iff (inv_ne_zero (pow_ne_zero 2 hδ.ne'))]
  have hx' (n : ℕ) : x (n + 1) = x n + (θ n / δ) • (x n + δ • (T (x n) - x n) - x n) := by
    rw [hx n, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hδ.ne']
  obtain ⟨hfej, hres, z, -, hRz, hweak⟩ := krasnoselskiiMann isClosed_univ convex_univ
    (mapsTo_univ _ _) hR ⟨z₀, mem_univ _, hfixR.2 (hfixT.2 hz₀)⟩ hθ' hdiv'
    (mem_univ _) hx'
  refine ⟨⟨z, hfixT.1 (hfixR.1 hRz), hweak⟩, fun p hp ↦ ?_⟩
  -- The residuals `T (x n) - x n` vanish and the iterates stay within `‖x 0 - p‖` of `p`.
  have hresT : Tendsto (fun n ↦ T (x n) - x n) atTop (𝓝 0) := by
    simpa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ.ne'] using hres.const_smul δ⁻¹
  exact hΓ.tendsto_apply_of_forwardBackward hC hγ hγβ hp (M := ‖x 0 - p‖)
    (fun n ↦ antitone_nat_of_succ_le (f := fun n ↦ ‖x n - p‖)
      (hfej p (mem_univ _) (hfixR.2 (hfixT.2 hp))) (Nat.zero_le n)) hresT

end TauCeti
