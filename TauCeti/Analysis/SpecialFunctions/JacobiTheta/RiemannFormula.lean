/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity

/-!
# Riemann's theta formula, the quartic identity and the quadratic relations

This file proves Riemann's theta formula in Jacobi's form (Jacobi's fundamental formula): for all
`w, x, y, z` and `τ`, with

  `w′ = (w + x + y + z)/2`, `x′ = (w + x - y - z)/2`, `y′ = (w - x + y - z)/2`,
  `z′ = (w - x - y + z)/2`,

the four theta functions satisfy

  `2 θ₃(w)θ₃(x)θ₃(y)θ₃(z) = ∑_{j=1}^{4} θⱼ(w′)θⱼ(x′)θⱼ(y′)θⱼ(z′)`,

all at the same `τ`. At `w = x = y = z = 0`, where `θ₁` vanishes, it gives Jacobi's quartic
identity `θ₃⁴(0|τ) = θ₂⁴(0|τ) + θ₄⁴(0|τ)`. At `(w, x, y, z) = (z, z, 0, 0)`, which the formula
leaves fixed, it gives the quadratic relation
`θ₄²(z|τ)θ₄²(0|τ) = θ₃²(z|τ)θ₃²(0|τ) - θ₂²(z|τ)θ₂²(0|τ)`, and the half-period translations
`z ↦ z + π/2`, `z ↦ z + πτ/2` turn it into the other three relations expressing `θⱼ²(z|τ)θ₄²(0|τ)`
through the squares of the other functions. Divided by theta constants, the quadratic relations
are the relations `sn² + cn² = 1`, `dn² + k² sn² = 1` of the Jacobian elliptic functions.

The proof is Mumford's. The product `θ₃(w)θ₃(x)θ₃(y)θ₃(z)` is the absolutely convergent sum over
`n ∈ ℤ⁴` of `e^{iπτ|n|² + 2i n·v}` with `v = (w, x, y, z)`. The matrix
`A = ½[[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]]` is symmetric and orthogonal and sends
`v` to `v′ = (w′, x′, y′, z′)`, so the summand is `e^{iπτ|An|² + 2i An·v′}`. The vector `An` has
integral coordinates when `n₁ + n₂ + n₃ + n₄` is even and coordinates in `½ + ℤ` when it is odd,
and in either case the coordinates of `An` (less `½` in the odd case) have even sum; both
correspondences are bijections onto the vectors of `ℤ⁴` of even coordinate sum. The sum over
those vectors is half the sum of `(1 + (-1)^{k₁ + k₂ + k₃ + k₄})` times the summand over all of
`ℤ⁴`, and expanding the bilateral series of `θ₃`, `θ₄` (integral indices) and of `θ₂`, `i θ₁`
(indices in `½ + ℤ`) at `v′` gives exactly these four sums.

## Main results

* `TauCeti.two_mul_jacobiThetaThree_mul_eq_sum`: Riemann's theta formula.
* `TauCeti.jacobiThetaThree_zero_pow_four`: Jacobi's quartic identity
  `θ₃⁴(0|τ) = θ₂⁴(0|τ) + θ₄⁴(0|τ)`.
* `TauCeti.jacobiThetaOne_sq_mul_jacobiThetaFour_zero_sq`, …,
  `TauCeti.jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq`: the four quadratic relations.

All hold for every `τ`: for `τ.im ≤ 0` all four theta functions are the junk value `0`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.2, pp. 466–467,
  with its Corollary, p. 467, and §21.22, pp. 467–468.
* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983, Ch. I, §5: the proof of (R₁),
  pp. 15–16, the quadratic relations (A₁)–(A₃), p. 21, and (J), p. 23.
* NIST *Digital Library of Mathematical Functions*, 20.7.1–20.7.5.
-/

public section

open Complex Function Set
open scoped Real

namespace TauCeti

/-! ### The terms of the bilateral series -/

/-- The term `e^{iπτt² + 2itu}` shared by the bilateral series of the four theta functions: the
terms of `θ₃(u|τ)` and `θ₄(u|τ)` are its values at `t ∈ ℤ`, those of `θ₂(u|τ)` and `i θ₁(u|τ)`
its values at `t ∈ ½ + ℤ`, up to the signs `(-1)^n` for `θ₄` and `θ₁`. -/
private noncomputable def thetaTerm (τ t u : ℂ) : ℂ := cexp (π * I * τ * t ^ 2 + 2 * I * t * u)

/-- The term of index `n ∈ ℤ⁴` of the product of four bilateral series, with every index shifted
by `c`: `e^{iπτ|n + c|² + 2i (n + c)·(w, x, y, z)}`. -/
private noncomputable def thetaTermFour (τ c w x y z : ℂ) (n : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  thetaTerm τ (n.1 + c) w * thetaTerm τ (n.2.1 + c) x * thetaTerm τ (n.2.2.1 + c) y *
    thetaTerm τ (n.2.2.2 + c) z

private theorem thetaTermFour_eq (τ c w x y z : ℂ) (n : ℤ × ℤ × ℤ × ℤ) :
    thetaTermFour τ c w x y z n = cexp (π * I * τ * ((n.1 + c) ^ 2 + (n.2.1 + c) ^ 2 +
      (n.2.2.1 + c) ^ 2 + (n.2.2.2 + c) ^ 2) + 2 * I * ((n.1 + c) * w + (n.2.1 + c) * x +
        (n.2.2.1 + c) * y + (n.2.2.2 + c) * z)) := by
  simp only [thetaTermFour, thetaTerm, ← exp_add]
  congr 1
  ring

private theorem hasSum_thetaTerm_three (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ thetaTerm τ (n + 0) u) (jacobiThetaThree u τ) :=
  (hasSum_int_jacobiThetaThree u hτ).congr_fun fun n ↦ by
    rw [thetaTerm, ← exp_add]
    congr 1
    ring

private theorem hasSum_thetaTerm_four (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * thetaTerm τ (n + 0) u) (jacobiThetaFour u τ) :=
  (hasSum_int_jacobiThetaFour u hτ).congr_fun fun n ↦ by
    rw [thetaTerm, mul_assoc _ (cexp _), ← exp_add]
    congr 2
    ring

private theorem hasSum_thetaTerm_two (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ thetaTerm τ (n + 1 / 2) u) (jacobiThetaTwo u τ) :=
  (hasSum_int_jacobiThetaTwo u hτ).congr_fun fun n ↦ by
    rw [thetaTerm, ← exp_add]
    congr 1
    ring

private theorem hasSum_thetaTerm_one (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * thetaTerm τ (n + 1 / 2) u) (I * jacobiThetaOne u τ) :=
  (hasSum_int_jacobiThetaOne u hτ).congr_fun fun n ↦ by
    rw [thetaTerm, mul_assoc _ (cexp _), ← exp_add]
    congr 2
    ring

/-! ### Products of four series -/

/-- The product `θ(w)θ(x)θ(y)θ(z)` of four series with terms `ε(n) thetaTerm τ (n + c) ·` is the
series over `ℤ⁴` of `ε(n₁)ε(n₂)ε(n₃)ε(n₄)` times `thetaTermFour τ c w x y z`. -/
private theorem hasSum_mul_thetaTermFour (w x y z : ℂ) {τ c : ℂ} {ε : ℤ → ℂ} {θ : ℂ → ℂ}
    (h : ∀ u, HasSum (fun n : ℤ ↦ ε n * thetaTerm τ (n + c) u) (θ u)) :
    HasSum (fun n : ℤ × ℤ × ℤ × ℤ ↦
        ε n.1 * ε n.2.1 * ε n.2.2.1 * ε n.2.2.2 * thetaTermFour τ c w x y z n)
      (θ w * θ x * θ y * θ z) := by
  -- in `ℂ` every convergent series converges absolutely, so the series may be multiplied out
  have key {α β : Type} {f : α → ℂ} {g : β → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
      HasSum (fun p : α × β ↦ f p.1 * g p.2) (a * b) :=
    hf.mul hg (summable_mul_of_summable_norm (summable_norm_iff.2 hf.summable)
      (summable_norm_iff.2 hg.summable))
  have h₄ := key (h w) (key (h x) (key (h y) (h z)))
  rw [← mul_assoc, ← mul_assoc] at h₄
  exact h₄.congr_fun fun n ↦ by
    rw [thetaTermFour]
    ring

/-- The product `θ(w)θ(x)θ(y)θ(z)` of four series with terms `thetaTerm τ (n + c) ·` is the
series of `thetaTermFour τ c w x y z` over `ℤ⁴`. -/
private theorem hasSum_thetaTermFour (w x y z : ℂ) {τ c : ℂ} {θ : ℂ → ℂ}
    (h : ∀ u, HasSum (fun n : ℤ ↦ thetaTerm τ (n + c) u) (θ u)) :
    HasSum (thetaTermFour τ c w x y z) (θ w * θ x * θ y * θ z) :=
  (hasSum_mul_thetaTermFour w x y z (ε := fun _ ↦ 1) fun u ↦ by
    simpa only [one_mul] using h u).congr_fun fun n ↦ by ring

/-- The signed form of `hasSum_thetaTermFour`: the product of four series with terms
`(-1)ⁿ thetaTerm τ (n + c) ·` is the series of `(-1)^{n₁ + n₂ + n₃ + n₄}` times
`thetaTermFour τ c w x y z` over `ℤ⁴`. -/
private theorem hasSum_neg_one_zpow_mul_thetaTermFour (w x y z : ℂ) {τ c : ℂ} {θ : ℂ → ℂ}
    (h : ∀ u, HasSum (fun n : ℤ ↦ (-1) ^ n * thetaTerm τ (n + c) u) (θ u)) :
    HasSum (fun n : ℤ × ℤ × ℤ × ℤ ↦
        (-1) ^ (n.1 + n.2.1 + n.2.2.1 + n.2.2.2) * thetaTermFour τ c w x y z n)
      (θ w * θ x * θ y * θ z) :=
  (hasSum_mul_thetaTermFour w x y z h).congr_fun fun n ↦ by
    have h1 : (-1 : ℂ) ≠ 0 := by norm_num
    rw [zpow_add₀ h1, zpow_add₀ h1, zpow_add₀ h1]

/-! ### The change of summation variables -/

/-- If `g` is injective with image the vectors of `ℤ⁴` of even coordinate sum, a series along
`g` becomes, with twice its sum, the series over `ℤ⁴` of `(1 + (-1)^{k₁ + k₂ + k₃ + k₄})` times
its terms. -/
private theorem hasSum_one_add_neg_one_zpow_mul {G : ℤ × ℤ × ℤ × ℤ → ℂ}
    {g : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ} {a : ℂ} (hg : Injective g)
    (hrange : ∀ k, Even (k.1 + k.2.1 + k.2.2.1 + k.2.2.2) ↔ k ∈ range g)
    (h : HasSum (G ∘ g) a) :
    HasSum (fun k ↦ (1 + (-1) ^ (k.1 + k.2.1 + k.2.2.1 + k.2.2.2)) * G k) (2 * a) := by
  refine (hg.hasSum_iff fun k hk ↦ ?_).1 ((h.mul_left 2).congr_fun fun p ↦ ?_)
  · rw [(Int.not_even_iff_odd.1 (mt (hrange k).1 hk)).neg_one_zpow]
    ring
  · simp only [comp_apply, ((hrange (g p)).2 ⟨p, rfl⟩).neg_one_zpow]
    ring

/-- The vectors `(d, a + b - d, a + c - d, d - b - c)`, `(a, b, c, d) ∈ ℤ⁴`, are exactly those of
even coordinate sum: a series in this parametrization becomes, with twice its sum, the series over
`ℤ⁴` of `(1 + (-1)^{k₁ + k₂ + k₃ + k₄})` times its terms. -/
private theorem hasSum_one_add_neg_one_zpow_mul_of_even {G : ℤ × ℤ × ℤ × ℤ → ℂ} {a : ℂ}
    (h : HasSum (fun p : ℤ × ℤ × ℤ × ℤ ↦ G (p.2.2.2, p.1 + p.2.1 - p.2.2.2,
      p.1 + p.2.2.1 - p.2.2.2, p.2.2.2 - p.2.1 - p.2.2.1)) a) :
    HasSum (fun k ↦ (1 + (-1) ^ (k.1 + k.2.1 + k.2.2.1 + k.2.2.2)) * G k) (2 * a) := by
  refine hasSum_one_add_neg_one_zpow_mul (fun p q hpq ↦ ?_) (fun k ↦ ⟨fun ⟨r, hr⟩ ↦
    ⟨(r, k.2.1 - r + k.1, k.2.2.1 - r + k.1, k.1), ?_⟩, ?_⟩) h
  · simp only [Prod.ext_iff] at hpq ⊢
    omega
  · simp only [Prod.ext_iff, true_and]
    omega
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, by ring⟩

/-- The vectors `(d, a + b - d - 1, a + c - d - 1, d - b - c)`, `(a, b, c, d) ∈ ℤ⁴`, are exactly
those of even coordinate sum: a series in this parametrization becomes, with twice its sum, the
series over `ℤ⁴` of `(1 + (-1)^{k₁ + k₂ + k₃ + k₄})` times its terms. -/
private theorem hasSum_one_add_neg_one_zpow_mul_of_odd {G : ℤ × ℤ × ℤ × ℤ → ℂ} {a : ℂ}
    (h : HasSum (fun p : ℤ × ℤ × ℤ × ℤ ↦ G (p.2.2.2, p.1 + p.2.1 - p.2.2.2 - 1,
      p.1 + p.2.2.1 - p.2.2.2 - 1, p.2.2.2 - p.2.1 - p.2.2.1)) a) :
    HasSum (fun k ↦ (1 + (-1) ^ (k.1 + k.2.1 + k.2.2.1 + k.2.2.2)) * G k) (2 * a) := by
  refine hasSum_one_add_neg_one_zpow_mul (fun p q hpq ↦ ?_) (fun k ↦ ⟨fun ⟨r, hr⟩ ↦
    ⟨(r + 1, k.2.1 - r + k.1, k.2.2.1 - r + k.1, k.1), ?_⟩, ?_⟩) h
  · simp only [Prod.ext_iff] at hpq ⊢
    omega
  · simp only [Prod.ext_iff, true_and]
    omega
  · rintro ⟨p, rfl⟩
    exact ⟨p.1 - 1, by ring⟩

/-- **The change of variables `n ↦ An`.** If `thetaTermFour τ 0 w x y z` sums to `S` over `ℤ⁴`,
then twice `S` is the sum over `ℤ⁴` of `(1 + (-1)^{k₁ + k₂ + k₃ + k₄})` times the terms at
`v′ = (w′, x′, y′, z′)` with integral indices plus those with indices in `½ + ℤ`. -/
private theorem hasSum_reindex_thetaTermFour {τ w x y z S : ℂ}
    (h : HasSum (thetaTermFour τ 0 w x y z) S) :
    HasSum (fun k : ℤ × ℤ × ℤ × ℤ ↦ (1 + (-1) ^ (k.1 + k.2.1 + k.2.2.1 + k.2.2.2)) *
        (thetaTermFour τ 0 ((w + x + y + z) / 2) ((w + x - y - z) / 2) ((w - x + y - z) / 2)
            ((w - x - y + z) / 2) k +
          thetaTermFour τ (1 / 2) ((w + x + y + z) / 2) ((w + x - y - z) / 2)
            ((w - x + y - z) / 2) ((w - x - y + z) / 2) k))
      (2 * S) := by
  -- `E` and `E'` parametrize the vectors `n` of even and of odd coordinate sum
  let E : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p ↦
    (p.1, p.2.1, p.2.2.1, 2 * p.2.2.2 - p.1 - p.2.1 - p.2.2.1)
  let E' : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p ↦
    (p.1, p.2.1, p.2.2.1, 2 * p.2.2.2 + 1 - p.1 - p.2.1 - p.2.2.1)
  have hE : Injective E := fun p q hpq ↦ by
    simp only [E, Prod.ext_iff] at hpq ⊢
    omega
  have hE' : Injective E' := fun p q hpq ↦ by
    simp only [E', Prod.ext_iff] at hpq ⊢
    omega
  have hc : IsCompl (range E) (range E') := by
    refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall fun n ↦ ?_)⟩
    · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      simp only [E, E', Prod.ext_iff] at hq
      omega
    · obtain ⟨d, hd | hd⟩ := Int.even_or_odd' (n.1 + n.2.1 + n.2.2.1 + n.2.2.2)
      · exact Or.inl ⟨(n.1, n.2.1, n.2.2.1, d), by simp only [E, Prod.ext_iff, true_and]; omega⟩
      · exact Or.inr ⟨(n.1, n.2.1, n.2.2.1, d), by simp only [E', Prod.ext_iff, true_and]; omega⟩
  have hS := h.unique ((hE.hasSum_range_iff.2 (h.summable.comp_injective hE).hasSum).add_isCompl
    hc (hE'.hasSum_range_iff.2 (h.summable.comp_injective hE').hasSum))
  simp only [hS, mul_add]
  -- `n ↦ An` sends `E` to the vectors with integral coordinates, and `E'` to those in `½ + ℤ`
  refine HasSum.add (hasSum_one_add_neg_one_zpow_mul_of_even ?_)
    (hasSum_one_add_neg_one_zpow_mul_of_odd ?_)
  · refine (h.summable.comp_injective hE).hasSum.congr_fun fun p ↦ ?_
    simp only [comp_apply, thetaTermFour_eq, E]
    congr 1
    push_cast
    ring
  · refine (h.summable.comp_injective hE').hasSum.congr_fun fun p ↦ ?_
    simp only [comp_apply, thetaTermFour_eq, E']
    congr 1
    push_cast
    ring

/-! ### Riemann's theta formula -/

/-- **Riemann's theta formula** in Jacobi's form: with `w′ = (w + x + y + z)/2`,
`x′ = (w + x - y - z)/2`, `y′ = (w - x + y - z)/2` and `z′ = (w - x - y + z)/2`,
`2 θ₃(w)θ₃(x)θ₃(y)θ₃(z) = ∑_{j=1}^{4} θⱼ(w′)θⱼ(x′)θⱼ(y′)θⱼ(z′)`, all at `τ`, for every `τ`
(Whittaker–Watson §21.22; Mumford, Ch. I §5 (R₁)). -/
theorem two_mul_jacobiThetaThree_mul_eq_sum (w x y z τ : ℂ) :
    2 * jacobiThetaThree w τ * jacobiThetaThree x τ * jacobiThetaThree y τ *
        jacobiThetaThree z τ =
      jacobiThetaOne ((w + x + y + z) / 2) τ * jacobiThetaOne ((w + x - y - z) / 2) τ *
          jacobiThetaOne ((w - x + y - z) / 2) τ * jacobiThetaOne ((w - x - y + z) / 2) τ +
        jacobiThetaTwo ((w + x + y + z) / 2) τ * jacobiThetaTwo ((w + x - y - z) / 2) τ *
          jacobiThetaTwo ((w - x + y - z) / 2) τ * jacobiThetaTwo ((w - x - y + z) / 2) τ +
        jacobiThetaThree ((w + x + y + z) / 2) τ * jacobiThetaThree ((w + x - y - z) / 2) τ *
          jacobiThetaThree ((w - x + y - z) / 2) τ * jacobiThetaThree ((w - x - y + z) / 2) τ +
        jacobiThetaFour ((w + x + y + z) / 2) τ * jacobiThetaFour ((w + x - y - z) / 2) τ *
          jacobiThetaFour ((w - x + y - z) / 2) τ * jacobiThetaFour ((w - x - y + z) / 2) τ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp only [jacobiThetaOne_undef _ hτ, jacobiThetaTwo_undef _ hτ, jacobiThetaThree_undef _ hτ,
      jacobiThetaFour_undef _ hτ]
    ring
  have hL := hasSum_reindex_thetaTermFour (hasSum_thetaTermFour w x y z fun u ↦
    hasSum_thetaTerm_three u hτ)
  set w' := (w + x + y + z) / 2
  set x' := (w + x - y - z) / 2
  set y' := (w - x + y - z) / 2
  set z' := (w - x - y + z) / 2
  have hR := (((hasSum_neg_one_zpow_mul_thetaTermFour w' x' y' z' fun u ↦
    hasSum_thetaTerm_one u hτ).add (hasSum_thetaTermFour w' x' y' z' fun u ↦
      hasSum_thetaTerm_two u hτ)).add (hasSum_thetaTermFour w' x' y' z' fun u ↦
        hasSum_thetaTerm_three u hτ)).add (hasSum_neg_one_zpow_mul_thetaTermFour w' x' y' z'
          fun u ↦ hasSum_thetaTerm_four u hτ)
  have h := hL.unique (hR.congr_fun fun k ↦ by ring)
  -- `hasSum_thetaTerm_one` contributes a factor `I` per variable, and `(I θ₁)⁴ = θ₁⁴` as `I⁴ = 1`
  linear_combination h + jacobiThetaOne w' τ * jacobiThetaOne x' τ * jacobiThetaOne y' τ *
    jacobiThetaOne z' τ * I_pow_four

/-- **Jacobi's quartic identity** `θ₃⁴(0|τ) = θ₂⁴(0|τ) + θ₄⁴(0|τ)`, for every `τ`
(Whittaker–Watson §21.2, Corollary; Mumford, Ch. I §5 (J); DLMF 20.7.5). -/
theorem jacobiThetaThree_zero_pow_four (τ : ℂ) :
    jacobiThetaThree 0 τ ^ 4 = jacobiThetaTwo 0 τ ^ 4 + jacobiThetaFour 0 τ ^ 4 := by
  have h := two_mul_jacobiThetaThree_mul_eq_sum 0 0 0 0 τ
  simp only [add_zero, sub_zero, zero_div, jacobiThetaOne_zero] at h
  linear_combination h

/-! ### The quadratic relations -/

/-- The quadratic relation `θ₄²(z|τ)θ₄²(0|τ) = θ₃²(z|τ)θ₃²(0|τ) - θ₂²(z|τ)θ₂²(0|τ)`, for every
`τ` (Whittaker–Watson §21.2; DLMF 20.7.1–20.7.4). -/
theorem jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq (z τ : ℂ) :
    jacobiThetaFour z τ ^ 2 * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaThree z τ ^ 2 * jacobiThetaThree 0 τ ^ 2 -
        jacobiThetaTwo z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2 := by
  have h := two_mul_jacobiThetaThree_mul_eq_sum z z 0 0 τ
  rw [show (z + z + 0 + 0) / 2 = z by ring, show (z + z - 0 - 0) / 2 = z by ring,
    show (z - z + 0 - 0) / 2 = 0 by ring, show (z - z - 0 + 0) / 2 = 0 by ring,
    jacobiThetaOne_zero] at h
  linear_combination -h

/-- The quadratic relation `θ₃²(z|τ)θ₄²(0|τ) = θ₄²(z|τ)θ₃²(0|τ) - θ₁²(z|τ)θ₂²(0|τ)`, for every
`τ` (Whittaker–Watson §21.2; DLMF 20.7.1–20.7.4). -/
theorem jacobiThetaThree_sq_mul_jacobiThetaFour_zero_sq (z τ : ℂ) :
    jacobiThetaThree z τ ^ 2 * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaFour z τ ^ 2 * jacobiThetaThree 0 τ ^ 2 -
        jacobiThetaOne z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2 := by
  have h := jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq (z + π / 2) τ
  rw [jacobiThetaFour_add_pi_div_two, jacobiThetaThree_add_pi_div_two,
    jacobiThetaTwo_add_pi_div_two] at h
  linear_combination h

/-- The quadratic relation `θ₁²(z|τ)θ₄²(0|τ) = θ₃²(z|τ)θ₂²(0|τ) - θ₂²(z|τ)θ₃²(0|τ)`, for every
`τ` (Whittaker–Watson §21.2; DLMF 20.7.1–20.7.4). -/
theorem jacobiThetaOne_sq_mul_jacobiThetaFour_zero_sq (z τ : ℂ) :
    jacobiThetaOne z τ ^ 2 * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaThree z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2 -
        jacobiThetaTwo z τ ^ 2 * jacobiThetaThree 0 τ ^ 2 := by
  -- the relation for `θ₄²` at `z + πτ/2`, where each function picks up the factor `M(z|τ)⁻¹`
  have h := jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq (z + π * τ / 2) τ
  rw [jacobiThetaFour_add_pi_mul_div_two, jacobiThetaThree_add_pi_mul_div_two,
    jacobiThetaTwo_add_pi_mul_div_two] at h
  -- `h` is the goal multiplied by `M(z|τ)⁻²`, up to `i² = -1`; cancel that factor
  refine mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero (thetaMultiplier_ne_zero z τ))) ?_
  linear_combination -h + (thetaMultiplier z τ)⁻¹ ^ 2 * jacobiThetaOne z τ ^ 2 *
    jacobiThetaFour 0 τ ^ 2 * I_sq

/-- The quadratic relation `θ₂²(z|τ)θ₄²(0|τ) = θ₄²(z|τ)θ₂²(0|τ) - θ₁²(z|τ)θ₃²(0|τ)`, for every
`τ` (Whittaker–Watson §21.2; DLMF 20.7.1–20.7.4). -/
theorem jacobiThetaTwo_sq_mul_jacobiThetaFour_zero_sq (z τ : ℂ) :
    jacobiThetaTwo z τ ^ 2 * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaFour z τ ^ 2 * jacobiThetaTwo 0 τ ^ 2 -
        jacobiThetaOne z τ ^ 2 * jacobiThetaThree 0 τ ^ 2 := by
  have h := jacobiThetaOne_sq_mul_jacobiThetaFour_zero_sq (z + π / 2) τ
  rw [jacobiThetaOne_add_pi_div_two, jacobiThetaThree_add_pi_div_two,
    jacobiThetaTwo_add_pi_div_two] at h
  linear_combination h

end TauCeti
