/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, PDEAtlas Team
-/
module

public import Mathlib.Analysis.Convex.Strong
public import TauCeti.Analysis.Convex.Conjugate
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Module
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.InnerProductSpace.Young

/-!
# Semiconcave functions and the Legendre transform of a strongly convex function

A function `u` on a real normed space is *semiconcave with constant `C`* on a convex set `s` when
`x ↦ u x - C / 2 * ‖x‖ ^ 2` is concave on `s`, and *semiconvex* when `-u` is semiconcave. In an
inner product space this is Mathlib's signed strong concavity `StrongConcaveOn s (-C) u`, by
`strongConcaveOn_iff_convex`, and semiconvexity is `StrongConvexOn s (-C) u`. We use these
predicates, which make sense in every real normed space, rather than a new definition.

A semiconcave function has second differences bounded by `C ‖z‖ ^ 2`. Conversely, a lower
semicontinuous function on a convex set whose second differences are so bounded is semiconcave
with constant `C`. Both conditions concern one line at a time, and on the real line the bound says
that `-(u - C / 2 ‖·‖ ^ 2)` is midpoint convex, which Jensen's theorem
`TauCeti.convexOn_of_midpoint` upgrades to convexity.

A pointwise infimum of functions with a common uniform concavity modulus has the same modulus,
whenever it is finite. The real Legendre transform of a `θ`-strongly convex `H` is semiconcave
with constant `θ⁻¹`, since the conjugate of `H` is finite everywhere or nowhere. These are the
facts behind the semiconcavity of the Hopf–Lax formula in
`TauCeti.Analysis.PDE.HopfLax.Semiconcave`.

## Main results

* `StrongConcaveOn.sub_two_mul_add_le`: a semiconcave function with constant `C` satisfies
  `u (x + z) - 2 u x + u (x - z) ≤ C ‖z‖ ^ 2` whenever `x ± z ∈ s`.
* `TauCeti.strongConcaveOn_neg_iff_forall_sub_two_mul_add_le`: for lower semicontinuous `u` on a
  convex subset of a real normed space, semiconcavity with constant `C` is equivalent to this
  bound on second differences.
* `TauCeti.uniformConcaveOn_ciInf`: a pointwise infimum, bounded below, of functions with a
  uniform concavity modulus `ψ` has modulus `ψ`.
* `StrongConvexOn.fenchelConjugate_coe_ne_top_of_ne_top`: the conjugate of a strongly convex
  function is finite everywhere as soon as it is finite at one point.
* `StrongConvexOn.strongConcaveOn_legendreTransformToReal`: if `H` is `θ`-strongly convex, its real
  Legendre transform is semiconcave with constant `θ⁻¹`.

## Provenance

The bound on second differences of the Legendre transform is ported, with its authors'
agreement, from PDEAtlas (https://github.com/lean-dojo/PDEAtlas, Apache-2.0, commit 69b65dd,
`PDE/Hyperbolic/HamiltonJacobi/HopfLax/Semiconcavity/Hamiltonian.lean`), where it is proved at
midpoints for superlinear `H`. Here it is proved for every convex combination, which is strong
concavity, with no hypothesis of superlinearity or finiteness.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.3.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace NNReal

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {ψ : ℝ → ℝ}
  {u : E → ℝ}

/-- Adding a constant preserves a uniform concavity modulus. -/
theorem _root_.UniformConcaveOn.const_add {f : E → ℝ}
    (hf : UniformConcaveOn s ψ f) (c : ℝ) : UniformConcaveOn s ψ fun x ↦ c + f x := by
  simpa only [zero_add, Pi.add_def] using
    (concaveOn_const c hf.1).uniformConcaveOn_zero.add hf

/-- A Lipschitz function on the whole space has no positive uniform concavity modulus. With
`w = (y - x) / 2` and `φ k = u (x + k w)`, the modulus bounds the second differences of `φ` by
`-ψ ‖x - y‖ / 2`, and the first differences of `φ` are bounded by `K ‖w‖`. -/
theorem _root_.UniformConcaveOn.apply_norm_sub_nonpos_of_lipschitzWith {K : ℝ≥0}
    (hgc : UniformConcaveOn univ ψ u) (hg : LipschitzWith K u) (x y : E) : ψ ‖x - y‖ ≤ 0 := by
  set w : E := (2⁻¹ : ℝ) • (y - x) with hw
  let φ (k : ℕ) := u (x + (k : ℝ) • w)
  have hgap (k : ℕ) : φ (k + 1 + 1) - 2 * φ (k + 1) + φ k ≤ -(ψ ‖x - y‖ / 2) := by
    have h := hgc.2 (mem_univ (x + (k : ℝ) • w)) (mem_univ (x + ((k + 1 + 1 : ℕ) : ℝ) • w))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm : (1 / 2 : ℝ) • (x + (k : ℝ) • w) + (1 / 2 : ℝ) • (x + ((k + 1 + 1 : ℕ) : ℝ) • w) =
        x + ((k + 1 : ℕ) : ℝ) • w := by
      push_cast
      module
    have hd : x + (k : ℝ) • w - (x + ((k + 1 + 1 : ℕ) : ℝ) • w) = x - y := by
      rw [hw]
      push_cast
      module
    rw [hm, hd] at h
    simp only [smul_eq_mul] at h
    dsimp only [φ]
    linarith
  have hdiff (n : ℕ) : φ (n + 1) - φ n ≤ φ 1 - φ 0 - n * (ψ ‖x - y‖ / 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [hgap n]
  have hlip (k : ℕ) : |φ (k + 1) - φ k| ≤ K * ‖w‖ := by
    have h := hg.dist_le_mul (x + ((k + 1 : ℕ) : ℝ) • w) (x + (k : ℝ) • w)
    rw [Real.dist_eq, dist_add_left, dist_eq_norm, ← sub_smul, Nat.cast_succ,
      add_sub_cancel_left, one_smul] at h
    simpa only [φ, Nat.cast_succ] using h
  have h₀ := hlip 0
  rw [zero_add] at h₀
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * K * ‖w‖ / ψ ‖x - y‖)
  rw [div_lt_iff₀ hpos] at hn
  linarith [hdiff n, (abs_le.1 (hlip n)).1, (abs_le.1 h₀).2]

/-- A pointwise infimum of functions with a common uniform concavity modulus, bounded below at
each point of the domain, has the same modulus. -/
theorem uniformConcaveOn_ciInf {ι : Type*} [Nonempty ι] {f : ι → E → ℝ}
    (hf : ∀ i, UniformConcaveOn s ψ (f i)) (hbdd : ∀ x ∈ s, BddBelow (range fun i ↦ f i x)) :
    UniformConcaveOn s ψ fun x ↦ ⨅ i, f i x := by
  refine ⟨(hf (Classical.arbitrary ι)).1, fun x hx y hy a b ha hb hab ↦ le_ciInf fun i ↦ ?_⟩
  have h := (hf i).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith [mul_le_mul_of_nonneg_left (ciInf_le (hbdd x hx) i) ha,
    mul_le_mul_of_nonneg_left (ciInf_le (hbdd y hy) i) hb]

/-- A semiconcave function with constant `C` has second differences at most `C ‖z‖ ^ 2`. -/
theorem _root_.StrongConcaveOn.sub_two_mul_add_le {C : ℝ} (hu : StrongConcaveOn s (-C) u)
    {x z : E} (h₁ : x + z ∈ s) (h₂ : x - z ∈ s) :
    u (x + z) - 2 * u x + u (x - z) ≤ C * ‖z‖ ^ 2 := by
  have h := hu.2 h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hx : (1 / 2 : ℝ) • (x + z) + (1 / 2 : ℝ) • (x - z) = x := by module
  have hz : x + z - (x - z) = (2 : ℝ) • z := by module
  simp only [hx, hz, norm_smul, Real.norm_two, smul_eq_mul] at h
  linear_combination 2 * h

/-- The bound on second differences gives semiconcavity on the real line, where `‖·‖ ^ 2` satisfies
the parallelogram law: the bound says that `-(f - C / 2 ‖·‖ ^ 2)` is midpoint convex, and
`TauCeti.convexOn_of_midpoint`, Jensen's theorem, upgrades midpoint convexity. -/
private theorem strongConcaveOn_neg_of_forall_sub_two_mul_add_le {T : Set ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hT : Convex ℝ T) (hf : LowerSemicontinuousOn f T)
    (h : ∀ t r, t + r ∈ T → t - r ∈ T → f (t + r) - 2 * f t + f (t - r) ≤ C * ‖r‖ ^ 2) :
    StrongConcaveOn T (-C) f := by
  rw [strongConcaveOn_iff_convex, ← neg_convexOn_iff]
  refine convexOn_of_midpoint hT ?_ fun x hx y hy ↦ ?_
  · have hq : LowerSemicontinuousOn (fun x : ℝ ↦ -C / 2 * ‖x‖ ^ 2) T :=
      (continuous_const.mul (continuous_norm.pow 2)).lowerSemicontinuous.lowerSemicontinuousOn T
    exact continuous_neg.comp_lowerSemicontinuousOn_antitone (hf.add hq) fun _ _ h ↦ neg_le_neg h
  · have hmx : midpoint ℝ x y + (2⁻¹ : ℝ) • (x - y) = x := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    have hmy : midpoint ℝ x y - (2⁻¹ : ℝ) • (x - y) = y := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    have h' := h (midpoint ℝ x y) ((2⁻¹ : ℝ) • (x - y)) (by rwa [hmx]) (by rwa [hmy])
    have hpar := parallelogram_law_with_norm ℝ (midpoint ℝ x y) ((2⁻¹ : ℝ) • (x - y))
    rw [hmx, hmy] at h' hpar
    simp only [Pi.neg_apply]
    linear_combination (1 / 2 : ℝ) * h' - C / 4 * hpar

/-- **Second differences characterize semiconcavity.** On a convex subset of a real normed space,
a lower semicontinuous function is semiconcave with constant `C` if and only if
`u (x + z) - 2 u x + u (x - z) ≤ C ‖z‖ ^ 2` whenever `x ± z` lie in the set. Both conditions
concern one line at a time: on the line through `x` and `y`, the bound makes
`t ↦ u (x + t (y - x))` semiconcave with constant `C ‖y - x‖ ^ 2`. -/
theorem strongConcaveOn_neg_iff_forall_sub_two_mul_add_le {C : ℝ} (hs : Convex ℝ s)
    (hu : LowerSemicontinuousOn u s) :
    StrongConcaveOn s (-C) u ↔
      ∀ x z, x + z ∈ s → x - z ∈ s → u (x + z) - 2 * u x + u (x - z) ≤ C * ‖z‖ ^ 2 := by
  refine ⟨fun h x z h₁ h₂ ↦ h.sub_two_mul_add_le h₁ h₂,
    fun h ↦ ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  set ℓ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y with hℓ
  have hℓc : Continuous ℓ := by
    rw [hℓ]
    exact AffineMap.lineMap_continuous
  have hℓ' (t r : ℝ) : ℓ (t + r) = ℓ t + r • (y - x) ∧ ℓ (t - r) = ℓ t - r • (y - x) := by
    simp only [hℓ, AffineMap.lineMap_apply_module']
    constructor <;> module
  have hline (t r : ℝ) (h₁ : t + r ∈ ℓ ⁻¹' s) (h₂ : t - r ∈ ℓ ⁻¹' s) :
      (u ∘ ℓ) (t + r) - 2 * (u ∘ ℓ) t + (u ∘ ℓ) (t - r) ≤ C * ‖y - x‖ ^ 2 * ‖r‖ ^ 2 := by
    rw [mem_preimage, (hℓ' t r).1] at h₁
    rw [mem_preimage, (hℓ' t r).2] at h₂
    have h' := h (ℓ t) (r • (y - x)) h₁ h₂
    rw [norm_smul, mul_pow] at h'
    simp only [Function.comp_apply, (hℓ' t r).1, (hℓ' t r).2]
    linear_combination h'
  have e₀ : ℓ 0 = x := by rw [hℓ, AffineMap.lineMap_apply_zero]
  have e₁ : ℓ 1 = y := by rw [hℓ, AffineMap.lineMap_apply_one]
  have e : ℓ b = a • x + b • y := by
    obtain rfl : a = 1 - b := by linarith
    rw [hℓ, AffineMap.lineMap_apply_module]
  have h' := (strongConcaveOn_neg_of_forall_sub_two_mul_add_le (hs.affine_preimage ℓ)
    (hu.comp hℓc.continuousOn (mapsTo_preimage ℓ s)) hline).2
    (show (0 : ℝ) ∈ ℓ ⁻¹' s by rwa [mem_preimage, e₀])
    (show (1 : ℝ) ∈ ℓ ⁻¹' s by rwa [mem_preimage, e₁]) ha hb hab
  simp only [Function.comp_apply, e₀, e₁, smul_eq_mul] at h' ⊢
  norm_num at h'
  rw [e] at h'
  rw [norm_sub_rev x y]
  linear_combination h'

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E → ℝ} {θ : ℝ}

/-- A function bounded below by `θ / 2 ‖·‖ ^ 2` plus a continuous affine function, `θ > 0`, has an
everywhere finite conjugate. -/
theorem fenchelConjugate_coe_ne_top_of_quadratic_minorant (hθ : 0 < θ) (l : E →L[ℝ] ℝ) (c : ℝ)
    (hl : ∀ p, l p + c ≤ H p - θ / 2 * ‖p‖ ^ 2) (q : E) :
    fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤ := by
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (θ⁻¹ / 2 * (‖q‖ + ‖l‖) ^ 2 - c))
    (fenchelConjugate_le (innerₗ E) fun p ↦ ?_)
  rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hθ' : θ⁻¹ * θ = 1 := inv_mul_cancel₀ hθ.ne'
  have hsq : 0 ≤ θ⁻¹ / 2 * (‖q‖ + ‖l‖ - θ * ‖p‖) ^ 2 :=
    mul_nonneg (div_nonneg (inv_nonneg.2 hθ.le) zero_le_two) (sq_nonneg _)
  have hpq : ⟪p, q⟫_ℝ - H p ≤ ‖p‖ * (‖q‖ + ‖l‖) - θ / 2 * ‖p‖ ^ 2 - c := by
    linarith [hl p, real_inner_le_norm p q, neg_abs_le (l p), l.le_opNorm p,
      Real.norm_eq_abs (l p)]
  linear_combination hpq + hsq - (‖p‖ * (‖q‖ + ‖l‖) - θ / 2 * ‖p‖ ^ 2) * hθ'

/-- The conjugate of a `θ`-strongly convex function, `θ > 0`, that is finite at one point is finite
everywhere: by strong convexity between `p` and `0`, the affine minorant `⟪·, q₀⟫ - H* q₀` of `H`
gives one of `H - θ / 4 ‖·‖ ^ 2`. -/
theorem _root_.StrongConvexOn.fenchelConjugate_coe_ne_top_of_ne_top
    (hH : StrongConvexOn univ θ H) (hθ : 0 < θ) {q₀ : E}
    (h₀ : fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q₀ ≠ ⊤) (q : E) :
    fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤ := by
  refine fenchelConjugate_coe_ne_top_of_quadratic_minorant (half_pos hθ) (innerSL ℝ q₀)
    (-2 * legendreTransformToReal H q₀ - H 0) (fun p ↦ ?_) q
  have h := hH.2 (mem_univ p) (mem_univ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hy := inner_le_add_legendreTransformToReal h₀ ((1 / 2 : ℝ) • p)
  simp only [smul_zero, add_zero, sub_zero, smul_eq_mul] at h
  rw [real_inner_smul_left] at hy
  rw [innerSL_apply_apply, real_inner_comm]
  linarith

/-- **The Legendre transform of a strongly convex function is semiconcave.** If `H` is
`θ`-strongly convex, `θ > 0`, then its real Legendre transform is semiconcave with constant `θ⁻¹`.
The conjugate is finite everywhere or nowhere, and in the second case the real Legendre transform
vanishes. -/
theorem _root_.StrongConvexOn.strongConcaveOn_legendreTransformToReal
    (hH : StrongConvexOn univ θ H) (hθ : 0 < θ) :
    StrongConcaveOn univ (-θ⁻¹) (legendreTransformToReal H) := by
  by_cases hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤
  swap
  · obtain ⟨q₀, h₀⟩ := not_forall.1 hfin
    have h0 (q : E) : legendreTransformToReal H q = 0 := by
      rw [legendreTransformToReal_apply,
        not_ne_iff.1 fun hq ↦ h₀ (hH.fenchelConjugate_coe_ne_top_of_ne_top hθ hq q₀),
        EReal.toReal_top]
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [h0, smul_zero, zero_add]
    have := mul_nonneg (mul_nonneg ha hb)
      (mul_nonneg (div_nonneg (inv_nonneg.2 hθ.le) zero_le_two) (sq_nonneg ‖x - y‖))
    linarith
  have happrox (q : E) (ε : ℝ) (hε : 0 < ε) :
      ∃ p, legendreTransformToReal H q - ε < ⟪p, q⟫_ℝ - H p := by
    by_contra! h
    linarith [(legendreTransformToReal_le_iff (hfin q)).2 h]
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨p₁, hp₁⟩ := happrox q₁ ε hε
  obtain ⟨p₂, hp₂⟩ := happrox q₂ ε hε
  have hconv := hH.2 (mem_univ p₁) (mem_univ p₂) ha hb hab
  have hFY := inner_le_add_legendreTransformToReal (hfin (a • q₁ + b • q₂)) (a • p₁ + b • p₂)
  -- The pairing of two convex combinations, expanded around the pairings of their endpoints.
  have hid : ⟪a • p₁ + b • p₂, a • q₁ + b • q₂⟫_ℝ =
      a * ⟪p₁, q₁⟫_ℝ + b * ⟪p₂, q₂⟫_ℝ - a * b * ⟪p₁ - p₂, q₁ - q₂⟫_ℝ := by
    obtain rfl : b = 1 - a := by linarith
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hy : ⟪p₁ - p₂, q₁ - q₂⟫_ℝ - θ / 2 * ‖p₁ - p₂‖ ^ 2 ≤ θ⁻¹ / 2 * ‖q₁ - q₂‖ ^ 2 := by
    have h := two_mul_re_inner_le_add_mul_norm_sq (𝕜 := ℝ) (p₁ - p₂) (q₁ - q₂) hθ
    change 2 * ⟪_, _⟫_ℝ ≤ _ at h
    linarith
  have hε' : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at hconv ⊢
  linarith [mul_le_mul_of_nonneg_left hp₁.le ha, mul_le_mul_of_nonneg_left hp₂.le hb,
    mul_le_mul_of_nonneg_left hy (mul_nonneg ha hb)]

end InnerProduct

end TauCeti
