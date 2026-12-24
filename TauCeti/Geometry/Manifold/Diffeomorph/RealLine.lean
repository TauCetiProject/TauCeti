/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth families of diffeomorphisms of the real line

Let `P` be a Banach space of parameters. A jointly `C^n` family of surjective functions
`x ↦ g (p, x)` of a real variable whose derivatives vanish nowhere is a family of diffeomorphisms of
the line, and the inverses are again jointly `C^n` in the parameter and the point
(`TauCeti.exists_diffeomorph_family_of_surjective_of_deriv_ne_zero`).

The main construction moves one end of an interval. Fix `a`, `b`, and let `s : P → ℝ` be `C^n` with
`s p < b - a` for every `p`. There is a jointly `C^n` family of diffeomorphisms of the line which
are the identity on `(-∞, a]` and the translation `x ↦ x - s p` on `[b, ∞)`, and which are the
identity everywhere when `s p = 0` (`TauCeti.exists_diffeomorph_family_eq_self_eq_sub`). So the
interval `[a, b]` is mapped onto `[a, b - s p]`. The condition `s p < b - a` says that this
interval is not degenerate, and it is the only restriction: an increasing map with these values at
`a` and `b` exists only if it holds.

The straight line between the identity and the translation, `x ↦ x - λ x * s p` for a cutoff `λ`
rising from `0` to `1` on `[a, b]`, is increasing only when `s p * λ' < 1`, which fails for `s p`
close to `b - a`. The family is instead a quotient of two *stretches*
`w ↦ w + e * λ ((w - a) / m)`, `e ≥ 0`, `m > 0`, which have derivative at least `1` for every `e`,
are the identity on `(-∞, a]`, and are the translation by `e` on `[a + m, ∞)`. With `ℓ = b - a` and
`r = b - a - s p` the lengths of the two intervals, take `m = ℓ * r / (ℓ + r)`, which is smaller
than both; the stretches with `e = ℓ - m` and `e = r - m` map `[a, a + m]` onto `[a, b]` and onto
`[a, b - s p]`.

## Main results

* `TauCeti.exists_diffeomorph_family_of_surjective_of_deriv_ne_zero`: a smooth family of surjective
  functions with nowhere vanishing derivatives is a smooth family of diffeomorphisms of the line.
* `TauCeti.exists_diffeomorph_family_eq_self_eq_sub`: a smooth family of diffeomorphisms of the
  line, the identity to the left of `a` and prescribed translations to the right of `b`.
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- **Smooth families of diffeomorphisms of the line.** Let `g : P × ℝ → ℝ` be `C^n`, `n ≠ 0`, such
that every slice `x ↦ g (p, x)` is surjective with nowhere vanishing derivative. Then the slices are
diffeomorphisms, and their inverses are jointly `C^n` in the parameter and the point. -/
theorem exists_diffeomorph_family_of_surjective_of_deriv_ne_zero {n : ℕ∞ω} (hn : n ≠ 0)
    {g : P × ℝ → ℝ} (hg : ContDiff ℝ n g) (hsurj : ∀ p, Surjective fun x ↦ g (p, x))
    (hderiv : ∀ p x, deriv (fun x ↦ g (p, x)) x ≠ 0) :
    ∃ G : P → ℝ ≃ₘ^n⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ p x, G p x = g (p, x)) ∧ ContDiff ℝ n fun q : P × ℝ ↦ (G q.1).symm q.2 := by
  have hbij (p : P) : Bijective fun x ↦ g (p, x) :=
    ⟨injOn_univ.mp <| ordConnected_univ.injOn_of_deriv_ne_zero fun x _ ↦ hderiv p x, hsurj p⟩
  have hinv : ContDiff ℝ n fun q : P × ℝ ↦ invFun (fun x ↦ g (q.1, x)) q.2 := by
    have h := hg.contDiffOn.parametric_invFun_of_injective_fderiv isOpen_univ
      (ENat.one_le_iff_ne_zero_withTop.mpr hn) (fun p _ ↦ hbij p) (fun p _ x v w hvw ↦ ?_) rfl
    · rwa [univ_prod_univ, contDiffOn_univ] at h
    · -- The derivative of a slice is multiplication by its slope.
      simpa [fderiv_eq_smul_deriv, hderiv p x] using hvw
  exact ⟨fun p ↦
    { toFun := fun x ↦ g (p, x)
      invFun := invFun fun x ↦ g (p, x)
      left_inv := leftInverse_invFun (hbij p).1
      right_inv := rightInverse_invFun (hbij p).2
      contMDiff_toFun := (hg.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hinv.comp (contDiff_const.prodMk contDiff_id)).contMDiff },
    fun _ _ ↦ rfl, hinv⟩

/-- **Stretches of the line.** For `C^n` functions `e ≥ 0` and `m > 0` of the parameter, the maps
`w ↦ w + e p * λ ((w - a) / m p)`, with `λ` the smooth transition, are a smooth family of
diffeomorphisms of the line. -/
private theorem exists_diffeomorph_family_stretch {n : ℕ∞} (hn : n ≠ 0) (a : ℝ) {e m : P → ℝ}
    (he : ContDiff ℝ n e) (hm : ContDiff ℝ n m) (he0 : ∀ p, 0 ≤ e p) (hm0 : ∀ p, 0 < m p) :
    ∃ G : P → ℝ ≃ₘ^n⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ p x, G p x = x + e p * Real.smoothTransition ((x - a) / m p)) ∧
        (ContDiff ℝ n fun q : P × ℝ ↦ G q.1 q.2) ∧
        ContDiff ℝ n fun q : P × ℝ ↦ (G q.1).symm q.2 := by
  have hg : ContDiff ℝ n
      fun q : P × ℝ ↦ q.2 + e q.1 * Real.smoothTransition ((q.2 - a) / m q.1) :=
    contDiff_snd.add <| (he.comp contDiff_fst).mul <| Real.smoothTransition.contDiff.comp <|
      (contDiff_snd.sub contDiff_const).div (hm.comp contDiff_fst) fun q ↦ (hm0 q.1).ne'
  have hsurj (p : P) :
      Surjective fun x ↦ x + e p * Real.smoothTransition ((x - a) / m p) := by
    -- The stretch moves points to the right, by at most `e p`.
    refine (hg.continuous.comp (Continuous.prodMk_right p)).surjective ?_ ?_
    · exact Filter.tendsto_atTop_mono (fun x ↦ le_add_of_nonneg_right
        (mul_nonneg (he0 p) (Real.smoothTransition.nonneg _))) Filter.tendsto_id
    · exact Filter.tendsto_atBot_mono (fun x ↦ add_le_add_right
        (mul_le_of_le_one_right (he0 p) (Real.smoothTransition.le_one _)) x)
        (Filter.tendsto_atBot_add_const_right _ (e p) Filter.tendsto_id)
  have hderiv (p : P) (x : ℝ) :
      deriv (fun x ↦ x + e p * Real.smoothTransition ((x - a) / m p)) x ≠ 0 := by
    have h : HasDerivAt (fun x ↦ x + e p * Real.smoothTransition ((x - a) / m p))
        (1 + e p * (deriv Real.smoothTransition ((x - a) / m p) * (1 / m p))) x :=
      (hasDerivAt_id x).add <| HasDerivAt.const_mul _ <|
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp x
          (((hasDerivAt_id x).sub_const a).div_const (m p))
    rw [h.deriv]
    have := Real.smoothTransition.deriv_nonneg ((x - a) / m p)
    have := he0 p
    have := hm0 p
    positivity
  obtain ⟨G, hG, hGs⟩ :=
    exists_diffeomorph_family_of_surjective_of_deriv_ne_zero (mod_cast hn) hg hsurj hderiv
  exact ⟨G, hG, by simpa only [hG] using hg, hGs⟩

/-- **Moving one end of an interval.** Let `s : P → ℝ` be `C^n`, `n ≠ 0`, with `s p < b - a` for
every `p`, where `a < b`. There is a jointly `C^n` family of diffeomorphisms `S p` of the line, with
jointly `C^n` inverses, such that `S p` is the identity on `(-∞, a]` and the translation
`x ↦ x - s p` on `[b, ∞)`, and `S p` is the identity when `s p = 0`. -/
theorem exists_diffeomorph_family_eq_self_eq_sub {n : ℕ∞} (hn : n ≠ 0) {a b : ℝ} (hab : a < b)
    {s : P → ℝ} (hs : ContDiff ℝ n s) (hlt : ∀ p, s p < b - a) :
    ∃ S : P → ℝ ≃ₘ^n⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (ContDiff ℝ n fun q : P × ℝ ↦ S q.1 q.2) ∧
      (ContDiff ℝ n fun q : P × ℝ ↦ (S q.1).symm q.2) ∧
      (∀ p, ∀ x ≤ a, S p x = x) ∧ (∀ p x, b ≤ x → S p x = x - s p) ∧
      ∀ p, s p = 0 → ∀ x, S p x = x := by
  -- The lengths `ℓ` and `r p` of the two intervals, and `m p` smaller than both.
  set ℓ := b - a
  have hℓ0 : 0 < ℓ := sub_pos.mpr hab
  set r : P → ℝ := fun p ↦ ℓ - s p with hr
  have hr0 (p : P) : 0 < r p := sub_pos.mpr (hlt p)
  have hsum (p : P) : 0 < ℓ + r p := add_pos hℓ0 (hr0 p)
  have hrs : ContDiff ℝ n r := contDiff_const.sub hs
  set m : P → ℝ := fun p ↦ ℓ * r p / (ℓ + r p) with hm
  have hm0 (p : P) : 0 < m p := div_pos (mul_pos hℓ0 (hr0 p)) (hsum p)
  have hms : ContDiff ℝ n m :=
    (contDiff_const.mul hrs).div (contDiff_const.add hrs) fun p ↦ (hsum p).ne'
  have hmℓ (p : P) : 0 ≤ ℓ - m p := by
    rw [sub_nonneg, hm, div_le_iff₀ (hsum p)]
    nlinarith [hr0 p]
  have hmr (p : P) : 0 ≤ r p - m p := by
    rw [sub_nonneg, hm, div_le_iff₀ (hsum p)]
    nlinarith [hr0 p]
  obtain ⟨K, hK, hKf, hKs⟩ :=
    exists_diffeomorph_family_stretch hn a (contDiff_const.sub hms) hms hmℓ hm0
  obtain ⟨L, hL, hLf, hLs⟩ := exists_diffeomorph_family_stretch hn a (hrs.sub hms) hms hmr hm0
  have hKsymm {p : P} {w x : ℝ} (h : K p w = x) : (K p).symm x = w := by
    rw [← h, Diffeomorph.symm_apply_apply]
  have hKK (p : P) : (K p).symm.symm = K p := Diffeomorph.ext fun _ ↦ rfl
  refine ⟨fun p ↦ (K p).symm.trans (L p),
    by simpa only [Diffeomorph.coe_trans, comp_def] using hLf.comp (contDiff_fst.prodMk hKs),
    by simpa only [Diffeomorph.symm_trans', Diffeomorph.coe_trans, hKK, comp_def] using
      hKf.comp (contDiff_fst.prodMk hLs),
    fun p x hx ↦ ?_, fun p x hx ↦ ?_, fun p hp x ↦ ?_⟩ <;>
    rw [Diffeomorph.coe_trans, comp_apply]
  · have h0 : Real.smoothTransition ((x - a) / m p) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (hm0 p).le)
    have hKx : K p x = x := by rw [hK, h0, mul_zero, add_zero]
    rw [hKsymm hKx, hL, h0, mul_zero, add_zero]
  · have h1 : Real.smoothTransition ((x - (ℓ - m p) - a) / m p) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (hm0 p)).mpr (by linarith))
    have hKx : K p (x - (ℓ - m p)) = x := by
      rw [hK, h1]
      ring
    rw [hKsymm hKx, hL, h1, hr]
    ring
  · have hLK (w : ℝ) : L p w = K p w := by simp only [hL, hK, hr, hp, sub_zero]
    rw [hLK, Diffeomorph.apply_symm_apply]

end TauCeti
