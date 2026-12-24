/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Geometry.Manifold.Diffeomorph.RealLine

/-!
# Correcting the holonomy and the advance of a map of the plane

Let `a < b` and let `R = (a, b) × (c, d)` be an open rectangle. Consider a map `Φ` of the plane
which is the identity to the left of, below and above `R`, and which has the form

`Φ (x, y) = (x + τ y, σ y)`   where `b ≤ x + τ y`,

that is, at the points it sends to the right of `R`. Such maps arise by integrating a vector field
without zeros which is the horizontal unit field outside `R`: a point is moved along its orbit, the
*holonomy* `σ` compares the heights at which an orbit comes in and leaves, and the *advance* `τ`
measures how far it is ahead of the horizontal motion. The map `Φ` is the identity outside `R` only
if `σ = id` and `τ = 0`.

This file removes the two defects. There is a diffeomorphism `C` of the plane, the identity to the
left of, below and above `R`, such that `Φ ∘ C` is the identity outside `R`
(`TauCeti.exists_diffeomorph_family_comp_eq_self_of_notMem`). To the right of `R` it has to be the
inverse of `(x, y) ↦ (x + τ y, σ y)`, and it depends on `σ` and `τ` only
(`TauCeti.exists_diffeomorph_family_eq_self_and_leftInverse_of_le`). Everything is done for
families: if `σ` and `τ` are jointly `C^n` in the point and a parameter in a Banach space, so are
`C` and its inverse. Where the holonomy is already trivial, `C` preserves the heights, and where `Φ`
is already the identity outside `R`, `C` is the identity. So the correction of a family leaves its
good members unchanged.

The correction is `C (x, y) = (S_{y'} x, y')`, where `y' = H_x⁻¹ y`, built from two families of
diffeomorphisms of the line, each moving one coordinate.

* **Holonomy.** With a cutoff `λ` rising from `0` at `a` to `1` at `b`, the maps
  `H_x : y ↦ (1 - λ x) y + λ x σ y` interpolate from the identity to `σ`. Each is increasing,
  because `σ` is, so it is a diffeomorphism. The correction applies the inverses `H_x⁻¹` to the
  heights, so on the heights it interpolates from the identity to `σ⁻¹`.
* **Advance.** On the horizontal line at height `y'` the correction applies `S_{y'}`, a
  diffeomorphism of the line which is the identity to the left of `a` and the translation by
  `-τ y'` to the right of `b` (`TauCeti.exists_diffeomorph_family_eq_self_eq_sub`). It exists
  because `τ y' < b - a`, and this holds for every `Φ` as above, which fixes the points `(a, y')`.

In Smale's proof that the diffeomorphisms of the square which are the identity near the boundary
form a contractible space, a diffeomorphism is recovered from the image `v` of the horizontal unit
field. Integrating `v` gives a map `Φ`, and the correction makes it supported in the square.

## Main results

* `TauCeti.exists_diffeomorph_family_eq_self_and_leftInverse_of_le`: a smooth family of
  diffeomorphisms of the plane, the identity to the left of, below and above the rectangle, and the
  inverse of `(x, y) ↦ (x + τ y, σ y)` to the right of it.
* `TauCeti.exists_diffeomorph_family_comp_eq_self_of_notMem`: composing with these diffeomorphisms
  makes a family of maps `Φ` as above the identity outside the rectangle.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proceedings of the American Mathematical Society 10
  (1959), 621-626, proof of Theorem B.
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞} {a b c d : ℝ}
  {σ τ : P × ℝ → ℝ}

/-- **Interpolating the holonomy.** Let `σ` be a family of `C^n` functions which are the identity
outside `(c, d)` and have nowhere vanishing derivatives. The maps
`y ↦ (1 - λ x) y + λ x σ (p, y)`, with `λ` rising from `0` at `a` to `1` at `b`, are a smooth family
of diffeomorphisms of the line, with parameter `(p, x)`. -/
private theorem exists_diffeomorph_family_interpolate [CompleteSpace P] (hn : n ≠ 0)
    (hσ : ContDiff ℝ n σ) (hσ' : ∀ p y, deriv (fun y ↦ σ (p, y)) y ≠ 0)
    (hσself : ∀ p, ∀ y ∉ Ioo c d, σ (p, y) = y) (a b : ℝ) :
    ∃ H : P × ℝ → ℝ ≃ₘ^n⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ q y, H q y = y + Real.smoothTransition ((q.2 - a) / (b - a)) * (σ (q.1, y) - y)) ∧
        (ContDiff ℝ n fun q : (P × ℝ) × ℝ ↦ H q.1 q.2) ∧
        ContDiff ℝ n fun q : (P × ℝ) × ℝ ↦ (H q.1).symm q.2 := by
  have hg : ContDiff ℝ n fun q : (P × ℝ) × ℝ ↦
      q.2 + Real.smoothTransition ((q.1.2 - a) / (b - a)) * (σ (q.1.1, q.2) - q.2) :=
    contDiff_snd.add <| (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      ((hσ.comp (by fun_prop)).sub contDiff_snd)
  have hsurj (q : P × ℝ) : Surjective fun y ↦
      y + Real.smoothTransition ((q.2 - a) / (b - a)) * (σ (q.1, y) - y) := by
    -- The interpolation is the identity outside `(c, d)`.
    have hself (y : ℝ) (hy : y ∉ Ioo c d) :
        y = y + Real.smoothTransition ((q.2 - a) / (b - a)) * (σ (q.1, y) - y) := by
      rw [hσself _ y hy, sub_self, mul_zero, add_zero]
    refine (hg.continuous.comp (Continuous.prodMk_right q)).surjective ?_ ?_
    · exact Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop d).mono fun y hy ↦
        hself y fun h ↦ h.2.not_ge hy)
    · exact Filter.tendsto_id.congr' ((Filter.eventually_le_atBot c).mono fun y hy ↦
        hself y fun h ↦ h.1.not_ge hy)
  have hderiv (q : P × ℝ) (y : ℝ) : deriv (fun y ↦
      y + Real.smoothTransition ((q.2 - a) / (b - a)) * (σ (q.1, y) - y)) y ≠ 0 := by
    have h : HasDerivAt
        (fun y ↦ y + Real.smoothTransition ((q.2 - a) / (b - a)) * (σ (q.1, y) - y))
        (1 + Real.smoothTransition ((q.2 - a) / (b - a)) * (deriv (fun y ↦ σ (q.1, y)) y - 1)) y :=
      (hasDerivAt_id y).add <|
        ((differentiableAt_of_deriv_ne_zero (hσ' q.1 y)).hasDerivAt.sub
          (hasDerivAt_id y)).const_mul _
    rw [h.deriv]
    -- The slope is a convex combination of `1` and the slope of `σ`.
    have h0 := Real.smoothTransition.nonneg ((q.2 - a) / (b - a))
    have h1 := Real.smoothTransition.le_one ((q.2 - a) / (b - a))
    -- The slope of `σ` is `1` left of `c`, so it is positive everywhere.
    have hpos : 0 < deriv (fun y ↦ σ (q.1, y)) y := by
      refine deriv_pos_of_deriv_ne_zero (hσ' q.1) (x₀ := c - 1) ?_ y
      have heq : (fun y ↦ σ (q.1, y)) =ᶠ[nhds (c - 1)] id := by
        filter_upwards [Iio_mem_nhds (sub_one_lt c)] with u hu
        exact hσself q.1 u fun hu' ↦ lt_asymm hu hu'.1
      rw [heq.deriv_eq, deriv_id]
      exact one_pos
    refine ne_of_gt ?_
    rcases h1.eq_or_lt with h1 | h1
    · rw [h1]
      linarith
    · nlinarith [mul_nonneg h0 hpos.le]
  obtain ⟨H, hH, hHs⟩ :=
    exists_diffeomorph_family_of_surjective_of_deriv_ne_zero (mod_cast hn) hg hsurj hderiv
  exact ⟨H, hH, by simpa only [hH] using hg, hHs⟩

/-- **Correcting the holonomy and the advance.** Let `a < b`, and let `σ` and `τ` be `C^n`
functions, `n ≠ 0`, of a parameter `p` in a Banach space and a height `y`. Suppose that outside
`(c, d)` every `σ (p, ·)` is the identity and every `τ (p, ·)` vanishes, that the derivatives of
the functions `σ (p, ·)` vanish nowhere, and that `τ < b - a`. Then there is a family of
diffeomorphisms `C p` of the plane, jointly `C^n` with jointly `C^n` inverses, such that

* `C p` is the identity to the left of, below and above the rectangle `(a, b) × (c, d)`;
* to the right of the rectangle, `C p` is inverse to `(x, y) ↦ (x + τ (p, y), σ (p, y))`;
* `C p` preserves the heights if `σ (p, ·)` is the identity, and is the identity if moreover
  `τ (p, ·)` vanishes. -/
theorem exists_diffeomorph_family_eq_self_and_leftInverse_of_le [CompleteSpace P] (hn : n ≠ 0)
    (hab : a < b) (hσ : ContDiff ℝ n σ) (hτ : ContDiff ℝ n τ)
    (hσ' : ∀ p y, deriv (fun y ↦ σ (p, y)) y ≠ 0) (hσself : ∀ p, ∀ y ∉ Ioo c d, σ (p, y) = y)
    (hτzero : ∀ p, ∀ y ∉ Ioo c d, τ (p, y) = 0) (hτlt : ∀ p y, τ (p, y) < b - a) :
    ∃ C : P → (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ),
      (ContDiff ℝ n fun q : P × (ℝ × ℝ) ↦ C q.1 q.2) ∧
      (ContDiff ℝ n fun q : P × (ℝ × ℝ) ↦ (C q.1).symm q.2) ∧
      (∀ p z, z.1 ≤ a ∨ z.2 ∉ Ioo c d → C p z = z) ∧
      (∀ p z, b ≤ z.1 → ((C p z).1 + τ (p, (C p z).2), σ (p, (C p z).2)) = z) ∧
      (∀ p, (∀ y, σ (p, y) = y) → ∀ z, (C p z).2 = z.2) ∧
      ∀ p, (∀ y, σ (p, y) = y) → (∀ y, τ (p, y) = 0) → ∀ z, C p z = z := by
  obtain ⟨H, hH, hHf, hHs⟩ := exists_diffeomorph_family_interpolate hn hσ hσ' hσself a b
  obtain ⟨S, hSf, hSs, hSa, hSb, hS0⟩ :=
    exists_diffeomorph_family_eq_self_eq_sub hn hab hτ fun q ↦ hτlt q.1 q.2
  -- The corrected height, and what it is where the interpolation fixes the height.
  have hHsymm {q : P × ℝ} {y w : ℝ} (h : H q y = w) : (H q).symm w = y := by
    rw [← h, Diffeomorph.symm_apply_apply]
  have hHσ {q : P × ℝ} {y : ℝ} (h : σ (q.1, y) = y) : (H q).symm y = y :=
    hHsymm (by rw [hH, h, sub_self, mul_zero, add_zero])
  have hf : ContDiff ℝ n fun q : P × (ℝ × ℝ) ↦
      (S (q.1, (H (q.1, q.2.1)).symm q.2.2) q.2.1, (H (q.1, q.2.1)).symm q.2.2) := by
    have h : ContDiff ℝ n fun q : P × (ℝ × ℝ) ↦ (H (q.1, q.2.1)).symm q.2.2 :=
      hHs.comp (g := fun q : (P × ℝ) × ℝ ↦ (H q.1).symm q.2)
        (f := fun q : P × (ℝ × ℝ) ↦ ((q.1, q.2.1), q.2.2)) (by fun_prop)
    exact (hSf.comp ((contDiff_fst.prodMk h).prodMk (contDiff_fst.comp contDiff_snd))).prodMk h
  have hi : ContDiff ℝ n fun q : P × (ℝ × ℝ) ↦
      ((S (q.1, q.2.2)).symm q.2.1, H (q.1, (S (q.1, q.2.2)).symm q.2.1) q.2.2) := by
    have h : ContDiff ℝ n fun q : P × (ℝ × ℝ) ↦ (S (q.1, q.2.2)).symm q.2.1 :=
      hSs.comp (g := fun q : (P × ℝ) × ℝ ↦ (S q.1).symm q.2)
        (f := fun q : P × (ℝ × ℝ) ↦ ((q.1, q.2.2), q.2.1)) (by fun_prop)
    exact h.prodMk
      (hHf.comp ((contDiff_fst.prodMk h).prodMk (contDiff_snd.comp contDiff_snd)))
  let C : P → (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) := fun p ↦
    { toFun := fun z ↦ (S (p, (H (p, z.1)).symm z.2) z.1, (H (p, z.1)).symm z.2)
      invFun := fun z ↦ ((S (p, z.2)).symm z.1, H (p, (S (p, z.2)).symm z.1) z.2)
      left_inv := fun z ↦ by simp
      right_inv := fun z ↦ by simp
      contMDiff_toFun := (hf.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hi.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have hC (p : P) (z : ℝ × ℝ) :
      C p z = (S (p, (H (p, z.1)).symm z.2) z.1, (H (p, z.1)).symm z.2) := rfl
  have hCs (p : P) (z : ℝ × ℝ) :
      (C p).symm z = ((S (p, z.2)).symm z.1, H (p, (S (p, z.2)).symm z.1) z.2) := rfl
  refine ⟨C, by simpa only [hC] using hf, by simpa only [hCs] using hi, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨x, y⟩ (hx | hy) <;> rw [hC]
    · have hy : (H (p, x)).symm y = y := hHsymm <| by
        rw [hH, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr hx) (sub_pos.mpr hab).le), zero_mul, add_zero]
      exact Prod.ext (hSa _ x hx) hy
    · have hy' : (H (p, x)).symm y = y := hHσ (hσself p y hy)
      exact Prod.ext (hS0 (p, (H (p, x)).symm y) (by rw [hy', hτzero p y hy]) x) hy'
  · rintro p ⟨x, y⟩ hx
    rw [hC]
    refine Prod.ext ?_ ?_
    · exact (congrArg (· + _) (hSb _ x hx)).trans (sub_add_cancel _ _)
    · have h := (H (p, x)).apply_symm_apply y
      rwa [hH, Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr
        (sub_le_sub_right hx a)), one_mul, add_sub_cancel] at h
  · exact fun p h z ↦ by rw [hC]; exact hHσ (h z.2)
  · exact fun p h h' z ↦ by rw [hC]; exact Prod.ext (hS0 _ (h' _) z.1) (hHσ (h z.2))

/-- **Making a family of maps the identity outside a rectangle.** Let `a < b`, and let `Φ p` be maps
of the plane, with `p` in a Banach space, which are the identity to the left of, below and above the
rectangle `(a, b) × (c, d)`, and are given by `Φ p (x, y) = (x + τ (p, y), σ (p, y))` at the points
with `b ≤ x + τ (p, y)`. Suppose that `σ` and `τ` are jointly `C^n`, `n ≠ 0`, and that the
derivatives of the functions `σ (p, ·)` vanish nowhere. Then there is a family of diffeomorphisms
`C p` of the plane, jointly `C^n` with jointly `C^n` inverses, such that

* `Φ p ∘ C p` is the identity outside the rectangle;
* `C p` is the identity to the left of, below and above the rectangle;
* `C p` preserves the heights if `σ (p, ·)` is the identity;
* `C p` is the identity if `Φ p` is the identity outside the rectangle. -/
theorem exists_diffeomorph_family_comp_eq_self_of_notMem [CompleteSpace P] (hn : n ≠ 0)
    (hab : a < b) {Φ : P → ℝ × ℝ → ℝ × ℝ} (hσ : ContDiff ℝ n σ) (hτ : ContDiff ℝ n τ)
    (hσ' : ∀ p y, deriv (fun y ↦ σ (p, y)) y ≠ 0)
    (hself : ∀ p z, z.1 ≤ a ∨ z.2 ∉ Ioo c d → Φ p z = z)
    (hright : ∀ p z, b ≤ z.1 + τ (p, z.2) → Φ p z = (z.1 + τ (p, z.2), σ (p, z.2))) :
    ∃ C : P → (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ),
      (ContDiff ℝ n fun q : P × (ℝ × ℝ) ↦ C q.1 q.2) ∧
      (ContDiff ℝ n fun q : P × (ℝ × ℝ) ↦ (C q.1).symm q.2) ∧
      (∀ p, ∀ z ∉ Ioo a b ×ˢ Ioo c d, Φ p (C p z) = z) ∧
      (∀ p z, z.1 ≤ a ∨ z.2 ∉ Ioo c d → C p z = z) ∧
      (∀ p, (∀ y, σ (p, y) = y) → ∀ z, (C p z).2 = z.2) ∧
      ∀ p, (∀ z ∉ Ioo a b ×ˢ Ioo c d, Φ p z = z) → ∀ z, C p z = z := by
  -- Where `Φ p` fixes a point far to the right at height `y`, the defects vanish at `y`.
  have htriv {p : P} {y : ℝ} (h : Φ p (b + |τ (p, y)|, y) = (b + |τ (p, y)|, y)) :
      σ (p, y) = y ∧ τ (p, y) = 0 := by
    rw [hright p _ (by linarith [neg_abs_le (τ (p, y))]), Prod.ext_iff] at h
    exact ⟨h.2, by simpa using h.1⟩
  have hout (p : P) (y : ℝ) (hy : y ∉ Ioo c d) : σ (p, y) = y ∧ τ (p, y) = 0 :=
    htriv (hself p _ (.inr hy))
  -- Since `Φ p` fixes `(a, y)`, this point is not sent to the right of the rectangle.
  have hlt (p : P) (y : ℝ) : τ (p, y) < b - a := by
    by_contra! hle
    have h := hright p (a, y) (by linarith)
    rw [hself p (a, y) (.inl le_rfl), Prod.ext_iff] at h
    have : a = a + τ (p, y) := h.1
    linarith
  obtain ⟨C, hC, hCs, hCself, hCright, hCheight, hCid⟩ :=
    exists_diffeomorph_family_eq_self_and_leftInverse_of_le hn hab hσ hτ hσ'
      (fun p y hy ↦ (hout p y hy).1) (fun p y hy ↦ (hout p y hy).2) hlt
  refine ⟨C, hC, hCs, fun p z hz ↦ ?_, hCself, hCheight, fun p h ↦ ?_⟩
  · by_cases hz' : z.1 ≤ a ∨ z.2 ∉ Ioo c d
    · rw [hCself p z hz', hself p z hz']
    · push Not at hz'
      have hbz : b ≤ z.1 := not_lt.mp fun hlt ↦ hz ⟨⟨hz'.1, hlt⟩, hz'.2⟩
      have hr := hCright p z hbz
      rw [hright p _ (hbz.trans_eq (congrArg Prod.fst hr).symm), hr]
  · have h0 (y : ℝ) := htriv (h (b + |τ (p, y)|, y) fun hz ↦
      (le_add_of_nonneg_right (abs_nonneg (τ (p, y)))).not_gt hz.1.2)
    exact hCid p (fun y ↦ (h0 y).1) fun y ↦ (h0 y).2

end TauCeti
