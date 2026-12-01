/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.FrobeniusRiesz.CharacterAverage
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.CyclicFamily.Basic
import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz.ScaleBounds
import TauCeti.NumberTheory.FrobeniusRiesz.Top.Comparison
import TauCeti.NumberTheory.FrobeniusRiesz.TranslateAverage
import TauCeti.RepresentationTheory.LinearCharacter.QuadraticCoset

/-!
# Comparison of cyclic Dirichlet remainders with averaged Frobenius sums

The character expansion, cap replacement, and the subgroup projection turn an average of
compensated prime sums into a sum over the tops. The `4 : 3` coset law of the tops makes its
retained part a positively weighted cyclic-family sum. The comparison is uniform in the host:
only the logarithmic derivatives of the discarded characters require a uniform bound.

This is the comparison of Levent Alpöge's `Deduction.CharacterBalanceMoves.core` in
[`ChCore.lean`][ch-core], using the cap and top comparisons separately.

[ch-core]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChCore.lean
-/

public section

open Finset Function
open scoped BigOperators ComplexConjugate

namespace MonoidHom

variable {N : ℕ} [NeZero N] {G κ : Type*} [Group G] [Fintype G]

open scoped Classical IsMulCommutative in
private theorem frobenius_thick_comparison
    (f : (ZMod N)ˣ →* G) (hf : Surjective f) (q : G →* ℂˣ) (hq : q * q = 1)
    (H : Subgroup G) [Fintype H] (tops : Finset G) (T : Finset H) (steps : Finset κ)
    (c d : G) (hc : q c ≠ 1) (hd : q d ≠ 1) (hH : H ≤ q.ker)
    (htops : ∀ t ∈ tops, t ∈ q.ker) (a : G → ℝ) (w : H → κ → G → ℝ)
    {x b b' D X S : ℝ} (hx : 3 ≤ x) (hb : 0 < b) (hD : 0 ≤ D)
    (hXb : b' * X ≤ x * b) (hscale : ∀ t ∈ tops, |a t / b - x| ≤ 1)
    (hthick : ∀ u j, j ∈ steps → ∀ s ∈ T, w u j (c * d * u * s) ∈ Set.Icc b (b + D))
    (hthin : ∀ (u : H) j, j ∈ steps → ∀ g ∈ q.ker,
      (∀ s ∈ T, c * d * u * s ≠ g) → w u j g ∈ Set.Ioc 0 (2 * b')) :
    let J := univ.filter fun g ↦ q g ≠ 1
    let R := fun χ : G →* ℂˣ ↦
      (TauCeti.PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))).rieszRemainder
    let I := univ.filter fun χ : G →* ℂˣ ↦ χ.comp H.subtype = 1
    let M := (steps.card : ℝ) * b * T.card / J.card
    (∀ χ, ∀ y ≥ X / 3, ‖R χ y‖ ≤ S * y) →
    (Fintype.card (G →* ℂˣ) : ℝ) * (3 * (x + 1) * D) ≤ b / x →
    (Fintype.card (G →* ℂˣ) : ℝ) * ((x + 1) * b * S) ≤ b / x →
    M * (∑ χ ∈ I, (conj (χ d : ℂ) * ∑ t ∈ tops, (χ t : ℂ) * R χ (a t / b)).re) ≤
      (𝔼 u : H, ∑ t ∈ tops, ∑ j ∈ steps,
        (2 * f.frobeniusRieszSum J (fun g ↦ w u j (c * t * g)) (a t) -
          (f.frobeniusRieszMainTerm q (w u j) (a t)).re)) +
        tops.card * steps.card * (b / x) := by
  intro J R I M hsaving hthickCost hthinCost
  have hJ (u : H) (t : G) (ht : t ∈ tops) (s : H) : d * u * s * t⁻¹ ∈ J := by
    simpa [J, map_mul, map_inv, mem_ker.mp (hH u.property), mem_ker.mp (hH s.property),
      mem_ker.mp (htops t ht)] using hd
  have hcap (t : G) (u s : H) : c * t * (d * u * s * t⁻¹) = c * d * u * s := by
    let _ := hf.isMulCommutative
    calc
      _ = (c * d * u * s) * (t * t⁻¹) := by ac_rfl
      _ = _ := by simp
  have hshift (t : G) (ht : t ∈ tops) (g : G) (hg : g ∈ J) : c * t * g ∈ q.ker := by
    have he : q (c * t) ≠ 1 := by simpa [map_mul, mem_ker.mp (htops t ht)] using hc
    exact mem_ker.mpr ((q.apply_ne_one_iff_apply_mul_eq_one hq he g).mp (mem_filter.mp hg).2)
  have hw (u : H) (j : κ) (hj : j ∈ steps) (g : G) (hg : g ∈ q.ker) : 0 < w u j g := by
    by_cases h : ∃ s ∈ T, c * d * u * s = g
    · obtain ⟨s, hs, rfl⟩ := h
      exact hb.trans_le (hthick u j hj s hs).1
    · exact (hthin u j hj g hg (by simpa only [not_exists, not_and] using h)).1
  have hcomp := H.norm_expect_sum_scaledRemainder_sub_card_mul_sum_filter_le J tops T steps
    univ (fun χ : G →* ℂˣ ↦ (Units.coeHom ℂ).comp χ) d R a
    (fun u t j g ↦ w u j (c * t * g)) (fun u t ht s _ ↦ hJ u t ht s)
    hx hD hXb hscale
    (fun u t _ j hj s hs ↦ by rw [hcap t u s]; exact hthick u j hj s hs)
    (fun u t ht j hj g hg hn ↦ by
      have hi := hthin u j hj (c * t * g) (hshift t ht g hg) fun s hs he ↦
        hn s hs (mul_left_cancel ((hcap t u s).trans he))
      exact ⟨hi.1.le, hi.2⟩)
    (fun χ _ ↦ hsaving χ)
    (fun t ht χ _ v hv ↦ by
      have ha' : 0 ≤ a t / b := by linarith only [hx, (abs_le.mp (hscale t ht)).1]
      have ha : 0 ≤ a t := by simpa only [zero_mul] using (le_div_iff₀ hb).mp ha'
      simpa only [min_eq_right hv.1, abs_of_nonneg (sub_nonneg.mpr hv.1)] using
        TauCeti.PrimitiveDirichletCharacter.norm_mul_rieszRemainder_div_sub_le
          (TauCeti.PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f)))
          ha (hb.trans_le hv.1) hb)
    (by simpa using hthickCost) (by simpa using hthinCost)
  have hmap (χ : G →* ℂˣ) : ((Units.coeHom ℂ).comp χ).comp H.subtype = 1 ↔
      χ.comp H.subtype = 1 := by simp [MonoidHom.ext_iff]
  have heq (u : H) (t : G) (ht : t ∈ tops) (j : κ) (hj : j ∈ steps) :=
    congrArg Complex.re (f.two_mul_frobeniusRieszSum_sub_frobeniusRieszMainTerm hf q hq
      (c := c * t) (by simpa [map_mul, mem_ker.mp (htops t ht)] using hc)
      (hw u j hj) (a t))
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at heq
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hcomp)).1
  -- Move the real-part map through the finite means and sums, then identify the prime sums.
  simp only [hmap, MonoidHom.comp_apply, Units.coeHom_apply, Complex.sub_re,
    expect_eq_sum_div_card, Complex.div_ofReal_re, Complex.re_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.re_ofReal_mul] at hre
  have hp := expect_congr (rfl : (univ : Finset H) = univ) fun u _ ↦ sum_congr rfl fun t ht ↦
    sum_congr rfl fun j hj ↦ heq u t ht j hj
  simp only [frobeniusRieszCharAverage_def] at hp
  rw [hp]
  simp only [expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum]
  dsimp only [M, R, I, J] at *
  linarith only [hre]

end MonoidHom

namespace TauCeti.PrimitiveDirichletCharacter

open scoped Classical in
/-- The compensated Frobenius sums averaged over `H` control the weighted cyclic-family
remainder. Here `q` cuts out the CM type, `c` is the partner shift, `d` is the thick-coset
shift before applying that partner, and `p` assigns a top to its coset in `Q`. The maps `η`
record the restriction of surviving characters to these cosets. The normalization is the
ratio of the thick count to the number of group elements outside the CM type.

The caps lie within `D` of `b` on the thick translates and are at most `2 * b'` elsewhere.
The two cap costs and the `4 : 3` coset-count estimate allow freezing the caps at `b` and the
arguments of the surviving Riesz remainders at `x`. The cutoff depends only on `ψ`, the
logarithmic derivative bound `C'` for discarded characters, and the precision exponent. -/
theorem exists_forall_ge_le_averaged_frobeniusRiesz (ψ : PrimitiveDirichletCharacter)
    (C' : ℝ) {ε : ℝ} (hε : -(1 / 2) < ε) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x ≥ x₀,
      ∀ {N : ℕ} [NeZero N] {G κ Q : Type*} [Group G] [Fintype G] [Group Q] [Fintype Q],
      ∀ (f : (ZMod N)ˣ →* G), Surjective f → ∀ (q : G →* ℂˣ), q * q = 1 →
      ∀ (H : Subgroup G) [Fintype H], H ≤ q.ker →
      ∀ (tops : Finset G) (T : Finset H) (steps : Finset κ), (∀ t ∈ tops, t ∈ q.ker) →
      ∀ (c d : G), q c ≠ 1 → q d ≠ 1 → ∀ (a : G → ℝ) (w : H → κ → G → ℝ),
      ∀ {b b' D X S : ℝ}, 0 < b → b' * X ≤ x * b →
      (∀ t ∈ tops, |a t / b - x| ≤ 1) →
      (∀ (u : H) j, j ∈ steps → ∀ s ∈ T, w u j (c * d * u * s) ∈ Set.Icc b (b + D)) →
      (∀ (u : H) j, j ∈ steps → ∀ g ∈ q.ker,
        (∀ s ∈ T, c * d * u * s ≠ g) → w u j g ∈ Set.Ioc 0 (2 * b')) →
      ∀ (p : G → Q) (η : (G →* ℂˣ) → Q →* ℂ), Fintype.card Q = ψ.cyclicFamily.card →
      (∀ v, |((tops.filter fun t ↦ p t = v).card : ℝ) -
        ((if v = 1 then 4 else 3) / (3 * (Fintype.card Q : ℝ) + 1)) * tops.card| ≤
          x ^ (-1 + ε) * tops.card) →
      let J := univ.filter fun g ↦ q g ≠ 1
      let pullback := fun χ : G →* ℂˣ ↦
        PrimitiveDirichletCharacter.of (MulChar.ofUnitHom (χ.comp f))
      let I := univ.filter fun χ : G →* ℂˣ ↦ χ.comp H.subtype = 1
      let K := I.filter fun χ ↦ pullback χ ∈ ψ.cyclicFamily
      let Y := ∑ ξ ∈ ψ.cyclicFamily,
        (if ξ = 1 then 1 else (3 * (ψ.cyclicFamily.card : ℝ) + 1)⁻¹) * (ξ.rieszRemainder x).re
      I.card ≤ 4 * ψ.cyclicFamily.card → K.image pullback = ψ.cyclicFamily →
      (∀ χ ∈ I, ∀ t ∈ tops, η χ (p t) = (χ t : ℂ)) →
      (∀ χ ∈ K, χ d = 1) → (∀ χ ∈ K, η χ = 1 ↔ χ = 1) →
      (∀ χ ∈ I \ K, ‖logDeriv (pullback χ).character.LFunction 1‖ ≤ C' * Real.log x) →
      (∀ χ, ∀ y ≥ X / 3, ‖(pullback χ).rieszRemainder y‖ ≤ S * y) →
      (Fintype.card (G →* ℂˣ) : ℝ) * (3 * (x + 1) * D) ≤ b / x →
      (Fintype.card (G →* ℂˣ) : ℝ) * ((x + 1) * b * S) ≤ b / x →
      (tops.card : ℝ) * steps.card * b * (T.card / (J.card : ℝ)) *
        (Y - (∑ χ ∈ I \ K, ‖(pullback χ).rieszRemainder x‖) - 4 * x ^ (1 / 2 + ε)) ≤
        (𝔼 u : H, ∑ t ∈ tops, ∑ j ∈ steps,
          (2 * f.frobeniusRieszSum J (fun g ↦ w u j (c * t * g)) (a t) -
            (f.frobeniusRieszMainTerm q (w u j) (a t)).re)) +
          tops.card * steps.card * (b / x) := by
  obtain ⟨C, hC, hbounds⟩ := exists_norm_rieszRemainder_sub_le_mul_log_and_norm_le ψ.cyclicFamily C'
  obtain ⟨x₀, hx₀, hcompare⟩ := exists_forall_ge_card_mul_le_sum_re_weighted_characters
    ψ.cyclicFamily.card C hε
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  intro N _ G κ Q _ _ _ _ f hf q hq H _ hH tops T steps htops c d hc hd a w b b' D X S
    hb hXb hscale hthick hthin p η hQ hν J pullback I K Y hI hK hη hdK hη1 hlog hsaving htc hsc
  have hx₂ : 2 ≤ x := by linarith only [hx₀, hx]
  have hbound (χ : G →* ℂˣ) (hi : χ ∈ I) {y : ℝ} (hy : |y - x| ≤ 1) :=
    hbounds (pullback χ) hx₂ hy fun hm _ ↦ hlog χ (mem_sdiff.mpr ⟨hi, by simp [K, hm]⟩)
  have hphase (χ : G →* ℂˣ) : ‖conj (χ d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_conj]
    simpa only [MonoidHom.comp_apply, Units.coeHom_apply] using
      (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite d)).norm_eq_one.le
  have h := hcompare x hx hQ.le tops p I K (filter_subset _ _) hI η (fun χ ↦ conj (χ d : ℂ))
    (fun χ ↦ (pullback χ).rieszRemainder x) (fun χ t ↦ (pullback χ).rieszRemainder (a t / b))
    hν (fun χ _ ↦ hphase χ) (fun χ hχ ↦ by simp [hdK χ hχ])
    (fun χ hi t ht ↦ by simpa only [abs_of_pos hC] using (hbound χ hi (hscale t ht)).1)
    (fun χ hi ↦ by simpa only [abs_of_pos hC] using
      (hbound χ (filter_subset _ _ hi) (y := x) (by simp)).2)
  have hpull : Injective pullback := by
    intro χ χ' heq
    apply MonoidHom.ext
    intro g
    obtain ⟨v, rfl⟩ := hf g
    exact congrFun (congrArg DFunLike.coe (MulChar.equivToUnitHom.symm.injective
      (by simpa only [← MulChar.ofUnitHom_eq] using of_injective heq))) v
  have hY : (∑ χ ∈ K, (if η χ = 1 then 1 else (3 * (Fintype.card Q : ℝ) + 1)⁻¹) *
      ((pullback χ).rieszRemainder x).re) = Y := by
    calc
      _ = ∑ ξ ∈ K.image pullback,
          (if ξ = 1 then 1 else (3 * (ψ.cyclicFamily.card : ℝ) + 1)⁻¹) *
            (ξ.rieszRemainder x).re := by
        rw [sum_image hpull.injOn]
        exact sum_congr rfl fun χ hi ↦ by
          rw [hQ, hη1 χ hi, of_ofUnitHom_comp_eq_one_iff hf]
      _ = Y := by rw [hK]
  rw [hY] at h
  have htop : (∑ χ ∈ I, (conj (χ d : ℂ) * ∑ t ∈ tops,
      η χ (p t) * (pullback χ).rieszRemainder (a t / b)).re) =
      ∑ χ ∈ I, (conj (χ d : ℂ) * ∑ t ∈ tops,
        (χ t : ℂ) * (pullback χ).rieszRemainder (a t / b)).re := by
    exact sum_congr rfl fun χ hi ↦ by
      rw [sum_congr rfl fun t ht ↦ by rw [hη χ hi t ht]]
  rw [htop] at h
  have htc' : (Fintype.card (G →* ℂˣ) : ℝ) * (3 * (x + 1) * max D 0) ≤ b / x := by
    rcases le_total D 0 with hD | hD
    · rw [max_eq_right hD, mul_zero, mul_zero]
      positivity
    · simpa only [max_eq_left hD] using htc
  have havg := f.frobenius_thick_comparison hf q hq H tops T steps c d hc hd hH htops a w
    (hx₀.trans hx) hb (le_max_right D 0) hXb hscale
    (fun u j hj s hs ↦ ⟨(hthick u j hj s hs).1,
      (hthick u j hj s hs).2.trans (add_le_add_right (le_max_left D 0) b)⟩)
    hthin hsaving htc' hsc
  dsimp only at havg
  have hM : 0 ≤ (steps.card : ℝ) * b * T.card / J.card := by positivity
  convert (mul_le_mul_of_nonneg_left h hM).trans havg using 1
  ring

end TauCeti.PrimitiveDirichletCharacter
