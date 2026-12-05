/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.Meromorphic.Counting.Jensen
import Mathlib.Analysis.Complex.AbsMax

/-!
# Backlund's horizontal argument bound

A continuous angle can vary by at most π between consecutive zeros of its cosine. Applying
Jensen's inequality to the analytic reflection of the real part bounds the variation along a
horizontal segment.

## References

* R. J. Backlund, *Über die Nullstellen der Riemannschen Zetafunktion*, Acta Math. 41 (1918).
* Axiom Math, `ZetaZerosV2`,
  [`ArgumentVariation.lean`](https://github.com/AxiomMath/ZetaZerosV2/blob/1d7edeb4e67096f9da1b37cd4b763e8b73886655/ZetaZeros/ZeroCount/ArgumentVariation.lean#L148-L224)
  and [`Backlund.lean`](https://github.com/AxiomMath/ZetaZerosV2/blob/1d7edeb4e67096f9da1b37cd4b763e8b73886655/ZetaZeros/ZeroCount/Backlund.lean#L168-L304)
  (prior formalization of the sign-change count and its zeta application).
-/

public section

open Complex Metric Set MeromorphicOn
open scoped ComplexConjugate

namespace TauCeti

private theorem exists_cos_zero_of_pi_lt_sub {u v : ℝ} (h : Real.pi < v - u) :
    ∃ w ∈ Ioo u v, Real.cos w = 0 := by
  let n : ℤ := ⌊(u - Real.pi / 2) / Real.pi⌋ + 1
  have hn : (↑n : ℝ) ≤ (u - Real.pi / 2) / Real.pi + 1 := by
    dsimp [n]
    push_cast
    linarith [Int.floor_le ((u - Real.pi / 2) / Real.pi)]
  have hlt : (u - Real.pi / 2) / Real.pi < (↑n : ℝ) := by
    simp [n]
  refine ⟨(n : ℝ) * Real.pi + Real.pi / 2, ⟨?_, ?_⟩, ?_⟩
  · linarith [(div_lt_iff₀ Real.pi_pos).mp hlt]
  · have hh := (le_div_iff₀ Real.pi_pos).mp
      (show (↑n : ℝ) - 1 ≤ (u - Real.pi / 2) / Real.pi by linarith)
    linarith
  · rw [Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]

private theorem abs_sub_le_pi_of_cos_ne_zero {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hθ : ContinuousOn θ (Icc a b)) (hnz : ∀ t ∈ Ioo a b, Real.cos (θ t) ≠ 0) :
    |θ b - θ a| ≤ Real.pi := by
  by_contra! h
  have hminmax : Real.pi < max (θ a) (θ b) - min (θ a) (θ b) := by
    rcases le_total (θ a) (θ b) with hle | hle
    · simpa [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)] using h
    · rw [max_eq_left hle, min_eq_right hle]
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
      linarith
  obtain ⟨w, hw, hzero⟩ := exists_cos_zero_of_pi_lt_sub hminmax
  have himage := intermediate_value_uIcc (uIcc_of_le hab ▸ hθ)
  obtain ⟨t, ht, htw⟩ := himage ⟨hw.1.le, hw.2.le⟩
  rw [uIcc_of_le hab] at ht
  have ha_ne : θ a ≠ w := by
    intro he
    rw [← he] at hw
    rcases le_total (θ a) (θ b) with hle | hle
    · exact (lt_irrefl _) ((min_eq_left hle) ▸ hw.1)
    · exact (lt_irrefl _) ((max_eq_left hle) ▸ hw.2)
  have hb_ne : θ b ≠ w := by
    intro he
    rw [← he] at hw
    rcases le_total (θ a) (θ b) with hle | hle
    · exact (lt_irrefl _) ((max_eq_right hle) ▸ hw.2)
    · exact (lt_irrefl _) ((min_eq_right hle) ▸ hw.1)
  have hta : a < t := ht.1.lt_of_ne fun e ↦ ha_ne (e ▸ htw)
  have htb : t < b := ht.2.lt_of_ne fun e ↦ hb_ne (e ▸ htw)
  exact hnz t ⟨hta, htb⟩ (htw ▸ hzero)

private theorem ncard_cosZeros_split {θ : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Ioo a b)
    (hz : Real.cos (θ c) = 0)
    (hfin : {x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}.Finite) :
    {x | x ∈ Ioo a c ∧ Real.cos (θ x) = 0}.ncard +
      {x | x ∈ Ioo c b ∧ Real.cos (θ x) = 0}.ncard + 1 =
        {x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}.ncard := by
  let A := {x | x ∈ Ioo a c ∧ Real.cos (θ x) = 0}
  let B := {x | x ∈ Ioo c b ∧ Real.cos (θ x) = 0}
  let S := {x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}
  have ha : A ⊆ S := fun _ h ↦ ⟨⟨h.1.1, h.1.2.trans hc.2⟩, h.2⟩
  have hb : B ⊆ S := fun _ h ↦ ⟨⟨hc.1.trans h.1.1, h.1.2⟩, h.2⟩
  have hd : Disjoint A B := Set.disjoint_left.mpr fun x h₁ h₂ ↦ (h₁.1.2.asymm h₂.1.1)
  have hcs : c ∉ A ∪ B := by simp [A, B]
  have hsplit : S = insert c (A ∪ B) := by
    ext x
    constructor
    · intro hx
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · exact mem_insert_of_mem _ (Or.inl ⟨⟨hx.1.1, hlt⟩, hx.2⟩)
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (Or.inr ⟨⟨hgt, hx.1.2⟩, hx.2⟩)
    · rintro (rfl | hx)
      · exact ⟨hc, hz⟩
      · exact hx.elim (fun h ↦ ha h) (fun h ↦ hb h)
  change A.ncard + B.ncard + 1 = S.ncard
  rw [hsplit, Set.ncard_insert_of_notMem hcs ((hfin.subset ha).union (hfin.subset hb)),
    Set.ncard_union_eq hd (hfin.subset ha) (hfin.subset hb)]

/-- The variation between the endpoints of a continuous real angle is at most π times one
more than the number of zeros of its cosine in the interior. -/
theorem abs_sub_le_ncard_cosZeros_mul_pi {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hθ : ContinuousOn θ (Icc a b))
    (hfin : {x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}.Finite) :
    |θ b - θ a| ≤ ({x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}.ncard + 1) * Real.pi := by
  generalize he : {x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}.ncard = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases h : ∃ c ∈ Ioo a b, Real.cos (θ c) = 0
    · obtain ⟨c, hc, hz⟩ := h
      have hleft : {x | x ∈ Ioo a c ∧ Real.cos (θ x) = 0}.Finite :=
        hfin.subset fun _ ht ↦ ⟨⟨ht.1.1, ht.1.2.trans hc.2⟩, ht.2⟩
      have hright : {x | x ∈ Ioo c b ∧ Real.cos (θ x) = 0}.Finite :=
        hfin.subset fun _ ht ↦ ⟨⟨hc.1.trans ht.1.1, ht.1.2⟩, ht.2⟩
      have hcard := ncard_cosZeros_split (θ := θ) hc hz hfin
      rw [he] at hcard
      have hL := ih _ (by omega) hc.1.le (hθ.mono (Icc_subset_Icc_right hc.2.le)) hleft rfl
      have hR := ih _ (by omega) hc.2.le (hθ.mono (Icc_subset_Icc_left hc.1.le)) hright rfl
      have hcardR := congrArg (fun m : ℕ ↦ (m : ℝ)) hcard
      push_cast at hcardR
      calc
        |θ b - θ a| ≤ |θ c - θ a| + |θ b - θ c| := by
          calc
            |θ b - θ a| = |(θ c - θ a) + (θ b - θ c)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by
          refine (add_le_add hL hR).trans_eq ?_
          rw [← add_mul]
          congr 1
          linarith only [hcardR]
    · have hπ := abs_sub_le_pi_of_cos_ne_zero hab hθ fun t ht hz ↦ h ⟨t, ht, hz⟩
      exact hπ.trans (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n])

private theorem ncard_zeros_le_sum_divisor {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : AnalyticOnNhd ℂ g (closedBall a r)) (hne : g a ≠ 0) :
    let S := {z | z ∈ closedBall a r ∧ g z = 0}
    S.Finite ∧ (S.ncard : ℝ) ≤ ∑ᶠ z, (MeromorphicOn.divisor g (closedBall a r) z : ℤ) := by
  classical
  dsimp only
  let S := {z | z ∈ closedBall a r ∧ g z = 0}
  have hpre := (convex_closedBall a r).isPreconnected
  have ha := mem_closedBall_self hr.le (x := a)
  have hfin : S.Finite := hg.finite_setOf_mem_and_eq_zero_of_isCompact hpre ha hne
    (isCompact_closedBall _ _) subset_rfl
  let D := MeromorphicOn.divisor g (closedBall a r)
  have hD (z : ℂ) (hz : z ∈ S) : 1 ≤ D z := by
    have htop : analyticOrderAt g z ≠ ⊤ := by
      intro h
      exact hne (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz.1
        (analyticOrderAt_eq_top.mp h) ha)
    have hz0 := (hg z hz.1).analyticOrderAt_ne_zero.mpr hz.2
    rw [show D z = _ from MeromorphicOn.AnalyticOnNhd.divisor_apply hg hz.1]
    cases ho : analyticOrderAt g z with
    | top => contradiction
    | coe n =>
      have hn : n ≠ 0 := by intro h; exact hz0 (by simp [ho, h])
      simp
      omega
  have hsupp := D.finiteSupport (isCompact_closedBall _ _)
  have hsubset : S ⊆ Function.support D := fun z hz ↦ (zero_lt_one.trans_le (hD z hz)).ne'
  refine ⟨hfin, ?_⟩
  have hbound : (S.ncard : ℤ) ≤ ∑ᶠ z, D z := by
    rw [Set.ncard_eq_toFinset_card S hfin,
      finsum_eq_sum_of_support_subset D (fun _ hz ↦ hsupp.mem_toFinset.mpr hz)]
    calc
      (hfin.toFinset.card : ℤ) = ∑ _ ∈ hfin.toFinset, (1 : ℤ) := by simp
      _ ≤ ∑ z ∈ hfin.toFinset, D z :=
        Finset.sum_le_sum fun z hz ↦ hD z (hfin.mem_toFinset.mp hz)
      _ ≤ ∑ z ∈ hsupp.toFinset, D z := Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz ↦ hsupp.mem_toFinset.mpr (hsubset (hfin.mem_toFinset.mp hz)))
        (fun z _ _ ↦ MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg z)
  exact_mod_cast hbound

private noncomputable def reflectedRealPart (T : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (f (z + T * I) + conj (f (conj z + T * I))) / 2

private theorem reflectedRealPart_ofReal (T : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    reflectedRealPart T f x = ((f (x + T * I)).re : ℂ) := by
  simp only [reflectedRealPart, conj_ofReal]
  apply Complex.ext <;> simp

private theorem analyticOnNhd_reflectedRealPart {a T R : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall ((a : ℂ) + T * I) R)) :
    AnalyticOnNhd ℂ (reflectedRealPart T f) (closedBall (a : ℂ) R) := by
  have hshift : AnalyticOnNhd ℂ (fun z ↦ f (z + T * I)) (closedBall (a : ℂ) R) := by
    intro z hz
    have hs : AnalyticAt ℂ (fun w : ℂ ↦ w + T * I) z := analyticAt_id.add analyticAt_const
    exact (hf (z + T * I) (by rwa [mem_closedBall, dist_add_right])).comp_of_eq hs rfl
  intro z hz
  have hconj : conj z ∈ closedBall (a : ℂ) R := by
    rw [mem_closedBall, ← conj_ofReal a, dist_conj_conj]
    exact hz
  exact ((hshift z hz).add (analyticAt_conj_conj_iff.mpr (hshift _ hconj))).div_const

private theorem norm_reflectedRealPart_le {a T R M : ℝ} {f : ℂ → ℂ}
    (hM : ∀ z ∈ sphere ((a : ℂ) + T * I) R, ‖f z‖ ≤ M) {z : ℂ}
    (hz : z ∈ sphere (a : ℂ) R) : ‖reflectedRealPart T f z‖ ≤ M := by
  have hconj : conj z ∈ sphere (a : ℂ) R := by
    rw [mem_sphere, ← conj_ofReal a, dist_conj_conj]
    exact hz
  have h₁ := hM (z + T * I) (by rwa [mem_sphere, dist_add_right])
  have h₂ := hM (conj z + T * I) (by rwa [mem_sphere, dist_add_right])
  rw [reflectedRealPart, norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith

private theorem pos_of_norm_le_on_sphere {g : ℂ → ℂ} {a : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall a R)) (hga : g a ≠ 0)
    (hbound : ∀ z ∈ sphere a R, ‖g z‖ ≤ M) : 0 < M := by
  have hgcl : DiffContOnCl ℂ g (ball a R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball a hR.ne']
    exact hg.differentiableOn
  exact (norm_pos_iff.mpr hga).trans_le
    (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hgcl
      (by simpa only [frontier_ball a hR.ne'] using hbound)
      (mem_of_mem_of_subset (mem_ball_self hR) subset_closure))

/-- Backlund's argument bound on a horizontal segment. The input `θ` is any continuous
argument on the segment. `M` is any upper bound for the boundary modulus. -/
theorem abs_sub_continuousArgument_le_backlund {a b T R M : ℝ}
    {f : ℂ → ℂ} {θ : ℝ → ℝ}
    (hab : b < a) (hR : a - b < R)
    (hf : AnalyticOnNhd ℂ f (closedBall ((a : ℂ) + T * I) R))
    (hne : (f ((a : ℂ) + T * I)).re ≠ 0)
    (hM : ∀ z ∈ sphere ((a : ℂ) + T * I) R, ‖f z‖ ≤ M)
    (hθ : ContinuousOn θ (Icc b a))
    (harg : ∀ x ∈ Icc b a, (‖f ((x : ℂ) + T * I)‖ : ℂ) *
      Complex.exp ((θ x : ℂ) * I) = f ((x : ℂ) + T * I)) :
    |θ a - θ b| ≤ (1 + Real.log (M / |(f ((a : ℂ) + T * I)).re|) /
      Real.log (R / (a - b))) * Real.pi := by
  let g := reflectedRealPart T f
  have hpos : 0 < a - b := sub_pos.mpr hab
  have hg := analyticOnNhd_reflectedRealPart (a := a) (T := T) hf
  have hga : g a ≠ 0 := by simpa [g, reflectedRealPart_ofReal] using hne
  have hgbound := fun z hz ↦ norm_reflectedRealPart_le (T := T) hM (z := z) hz
  have hRpos := hpos.trans hR
  have hMpos := pos_of_norm_le_on_sphere hRpos hg hga hgbound
  let G (z : ℂ) := g z / (M : ℂ)
  have hG : AnalyticOnNhd ℂ G (closedBall (a : ℂ) R) := fun z hz ↦ (hg z hz).div_const
  have hGa : G a ≠ 0 := div_ne_zero hga (by exact_mod_cast hMpos.ne')
  have hGn : ∀ z ∈ sphere (a : ℂ) R, ‖G z‖ ≤ 1 := by
    intro z hz
    dsimp only [G]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos, div_le_one hMpos]
    exact hgbound z hz
  obtain ⟨hfin, hcount⟩ := ncard_zeros_le_sum_divisor hpos
    (hG.mono (closedBall_subset_closedBall hR.le)) hGa
  let Z := {x : ℝ | x ∈ Ioo b a ∧ Real.cos (θ x) = 0}
  let K := {z : ℂ | z ∈ closedBall (a : ℂ) (a - b) ∧ G z = 0}
  have hmap : Complex.ofReal '' Z ⊆ K := by
    rintro z ⟨x, ⟨hx, hzero⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hx.2)]
      linarith [hx.1]
    · have hreal := congrArg Complex.re (harg x ⟨hx.1.le, hx.2.le⟩)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, hzero, mul_zero] at hreal
      simp [G, g, reflectedRealPart_ofReal, ← hreal]
  have hZ := (hfin.subset hmap).of_finite_image Complex.ofReal_injective.injOn
  have hn := Set.ncard_le_ncard hmap hfin
  rw [Set.ncard_image_of_injective _ Complex.ofReal_injective] at hn
  have hJ := AnalyticOnNhd.sum_divisor_le (r := a - b) (R := R) (M := 1) (by rwa [abs_of_pos hpos])
    (by simpa [abs_of_pos hpos, abs_of_pos (hpos.trans hR)] using hR) le_rfl
    (by simpa only [abs_of_pos hRpos] using hG) hGa
    (by simpa only [abs_of_pos (hpos.trans hR)] using hGn)
  rw [abs_of_pos hpos] at hJ
  have hnorm : ‖G a‖ = |(f ((a : ℂ) + T * I)).re| / M := by
    simp [G, g, reflectedRealPart_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
  rw [hnorm, one_div_div] at hJ
  have hcount' := (show (Z.ncard : ℝ) ≤ K.ncard by exact_mod_cast hn).trans (hcount.trans hJ)
  refine (abs_sub_le_ncard_cosZeros_mul_pi hab.le hθ hZ).trans ?_
  apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
  change (Z.ncard : ℝ) + 1 ≤ 1 + _
  linarith only [hcount']

end TauCeti
