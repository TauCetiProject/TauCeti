/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Codex
-/
module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.Transcendental.Liouville.Measure
public import TauCeti.Data.Rat.BoundedDen
import TauCeti.MeasureTheory.Measure.Irrational

/-!
# The irrationality exponent

This file defines the irrationality exponent of a real number as the supremum of the exponents
for which it satisfies Mathlib's `LiouvilleWith` predicate.  It establishes the order-theoretic
API of this definition, identifies infinite irrationality exponent with the Liouville property,
computes the exponent of rational numbers, and records its invariance under rational Möbius
transformations `ξ ↦ (a ξ + b) / (c ξ + d)` with `a d - b c ≠ 0`
(`irrationalityExponent_mul_add_div_mul_add`). The new ingredient beyond Mathlib's affine API for
`LiouvilleWith` is inversion, `LiouvilleWith.inv`; the general transformation is a composition
of affine maps and one inversion.

It then relates the exponent to approximation by reduced fractions: `irrationalityExponent ξ` is
the supremum of the `p` for which infinitely many `r : ℚ` satisfy `|ξ - r| < r.den ^ (-p)`
(`irrationalityExponent_eq_iSup_infinite`). Dirichlet's approximation theorem makes every
irrational number a Liouville number with exponent two, so the exponent is at least two exactly
on the irrational numbers (`two_le_irrationalityExponent_iff`), and Mathlib's measure estimate for
`LiouvilleWith` gives exponent two for almost every real number
(`ae_irrationalityExponent_eq_two`).

The definition follows Sondow, *Irrationality measures, irrationality bases, and a theorem of
Jarnik*, Definition 2. The invariance under rational Möbius transformations is classical; see
Bugeaud, *Approximation by Algebraic Numbers*, Cambridge Tracts in Mathematics 160 (2004).
-/

public section

open Filter
open scoped ENNReal

namespace TauCeti

/-- The irrationality exponent of `ξ` is the supremum of the real exponents `p` for which
`LiouvilleWith p ξ` holds. -/
noncomputable def irrationalityExponent (ξ : ℝ) : ℝ≥0∞ :=
  ⨆ (p : ℝ) (_ : LiouvilleWith p ξ), ENNReal.ofReal p

/-- The irrationality exponent is the supremum of `ENNReal.ofReal p` over the exponents `p` for
which `LiouvilleWith p ξ` holds. -/
theorem irrationalityExponent_def (ξ : ℝ) :
    irrationalityExponent ξ = ⨆ (p : ℝ) (_ : LiouvilleWith p ξ), ENNReal.ofReal p :=
  (rfl)

/-- An exponent satisfying `LiouvilleWith` is at most the irrationality exponent. -/
theorem le_irrationalityExponent_of_liouvilleWith {p ξ : ℝ} (h : LiouvilleWith p ξ) :
    ENNReal.ofReal p ≤ irrationalityExponent ξ :=
  le_iSup_of_le p <| le_iSup_of_le h le_rfl

/-- The irrationality exponent of every real number is at least one. -/
theorem one_le_irrationalityExponent (ξ : ℝ) : 1 ≤ irrationalityExponent ξ := by
  simpa using le_irrationalityExponent_of_liouvilleWith (liouvilleWith_one ξ)

/-- A real exponent strictly below the irrationality exponent satisfies `LiouvilleWith`. -/
theorem liouvilleWith_of_lt_irrationalityExponent {p ξ : ℝ}
    (h : ENNReal.ofReal p < irrationalityExponent ξ) : LiouvilleWith p ξ := by
  by_cases hp : p ≤ 0
  · exact (liouvilleWith_one ξ).mono (hp.trans zero_le_one)
  rw [irrationalityExponent, lt_iSup_iff] at h
  obtain ⟨q, hq⟩ := h
  rw [lt_iSup_iff] at hq
  obtain ⟨hqL, hpq⟩ := hq
  exact hqL.mono <| (ENNReal.ofReal_lt_ofReal_iff'.mp hpq).1.le

/-- The irrationality exponent is bounded by `a` exactly when every exponent satisfying
`LiouvilleWith` maps below `a`. -/
theorem irrationalityExponent_le_iff {ξ : ℝ} {a : ℝ≥0∞} :
    irrationalityExponent ξ ≤ a ↔ ∀ p : ℝ, LiouvilleWith p ξ → ENNReal.ofReal p ≤ a := by
  simp [irrationalityExponent]

/-- A real number has infinite irrationality exponent exactly when it is a Liouville number. -/
theorem irrationalityExponent_eq_top_iff (ξ : ℝ) :
    irrationalityExponent ξ = ⊤ ↔ Liouville ξ := by
  constructor
  · intro h
    rw [← forall_liouvilleWith_iff]
    intro p
    apply liouvilleWith_of_lt_irrationalityExponent
    rw [h]
    exact ENNReal.ofReal_lt_top
  · intro h
    apply top_unique
    rw [← ENNReal.iSup_natCast]
    refine iSup_le fun n ↦ ?_
    simpa using le_irrationalityExponent_of_liouvilleWith (h.liouvilleWith n)

/-- The irrationality exponent of a rational number is one. -/
@[simp]
theorem irrationalityExponent_ratCast (q : ℚ) : irrationalityExponent (q : ℝ) = 1 := by
  apply le_antisymm
  · rw [irrationalityExponent_le_iff]
    intro p hp
    have hp_one : p ≤ 1 := by
      by_contra hp_one
      exact q.not_irrational (hp.irrational (lt_of_not_ge hp_one))
    simpa using ENNReal.ofReal_le_ofReal hp_one
  · exact one_le_irrationalityExponent q

/-- Adding a rational number does not change the irrationality exponent. -/
@[simp]
theorem irrationalityExponent_add_ratCast (ξ : ℝ) (q : ℚ) :
    irrationalityExponent (ξ + q) = irrationalityExponent ξ := by
  simp only [irrationalityExponent, LiouvilleWith.add_rat_iff]

/-- Multiplying by a nonzero rational number does not change the irrationality exponent. -/
@[simp]
theorem irrationalityExponent_ratCast_mul (q : ℚ) (ξ : ℝ) (hq : q ≠ 0) :
    irrationalityExponent (q * ξ) = irrationalityExponent ξ := by
  simp only [irrationalityExponent, LiouvilleWith.rat_mul_iff hq]

/-- Negation does not change the irrationality exponent. -/
@[simp]
theorem irrationalityExponent_neg (ξ : ℝ) :
    irrationalityExponent (-ξ) = irrationalityExponent ξ := by
  simp only [irrationalityExponent, LiouvilleWith.neg_iff]

/-- An irrationality exponent strictly greater than one forces irrationality. -/
theorem irrational_of_one_lt_irrationalityExponent {ξ : ℝ}
    (hξ : 1 < irrationalityExponent ξ) : Irrational ξ := by
  rw [irrationalityExponent, lt_iSup_iff] at hξ
  obtain ⟨p, hp⟩ := hξ
  rw [lt_iSup_iff] at hp
  obtain ⟨hpL, hp_one⟩ := hp
  exact hpL.irrational <| (ENNReal.ofReal_lt_ofReal_iff'.mp <| by simpa using hp_one).1

/-! ### Inversion and Möbius transformations -/

/-- The reciprocal of a Liouville number with exponent `p` is a Liouville number with exponent
`p`. -/
theorem _root_.LiouvilleWith.inv {p x : ℝ} (h : LiouvilleWith p x) : LiouvilleWith p x⁻¹ := by
  rcases le_or_gt p 1 with hp | hp
  · exact (liouvilleWith_one _).mono hp
  wlog hx : 0 < x generalizing x
  · have hx' : 0 < -x := neg_pos.2 <| (not_lt.1 hx).lt_of_ne (h.irrational hp).ne_zero
    simpa only [inv_neg, LiouvilleWith.neg_iff] using this h.neg hx'
  -- For `1 < p`, the approximations `m / n` to `x` give the approximations `n / m` to `x⁻¹`.
  obtain ⟨C, hC₀, hC⟩ := h.exists_pos
  refine ⟨2 * C * (2 * x) ^ p / x ^ 2, frequently_atTop.2 fun N₀ ↦ ?_⟩
  -- Past a threshold, an approximation `m / n` lies within `x / 2` of `x`, and `n` is so large
  -- that the new denominator `m`, which is at least `x n / 2`, is at least `N₀`.
  have hsmall : ∀ᶠ n : ℕ in atTop, C / (n : ℝ) ^ p < x / 2 :=
    (((tendsto_rpow_atTop (zero_lt_one.trans hp)).comp
      tendsto_natCast_atTop_atTop).const_div_atTop C).eventually (gt_mem_nhds (half_pos hx))
  have hlarge : ∀ᶠ n : ℕ in atTop, (N₀ : ℝ) ≤ x / 2 * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hx)).eventually_ge_atTop _
  obtain ⟨n, ⟨hsm, hlg⟩, hn, m, hne, hlt⟩ := ((hsmall.and hlarge).and_frequently hC).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set y : ℝ := m / n
  have hym : y * n = m := div_mul_cancel₀ _ hn'.ne'
  have hxy := abs_sub_lt_iff.1 (hlt.trans hsm)
  have hy₀ : 0 < y := by linarith
  have hm : (0 : ℝ) < m := hym ▸ mul_pos hy₀ hn'
  have hmN : ((m.toNat : ℕ) : ℝ) = m := by
    exact_mod_cast Int.toNat_of_nonneg (show (0 : ℤ) ≤ m by exact_mod_cast hm.le)
  have hmx : (m : ℝ) ≤ 2 * x * n := by
    rw [← hym]
    gcongr
    linarith
  have hbound : C / (n : ℝ) ^ p ≤ C * (2 * x) ^ p / (m : ℝ) ^ p := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc,
      ← Real.mul_rpow (by positivity) hn'.le]
    gcongr
  refine ⟨m.toNat, ?_, n, ?_⟩
  · have hN₀ : (N₀ : ℝ) ≤ m.toNat := hmN ▸ hlg.trans (by rw [← hym]; gcongr; linarith)
    exact_mod_cast hN₀
  rw [Int.cast_natCast, hmN, ← inv_div]
  refine ⟨inv_injective.ne hne, ?_⟩
  rw [inv_sub_inv hx.ne' hy₀.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hx hy₀)]
  calc |x - y| / (x * y) ≤ |x - y| / (x * (x / 2)) := by gcongr; linarith
    _ < C / (n : ℝ) ^ p / (x * (x / 2)) := by gcongr
    _ ≤ C * (2 * x) ^ p / (m : ℝ) ^ p / (x * (x / 2)) := by gcongr
    _ = 2 * C * (2 * x) ^ p / x ^ 2 / (m : ℝ) ^ p := by field_simp

/-- A real number is a Liouville number with exponent `p` exactly when its reciprocal is. -/
@[simp]
theorem _root_.LiouvilleWith.inv_iff {p x : ℝ} : LiouvilleWith p x⁻¹ ↔ LiouvilleWith p x :=
  ⟨fun h ↦ inv_inv x ▸ h.inv, LiouvilleWith.inv⟩

/-- A real number is a Liouville number with exponent `p` exactly when its image under a Möbius
transformation `x ↦ (a x + b) / (c x + d)` with rational coefficients and nonzero determinant
`a d - b c` is. -/
theorem _root_.LiouvilleWith.mul_add_div_mul_add_iff {p x : ℝ} {a b c d : ℚ}
    (h : a * d - b * c ≠ 0) :
    LiouvilleWith p ((a * x + b) / (c * x + d)) ↔ LiouvilleWith p x := by
  rcases le_or_gt p 1 with hp | hp
  · exact iff_of_true ((liouvilleWith_one _).mono hp) ((liouvilleWith_one _).mono hp)
  rcases eq_or_ne c 0 with rfl | hc
  · -- An affine map `x ↦ (a / d) x + b / d`.
    have hd : d ≠ 0 := by rintro rfl; simp at h
    have ha : a ≠ 0 := by rintro rfl; simp at h
    have hmap : ((a : ℝ) * x + b) / (((0 : ℚ) : ℝ) * x + d) =
        ((a / d : ℚ) : ℝ) * x + ((b / d : ℚ) : ℝ) := by
      simp only [Rat.cast_zero, zero_mul, zero_add, Rat.cast_div]
      field_simp
    rw [hmap, LiouvilleWith.add_rat_iff, LiouvilleWith.rat_mul_iff (div_ne_zero ha hd)]
  by_cases hx : (c : ℝ) * x + d = 0
  · -- The pole `x = -d / c` is rational, and so is its image `0`.
    have hxq : x = ((-d / c : ℚ) : ℝ) := by
      push_cast
      field_simp
      linarith
    rw [hx, div_zero]
    exact iff_of_false (fun h' ↦ not_irrational_zero (h'.irrational hp))
      (fun h' ↦ Rat.not_irrational _ (hxq ▸ h'.irrational hp))
  · -- The partial-fraction decomposition `a / c + ((b c - a d) / c) (c x + d)⁻¹`.
    have hmap : ((a : ℝ) * x + b) / (c * x + d) =
        (((b * c - a * d) / c : ℚ) : ℝ) * (c * x + d)⁻¹ + ((a / c : ℚ) : ℝ) := by
      have hc' : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hc
      have hnum : (a : ℝ) * x + b = a / c * (c * x + d) + (b * c - a * d) / c := by
        field_simp
        ring
      rw [hnum, add_div, mul_div_cancel_right₀ _ hx, div_eq_mul_inv _ ((c : ℝ) * x + d)]
      push_cast
      ring
    have hk : (b * c - a * d) / c ≠ 0 :=
      div_ne_zero (fun h' ↦ h (by linear_combination -h')) hc
    rw [hmap, LiouvilleWith.add_rat_iff, LiouvilleWith.rat_mul_iff hk, LiouvilleWith.inv_iff,
      LiouvilleWith.add_rat_iff, LiouvilleWith.rat_mul_iff hc]

/-- The irrationality exponent is invariant under inversion. -/
@[simp]
theorem irrationalityExponent_inv (ξ : ℝ) :
    irrationalityExponent ξ⁻¹ = irrationalityExponent ξ := by
  simp only [irrationalityExponent, LiouvilleWith.inv_iff]

/-- The irrationality exponent is invariant under a Möbius transformation
`ξ ↦ (a ξ + b) / (c ξ + d)` with rational coefficients and nonzero determinant `a d - b c`. -/
theorem irrationalityExponent_mul_add_div_mul_add (ξ : ℝ) {a b c d : ℚ}
    (h : a * d - b * c ≠ 0) :
    irrationalityExponent ((a * ξ + b) / (c * ξ + d)) = irrationalityExponent ξ := by
  simp only [irrationalityExponent, LiouvilleWith.mul_add_div_mul_add_iff h]

/-! ### Approximation by reduced fractions -/

/-- If infinitely many rational numbers `r` satisfy `|ξ - r| < r.den ^ (-p)`, then `ξ` is a
Liouville number with exponent `p`. -/
theorem _root_.Set.Infinite.liouvilleWith_of_abs_sub_lt_rpow_neg {p ξ : ℝ}
    (h : {r : ℚ | |ξ - r| < (r.den : ℝ) ^ (-p)}.Infinite) : LiouvilleWith p ξ := by
  refine ⟨1, Nat.frequently_atTop_iff_infinite.2 fun hfin ↦ h ?_⟩
  obtain ⟨N, hN⟩ := hfin.bddAbove
  -- Every approximation `r ≠ ξ` has denominator in the finite set, hence at most `N`.
  have hden {r : ℚ} (hr : |ξ - r| < (r.den : ℝ) ^ (-p)) (hne : (r : ℝ) ≠ ξ) : r.den ≤ N := by
    refine hN ⟨r.num, ?_, ?_⟩ <;> rw [← Rat.cast_def]
    · exact hne.symm
    · rwa [one_div, ← Real.rpow_neg (Nat.cast_nonneg _)]
  -- A denominator `d ≤ N` gives `d ^ (-p) ≤ N ^ |p|`, so these approximations are bounded.
  have hbound {r : ℚ} (hr : |ξ - r| < (r.den : ℝ) ^ (-p)) (hle : r.den ≤ N) :
      (r : ℝ) ∈ Metric.ball ξ ((N : ℝ) ^ |p|) := by
    have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    calc |ξ - r| < (r.den : ℝ) ^ (-p) := hr
      _ ≤ (r.den : ℝ) ^ |p| := Real.rpow_le_rpow_of_exponent_le hd (neg_le_abs p)
      _ ≤ (N : ℝ) ^ |p| := by gcongr
  have hfin' := ((Metric.isBounded_ball (x := ξ) (r := (N : ℝ) ^ |p|)).finite_setOf_rat_den_le
    N).union
    ((Set.subsingleton_singleton (a := ξ)).preimage Rat.cast_injective).finite
  refine hfin'.subset ?_
  intro r hr
  by_cases hne : (r : ℝ) = ξ
  · exact Or.inr hne
  · have hle := hden hr hne
    exact Or.inl ⟨hle, hbound hr hle⟩

/-- An infinite set of rationals `r` with `|ξ - r| < r.den ^ (-p)` contains members of
arbitrarily large denominator. -/
theorem exists_le_den_of_infinite {p ξ : ℝ}
    (hS : {r : ℚ | |ξ - r| < (r.den : ℝ) ^ (-p)}.Infinite) (N : ℕ) :
    ∃ r : ℚ, |ξ - r| < (r.den : ℝ) ^ (-p) ∧ N ≤ r.den := by
  obtain ⟨r, hr, hrN⟩ := (hS.sdiff
    ((Metric.isBounded_ball (x := ξ) (r := (N : ℝ) ^ |p|)).finite_setOf_rat_den_le N)).nonempty
  refine ⟨r, hr, not_lt.mp fun h ↦ hrN ⟨h.le, ?_⟩⟩
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
  calc |ξ - r| < (r.den : ℝ) ^ (-p) := hr
    _ ≤ (r.den : ℝ) ^ |p| := Real.rpow_le_rpow_of_exponent_le hd (neg_le_abs p)
    _ ≤ (N : ℝ) ^ |p| := by gcongr

/-- A Liouville number with exponent `p` has, for every `q < p`, infinitely many rational
approximations `r` with `|ξ - r| < r.den ^ (-q)`. -/
theorem _root_.LiouvilleWith.infinite_setOf_abs_sub_lt_rpow_neg {p q ξ : ℝ}
    (h : LiouvilleWith p ξ) (hq : q < p) : {r : ℚ | |ξ - r| < (r.den : ℝ) ^ (-q)}.Infinite := by
  -- The sets decrease as the exponent grows, so it suffices to treat `0 < q < p` with `0 < p`.
  have hmono {q q' : ℝ} (hqq' : q ≤ q') :
      {r : ℚ | |ξ - r| < (r.den : ℝ) ^ (-q')} ⊆ {r : ℚ | |ξ - r| < (r.den : ℝ) ^ (-q)} :=
    fun r hr ↦ lt_of_lt_of_le hr <|
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast r.pos) (neg_le_neg hqq')
  wlog hp : 0 < p generalizing p
  · exact this (liouvilleWith_one ξ) (hq.trans_le (not_lt.mp hp |>.trans zero_le_one))
      zero_lt_one
  wlog hq₀ : 0 < q generalizing q
  · exact (this (max_lt hq (half_lt_self hp)) (lt_max_of_lt_right (half_pos hp))).mono
      (hmono (le_max_left q (p / 2)))
  intro hfin
  -- The finitely many approximations distinct from `ξ` stay at distance at least `1 / M`.
  obtain ⟨M, hM⟩ := (hfin.image fun r : ℚ ↦ |ξ - r|⁻¹).bddAbove
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-q) < (max M 1)⁻¹ :=
    ((tendsto_rpow_neg_atTop hq₀).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by positivity))
  obtain ⟨n, ⟨hn, hnM⟩, m, hne, hlt⟩ :=
    ((eventually_ge_atTop 1).and hsmall).and_frequently (h.frequently_lt_rpow_neg hq) |>.exists
  set r : ℚ := (m : ℚ) / n
  have hr : (r : ℝ) = m / n := by simp [r]
  have hden : r.den ≤ n := by
    have := Rat.den_dvd m n
    rw [Rat.divInt_eq_div] at this
    exact Nat.le_of_dvd hn (Int.natCast_dvd_natCast.mp this)
  have hpos : 0 < |ξ - r| := abs_pos.mpr (sub_ne_zero.mpr (hr ▸ hne))
  have hmem : r ∈ {r : ℚ | |ξ - r| < (r.den : ℝ) ^ (-q)} := by
    rw [Set.mem_ofPred_eq, hr]
    exact hlt.trans_le <| Real.rpow_le_rpow_of_nonpos (by exact_mod_cast r.pos)
      (by exact_mod_cast hden) (neg_nonpos.mpr hq₀.le)
  have hle : |ξ - r|⁻¹ ≤ max M 1 := (hM ⟨r, hmem, rfl⟩).trans (le_max_left _ _)
  have : (max M 1)⁻¹ ≤ |ξ - r| := by
    rwa [inv_le_comm₀ (by positivity) hpos]
  exact (lt_irrefl _) (this.trans_lt (hr ▸ hlt |>.trans hnM))

/-- The irrationality exponent of `ξ` is the supremum of the exponents `p` for which infinitely
many rational numbers `r` satisfy `|ξ - r| < r.den ^ (-p)`. -/
theorem irrationalityExponent_eq_iSup_infinite (ξ : ℝ) :
    irrationalityExponent ξ =
      ⨆ (p : ℝ) (_ : {r : ℚ | |ξ - r| < (r.den : ℝ) ^ (-p)}.Infinite), ENNReal.ofReal p := by
  refine le_antisymm (iSup₂_le fun p hp ↦ le_of_forall_lt fun c hc ↦ ?_)
    (iSup₂_le fun p hp ↦ le_irrationalityExponent_of_liouvilleWith
      hp.liouvilleWith_of_abs_sub_lt_rpow_neg)
  have hc' : c.toReal < p := (ENNReal.lt_ofReal_iff_toReal_lt hc.ne_top).mp hc
  obtain ⟨q, hcq, hqp⟩ := exists_between hc'
  exact ((ENNReal.lt_ofReal_iff_toReal_lt hc.ne_top).mpr hcq).trans_le <|
    le_iSup₂_of_le q (hp.infinite_setOf_abs_sub_lt_rpow_neg hqp) le_rfl

/-! ### Irrational numbers and almost every real number -/

/-- Every irrational number is a Liouville number with exponent `2`, by Dirichlet's
approximation theorem. -/
theorem _root_.Irrational.liouvilleWith_two {ξ : ℝ} (hξ : Irrational ξ) : LiouvilleWith 2 ξ := by
  refine Set.Infinite.liouvilleWith_of_abs_sub_lt_rpow_neg ?_
  convert Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ using 4 with r
  rw [Real.rpow_neg (Nat.cast_nonneg _), one_div, Real.rpow_two]

/-- A real number has irrationality exponent at least two exactly when it is irrational. -/
@[simp]
theorem two_le_irrationalityExponent_iff (ξ : ℝ) :
    2 ≤ irrationalityExponent ξ ↔ Irrational ξ := by
  refine ⟨fun h ↦ irrational_of_one_lt_irrationalityExponent (ENNReal.one_lt_two.trans_le h),
    fun h ↦ ?_⟩
  simpa using le_irrationalityExponent_of_liouvilleWith h.liouvilleWith_two

/-- The irrationality exponent of `ξ` is at most two exactly when `ξ` is not a Liouville number
with any exponent greater than two. -/
theorem irrationalityExponent_le_two_iff (ξ : ℝ) :
    irrationalityExponent ξ ≤ 2 ↔ ∀ p > (2 : ℝ), ¬LiouvilleWith p ξ := by
  rw [irrationalityExponent_le_iff]
  refine forall_congr' fun p ↦ ⟨fun h hp hL ↦ ?_, fun h hL ↦ ?_⟩
  · exact (ENNReal.ofReal_le_ofReal_iff zero_le_two).mp (by simpa using h hL) |>.not_gt hp
  · simpa using ENNReal.ofReal_le_ofReal (not_lt.mp fun hp ↦ h hp hL)

/-- Almost every real number has irrationality exponent two. -/
theorem ae_irrationalityExponent_eq_two : ∀ᵐ ξ : ℝ, irrationalityExponent ξ = 2 := by
  have hirr : ∀ᵐ ξ : ℝ, Irrational ξ :=
    MeasureTheory.mem_ae_iff.2 (MeasureTheory.Measure.measure_compl_setOf_irrational _)
  filter_upwards [hirr, ae_not_liouvilleWith] with ξ hξ hL
  exact le_antisymm ((irrationalityExponent_le_two_iff ξ).mpr hL)
    ((two_le_irrationalityExponent_iff ξ).mpr hξ)

end TauCeti
