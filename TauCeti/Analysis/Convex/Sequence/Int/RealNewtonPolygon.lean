/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.InfLegendre
public import TauCeti.Analysis.Convex.Sequence.Int.Basic

/-!
# Real Newton polygons of coefficient data and their Legendre transforms

Let `a : ℤ → WithTop ℝ` be coefficient data, for instance `a n = v(xₙ)` for the coefficients of a
series `∑ₙ [xₙ] πⁿ` over a valued field, with `a n = ⊤` when `xₙ = 0`. Its *real Newton polygon*
`realNewtonPolygon a : ℝ → EReal` is the supremum of the lines of nonpositive slope lying below
the points `(n, a n)`,

`realNewtonPolygon a x = ⨆_{r ≥ 0} (S(r) - r x)`, where `S(r) = infₙ (a n + r n)`,

with `S(r) = intSupportingValue a (-r)`. It is decreasing, convex and lower semicontinuous, and
lies below the right horizontal ray from each point. When some line of nonpositive slope lies
below the points, for instance when the heights are bounded below, it is the greatest
lower-semicontinuous convex decreasing minorant of the points that never takes the value `⊥`.
It is then `⊤` at `x` exactly when every point `(n, a n)` with `n ≤ x` has infinite height, and
it passes through every point `(k, a k)` whose left neighbours `n < k` all have infinite height.

The Legendre transform `TauCeti.infLegendre P r = inf_x (P x + r x)` of
`TauCeti.Analysis.Convex.InfLegendre` reads the polygon at source slopes `r`, minus the geometric
derivative. The transform of the real Newton polygon is the coefficient formula
`infLegendre (realNewtonPolygon a) r = infₙ (a n + r n)` for `r ≥ 0`, and `⊥` for `r < 0`
unless all heights are infinite. For the coefficients `a n = v(xₙ)` of `∑ₙ [xₙ] πⁿ` this formula
is the Gauss valuation at radius `q ^ (-r)`, and at `r = 0` the coefficient infimum, which is
different from the `π`-adic valuation.

Multiplying series adds their Gauss valuations, and the transform turns the infimal convolution
`TauCeti.infConv` into addition. So when some line of nonpositive slope lies below the points of
`c`, neither `a` nor `b` has all heights infinite, and the coefficient formulas of `c` are the sums
of those of `a` and `b`, the real Newton polygon of `c` is the closure of the infimal convolution
of the polygons of `a` and `b`: the source slopes of the two polygons are put together.

## Main definitions

* `TauCeti.realNewtonPolygon a`: the real Newton polygon of `a : ℤ → WithTop ℝ`.

## Main results

* `TauCeti.isGreatest_realNewtonPolygon`: when some line of nonpositive slope lies below the
  points, the real Newton polygon is the greatest lower-semicontinuous convex decreasing
  function that never takes the value `⊥` and lies below `a n` at every integer `n`.
* `TauCeti.infLegendre_realNewtonPolygon`: its transform is `infₙ (a n + r n)` for `r ≥ 0`.
* `TauCeti.infLegendre_realNewtonPolygon_of_neg`: its transform is `⊥` for `r < 0`.
* `TauCeti.realNewtonPolygon_eq_top_iff`, `TauCeti.realNewtonPolygon_eq_of_forall_lt`: under
  the same hypothesis it is `⊤` at `x` exactly when all heights at `n ≤ x` are infinite, and it
  passes through every point `(k, a k)` whose heights at `n < k` are all infinite.
* `TauCeti.infLegendre_infConv_realNewtonPolygon`: the transform of the infimal convolution of
  two real Newton polygons, neither with all heights infinite, is the sum of the coefficient
  formulas at every `r ≥ 0`.
* `TauCeti.isGreatest_realNewtonPolygon_of_intSupportingValue_eq_add`: if some line of
  nonpositive slope lies below the points of `c`, neither `a` nor `b` has all heights infinite,
  and the coefficient formulas of `c` are the sums of those of `a` and `b`, the real Newton
  polygon of `c` is the closure of the infimal convolution of the polygons of `a` and `b`.
* `TauCeti.realNewtonPolygon_update_top`: a single point `(n, v)` has polygon `⊤` on `x < n`
  and `v` on `x ≥ n`.
* `TauCeti.realNewtonPolygon_linear`, `TauCeti.infLegendre_realNewtonPolygon_linear`: the two
  points `(0, s)` and `(1, 0)` have polygon `s (1 - x)` on `[0, 1]` when `0 ≤ s`, and transform
  `min s r`.
* `TauCeti.infLegendre_infConv_realNewtonPolygon_linear`: the infimal convolution of the polygons
  of two linear factors `(0, s), (1, 0)` and `(0, t), (1, 0)` has transform `min s r + min t r`;
  when `0 ≤ s` and `0 ≤ t` these are the two slopes `s` and `t`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), Chapter 1, for the Newton polygon of an element of the period ring and
  its Legendre transform (§§1.5.1–1.5.2 of the authors' copy of 16 April 2017).
-/

public section

namespace TauCeti

open Set

/-! ### The real Newton polygon -/

variable {a : ℤ → WithTop ℝ} {x : ℝ}

/-- Subtracting a real number is adjoint to adding it. -/
private theorem sub_coe_le_iff {s t : EReal} {y : ℝ} : s - (y : EReal) ≤ t ↔ s ≤ t + y :=
  EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))

/-- Subtracting `-r y` adds `r y`. -/
private theorem sub_coe_neg_mul (s : EReal) (r y : ℝ) :
    s - ((-r * y : ℝ) : EReal) = s + ((r * y : ℝ) : EReal) := by
  rw [neg_mul, EReal.coe_neg, sub_eq_add_neg, neg_neg]

/-- A supporting value `S(r) ≠ ⊥` at a slope `-r ≤ 0` gives a real line of that slope below the
points `(n, a n)`. -/
private theorem exists_coe_sub_mul_le (h : ∃ r, 0 ≤ r ∧ intSupportingValue a (-r) ≠ ⊥) :
    ∃ r c : ℝ, 0 ≤ r ∧ ∀ n : ℤ, ((c - r * n : ℝ) : WithTop ℝ) ≤ a n := by
  obtain ⟨r, hr, hS⟩ := h
  obtain ⟨c, hc⟩ := intSupportingValue_ne_bot_iff.1 hS
  exact ⟨r, c, hr, fun n => by simpa [sub_eq_add_neg] using hc n⟩

/-- The real Newton polygon of coefficient data `a : ℤ → WithTop ℝ`: the supremum of the lines
`x ↦ S(r) - r x` of nonpositive slope `-r` lying below the points `(n, a n)`, where
`S(r) = infₙ (a n + r n)` is `intSupportingValue a (-r)`. When some line of nonpositive slope
lies below the points, it is the greatest lower-semicontinuous convex decreasing minorant of these
points that never takes the value `⊥` (`TauCeti.isGreatest_realNewtonPolygon`). -/
noncomputable def realNewtonPolygon (a : ℤ → WithTop ℝ) (x : ℝ) : EReal :=
  ⨆ (r : ℝ) (_ : 0 ≤ r), (intSupportingValue a (-r) - ((r * x : ℝ) : EReal))

theorem realNewtonPolygon_def (a : ℤ → WithTop ℝ) (x : ℝ) :
    realNewtonPolygon a x =
      ⨆ (r : ℝ) (_ : 0 ≤ r), (intSupportingValue a (-r) - ((r * x : ℝ) : EReal)) := (rfl)

/-- Each supporting line `x ↦ S(r) - r x` with `r ≥ 0` lies below the real Newton polygon. -/
theorem intSupportingValue_sub_le_realNewtonPolygon {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    intSupportingValue a (-r) - ((r * x : ℝ) : EReal) ≤ realNewtonPolygon a x :=
  le_iSup₂ (f := fun r (_ : 0 ≤ r) => intSupportingValue a (-r) - ((r * x : ℝ) : EReal)) r hr

/-- A line `y ↦ c - r y` of nonpositive slope lying below every point `(n, a n)` lies below the
real Newton polygon. -/
theorem coe_sub_le_realNewtonPolygon {c r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n : ℤ, ((c - r * n : ℝ) : WithTop ℝ) ≤ a n) (x : ℝ) :
    ((c - r * x : ℝ) : EReal) ≤ realNewtonPolygon a x := by
  have hc : (c : EReal) ≤ intSupportingValue a (-r) :=
    coe_le_intSupportingValue_iff.2 fun n => by simpa [sub_eq_add_neg] using h n
  rw [EReal.coe_sub]
  exact (EReal.sub_le_sub hc le_rfl).trans (intSupportingValue_sub_le_realNewtonPolygon hr x)

/-- The real Newton polygon lies below the right horizontal ray from each point `(n, a n)`. -/
theorem realNewtonPolygon_le_of_le {n : ℤ} (hn : (n : ℝ) ≤ x) :
    realNewtonPolygon a x ≤ (a n).toEReal := by
  refine iSup₂_le fun r hr => ?_
  by_cases han : a n = ⊤
  · rw [han, WithTop.toEReal_top]
    exact le_top
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 han
  have hS := intSupportingValue_le a (-r) n
  rw [← hv, WithTop.toEReal_coe, ← EReal.coe_sub] at hS
  rw [← hv, WithTop.toEReal_coe]
  rw [sub_coe_le_iff, ← EReal.coe_add]
  refine hS.trans (EReal.coe_le_coe_iff.2 ?_)
  nlinarith

/-- The real Newton polygon lies below every point `(n, a n)`. -/
theorem realNewtonPolygon_le (a : ℤ → WithTop ℝ) (n : ℤ) :
    realNewtonPolygon a n ≤ (a n).toEReal :=
  realNewtonPolygon_le_of_le le_rfl

/-- The real Newton polygon is decreasing. -/
theorem antitone_realNewtonPolygon (a : ℤ → WithTop ℝ) : Antitone (realNewtonPolygon a) :=
  fun _ _ hxy => iSup₂_mono fun _ hr =>
    EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left hxy hr))

/-- Raising the heights raises the real Newton polygon. -/
theorem monotone_realNewtonPolygon : Monotone realNewtonPolygon :=
  fun _ _ hab _ => iSup₂_mono fun _ _ => EReal.sub_le_sub (intSupportingValue_mono hab _) le_rfl

/-- Data with all heights infinite has the constant polygon `⊤`. -/
@[simp]
theorem realNewtonPolygon_top : realNewtonPolygon (⊤ : ℤ → WithTop ℝ) = ⊤ := by
  funext x
  rw [Pi.top_apply]
  refine top_unique (le_trans (le_of_eq ?_)
    (intSupportingValue_sub_le_realNewtonPolygon (a := ⊤) le_rfl x))
  rw [intSupportingValue_top, EReal.top_sub_coe]

/-- The real Newton polygon is a Legendre–Fenchel conjugate for the multiplication pairing on
`ℝ`: that of the function equal to `-S(-s)` at `s ≤ 0` and `⊤` at `s > 0`. -/
private theorem realNewtonPolygon_eq_fenchelConjugate (a : ℤ → WithTop ℝ) :
    realNewtonPolygon a = fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun s => if s ≤ 0 then -intSupportingValue a s else ⊤) := by
  funext x
  have key (s : ℝ) : ((s * x : ℝ) : EReal) - -intSupportingValue a s =
      intSupportingValue a (- -s) - ((-s * x : ℝ) : EReal) := by
    rw [sub_coe_neg_mul, neg_neg, sub_eq_add_neg, neg_neg, add_comm]
  rw [realNewtonPolygon_def, fenchelConjugate_apply]
  refine le_antisymm (iSup₂_le fun r hr => ?_) (iSup_le fun s => ?_)
  · refine le_trans (le_of_eq ?_) (le_iSup _ (-r))
    simp only [LinearMap.mul_apply', neg_nonpos, hr, ↓reduceIte, key, neg_neg]
  · rw [LinearMap.mul_apply']
    split_ifs with hs
    · rw [key]
      exact intSupportingValue_sub_le_realNewtonPolygon (neg_nonneg.2 hs) x
    · rw [EReal.sub_top]
      exact bot_le

/-- The real Newton polygon has convex epigraph. -/
theorem convex_epigraph_realNewtonPolygon (a : ℤ → WithTop ℝ) :
    Convex ℝ {p : ℝ × ℝ | realNewtonPolygon a p.1 ≤ p.2} := by
  rw [realNewtonPolygon_eq_fenchelConjugate]
  exact convex_epigraph_fenchelConjugate _ _

/-- The real Newton polygon is lower semicontinuous. -/
theorem lowerSemicontinuous_realNewtonPolygon (a : ℤ → WithTop ℝ) :
    LowerSemicontinuous (realNewtonPolygon a) := by
  rw [realNewtonPolygon_eq_fenchelConjugate]
  exact lowerSemicontinuous_fenchelConjugate _ (fun s => continuous_const.mul continuous_id) _

/-- The real Newton polygon avoids `⊥` exactly when some line of nonpositive slope lies below all
the points; then it avoids `⊥` everywhere. -/
theorem realNewtonPolygon_ne_bot_iff :
    realNewtonPolygon a x ≠ ⊥ ↔ ∃ r, 0 ≤ r ∧ intSupportingValue a (-r) ≠ ⊥ := by
  refine ⟨fun h => ?_, fun ⟨r, hr, hS⟩ => ?_⟩
  · by_contra! hS
    refine h (eq_bot_iff.2 (iSup₂_le fun r hr => ?_))
    rw [hS r hr, EReal.bot_sub]
  · refine ne_bot_of_le_ne_bot ?_ (intSupportingValue_sub_le_realNewtonPolygon hr x)
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_bot_iff.2 ⟨hS, EReal.coe_ne_bot _⟩

/-- Every lower-semicontinuous convex decreasing function that never takes the value `⊥` and lies
below the points `(n, a n)` lies
below the real Newton polygon. -/
theorem le_realNewtonPolygon {P : ℝ → EReal} (hP : Convex ℝ {p : ℝ × ℝ | P p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous P) (hbot : ∀ x, P x ≠ ⊥) (hanti : Antitone P)
    (hle : ∀ n : ℤ, P n ≤ (a n).toEReal) : P ≤ realNewtonPolygon a := by
  intro x
  by_cases ha : a = ⊤
  · rw [ha, realNewtonPolygon_top]
    exact le_top
  obtain ⟨n, hn⟩ := Function.ne_iff.1 ha
  have hPn : P n ≠ ⊤ := ne_top_of_le_ne_top (by simpa using hn) (hle n)
  rw [← iSup_infLegendre_sub hP hlsc hbot x]
  refine iSup_le fun r => ?_
  rcases lt_or_ge r 0 with hr | hr
  · rw [infLegendre_eq_bot_of_neg hanti hPn hr, EReal.bot_sub]
    exact bot_le
  -- At `r ≥ 0` the transform of `P` is at most the supporting value of the points.
  refine le_trans (EReal.sub_le_sub ?_ le_rfl) (intSupportingValue_sub_le_realNewtonPolygon hr x)
  refine le_intSupportingValue_iff.2 fun m => (infLegendre_le P r m).trans ?_
  rw [sub_coe_neg_mul]
  exact add_le_add (hle m) le_rfl

/-- **The real Newton polygon is the greatest minorant.** When some line of nonpositive slope lies
below the points `(n, a n)`, for instance when the heights are bounded below, the real Newton
polygon is the greatest lower-semicontinuous function with convex epigraph, never `⊥`, that is
decreasing and lies below `a n` at every integer `n`. -/
theorem isGreatest_realNewtonPolygon (h : ∃ r, 0 ≤ r ∧ intSupportingValue a (-r) ≠ ⊥) :
    IsGreatest {P : ℝ → EReal | Convex ℝ {p : ℝ × ℝ | P p.1 ≤ p.2} ∧ LowerSemicontinuous P ∧
      (∀ x, P x ≠ ⊥) ∧ Antitone P ∧ ∀ n : ℤ, P n ≤ (a n).toEReal} (realNewtonPolygon a) :=
  ⟨⟨convex_epigraph_realNewtonPolygon a, lowerSemicontinuous_realNewtonPolygon a,
      fun _ => realNewtonPolygon_ne_bot_iff.2 h, antitone_realNewtonPolygon a,
      realNewtonPolygon_le a⟩,
    fun _ ⟨hP, hlsc, hbot, hanti, hle⟩ => le_realNewtonPolygon hP hlsc hbot hanti hle⟩

/-! ### The Legendre transform of the real Newton polygon -/

/-- **The Legendre transform of the real Newton polygon.** At every source slope `r ≥ 0` it is
the coefficient formula `infₙ (a n + r n)`, the supporting value of the points at slope `-r`. -/
theorem infLegendre_realNewtonPolygon {r : ℝ} (hr : 0 ≤ r) :
    infLegendre (realNewtonPolygon a) r = intSupportingValue a (-r) := by
  refine le_antisymm (le_intSupportingValue_iff.2 fun n => ?_) (le_infLegendre_iff.2 fun y => ?_)
  · refine (infLegendre_le _ r n).trans ?_
    rw [sub_coe_neg_mul]
    exact add_le_add (realNewtonPolygon_le a n) le_rfl
  · rw [← sub_coe_le_iff]
    exact intSupportingValue_sub_le_realNewtonPolygon hr y

/-- The real Newton polygon of data that are not all infinite is finite somewhere. -/
theorem exists_realNewtonPolygon_ne_top (ha : a ≠ ⊤) : ∃ x, realNewtonPolygon a x ≠ ⊤ := by
  obtain ⟨n, hn⟩ := Function.ne_iff.1 ha
  exact ⟨n, ne_top_of_le_ne_top (by simpa using hn) (realNewtonPolygon_le a n)⟩

/-- At negative source slopes the Legendre transform of the real Newton polygon is `⊥`, unless
all heights are infinite. -/
theorem infLegendre_realNewtonPolygon_of_neg (ha : a ≠ ⊤) {r : ℝ} (hr : r < 0) :
    infLegendre (realNewtonPolygon a) r = ⊥ :=
  let ⟨_, hn⟩ := exists_realNewtonPolygon_ne_top ha
  infLegendre_eq_bot_of_neg (antitone_realNewtonPolygon a) hn hr

/-! ### Products as infimal convolutions -/

section Product

variable {b c : ℤ → WithTop ℝ}

/-- **The product rule for real Newton polygons.** At every source slope `r ≥ 0` the transform of
the infimal convolution of the polygons of `a` and `b`, neither with all heights infinite, is the
sum `infₙ (a n + r n) + infₙ (b n + r n)` of their coefficient formulas. -/
theorem infLegendre_infConv_realNewtonPolygon (ha : a ≠ ⊤) (hb : b ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    infLegendre (infConv (realNewtonPolygon a) (realNewtonPolygon b)) r =
      intSupportingValue a (-r) + intSupportingValue b (-r) := by
  rw [infLegendre_infConv (exists_realNewtonPolygon_ne_top ha) (exists_realNewtonPolygon_ne_top hb),
    infLegendre_realNewtonPolygon hr, infLegendre_realNewtonPolygon hr]

/-- **The polygon of a product is the closed infimal convolution.** Let some line of nonpositive
slope lie below the points of `c`, let neither `a` nor `b` have all heights infinite, and let the
coefficient formula of `c` be the sum of those of `a` and `b` at every source slope `r ≥ 0`, as
for the Gauss valuations of a product of series. Then the real Newton polygon of `c` is the
greatest lower-semicontinuous function with convex epigraph, never `⊥`, lying below the infimal
convolution of the polygons of `a` and `b`. -/
theorem isGreatest_realNewtonPolygon_of_intSupportingValue_eq_add
    (hc : ∃ r, 0 ≤ r ∧ intSupportingValue c (-r) ≠ ⊥) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : ∀ r, 0 ≤ r →
      intSupportingValue c (-r) = intSupportingValue a (-r) + intSupportingValue b (-r)) :
    IsGreatest {S : ℝ → EReal | Convex ℝ {p : ℝ × ℝ | S p.1 ≤ p.2} ∧ LowerSemicontinuous S ∧
      (∀ x, S x ≠ ⊥) ∧ S ≤ infConv (realNewtonPolygon a) (realNewtonPolygon b)}
      (realNewtonPolygon c) := by
  have hc' : c ≠ ⊤ := by
    rintro rfl
    have h₀ := h 0 le_rfl
    rw [intSupportingValue_top] at h₀
    exact EReal.add_ne_top (mt intSupportingValue_eq_top_iff.1 ha)
      (mt intSupportingValue_eq_top_iff.1 hb) h₀.symm
  refine isGreatest_of_infLegendre_eq_add (convex_epigraph_realNewtonPolygon c)
    (lowerSemicontinuous_realNewtonPolygon c) (fun _ => realNewtonPolygon_ne_bot_iff.2 hc)
    (exists_realNewtonPolygon_ne_top ha) (exists_realNewtonPolygon_ne_top hb) fun r => ?_
  rcases lt_or_ge r 0 with hr | hr
  · rw [infLegendre_realNewtonPolygon_of_neg hc' hr, infLegendre_realNewtonPolygon_of_neg ha hr,
      EReal.bot_add]
  · rw [infLegendre_realNewtonPolygon hr, infLegendre_realNewtonPolygon hr,
      infLegendre_realNewtonPolygon hr, h r hr]

end Product

/-! ### Values at the left end -/

/-- Given a line `c - r₀ n` with `r₀ ≥ 0` below the points and `x < m`, for every height `t` some
line `t - r (y - x)` with `r ≥ 0` lies below every point `(n, a n)` with `n ≥ m`. -/
private theorem exists_coe_sub_le {r₀ c : ℝ} (hr₀ : 0 ≤ r₀)
    (hc : ∀ n : ℤ, ((c - r₀ * n : ℝ) : WithTop ℝ) ≤ a n) {m : ℤ} (hm : x < m) (t : ℝ) :
    ∃ r, 0 ≤ r ∧ ∀ n : ℤ, n < m ∨ ((t - r * (n - x) : ℝ) : WithTop ℝ) ≤ a n := by
  -- Steepen the line until it lies below `c - r₀ n` at every `n ≥ m`.
  set r := max r₀ ((t - c + r₀ * m) / (m - x))
  have hmx : 0 < (m : ℝ) - x := sub_pos.2 hm
  refine ⟨r, hr₀.trans (le_max_left _ _), fun n => or_iff_not_imp_left.2 fun hn => ?_⟩
  have hnm : (m : ℝ) ≤ n := by exact_mod_cast not_lt.1 hn
  refine le_trans (WithTop.coe_le_coe.2 ?_) (hc n)
  have h₁ : t - c + r₀ * m ≤ r * (m - x) := (div_le_iff₀ hmx).1 (le_max_right _ _)
  have h₂ : r₀ ≤ r := le_max_left _ _
  nlinarith

/-- When some line of nonpositive slope lies below the points and `x < m`, a height `t` lies
below the real Newton polygon at `x` as soon as every line `t - r (n - x)` lies below the points
`(n, a n)` with `n < m`. -/
private theorem coe_le_realNewtonPolygon (h : ∃ r, 0 ≤ r ∧ intSupportingValue a (-r) ≠ ⊥)
    {m : ℤ} (hm : x < m) {t : ℝ}
    (hleft : ∀ n < m, ∀ r : ℝ, ((t - r * (n - x) : ℝ) : WithTop ℝ) ≤ a n) :
    (t : EReal) ≤ realNewtonPolygon a x := by
  obtain ⟨r₀, c, hr₀, hc⟩ := exists_coe_sub_mul_le h
  obtain ⟨r, hr, hline⟩ := exists_coe_sub_le hr₀ hc hm t
  refine le_trans (EReal.coe_le_coe_iff.2 (le_of_eq (by ring)))
    (coe_sub_le_realNewtonPolygon (c := t + r * x) hr (fun n => ?_) x)
  exact (WithTop.coe_le_coe.2 (le_of_eq (by ring))).trans ((hline n).elim (hleft n · r) id)

/-- When some line of nonpositive slope lies below the points, the real Newton polygon is `⊤`
at `x` exactly when every point `(n, a n)` with `n ≤ x` has infinite height. -/
theorem realNewtonPolygon_eq_top_iff (h : ∃ r, 0 ≤ r ∧ intSupportingValue a (-r) ≠ ⊥) :
    realNewtonPolygon a x = ⊤ ↔ ∀ n : ℤ, (n : ℝ) ≤ x → a n = ⊤ := by
  refine ⟨fun hx n hn => ?_, fun hfin => ?_⟩
  · simpa [hx] using realNewtonPolygon_le_of_le (a := a) hn
  refine eq_top_iff.2 (EReal.ge_of_forall_gt_iff_ge.1 fun t _ =>
    coe_le_realNewtonPolygon h (m := ⌊x⌋ + 1) (by exact_mod_cast Int.lt_floor_add_one x)
      fun n hn _ => ?_)
  rw [hfin n (by exact_mod_cast Int.le_floor.1 (Int.lt_add_one_iff.1 hn))]
  exact le_top

/-- When some line of nonpositive slope lies below the points and all heights left of `k` are
infinite, the real Newton polygon passes through the point `(k, a k)`. -/
theorem realNewtonPolygon_eq_of_forall_lt (h : ∃ r, 0 ≤ r ∧ intSupportingValue a (-r) ≠ ⊥)
    {k : ℤ} (hk : ∀ n < k, a n = ⊤) : realNewtonPolygon a k = (a k).toEReal := by
  refine le_antisymm (realNewtonPolygon_le a k) ?_
  induction hak : a k using WithTop.recTopCoe with
  | top =>
    rw [WithTop.toEReal_top, (realNewtonPolygon_eq_top_iff h).2 fun n hn => ?_]
    rcases (Int.cast_le.1 hn).lt_or_eq with hn | rfl
    · exact hk n hn
    · exact hak
  | coe v =>
    rw [WithTop.toEReal_coe]
    refine coe_le_realNewtonPolygon h (m := k + 1) (by push_cast; linarith) fun n hn r => ?_
    rcases (Int.lt_add_one_iff.1 hn).lt_or_eq with hn | rfl
    · rw [hk n hn]
      exact le_top
    · rw [hak]
      exact WithTop.coe_le_coe.2 (le_of_eq (by ring))

/-! ### Examples -/

/-- The real Newton polygon of a single point `(n, v)` is `⊤` left of `n` and the horizontal ray
of height `v` from `n`. -/
theorem realNewtonPolygon_update_top (n : ℤ) (v x : ℝ) :
    realNewtonPolygon (Function.update (⊤ : ℤ → WithTop ℝ) n (v : WithTop ℝ)) x =
      if x < n then ⊤ else (v : EReal) := by
  split_ifs with hx
  · refine (realNewtonPolygon_eq_top_iff ⟨0, le_rfl, by simp [intSupportingValue_update_top]⟩).2
      fun m hm => Function.update_of_ne ?_ _ _
    rintro rfl
    exact (lt_irrefl _ (hm.trans_lt hx))
  · refine le_antisymm ((realNewtonPolygon_le_of_le (not_lt.1 hx)).trans (by simp)) ?_
    exact le_of_eq_of_le (by simp) (intSupportingValue_sub_le_realNewtonPolygon le_rfl x)

/-- A line `c - r n` with `c ≤ s` and `c - r ≤ 0` lies below the coefficient data `(0, s)`,
`(1, 0)` of a linear factor `π - [b]` with `v(b) = s`. -/
private theorem linear_data_le {s r c : ℝ} (h₀ : c ≤ s) (h₁ : c - r ≤ 0) (n : ℤ) :
    ((c - r * n : ℝ) : WithTop ℝ) ≤
      Function.update (Function.update (⊤ : ℤ → WithTop ℝ) 0 (s : WithTop ℝ)) 1 (0 : ℝ) n := by
  rcases eq_or_ne n 1 with rfl | h1
  · rw [Function.update_self]
    exact WithTop.coe_le_coe.2 (by simpa using h₁)
  rcases eq_or_ne n 0 with rfl | h0
  · rw [Function.update_of_ne h1, Function.update_self]
    exact WithTop.coe_le_coe.2 (by simpa using h₀)
  · rw [Function.update_of_ne h1, Function.update_of_ne h0]
    exact le_top

/-- The real Newton polygon of the coefficient data `(0, s)`, `(1, 0)` of a linear factor
`π - [b]` with `v(b) = s ≥ 0` is the segment `s (1 - x)` on `[0, 1]`, of source slope `s`. -/
theorem realNewtonPolygon_linear {s : ℝ} (hs : 0 ≤ s) (hx : x ∈ Icc (0 : ℝ) 1) :
    realNewtonPolygon
        (Function.update (Function.update (⊤ : ℤ → WithTop ℝ) 0 (s : WithTop ℝ)) 1 (0 : ℝ)) x =
      ((s * (1 - x) : ℝ) : EReal) := by
  set a := Function.update (Function.update (⊤ : ℤ → WithTop ℝ) 0 (s : WithTop ℝ)) 1 (0 : ℝ)
  refine le_antisymm ?_ (le_of_eq_of_le (by ring_nf)
    (coe_sub_le_realNewtonPolygon hs (linear_data_le le_rfl (by simp)) x))
  -- Convexity between the points `(0, s)` and `(1, 0)`.
  have h₀ : realNewtonPolygon a 0 ≤ ((s : ℝ) : EReal) := by
    have h := realNewtonPolygon_le a 0
    rwa [show a 0 = ((s : ℝ) : WithTop ℝ) by simp [a], WithTop.toEReal_coe, Int.cast_zero] at h
  have h₁ : realNewtonPolygon a 1 ≤ ((0 : ℝ) : EReal) := by
    have h := realNewtonPolygon_le a 1
    rwa [show a 1 = ((0 : ℝ) : WithTop ℝ) by simp [a], WithTop.toEReal_coe, Int.cast_one] at h
  have := convex_epigraph_realNewtonPolygon a (x := ((0 : ℝ), s)) (y := ((1 : ℝ), (0 : ℝ))) h₀ h₁
    (sub_nonneg.2 hx.2) hx.1 (by ring)
  simpa [mul_comm] using this

/-- The Legendre transform of the real Newton polygon of a linear factor `π - [b]` with
`v(b) = s` is `min s r` at every source slope `r ≥ 0`. -/
theorem infLegendre_realNewtonPolygon_linear (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    infLegendre (realNewtonPolygon
        (Function.update (Function.update (⊤ : ℤ → WithTop ℝ) 0 (s : WithTop ℝ)) 1 (0 : ℝ))) r =
      ((min s r : ℝ) : EReal) := by
  rw [infLegendre_realNewtonPolygon hr]
  refine le_antisymm ?_ (coe_le_intSupportingValue_iff.2 fun n => le_trans
    (WithTop.coe_le_coe.2 (le_of_eq (by ring)))
    (linear_data_le (r := r) (min_le_left s r) (by linarith [min_le_right s r]) n))
  rcases min_cases s r with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
  · exact (intSupportingValue_le _ _ 0).trans (le_of_eq (by simp))
  · exact (intSupportingValue_le _ _ 1).trans (le_of_eq (by simp [-WithTop.coe_zero]))

/-- The infimal convolution of the real Newton polygons of two linear factors `π - [b₁]` and
`π - [b₂]` with `v(b₁) = s` and `v(b₂) = t` has transform `min s r + min t r` at every source
slope `r ≥ 0`. When `0 ≤ s` and `0 ≤ t`, this says that it has the two slopes `s` and `t`. -/
theorem infLegendre_infConv_realNewtonPolygon_linear (s t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    infLegendre (infConv
        (realNewtonPolygon
          (Function.update (Function.update (⊤ : ℤ → WithTop ℝ) 0 (s : WithTop ℝ)) 1 (0 : ℝ)))
        (realNewtonPolygon
          (Function.update (Function.update (⊤ : ℤ → WithTop ℝ) 0 (t : WithTop ℝ)) 1 (0 : ℝ))))
        r =
      ((min s r + min t r : ℝ) : EReal) := by
  have hne (u : ℝ) :
      Function.update (Function.update (⊤ : ℤ → WithTop ℝ) 0 (u : WithTop ℝ)) 1 (0 : ℝ) ≠ ⊤ :=
    Function.ne_iff.2 ⟨1, by simp⟩
  rw [infLegendre_infConv (exists_realNewtonPolygon_ne_top (hne s))
    (exists_realNewtonPolygon_ne_top (hne t)), infLegendre_realNewtonPolygon_linear s hr,
    infLegendre_realNewtonPolygon_linear t hr, EReal.coe_add]

end TauCeti
