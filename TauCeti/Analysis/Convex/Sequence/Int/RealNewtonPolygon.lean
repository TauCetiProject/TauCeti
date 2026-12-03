/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FenchelMoreau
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
below the points, for instance when the heights are bounded below, it is the greatest proper
lower-semicontinuous convex decreasing minorant of the points, it is `⊤` exactly to the left of
the first finite point, and it passes through that point.

The Legendre transform used for Newton polygons is `infLegendre P r = inf_x (P x + r x)`, that is
`-P⋆(-r)` for the Legendre–Fenchel conjugate `P⋆` of the multiplication pairing on `ℝ`. A source
slope `r` is minus the geometric derivative, so the transform of a decreasing polygon is read at
`r ≥ 0`. For a proper, lower-semicontinuous convex `P` the transform recovers `P` as
`P x = ⨆ r, (infLegendre P r - r x)`. The transform of the real Newton polygon is the coefficient
formula `infLegendre (realNewtonPolygon a) r = infₙ (a n + r n)` for `r ≥ 0`, and `⊥` for `r < 0`
unless all heights are infinite. For the coefficients `a n = v(xₙ)` of `∑ₙ [xₙ] πⁿ` this formula
is the Gauss valuation at radius `q ^ (-r)`, and at `r = 0` the coefficient infimum, which is
different from the `π`-adic valuation.

## Main definitions

* `TauCeti.infLegendre P r`: the transform `inf_x (P x + r x)` of `P : ℝ → EReal`.
* `TauCeti.realNewtonPolygon a`: the real Newton polygon of `a : ℤ → WithTop ℝ`.

## Main results

* `TauCeti.infLegendre_eq_neg_fenchelConjugate`: `infLegendre P r = -P⋆(-r)`.
* `TauCeti.iSup_infLegendre_sub`: Legendre biduality for proper lower-semicontinuous convex `P`.
* `TauCeti.isGreatest_realNewtonPolygon`: when some line of nonpositive slope lies below the
  points, the real Newton polygon is the greatest proper lower-semicontinuous convex decreasing
  function lying below `a n` at every integer `n`.
* `TauCeti.infLegendre_realNewtonPolygon`: its transform is `infₙ (a n + r n)` for `r ≥ 0`.
* `TauCeti.infLegendre_realNewtonPolygon_of_neg`: its transform is `⊥` for `r < 0`.
* `TauCeti.realNewtonPolygon_eq_top_iff`, `TauCeti.realNewtonPolygon_eq_of_forall_lt`: under
  the same hypothesis it is `⊤` exactly left of the first finite height, and passes through the
  first finite point.
* `TauCeti.realNewtonPolygon_update_top`: a single point `(n, v)` has polygon `⊤` on `x < n`
  and `v` on `x ≥ n`.
* `TauCeti.realNewtonPolygon_linear`, `TauCeti.infLegendre_realNewtonPolygon_linear`: the two
  points `(0, s)` and `(1, 0)` have polygon `s (1 - x)` on `[0, 1]` and transform `min s r`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), Chapter 1, for the Newton polygon of an element of the period ring and
  its Legendre transform (§§1.5.1–1.5.2 of the authors' copy of 16 April 2017).
-/

public section

namespace TauCeti

open Set

/-! ### The Legendre transform in the Newton polygon convention -/

section Legendre

variable {P : ℝ → EReal}

/-- The Legendre transform `inf_x (P x + r x)` of `P : ℝ → EReal`, in the sign convention of
Newton polygons: a source slope `r` is minus the geometric derivative. -/
noncomputable def infLegendre (P : ℝ → EReal) (r : ℝ) : EReal :=
  ⨅ x : ℝ, P x + ((r * x : ℝ) : EReal)

theorem infLegendre_def (P : ℝ → EReal) (r : ℝ) :
    infLegendre P r = ⨅ x : ℝ, P x + ((r * x : ℝ) : EReal) := (rfl)

/-- The transform at `r` lies below `P x + r x` at every `x`. -/
theorem infLegendre_le (P : ℝ → EReal) (r x : ℝ) :
    infLegendre P r ≤ P x + ((r * x : ℝ) : EReal) :=
  iInf_le _ x

/-- A lower bound of the transform at `r` is a lower bound of `P x + r x` at every `x`. -/
theorem le_infLegendre_iff {r : ℝ} {t : EReal} :
    t ≤ infLegendre P r ↔ ∀ x, t ≤ P x + ((r * x : ℝ) : EReal) :=
  le_iInf_iff

/-- The transform is the negated Legendre–Fenchel conjugate for the multiplication pairing,
read at `-r`. -/
theorem infLegendre_eq_neg_fenchelConjugate (P : ℝ → EReal) (r : ℝ) :
    infLegendre P r = -fenchelConjugate (LinearMap.mul ℝ ℝ) P (-r) := by
  have key (x : ℝ) : -(((LinearMap.mul ℝ ℝ x (-r) : ℝ) : EReal) - P x) =
      P x + ((r * x : ℝ) : EReal) := by
    rw [LinearMap.mul_apply', EReal.neg_sub (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _)), ← EReal.coe_neg, add_comm, mul_neg, neg_neg, mul_comm]
  rw [fenchelConjugate_apply]
  refine le_antisymm (EReal.le_neg.1 (iSup_le fun x => ?_)) (le_iInf fun x => ?_)
  · rw [EReal.le_neg, key]
    exact infLegendre_le P r x
  · rw [← key, EReal.neg_le_neg_iff]
    exact le_iSup (fun x => ((LinearMap.mul ℝ ℝ x (-r) : ℝ) : EReal) - P x) x

/-- **Legendre biduality.** A lower-semicontinuous function `P : ℝ → EReal` with convex epigraph
that never takes the value `⊥` is recovered from its transform. -/
theorem iSup_infLegendre_sub (hP : Convex ℝ {p : ℝ × ℝ | P p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous P) (hbot : ∀ x, P x ≠ ⊥) (x : ℝ) :
    ⨆ r : ℝ, (infLegendre P r - ((r * x : ℝ) : EReal)) = P x := by
  refine le_antisymm (iSup_le fun r => ?_) (EReal.ge_of_forall_gt_iff_ge.1 fun t ht => ?_)
  · rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    exact infLegendre_le P r x
  -- A continuous affine minorant `y ↦ c - r y` through `(x, t)` gives `c ≤ infLegendre P r`.
  obtain ⟨ℓ, c, hle, hx⟩ := exists_affine_le_of_lt hP hlsc hbot ht
  have hℓ (y : ℝ) : ℓ y = y * ℓ 1 := by
    rw [← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]
  refine le_trans ?_ (le_iSup _ (-ℓ 1))
  have hc : (c : EReal) ≤ infLegendre P (-ℓ 1) := le_infLegendre_iff.2 fun y => by
    rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
      ← EReal.coe_sub]
    exact le_trans (EReal.coe_le_coe_iff.2 (le_of_eq (by rw [hℓ y]; ring))) (hle y)
  calc (t : EReal) = (c : EReal) - ((-ℓ 1 * x : ℝ) : EReal) := by
        rw [← EReal.coe_sub, ← hx, hℓ]; ring_nf
    _ ≤ _ := EReal.sub_le_sub hc le_rfl

/-- The transform of a decreasing function that is not identically `⊤` is `⊥` at every negative
source slope. -/
theorem infLegendre_eq_bot_of_neg (hP : Antitone P) {x₀ : ℝ} (hx₀ : P x₀ ≠ ⊤) {r : ℝ}
    (hr : r < 0) : infLegendre P r = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).2 fun t => ?_
  -- Bound `P x₀` by a real `v` and go far enough to the right.
  obtain ⟨v, hv⟩ : ∃ v : ℝ, P x₀ ≤ v := ⟨(P x₀).toReal, EReal.le_coe_toReal hx₀⟩
  set y := max x₀ ((t - 1 - v) / r)
  have hy : r * y ≤ t - 1 - v := by
    calc r * y ≤ r * ((t - 1 - v) / r) :=
          mul_le_mul_of_nonpos_left (le_max_right _ _) hr.le
      _ = t - 1 - v := mul_div_cancel₀ _ hr.ne
  calc infLegendre P r ≤ P y + ((r * y : ℝ) : EReal) := infLegendre_le P r y
    _ ≤ (v : EReal) + ((r * y : ℝ) : EReal) :=
        add_le_add ((hP (le_max_left _ _)).trans hv) le_rfl
    _ < t := by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith

end Legendre

/-! ### The real Newton polygon -/

variable {a : ℤ → WithTop ℝ} {x : ℝ}

/-- The real Newton polygon of coefficient data `a : ℤ → WithTop ℝ`: the supremum of the lines
`x ↦ S(r) - r x` of nonpositive slope `-r` lying below the points `(n, a n)`, where
`S(r) = infₙ (a n + r n)` is `intSupportingValue a (-r)`. It is the greatest proper
lower-semicontinuous convex decreasing minorant of these points
(`TauCeti.isGreatest_realNewtonPolygon`). -/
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
  rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add]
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
    rw [neg_neg, sub_eq_add_neg, neg_neg, sub_eq_add_neg, ← EReal.coe_neg, neg_mul, neg_neg,
      add_comm]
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

/-- Every proper lower-semicontinuous convex decreasing function below the points `(n, a n)` lies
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
  rw [sub_eq_add_neg, ← EReal.coe_neg, neg_mul, neg_neg]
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
    rw [sub_eq_add_neg, ← EReal.coe_neg, neg_mul, neg_neg]
    exact add_le_add (realNewtonPolygon_le a n) le_rfl
  · rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    exact intSupportingValue_sub_le_realNewtonPolygon hr y

/-- At negative source slopes the Legendre transform of the real Newton polygon is `⊥`, unless
all heights are infinite. -/
theorem infLegendre_realNewtonPolygon_of_neg (ha : a ≠ ⊤) {r : ℝ} (hr : r < 0) :
    infLegendre (realNewtonPolygon a) r = ⊥ := by
  obtain ⟨n, hn⟩ := Function.ne_iff.1 ha
  exact infLegendre_eq_bot_of_neg (antitone_realNewtonPolygon a)
    (ne_top_of_le_ne_top (by simpa using hn) (realNewtonPolygon_le a n)) hr

/-! ### Values at the left end -/

/-- A line of nonpositive slope below the points gives, beyond any index `m` past which the
line through any height at `x < m` that lies below the points at every index `n ≥ m`. -/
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

/-- When some line of nonpositive slope lies below the points, the real Newton polygon is `⊤`
at `x` exactly when every point `(n, a n)` with `n ≤ x` has infinite height. -/
theorem realNewtonPolygon_eq_top_iff (h : ∃ r, 0 ≤ r ∧ intSupportingValue a (-r) ≠ ⊥) :
    realNewtonPolygon a x = ⊤ ↔ ∀ n : ℤ, (n : ℝ) ≤ x → a n = ⊤ := by
  refine ⟨fun hx n hn => ?_, fun hfin => ?_⟩
  · simpa [hx] using realNewtonPolygon_le_of_le (a := a) hn
  obtain ⟨r₀, hr₀, hS⟩ := h
  obtain ⟨c, hc⟩ := intSupportingValue_ne_bot_iff.1 hS
  replace hc (n : ℤ) : ((c - r₀ * n : ℝ) : WithTop ℝ) ≤ a n := by
    simpa [sub_eq_add_neg] using hc n
  refine eq_top_iff.2 (EReal.ge_of_forall_gt_iff_ge.1 fun t _ => ?_)
  obtain ⟨r, hr, hline⟩ := exists_coe_sub_le hr₀ hc (m := ⌊x⌋ + 1)
    (by exact_mod_cast Int.lt_floor_add_one x) t
  have := coe_sub_le_realNewtonPolygon (a := a) (c := t + r * x) hr (fun n => by
    rcases hline n with hn | hn
    · rw [hfin n (by exact_mod_cast Int.le_floor.1 (Int.lt_add_one_iff.1 hn))]
      exact le_top
    · exact le_trans (WithTop.coe_le_coe.2 (le_of_eq (by ring))) hn) x
  exact le_trans (EReal.coe_le_coe_iff.2 (le_of_eq (by ring))) this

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
    obtain ⟨r₀, hr₀, hS⟩ := h
    obtain ⟨c, hc⟩ := intSupportingValue_ne_bot_iff.1 hS
    replace hc (n : ℤ) : ((c - r₀ * n : ℝ) : WithTop ℝ) ≤ a n := by
      simpa [sub_eq_add_neg] using hc n
    obtain ⟨r, hr, hline⟩ := exists_coe_sub_le (x := k) hr₀ hc (m := k + 1)
      (by push_cast; linarith) v
    have := coe_sub_le_realNewtonPolygon (a := a) (c := v + r * k) hr (fun n => by
        rcases hline n with hn | hn
        · rcases (Int.lt_add_one_iff.1 hn).lt_or_eq with hn | rfl
          · rw [hk n hn]
            exact le_top
          · rw [hak]
            exact WithTop.coe_le_coe.2 (le_of_eq (by ring))
        · exact le_trans (WithTop.coe_le_coe.2 (le_of_eq (by ring))) hn) k
    rw [WithTop.toEReal_coe]
    exact le_trans (EReal.coe_le_coe_iff.2 (le_of_eq (by ring))) this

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
    refine le_of_eq_of_le (by simp) (coe_sub_le_realNewtonPolygon (c := v) le_rfl (fun m => ?_) x)
    rcases eq_or_ne m n with rfl | hm
    · simp
    · simp [Function.update_of_ne hm]

/-- The coefficient data `(0, s)`, `(1, 0)` of a linear factor `π - [b]` with `v(b) = s`. -/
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
  · refine (intSupportingValue_le _ _ 0).trans (le_of_eq ?_)
    rw [Function.update_of_ne zero_ne_one, Function.update_self, WithTop.toEReal_coe,
      ← EReal.coe_sub]
    simp
  · refine (intSupportingValue_le _ _ 1).trans (le_of_eq ?_)
    rw [Function.update_self, WithTop.toEReal_coe, ← EReal.coe_sub]
    simp

end TauCeti
