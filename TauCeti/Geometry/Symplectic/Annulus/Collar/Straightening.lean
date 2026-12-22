/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.UnitInterval
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Straightening a map of the strip near a boundary line

Let `h` be a `C¹` map of the plane commuting with the deck translation `(x, y) ↦ (x + 1, y)`,
injective on the strip `S = ℝ × [0, 1]`, which fixes the boundary line `y = 0` pointwise and is
tangent to the identity along it: `h (x, 0) = (x, 0)` and `Dh (x, 0) = id` for every `x`. Such a
map arises as the lift of a diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]` which fixes a
boundary circle together with its first-order jet there. This file deforms `h`, through the maps

`H_t (p) = p + (1 - t χ(y / ε)) (h p - p)`, `p = (x, y)`, `t ∈ [0, 1]`

(`TauCeti.stripCollarStraightening h χ ε t`), into a map that is the identity on a collar of the
line. Here `χ` is a `C¹` cut-off profile with compact support and values in `[0, 1]`, and `ε > 0`
is a width. The map `H_t` is the convex combination `(1 - λ) h + λ id` with the weight
`λ = t χ(y / ε)`, which depends on the height only. So `H_0 = h`, `H_t = h` wherever
`χ(y / ε) = 0`, and `H_1 = id` wherever `χ(y / ε) = 1`, for instance on the collar `ℝ × [0, ε]`
when `χ = 1` on `[0, 1]`. Every `H_t` fixes the line `y = 0` pointwise, commutes with the deck
translations, depends smoothly on `(t, p)` when `h` and `χ` are smooth, and maps the strip into
itself when `h` does.

The main result (`TauCeti.exists_pos_forall_injOn_stripCollarStraightening`) is that for every
small width `ε` all the maps `H_t`, `t ∈ [0, 1]`, are injective on the strip, with invertible
differential wherever `h` has one. So when `h` is a local diffeomorphism, the deformation runs
through injective local diffeomorphisms of the strip, and when moreover `χ = 1` near `0` it ends at
a map equal to the identity near the line `y = 0`.

The point is that a thin collar is harmless here because `h` is tangent to the identity along the
line. The derivative of `H_t - id = (1 - t χ(y / ε)) (h - id)` is

`(1 - t χ(y / ε)) D(h - id) - (t / ε) χ'(y / ε) (h - id) ⊗ dy`.

On a band `|y| < η` the first term is at most `sup ‖Dh - id‖`, which tends to zero with `η`, by
compactness modulo the deck translations, since `Dh = id` on the line. The second term is the
dangerous one, since `χ'(y / ε) / ε` is of order `1 / ε`. But `h - id` vanishes on the line, so the
mean value theorem along vertical segments bounds `‖h p - p‖` by `|y| sup ‖Dh - id‖`, and the
second term is at most `|u χ'(u)| sup ‖Dh - id‖` with `u = y / ε`, bounded independently of `ε`.
Hence `H_t - id` has small derivative on a band about the line, so `H_t` is injective there, and it
moves the points of the support of `χ(y / ε)` only by `O(ε)` in height. Away from the band
`H_t = h`, and `h` keeps the points of the strip at height at least `η` a positive distance from
the line, by injectivity and compactness modulo the deck translations. These two facts separate
the values of `H_t` on the two regions.

Without tangency to the identity the convex combination may fold: if `Dh (x, 0)` scales the
normal direction by `b < 1`, the normal derivative of the second coordinate of `H_t` is, up to
`O(ε)`, `b + t (1 - b) (u χ(u))'`, which at `t = 1` is negative where `(u χ(u))'` is below
`-b / (1 - b)`. The first order jet of `h` along the line has to be removed before this
deformation applies.

## Main definitions

* `TauCeti.stripCollarStraightening h χ ε t`: the map `p ↦ p + (1 - t χ(y / ε)) (h p - p)`.

## Main results

* `TauCeti.contDiff_stripCollarStraightening`: the family is jointly `C^n` in the time and the
  point, also when the map and the time depend `C^n` on a parameter;
  `TauCeti.contDiff_stripCollarStraightening_apply` is its fixed-time form.
* `TauCeti.mapsTo_stripCollarStraightening`: it maps the strip into itself when `h` does.
* `TauCeti.exists_pos_forall_injOn_stripCollarStraightening`: for every small width the maps
  `H_t`, `t ∈ [0, 1]`, are injective on the strip, with invertible differential wherever `h` has
  one.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626
  (diffeomorphisms of the square that are the identity near the boundary).
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology

namespace TauCeti

/-- The **collar straightening** `H_t (p) = p + (1 - t χ(y / ε)) (h p - p)` of a map `h` of the
plane near the line `y = 0`, with cut-off profile `χ`, width `ε` and time `t`. It is the convex
combination `(1 - λ) h + λ id` with the weight `λ = t χ(y / ε)`: it is `h` at `t = 0` and wherever
`χ(y / ε) = 0`, and the identity at `t = 1` wherever `χ(y / ε) = 1`. -/
def stripCollarStraightening (h : ℝ × ℝ → ℝ × ℝ) (χ : ℝ → ℝ) (ε t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  p + (1 - t * χ (p.2 / ε)) • (h p - p)

variable {h : ℝ × ℝ → ℝ × ℝ} {χ : ℝ → ℝ} {ε t : ℝ}

/-- The defining formula of the collar straightening. -/
theorem stripCollarStraightening_apply (h : ℝ × ℝ → ℝ × ℝ) (χ : ℝ → ℝ) (ε t : ℝ)
    (p : ℝ × ℝ) :
    stripCollarStraightening h χ ε t p = p + (1 - t * χ (p.2 / ε)) • (h p - p) :=
  (rfl)

/-- At time `0` the collar straightening is the map itself. -/
@[simp]
theorem stripCollarStraightening_zero (h : ℝ × ℝ → ℝ × ℝ) (χ : ℝ → ℝ) (ε : ℝ) :
    stripCollarStraightening h χ ε 0 = h := by
  ext1 p
  simp [stripCollarStraightening_apply]

/-- Where the profile vanishes, the collar straightening is the map itself. -/
theorem stripCollarStraightening_of_eq_zero {p : ℝ × ℝ} (hp : χ (p.2 / ε) = 0) :
    stripCollarStraightening h χ ε t p = h p := by
  simp [stripCollarStraightening_apply, hp]

/-- At time `1`, where the profile is `1`, the collar straightening is the identity. -/
theorem stripCollarStraightening_one_of_eq_one {p : ℝ × ℝ} (hp : χ (p.2 / ε) = 1) :
    stripCollarStraightening h χ ε 1 p = p := by
  simp [stripCollarStraightening_apply, hp]

/-- The collar straightening fixes every point that the map fixes, for instance the points of the
line `y = 0`, or of a segment joining the boundary lines of the strip when the map fixes it. -/
theorem stripCollarStraightening_of_apply_eq {p : ℝ × ℝ} (hp : h p = p) :
    stripCollarStraightening h χ ε t p = p := by
  simp [stripCollarStraightening_apply, hp]

/-- The collar straightening of a map commuting with the deck translations commutes with them. -/
theorem stripCollarStraightening_add_int
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0)) (p : ℝ × ℝ)
    (k : ℤ) :
    stripCollarStraightening h χ ε t (p + ((k : ℝ), 0)) =
      stripCollarStraightening h χ ε t p + ((k : ℝ), 0) := by
  simp only [stripCollarStraightening_apply, hper, Prod.snd_add, add_zero,
    add_sub_add_right_eq_sub]
  abel

/-- The collar straightening of a jointly `C^n` family of maps `F s`, at times given by a `C^n`
function `σ`, is `C^n` jointly in the parameter and the point when the profile is. For `F`
constant and `σ = id`, it is `C^n` jointly in the time and the point. -/
theorem contDiff_stripCollarStraightening {n : WithTop ℕ∞} {F : ℝ → ℝ × ℝ → ℝ × ℝ}
    {σ : ℝ → ℝ} (hF : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2) (hχ : ContDiff ℝ n χ)
    (hσ : ContDiff ℝ n σ) (ε : ℝ) :
    ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ stripCollarStraightening (F q.1) χ ε (σ q.1) q.2 := by
  simp only [stripCollarStraightening_apply]
  exact contDiff_snd.add ((contDiff_const.sub ((hσ.comp contDiff_fst).mul
    (hχ.comp (contDiff_snd.snd.div_const ε)))).smul (hF.sub contDiff_snd))

/-- At a fixed width and time, the collar straightening of a `C^n` map with a `C^n` profile is
`C^n`. -/
theorem contDiff_stripCollarStraightening_apply {n : WithTop ℕ∞} (hh : ContDiff ℝ n h)
    (hχ : ContDiff ℝ n χ) (ε t : ℝ) : ContDiff ℝ n (stripCollarStraightening h χ ε t) :=
  (contDiff_stripCollarStraightening (F := fun _ ↦ h) (σ := id) (hh.comp contDiff_snd) hχ
    contDiff_id ε).comp (contDiff_const.prodMk contDiff_id)

/-- For `t ∈ [0, 1]` and a profile with values in `[0, 1]`, the collar straightening of a map of
the strip `ℝ × [0, 1]` into itself maps the strip into itself: its values are convex combinations
of a point and its image. -/
theorem mapsTo_stripCollarStraightening (hh : MapsTo h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hχ : ∀ u, χ u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    MapsTo (stripCollarStraightening h χ ε t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) :=
  fun _ hp ↦ (convex_univ.prod (convex_Icc 0 1)).add_smul_sub_mem hp (hh hp)
    (Icc.one_sub_mem (unitInterval.mul_mem ht (hχ _)))

/-! ### Estimates near the line -/

/-- If a `C¹` map commuting with the deck translations has derivative the identity along the line
`y = 0`, its derivative is uniformly close to the identity on a band `|y| < η`. -/
private theorem exists_pos_forall_norm_fderiv_sub_id_lt (hh : ContDiff ℝ 1 h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hedge : ∀ x : ℝ, fderiv ℝ h (x, 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ)) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ η > 0, ∀ p : ℝ × ℝ, |p.2| < η →
      ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ < κ := by
  set U := {p : ℝ × ℝ | ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ < κ}
  have hU : IsOpen U := isOpen_lt
    ((hh.continuous_fderiv one_ne_zero).sub continuous_const).norm continuous_const
  have hUper (x y : ℝ) (k : ℤ) (hxy : (x, y) ∈ U) : (x + k, y) ∈ U := by
    simpa [U, fderiv_add_fst_of_apply_add_eq_add (fun q ↦ hper q k)] using hxy
  obtain ⟨η, hη, hsub⟩ := isCompact_singleton.exists_univ_prod_thickening_subset_open hU hUper
    fun p hp ↦ by
      obtain ⟨x, y⟩ := p
      obtain rfl : y = 0 := hp.2
      simpa [U, hedge] using hκ
  refine ⟨η, hη, fun p hp ↦ hsub ⟨mem_univ _, ?_⟩⟩
  rwa [Metric.thickening_singleton, Metric.mem_ball, Real.dist_0_eq_abs]

/-- A map fixing the line `y = 0` pointwise, whose derivative is within `κ` of the identity on a
band `|y| < η`, moves each point `p` of the band by at most `κ |p.2|`. -/
private theorem norm_sub_le_mul_abs_snd (hh : ContDiff ℝ 1 h) (hfix : ∀ x : ℝ, h (x, 0) = (x, 0))
    {η κ : ℝ}
    (hκ : ∀ p : ℝ × ℝ, |p.2| < η → ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    {p : ℝ × ℝ} (hp : |p.2| < η) : ‖h p - p‖ ≤ κ * |p.2| := by
  have hmem : ∀ q : ℝ × ℝ, q ∈ univ ×ˢ Ioo (-η) η ↔ |q.2| < η := fun q ↦ by
    simp [abs_lt]
  have hη : 0 < η := (abs_nonneg _).trans_lt hp
  have := ((convex_univ : Convex ℝ (univ : Set ℝ)).prod
    (convex_Ioo (-η) η)).norm_sub_le_of_norm_fderiv_sub_id_le
    (fun q _ ↦ hh.differentiable one_ne_zero q) (fun q hq ↦ hκ q ((hmem q).1 hq))
    ((hmem (p.1, 0)).2 (by simpa using hη)) ((hmem p).2 hp) (hfix p.1)
  have hp' : p - (p.1, 0) = (0, p.2) := by ext <;> simp
  simpa [hp', Prod.norm_def] using this

section Band

variable {B η κ : ℝ}

/-- On a band `|y| < η` on which the derivative of `h` is within `κ` of the identity, the
derivative of `H_t` is within `κ (1 + B)` of the identity, where `B` bounds `|u| |χ'(u)|`. The
factor `1 / ε` of the derivative of `χ(y / ε)` is compensated by the bound `κ |y|` on the
displacement `h p - p`. -/
private theorem norm_fderiv_stripCollarStraightening_sub_id_le (hh : ContDiff ℝ 1 h)
    (hχ : ContDiff ℝ 1 χ) (hfix : ∀ x : ℝ, h (x, 0) = (x, 0)) (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1)
    (hB : ∀ u, |u| * |deriv χ u| ≤ B)
    (hκ : ∀ p : ℝ × ℝ, |p.2| < η → ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : |p.2| < η) :
    ‖fderiv ℝ (stripCollarStraightening h χ ε t) p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤
      κ * (1 + B) :=
  norm_fderiv_cutoff_perturbation_comp_div_sub_id_le (ℓ := ContinuousLinearMap.snd ℝ ℝ ℝ)
    (hh.differentiable one_ne_zero p) (hχ.differentiable one_ne_zero _)
    (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (hχ01 _) (hB _) ht (hκ p hp)
    (norm_sub_le_mul_abs_snd hh hfix hκ hp)

/-- Let the derivative of `h` be within `κ` of the identity on the band `|y| < η`, with
`κ (1 + B) ≤ 1 / 2` where `B` bounds `|u| |χ'(u)|`. Then `H_t` is injective on the band, with
invertible differential there, since its derivative is within `1 / 2` of the identity. -/
private theorem injOn_and_isInvertible_stripCollarStraightening_band (hh : ContDiff ℝ 1 h)
    (hχ : ContDiff ℝ 1 χ) (hfix : ∀ x : ℝ, h (x, 0) = (x, 0)) (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1)
    (hB : ∀ u, |u| * |deriv χ u| ≤ B)
    (hκ : ∀ p : ℝ × ℝ, |p.2| < η → ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    (hκB : κ * (1 + B) ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) :
    InjOn (stripCollarStraightening h χ ε t) (univ ×ˢ Ioo (-η) η) ∧
      ∀ p ∈ univ ×ˢ Ioo (-η) η, (fderiv ℝ (stripCollarStraightening h χ ε t) p).IsInvertible :=
  ((convex_univ : Convex ℝ (univ : Set ℝ)).prod
    (convex_Ioo (-η) η)).injOn_and_isInvertible_of_norm_fderiv_sub_id_le
    (by norm_num : (1 / 2 : ℝ) < 1)
    (fun p _ ↦ (contDiff_stripCollarStraightening_apply hh hχ ε t).differentiable one_ne_zero p)
    fun p hp ↦ (norm_fderiv_stripCollarStraightening_sub_id_le hh hχ hfix hχ01 hB hκ ht
      (abs_lt.2 (mem_Ioo.1 hp.2))).trans hκB

/-- Under the hypotheses of `injOn_and_isInvertible_stripCollarStraightening_band`, `H_t` at most
doubles the distance of a point of the band `|y| < η` to the line `y = 0`. -/
private theorem abs_snd_stripCollarStraightening_le (hh : ContDiff ℝ 1 h)
    (hfix : ∀ x : ℝ, h (x, 0) = (x, 0)) (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1) (hB0 : 0 ≤ B)
    (hκ : ∀ p : ℝ × ℝ, |p.2| < η → ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    (hκB : κ * (1 + B) ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : |p.2| < η) :
    |(stripCollarStraightening h χ ε t p).2| ≤ 2 * |p.2| := by
  have hκ1 : κ ≤ 1 := by nlinarith [(norm_nonneg _).trans (hκ p hp)]
  exact abs_apply_add_smul_le_two_mul (ℓ := ContinuousLinearMap.snd ℝ ℝ ℝ)
    (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (abs_one_sub_mul_le_one ht (hχ01 _))
    ((norm_sub_le_mul_abs_snd hh hfix hκ hp).trans (mul_le_of_le_one_left (abs_nonneg _) hκ1))

end Band

/-- A continuous map commuting with the deck translations, injective on the strip and fixing the
line `y = 0`, keeps the points of the strip at height at least `η` a positive distance `m` from
the line. -/
private theorem exists_pos_le_abs_snd (hh : Continuous h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hfix : ∀ x : ℝ, h (x, 0) = (x, 0)) (hinj : InjOn h (univ ×ˢ Icc 0 1)) {η : ℝ}
    (hη : 0 < η) :
    ∃ m > 0, ∀ q ∈ univ ×ˢ Icc (0 : ℝ) 1, η ≤ q.2 → m ≤ |(h q).2| := by
  rcases lt_or_ge 1 η with hη1 | hη1
  · exact ⟨1, one_pos, fun q hq hqη ↦ absurd (hqη.trans hq.2.2) (not_le.2 hη1)⟩
  set K := Icc (0 : ℝ) 1 ×ˢ Icc η 1
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_isMinOn
    ⟨(0, η), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 hη1⟩⟩
    (continuous_snd.comp hh).abs.continuousOn
  refine ⟨|(h q₀).2|, abs_pos.2 fun h0 ↦ ?_, fun q hq hqη ↦ ?_⟩
  · -- A point of height zero in the image is the image of a point of the line.
    have h' : h q₀ = h ((h q₀).1, 0) := by rw [hfix]; ext <;> simp [h0]
    have := congrArg Prod.snd (hinj ⟨mem_univ _, hη.le.trans hq₀.2.1, hq₀.2.2⟩
      ⟨mem_univ _, le_rfl, zero_le_one⟩ h')
    exact (hη.trans_le hq₀.2.1).ne' this
  · -- Translate `q` by an integer into `K`.
    have hqK : q + (((-⌊q.1⌋ : ℤ) : ℝ), 0) ∈ K :=
      ⟨fst_add_neg_floor_mem q, by simpa using hqη, by simpa using hq.2.2⟩
    have := isMinOn_iff.1 hmin _ hqK
    rwa [comp_apply, comp_apply, hper, Prod.snd_add, add_zero] at this

/-! ### Injectivity -/

/-- `H_t` is injective on the strip `ℝ × [0, 1]` once it is injective on a band `|y| < η₀`, equal
to `h` above height `a`, and keeps the points below height `a` below height `m`, while `h` keeps
the points at height at least `η ∈ [a, η₀)` at height at least `m`. Two points at height at least
`η` have the same images under `H_t` and `h`. Two points below `η` lie in the band. In the mixed
case the lower point either lies above `a` too, or has image below height `m`, unlike the upper
one. -/
private theorem injOn_stripCollarStraightening_of_separated {a η η₀ m : ℝ}
    (hinj : InjOn h (univ ×ˢ Icc 0 1))
    (hband : InjOn (stripCollarStraightening h χ ε t) (univ ×ˢ Ioo (-η₀) η₀)) (haη : a ≤ η)
    (hηη₀ : η < η₀) (habove : ∀ q : ℝ × ℝ, a ≤ q.2 → χ (q.2 / ε) = 0)
    (hbelow : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 < a → |(stripCollarStraightening h χ ε t p).2| < m)
    (hmh : ∀ q ∈ univ ×ˢ Icc (0 : ℝ) 1, η ≤ q.2 → m ≤ |(h q).2|) :
    InjOn (stripCollarStraightening h χ ε t) (univ ×ˢ Icc 0 1) := by
  have hkey : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Icc (0 : ℝ) 1, η ≤ q.2 →
      stripCollarStraightening h χ ε t p = stripCollarStraightening h χ ε t q → p = q :=
    fun p hp q hq hqη hpq ↦ by
    have hHq : stripCollarStraightening h χ ε t q = h q :=
      stripCollarStraightening_of_eq_zero (habove q (haη.trans hqη))
    rcases lt_or_ge p.2 a with hpa | hpa
    · have hlt := hbelow p hp hpa
      rw [hpq, hHq] at hlt
      exact absurd (hmh q hq hqη) (not_le.2 hlt)
    · rw [hHq, stripCollarStraightening_of_eq_zero (habove p hpa)] at hpq
      exact hinj hp hq hpq
  intro p hp q hq hpq
  by_cases hqη : η ≤ q.2
  · exact hkey p hp q hq hqη hpq
  by_cases hpη : η ≤ p.2
  · exact (hkey q hq p hp hpη hpq.symm).symm
  have hmem : ∀ r : ℝ × ℝ, r ∈ univ ×ˢ Icc (0 : ℝ) 1 → ¬η ≤ r.2 → r ∈ univ ×ˢ Ioo (-η₀) η₀ :=
    fun r hr hrη ↦ mem_prod.2 ⟨mem_univ _,
      mem_Ioo.2 ⟨by linarith [hr.2.1], by linarith [not_le.1 hrη]⟩⟩
  exact hband (hmem p hp hpη) (hmem q hq hqη) hpq


/-- **Straightening a map of the strip near a boundary line.** Let `h` be a `C¹` map of the plane
commuting with the deck translations `(x, y) ↦ (x + k, y)`, injective on the strip
`ℝ × [0, 1]`, which fixes the line `y = 0` pointwise and has derivative the identity along it.
Let `χ` be a `C¹` profile with compact support and values in `[0, 1]`. Then for every small width
`ε > 0` and every `t ∈ [0, 1]`, the collar straightening
`H_t (p) = p + (1 - t χ(y / ε)) (h p - p)` is injective on the strip, and its differential at a
point of the strip is invertible wherever that of `h` is. -/
theorem exists_pos_forall_injOn_stripCollarStraightening (hh : ContDiff ℝ 1 h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hfix : ∀ x : ℝ, h (x, 0) = (x, 0))
    (hedge : ∀ x : ℝ, fderiv ℝ h (x, 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (hinj : InjOn h (univ ×ˢ Icc 0 1)) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Icc (0 : ℝ) 1,
      InjOn (stripCollarStraightening h χ ε t) (univ ×ˢ Icc 0 1) ∧
      ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ h p).IsInvertible →
        (fderiv ℝ (stripCollarStraightening h χ ε t) p).IsInvertible := by
  -- The constants: `|u χ'(u)| ≤ B`, `χ` vanishes outside `(-R, R)`, the derivative of `h` is
  -- within `κ` of the identity on the band `|y| < η₀`, and `h` keeps the points of the strip at
  -- height at least `η` at height at least `m`. For `R ε ≤ η` and `2 R ε ≤ m`, the map `H_t` is
  -- injective on the band and equal to `h` above the collar `|y| < R ε`, and it keeps the collar
  -- below height `m`, which separates the two regions.
  obtain ⟨B, R, hB0, hR, hB, hχR⟩ :=
    exists_abs_mul_abs_deriv_le_and_eq_zero_of_le_abs hχ hχc
  obtain ⟨κ, hκ, hκB⟩ : ∃ κ > 0, κ * (1 + B) = 1 / 2 :=
    ⟨(2 * (1 + B))⁻¹, by positivity, by field_simp⟩
  obtain ⟨η₀, hη₀, hDh⟩ := exists_pos_forall_norm_fderiv_sub_id_lt hh hper hedge hκ
  have hDh' := fun p hp ↦ (hDh p hp).le
  obtain ⟨η, hη, hηη₀⟩ : ∃ η > 0, η < η₀ := ⟨η₀ / 2, half_pos hη₀, half_lt_self hη₀⟩
  obtain ⟨m, hm, hmh⟩ := exists_pos_le_abs_snd hh.continuous hper hfix hinj hη
  refine ⟨min (η / R) (m / (2 * R)), lt_min (div_pos hη hR) (div_pos hm (by positivity)),
    fun ε hε t ht ↦ ?_⟩
  have hε0 := hε.1
  have hRε : R * ε ≤ η := by
    have := (le_div_iff₀' hR).1 (hε.2.trans (min_le_left _ _))
    linarith
  have hRεm : 2 * (R * ε) ≤ m := by
    have := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * R)).1 (hε.2.trans (min_le_right _ _))
    linarith
  -- Above height `R ε` the profile vanishes, so `H_t = h` there.
  have hout : ∀ q : ℝ × ℝ, R * ε ≤ q.2 → χ (q.2 / ε) = 0 := fun q hq ↦
    comp_div_eq_zero_of_mul_le_abs hχR hε0 (hq.trans (le_abs_self _))
  -- Below height `R ε` the image stays below height `2 R ε ≤ m`.
  have hbelow : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 < R * ε →
      |(stripCollarStraightening h χ ε t p).2| < m := fun p hp hpR ↦ by
    have hp' : |p.2| < η₀ := by rw [abs_of_nonneg hp.2.1]; linarith
    have := abs_snd_stripCollarStraightening_le (ε := ε) hh hfix hχ01 hB0 hDh' hκB.le ht hp'
    rw [abs_of_nonneg hp.2.1] at this
    linarith
  have hband := injOn_and_isInvertible_stripCollarStraightening_band hh hχ hfix hχ01 hB hDh'
    hκB.le ht (ε := ε)
  refine ⟨injOn_stripCollarStraightening_of_separated hinj hband.1 hRε hηη₀ hout hbelow hmh,
    fun p hp hinv ↦ ?_⟩
  by_cases hpη₀ : |p.2| < η₀
  · exact hband.2 p ⟨mem_univ _, abs_lt.1 hpη₀⟩
  · -- Above the band, `H_t` agrees with `h` near `p`.
    have hp' : R * ε < p.2 := by
      rw [abs_of_nonneg hp.2.1] at hpη₀
      linarith
    have heq : stripCollarStraightening h χ ε t =ᶠ[𝓝 p] h := by
      filter_upwards [(continuous_snd.isOpen_preimage _ isOpen_Ioi).mem_nhds hp'] with q hq
      exact stripCollarStraightening_of_eq_zero (hout q (le_of_lt hq))
    rwa [heq.fderiv_eq]

end TauCeti
