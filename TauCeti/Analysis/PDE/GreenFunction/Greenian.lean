/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Rescaled
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.EReal
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.RemovableSingularity

/-!
# Greenian sets and the Green function

The fundamental solution of `-Δ` on `ℝⁿ` is `Φ = TauCeti.fundamentalSolution n`, with value `⊤`
at the origin, the Newtonian kernel `TauCeti.newtonianKernel n` elsewhere for `n ≠ 2`, and
`-(2π)⁻¹ log ‖x‖` elsewhere for `n = 2`; it takes values in `EReal` and is defined in
`TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.EReal`. An open set `Ω` is
**Greenian** (`TauCeti.IsGreenian`) when, for every pole `x ∈ Ω`, the function `Φ(· - x)` has a
harmonic minorant on `Ω`. The greatest harmonic minorant of `s : ℝⁿ → EReal` on `Ω`
(`TauCeti.greatestHarmonicMinorant`) is the supremum of the values of its real harmonic
minorants, and the **Green function** of `Ω` is

`G_Ω(x, y) = Φ(x - y) - h_x(y)`,

with `h_x` the greatest harmonic minorant of `Φ(· - x)` on `Ω`, truncated below at `0`
(`TauCeti.greenFunction`, valued in `ℝ≥0∞`).

For `n ≥ 3` the Newtonian kernel is nonnegative, so `0` is a harmonic minorant and every open
set is Greenian (`TauCeti.isGreenian_of_three_le`). In every dimension `Φ` is bounded below on
bounded sets, so a constant is a harmonic minorant and every bounded open set is Greenian
(`TauCeti.isGreenian_of_isBounded`); this is how bounded planar open sets are Greenian. Open
subsets of Greenian sets are Greenian (`TauCeti.IsGreenian.mono`). In the plane, by contrast, an
open set missing at most one point `a` is not Greenian
(`TauCeti.not_isGreenian_of_compl_subset_singleton`): a harmonic minorant `h` of `Φ(· - x)` with
`x ≠ a` is at most `-(2π)⁻¹ log t` on the sphere `S(a, ‖x - a‖ + t)`, and bounded above near `a`,
so the comparison principle with the exceptional point `a` gives `h x ≤ -(2π)⁻¹ log t` for every
`t ≥ 1`, which is impossible. In particular `ℝ²` and `ℝ² ∖ {a}` are not Greenian.

Every harmonic minorant on `Ω₂` restricts to one on `Ω₁ ⊆ Ω₂`, so the greatest harmonic minorant
decreases and the Green function increases with the set (`TauCeti.greatestHarmonicMinorant_anti`,
`TauCeti.greenFunction_mono`).

On a ball `B(c, R)`, outside dimension two, the greatest harmonic minorant of `Φ(· - x)` is the
corrector `TauCeti.rescaledBallGreenCorrector n c R x` of the ball's Green kernel
(`TauCeti.greatestHarmonicMinorant_ball`): the corrector is a minorant because the Green kernel
`TauCeti.rescaledBallGreenKernel n c R x` is positive, and every harmonic minorant `h` satisfies
`h - (corrector) ≤ (kernel)`, which tends to `0` at the sphere, so `h ≤ (corrector)` by the
comparison principle. Hence the Green function of the ball is
`TauCeti.rescaledBallGreenKernel n c R` off the diagonal (`TauCeti.greenFunction_ball`), and that
of the unit ball is `TauCeti.ballGreenKernel n` (`TauCeti.greenFunction_unitBall`). On the whole
ball, diagonal included, it is `Φ(x - y)` minus the corrector (`TauCeti.greenFunction_ball_eq`), so
it is `⊤` on the diagonal (`TauCeti.greenFunction_ball_self`).

## Main definitions

* `TauCeti.IsGreenian Ω`: `Ω` is open and `Φ(· - x)` has a harmonic minorant on `Ω` for `x ∈ Ω`.
* `TauCeti.greatestHarmonicMinorant s Ω`: the supremum of the harmonic minorants of `s` on `Ω`.
* `TauCeti.greenFunction Ω x y`: the Green function of `Ω`.

## Main statements

* `TauCeti.isGreenian_of_three_le`: for `n ≥ 3`, every open set is Greenian.
* `TauCeti.isGreenian_of_isBounded`: every bounded open set is Greenian.
* `TauCeti.IsGreenian.mono`: an open subset of a Greenian set is Greenian.
* `TauCeti.not_isGreenian_of_compl_subset_singleton`, `TauCeti.not_isGreenian_univ`,
  `TauCeti.not_isGreenian_compl_singleton`: in the plane, an open set whose complement has at most
  one point is not Greenian.
* `TauCeti.greenFunction_mono`: `Ω₁ ⊆ Ω₂` gives `G_{Ω₁} ≤ G_{Ω₂}`.
* `TauCeti.greatestHarmonicMinorant_eq_of_fundamentalSolution_eq_add`: on a bounded open set, a
  harmonic `h` with `Φ(· - x) = K + h` off the pole, for some `K ≥ 0` vanishing at the frontier, is
  the greatest harmonic minorant of `Φ(· - x)`.
* `TauCeti.greatestHarmonicMinorant_ball`, `TauCeti.greatestHarmonicMinorant_unitBall`: on a ball,
  for `n ≠ 0, 2`, the greatest harmonic minorant of `Φ(· - x)` is the corrector of the ball's Green
  kernel.
* `TauCeti.greenFunction_ball`, `TauCeti.greenFunction_unitBall`: for `n ≠ 2` the Green function
  of a ball is the ball's Green kernel off the diagonal.
* `TauCeti.greenFunction_ball_eq`, `TauCeti.greenFunction_ball_self`: for `n ≠ 0, 2` the Green
  function of a ball is `Φ(x - y)` minus the corrector on the whole ball, and `⊤` on its diagonal.
* `TauCeti.greenFunction_ball_comm`: for `n ≠ 2` the Green function of a ball is symmetric.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, 2001, Chapter 4 (Greenian sets and Green functions).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Metric Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

/-! ### Greenian sets and greatest harmonic minorants -/

/-- `Ω` is **Greenian** when it is open and, for each `x ∈ Ω`, `Φ(· - x)` has a harmonic minorant
on `Ω`. -/
def IsGreenian (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ Ω, ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
    InnerProductSpace.HarmonicOnNhd h Ω ∧ ∀ y ∈ Ω, (h y : EReal) ≤ fundamentalSolution n (y - x)

/-- Unfolding `TauCeti.IsGreenian`. -/
theorem isGreenian_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsGreenian Ω ↔ IsOpen Ω ∧ ∀ x ∈ Ω, ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      HarmonicOnNhd h Ω ∧ ∀ y ∈ Ω, (h y : EReal) ≤ fundamentalSolution n (y - x) :=
  Iff.rfl

/-- A Greenian set is open. -/
theorem IsGreenian.isOpen {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsGreenian Ω) : IsOpen Ω :=
  hΩ.1

/-- The greatest harmonic minorant of `s` on `Ω`, as the supremum of the values of its real
harmonic minorants. It is `⊥` when `s` has no harmonic minorant. -/
def greatestHarmonicMinorant (s : EuclideanSpace ℝ (Fin n) → EReal)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨆ (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (_ : InnerProductSpace.HarmonicOnNhd h Ω ∧ ∀ z ∈ Ω, (h z : EReal) ≤ s z), (h y : EReal)

/-- Unfolding `TauCeti.greatestHarmonicMinorant`. -/
theorem greatestHarmonicMinorant_def (s : EuclideanSpace ℝ (Fin n) → EReal)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    greatestHarmonicMinorant s Ω y =
      ⨆ (h : EuclideanSpace ℝ (Fin n) → ℝ)
        (_ : HarmonicOnNhd h Ω ∧ ∀ z ∈ Ω, (h z : EReal) ≤ s z), (h y : EReal) :=
  (rfl)

/-- Every harmonic minorant lies below the greatest harmonic minorant. -/
theorem le_greatestHarmonicMinorant {s : EuclideanSpace ℝ (Fin n) → EReal}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : HarmonicOnNhd h Ω) (hle : ∀ z ∈ Ω, (h z : EReal) ≤ s z) (y : EuclideanSpace ℝ (Fin n)) :
    (h y : EReal) ≤ greatestHarmonicMinorant s Ω y :=
  le_iSup₂ (f := fun (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (_ : HarmonicOnNhd h Ω ∧ ∀ z ∈ Ω, (h z : EReal) ≤ s z) ↦ (h y : EReal)) h ⟨hh, hle⟩

/-- The greatest harmonic minorant is at most `c` at `y` when every harmonic minorant is. -/
theorem greatestHarmonicMinorant_le {s : EuclideanSpace ℝ (Fin n) → EReal}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} {c : EReal}
    (H : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicOnNhd h Ω → (∀ z ∈ Ω, (h z : EReal) ≤ s z) →
      (h y : EReal) ≤ c) :
    greatestHarmonicMinorant s Ω y ≤ c :=
  iSup₂_le fun h hh ↦ H h hh.1 hh.2

/-- The greatest harmonic minorant of `s` on `Ω` lies below `s` on `Ω`. -/
theorem greatestHarmonicMinorant_le_self {s : EuclideanSpace ℝ (Fin n) → EReal}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    greatestHarmonicMinorant s Ω y ≤ s y :=
  greatestHarmonicMinorant_le fun _ _ hle ↦ hle y hy

/-- The Green function `G_Ω(x, y) = Φ(x - y) - h_x(y)` of `Ω`, with `h_x` the greatest harmonic
minorant of `Φ(· - x)` on `Ω`, truncated below at `0`.

In dimension one its value at the pole `y = x` only reflects the convention `Φ(0) = ⊤`: the
classical Green function of an interval is finite and continuous on the diagonal, and is
`TauCeti.rescaledBallGreenKernel 1 c R`. -/
def greenFunction (Ω : Set (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  (fundamentalSolution n (x - y) -
    greatestHarmonicMinorant (fun z => fundamentalSolution n (z - x)) Ω y).toENNReal

/-- Unfolding `TauCeti.greenFunction`. -/
theorem greenFunction_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (x y : EuclideanSpace ℝ (Fin n)) :
    greenFunction Ω x y = (fundamentalSolution n (x - y) -
      greatestHarmonicMinorant (fun z => fundamentalSolution n (z - x)) Ω y).toENNReal :=
  (rfl)

/-- **Every open set is Greenian when `n ≥ 3`**: the Newtonian kernel is nonnegative, so `0` is a
harmonic minorant of `Φ(· - x)`. -/
theorem isGreenian_of_three_le (hn : 3 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) : IsGreenian Ω := by
  refine ⟨hΩ, fun x _ ↦ ⟨0, harmonicOnNhd_const 0, fun y _ ↦ ?_⟩⟩
  rcases eq_or_ne (y - x) 0 with h | h
  · rw [h, fundamentalSolution_zero]
    exact le_top
  · rw [fundamentalSolution_of_ne_zero (by omega) h, Pi.zero_apply, EReal.coe_le_coe_iff]
    exact (newtonianKernel_pos n hn h).le

/-- An open subset of a Greenian set is Greenian. -/
theorem IsGreenian.mono {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₂ : IsGreenian Ω₂)
    (h : Ω₁ ⊆ Ω₂) (hΩ₁ : IsOpen Ω₁) : IsGreenian Ω₁ := by
  refine ⟨hΩ₁, fun x hx ↦ ?_⟩
  obtain ⟨g, hg, hle⟩ := hΩ₂.2 x (h hx)
  exact ⟨g, hg.mono h, fun y hy ↦ hle y (h hy)⟩

/-- **Bounded open sets are Greenian**, in every dimension, in particular in the plane. -/
theorem isGreenian_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) : IsGreenian Ω := by
  -- `Φ` is bounded below on `closedBall 0 (diam Ω) ∋ y - x`, so a constant is a minorant.
  obtain ⟨c, hc⟩ := exists_coe_le_fundamentalSolution_of_isBounded
    (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := Metric.diam Ω))
  refine ⟨hΩ, fun x hx ↦ ⟨fun _ ↦ c, harmonicOnNhd_const c, fun y hy ↦ hc _ ?_⟩⟩
  rw [mem_closedBall_zero_iff, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hb hy hx

/-- In the plane, a set whose complement has at most one point `a` is not Greenian. -/
theorem not_isGreenian_of_compl_subset_singleton {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {a : EuclideanSpace ℝ (Fin 2)} (hΩ : Ωᶜ ⊆ {a}) : ¬ IsGreenian Ω := by
  -- A harmonic minorant `h` of `Φ(· - x)`, for a pole `x ≠ a`, is bounded above near `a` and at
  -- most `-(2π)⁻¹ log t` on the sphere `S(a, ‖x - a‖ + t)` for `t ≥ 1`. The comparison principle
  -- with the exceptional point `a` gives `h x ≤ -(2π)⁻¹ log t` for every `t ≥ 1`: impossible.
  rintro ⟨-, hG⟩
  have hsub : {a}ᶜ ⊆ Ω := fun y hy ↦ by_contra fun h ↦ hy (hΩ h)
  obtain ⟨x, hxa⟩ := exists_ne a
  obtain ⟨h, hh, hle⟩ := hG x (hsub hxa)
  -- Away from the pole, `h` lies below `-(2π)⁻¹ log r` wherever `r ≤ ‖y - x‖`.
  have hbound : ∀ y ≠ a, ∀ r : ℝ, 0 < r → r ≤ ‖y - x‖ → h y ≤ -(2 * Real.pi)⁻¹ * Real.log r := by
    intro y hya r hr hry
    have hyx : y - x ≠ 0 := norm_pos_iff.1 (hr.trans_le hry)
    have := hle y (hsub hya)
    rw [fundamentalSolution_two_of_ne_zero hyx, EReal.coe_le_coe_iff] at this
    exact this.trans (antitoneOn_neg_inv_two_pi_mul_log hr (hr.trans_le hry) hry)
  have hd : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
  have key : ∀ t : ℝ, 1 ≤ t → h x ≤ -(2 * Real.pi)⁻¹ * Real.log t := by
    intro t ht
    have hpunct : closure (ball a (‖x - a‖ + t)) \ {a} ⊆ Ω := fun y hy ↦ hsub hy.2
    refine SubharmonicOn.le_of_le_frontier_of_isBoundedUnder
      (w := fun _ ↦ -(2 * Real.pi)⁻¹ * Real.log t) (by simp) isOpen_ball isBounded_ball
      ((hh.mono ((Set.sdiff_subset_sdiff_left subset_closure).trans hpunct)).subharmonicOn)
      ((hh.mono hpunct).continuousOn) (harmonicOnNhd_const _).neg.subharmonicOn
      continuousOn_const ?_ (fun y hy hya ↦ hbound y hya t (by linarith) ?_) x
      ⟨subset_closure (by simp [dist_eq_norm, ht.trans_lt' one_pos]), hxa⟩
    · -- Near `a`, `‖y - x‖ ≥ ‖x - a‖ / 2`, so `h` is bounded above there.
      refine isBoundedUnder_of_eventually_le (a := -(2 * Real.pi)⁻¹ * Real.log (‖x - a‖ / 2) -
        -(2 * Real.pi)⁻¹ * Real.log t) ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds a (half_pos hd)), self_mem_nhdsWithin]
        with y hy hy'
      have : ‖x - a‖ / 2 ≤ ‖y - x‖ := by
        rw [mem_ball, dist_eq_norm] at hy
        linarith [norm_sub_le_norm_sub_add_norm_sub x y a, norm_sub_rev x y]
      exact sub_le_sub_right (hbound y hy'.2 _ (half_pos hd) this) _
    · -- On the sphere `S(a, ‖x - a‖ + t)`, `‖y - x‖ ≥ t`.
      have := frontier_ball_subset_sphere hy
      rw [mem_sphere, dist_eq_norm] at this
      linarith [norm_sub_le_norm_sub_add_norm_sub y x a]
  have hlim : Tendsto (fun t : ℝ ↦ -(2 * Real.pi)⁻¹ * Real.log t) atTop atBot :=
    Real.tendsto_log_atTop.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity))
  obtain ⟨t, ht, htx⟩ :=
    ((eventually_ge_atTop 1).and (hlim.eventually (eventually_lt_atBot (h x)))).exists
  exact (key t ht).not_gt htx

/-- **`ℝ²` is not Greenian.** -/
theorem not_isGreenian_univ : ¬ IsGreenian (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
  not_isGreenian_of_compl_subset_singleton (a := 0) (by simp)

/-- **The punctured plane `ℝ² ∖ {a}` is not Greenian.** -/
theorem not_isGreenian_compl_singleton (a : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsGreenian ({a}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
  not_isGreenian_of_compl_subset_singleton (compl_compl _).subset

/-! ### Monotonicity in the set -/

/-- The greatest harmonic minorant decreases as the set grows: `Ω₁ ⊆ Ω₂` gives
`greatestHarmonicMinorant s Ω₂ ≤ greatestHarmonicMinorant s Ω₁`. -/
theorem greatestHarmonicMinorant_anti {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (h : Ω₁ ⊆ Ω₂)
    (s : EuclideanSpace ℝ (Fin n) → EReal) (y : EuclideanSpace ℝ (Fin n)) :
    greatestHarmonicMinorant s Ω₂ y ≤ greatestHarmonicMinorant s Ω₁ y :=
  greatestHarmonicMinorant_le fun _ hg hle ↦
    le_greatestHarmonicMinorant (hg.mono h) (fun z hz ↦ hle z (h hz)) y

/-- **The Green function increases with the set**: `Ω₁ ⊆ Ω₂` gives `G_{Ω₁} ≤ G_{Ω₂}`. -/
theorem greenFunction_mono {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (h : Ω₁ ⊆ Ω₂)
    (x y : EuclideanSpace ℝ (Fin n)) : greenFunction Ω₁ x y ≤ greenFunction Ω₂ x y := by
  rw [greenFunction_def, greenFunction_def]
  exact EReal.toENNReal_le_toENNReal
    (EReal.sub_le_sub le_rfl (greatestHarmonicMinorant_anti h _ y))

/-! ### Identifying the greatest harmonic minorant -/

/-- **The greatest harmonic minorant from a Green kernel.** Let `Ω` be a bounded open set
containing the pole `x`, and split `Φ(z - x) = K z + h z` off the pole, with `h` harmonic on `Ω`
and `K ≥ 0` on `Ω` tending to `0` at every frontier point. Then `h` is the greatest harmonic
minorant of `Φ(· - x)` on `Ω`: it is a minorant because `K ≥ 0`, and every harmonic minorant `g`
satisfies `g - h ≤ K`, so `g ≤ h` by the comparison principle. -/
theorem greatestHarmonicMinorant_eq_of_fundamentalSolution_eq_add [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hy : y ∈ Ω)
    {K h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : HarmonicOnNhd h Ω)
    (hΦ : ∀ z ∈ Ω, z ≠ x → fundamentalSolution n (z - x) = ((K z + h z : ℝ) : EReal))
    (hK : ∀ z ∈ Ω, z ≠ x → 0 ≤ K z) (hKt : ∀ ξ ∈ frontier Ω, Tendsto K (𝓝[Ω] ξ) (𝓝 0)) :
    greatestHarmonicMinorant (fun z => fundamentalSolution n (z - x)) Ω y = h y := by
  refine le_antisymm (greatestHarmonicMinorant_le fun g hg hle ↦ ?_)
    (le_greatestHarmonicMinorant hh (fun z hz ↦ ?_) y)
  · -- Comparison principle for `g` against `h`, with limsup boundary values.
    refine EReal.coe_le_coe_iff.2 (hg.subharmonicOn.le_of_forall_frontier_eventually_le
      hΩ hΩb (by simpa using hh.neg.subharmonicOn) (fun ξ hξ δ hδ ↦ ?_) y hy)
    have hξx : ξ ≠ x := fun h ↦ (hΩ.inter_frontier_eq.subset ⟨hx, h ▸ hξ⟩).elim
    filter_upwards [(hKt ξ hξ).eventually (gt_mem_nhds hδ),
      nhdsWithin_le_nhds (eventually_ne_nhds hξx), self_mem_nhdsWithin]
      with z hzδ hzx hz
    have := hle z hz
    rw [hΦ z hz hzx, EReal.coe_le_coe_iff] at this
    linarith
  · rcases eq_or_ne z x with rfl | hzx
    · rw [sub_self, fundamentalSolution_zero]
      exact le_top
    · rw [hΦ z hz hzx, EReal.coe_le_coe_iff]
      exact le_add_of_nonneg_left (hK z hz hzx)

/-! ### Balls -/

/-- **The greatest harmonic minorant on a ball**: outside dimensions zero and two, for a pole `x`
in the ball `B(c, R)`, the greatest harmonic minorant of `Φ(· - x)` on the ball is the corrector
`rescaledBallGreenCorrector n c R x` of its Green kernel, at every point of the ball. -/
theorem greatestHarmonicMinorant_ball (hn : n ≠ 2) (hn0 : n ≠ 0)
    {c x y : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    greatestHarmonicMinorant (fun z => fundamentalSolution n (z - x)) (ball c R) y =
      rescaledBallGreenCorrector n c R x y := by
  have : NeZero n := ⟨hn0⟩
  have hR : 0 < R := pos_of_mem_ball hx
  have hx' : ‖x - c‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
  -- Off the pole, `Φ(z - x) = G(x, z) + φˣ(z)`, with `G(x, ·)` positive and zero at the sphere.
  refine greatestHarmonicMinorant_eq_of_fundamentalSolution_eq_add
    (K := rescaledBallGreenKernel n c R x) isOpen_ball isBounded_ball hx hy
    (harmonicOnNhd_rescaledBallGreenCorrector hx'.le) (fun z _ hz ↦ ?_) (fun z hz hzx ↦ ?_)
    (fun ξ hξ ↦ ?_)
  · rw [fundamentalSolution_of_ne_zero hn (sub_ne_zero.2 hz), rescaledBallGreenKernel_def,
      sub_add_cancel]
  · refine (rescaledBallGreenKernel_pos hn hx' ?_ hzx).le
    rwa [← dist_eq_norm]
  · have hξ : ‖ξ - c‖ = R := by
      simpa [dist_eq_norm] using frontier_ball_subset_sphere hξ
    exact (tendsto_rescaledBallGreenKernel_of_norm_sub_eq_right hR x hξ).mono_left
      nhdsWithin_le_nhds

/-- **The greatest harmonic minorant on the unit ball**: outside dimensions zero and two, for a
pole `x` in the unit ball, the greatest harmonic minorant of `Φ(· - x)` on the ball is the
reflected-pole corrector `ballGreenCorrector n x`, at every point of the ball. -/
theorem greatestHarmonicMinorant_unitBall (hn : n ≠ 2) (hn0 : n ≠ 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    greatestHarmonicMinorant (fun z => fundamentalSolution n (z - x))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) y = ballGreenCorrector n x y := by
  rw [greatestHarmonicMinorant_ball hn hn0 hx hy, rescaledBallGreenCorrector_zero_one]

/-- **The Green function of a ball**: outside dimension two, `G_{B(c,R)}(x, y)` is the Green kernel
`rescaledBallGreenKernel n c R x y` of the ball, for distinct `x` and `y` in the ball. -/
theorem greenFunction_ball (hn : n ≠ 2) {c x y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : x ∈ ball c R) (hy : y ∈ ball c R) (hxy : x ≠ y) :
    greenFunction (ball c R) x y = ENNReal.ofReal (rescaledBallGreenKernel n c R x y) := by
  -- In dimension zero the ball is a single point, so `x = y`.
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hxy (Subsingleton.elim x y)
  rw [greenFunction_def, greatestHarmonicMinorant_ball hn hn0 hx hy,
    fundamentalSolution_of_ne_zero hn (sub_ne_zero.2 hxy), ← EReal.coe_sub,
    EReal.real_coe_toENNReal, rescaledBallGreenKernel_def, newtonianKernel_sub_comm]

/-- **The Green function of a ball through the corrector.** Outside dimensions zero and two, at
points `x, y` of the ball `B(c, R)`, diagonal included, the Green function is
`Φ(x - y) - φ(x, y)` with `Φ` the extended-real fundamental solution and `φ` the corrector
`rescaledBallGreenCorrector n c R`. -/
theorem greenFunction_ball_eq (hn : n ≠ 2) (hn0 : n ≠ 0) {c x y : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    greenFunction (ball c R) x y =
      (fundamentalSolution n (x - y) - rescaledBallGreenCorrector n c R x y).toENNReal := by
  rw [greenFunction_def, greatestHarmonicMinorant_ball hn hn0 hx hy]

/-- Outside dimensions zero and two, the Green function of a ball is `⊤` on the diagonal of the
ball. In dimension one this only reflects the convention `Φ(0) = ⊤`: the classical Green function of
an interval is finite and continuous on the diagonal, and is
`TauCeti.rescaledBallGreenKernel 1 c R`. -/
@[simp]
theorem greenFunction_ball_self (hn : n ≠ 2) (hn0 : n ≠ 0) {c x : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hx : x ∈ ball c R) : greenFunction (ball c R) x x = ⊤ := by
  rw [greenFunction_ball_eq hn hn0 hx hx, sub_self, fundamentalSolution_zero, EReal.top_sub_coe,
    EReal.toENNReal_top]

/-- **The Green function of a ball is symmetric**: outside dimension two,
`G_{B(c,R)}(x, y) = G_{B(c,R)}(y, x)` for `x` and `y` in the ball. -/
theorem greenFunction_ball_comm (hn : n ≠ 2) {c x y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : x ∈ ball c R) (hy : y ∈ ball c R) :
    greenFunction (ball c R) x y = greenFunction (ball c R) y x := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  rw [greenFunction_ball hn hx hy hxy, greenFunction_ball hn hy hx hxy.symm,
    rescaledBallGreenKernel_comm]

/-- **The Green function of the unit ball**: outside dimension two, `G_{B(0,1)}(x, y)` is the Green
kernel `ballGreenKernel n x y` of the unit ball, for distinct `x` and `y` in the ball. -/
theorem greenFunction_unitBall (hn : n ≠ 2) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hxy : x ≠ y) :
    greenFunction (ball (0 : EuclideanSpace ℝ (Fin n)) 1) x y =
      ENNReal.ofReal (ballGreenKernel n x y) := by
  rw [greenFunction_ball hn hx hy hxy, rescaledBallGreenKernel_zero_one]

end TauCeti
