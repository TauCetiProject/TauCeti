/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Greenian sets and the Green function

The fundamental solution of `-Δ` on `ℝⁿ` is `Φ = TauCeti.fundamentalSolution n`, with value `⊤`
at the origin, the Newtonian kernel `TauCeti.newtonianKernel n` elsewhere for `n ≠ 2`, and
`-(2π)⁻¹ log ‖x‖` elsewhere for `n = 2`; it takes values in `EReal`. An open set `Ω` is
**Greenian** (`TauCeti.IsGreenian`) when, for every pole `x ∈ Ω`, the function `Φ(· - x)` has a
harmonic minorant on `Ω`. The greatest harmonic minorant of `s : ℝⁿ → EReal` on `Ω`
(`TauCeti.greatestHarmonicMinorant`) is the supremum of the values of its real harmonic
minorants, and the **Green function** of `Ω` is

`G_Ω(x, y) = Φ(x - y) - h_x(y)`,

with `h_x` the greatest harmonic minorant of `Φ(· - x)` on `Ω`, truncated below at `0`
(`TauCeti.greenFunction`, valued in `ℝ≥0∞`).

For `n ≥ 3` the Newtonian kernel is nonnegative, so `0` is a harmonic minorant and every open
set is Greenian (`TauCeti.isGreenian_of_three_le`). On the unit ball, outside dimension two, the
greatest harmonic minorant of `Φ(· - x)` is Tau Ceti's reflected-pole corrector
`TauCeti.ballGreenCorrector n x` (`TauCeti.greatestHarmonicMinorant_unitBall`): the corrector is a
minorant because the ball's Green kernel `TauCeti.ballGreenKernel n x` is positive, and every
harmonic minorant `h` satisfies `h - (corrector) ≤ (kernel)`, which tends to `0` at the unit
sphere, so `h ≤ (corrector)` by the comparison principle. Hence the Green function of the unit
ball is `TauCeti.ballGreenKernel n` off the diagonal (`TauCeti.greenFunction_unitBall`).

## Main definitions

* `TauCeti.fundamentalSolution n`: the fundamental solution of `-Δ`, as an `EReal`-valued function.
* `TauCeti.IsGreenian Ω`: `Ω` is open and `Φ(· - x)` has a harmonic minorant on `Ω` for `x ∈ Ω`.
* `TauCeti.greatestHarmonicMinorant s Ω`: the supremum of the harmonic minorants of `s` on `Ω`.
* `TauCeti.greenFunction Ω x y`: the Green function of `Ω`.

## Main statements

* `TauCeti.isGreenian_of_three_le`: for `n ≥ 3`, every open set is Greenian.
* `TauCeti.greatestHarmonicMinorant_unitBall`: on the unit ball, for `n ≠ 0, 2`, the greatest
  harmonic minorant of `Φ(· - x)` is the reflected-pole corrector.
* `TauCeti.greenFunction_unitBall`: for `n ≠ 2` the Green function of the unit ball is the ball's
  Green kernel off the diagonal.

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

/-! ### The fundamental solution -/

/-- The fundamental solution of `-Δ` on `ℝⁿ`: `⊤` at the origin, `newtonianKernel n` elsewhere
for `n ≠ 2`, and `-(2π)⁻¹ log ‖x‖` elsewhere for `n = 2`. -/
def fundamentalSolution (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  if x = 0 then ⊤
  else if n = 2 then ((-(2 * Real.pi)⁻¹ * Real.log ‖x‖ : ℝ) : EReal)
  else (newtonianKernel n x : EReal)

/-- Unfolding `TauCeti.fundamentalSolution`. -/
theorem fundamentalSolution_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    fundamentalSolution n x =
      if x = 0 then ⊤
      else if n = 2 then ((-(2 * Real.pi)⁻¹ * Real.log ‖x‖ : ℝ) : EReal)
      else (newtonianKernel n x : EReal) :=
  (rfl)

/-- The fundamental solution is `⊤` at the origin. -/
@[simp]
theorem fundamentalSolution_zero (n : ℕ) : fundamentalSolution n 0 = ⊤ := by
  simp [fundamentalSolution_def]

/-- Away from the origin and outside dimension two, the fundamental solution is the Newtonian
kernel. -/
theorem fundamentalSolution_of_ne_zero (hn : n ≠ 2) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    fundamentalSolution n x = newtonianKernel n x := by
  simp [fundamentalSolution_def, hx, hn]

/-- Away from the origin in the plane, the fundamental solution is `-(2π)⁻¹ log ‖x‖`. -/
theorem fundamentalSolution_two_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    fundamentalSolution 2 x = ((-(2 * Real.pi)⁻¹ * Real.log ‖x‖ : ℝ) : EReal) := by
  simp [fundamentalSolution_def, hx]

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

/-- The Green function `G_Ω(x, y) = Φ(x - y) - h_x(y)` of `Ω`, with `h_x` the greatest harmonic
minorant of `Φ(· - x)` on `Ω`, truncated below at `0`. -/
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

/-! ### The unit ball -/

/-- The Green kernel of the unit ball with any pole `x` tends to `0` at every point of the unit
sphere. -/
theorem tendsto_ballGreenKernel_of_norm_eq_one (x : EuclideanSpace ℝ (Fin n))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ = 1) : Tendsto (ballGreenKernel n x) (𝓝 ξ) (𝓝 0) := by
  rcases eq_or_ne ‖x‖ 1 with hx | hx
  · -- For a pole on the sphere the kernel vanishes identically.
    have h0 : ballGreenKernel n x = fun _ ↦ 0 :=
      funext (ballGreenKernel_eq_zero_of_norm_eq_one_left hx)
    rw [h0]
    exact tendsto_const_nhds
  have hξx : ξ ≠ x := fun h ↦ hx (h ▸ hξ)
  have hpos : 0 < ‖x‖ ^ 2 * ‖ξ‖ ^ 2 - 2 * ⟪x, ξ⟫_ℝ + 1 :=
    norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos (by rw [hξ, mul_one]; exact hx)
  simpa [ballGreenKernel_eq_zero_of_norm_eq_one_right x hξ] using
    (harmonicAt_ballGreenKernel hξx hpos).1.continuousAt.tendsto

/-- **The greatest harmonic minorant on the unit ball**: outside dimensions zero and two, for a
pole `x` in the unit ball, the greatest harmonic minorant of `Φ(· - x)` on the ball is the
reflected-pole corrector `ballGreenCorrector n x`, at every point of the ball. -/
theorem greatestHarmonicMinorant_unitBall (hn : n ≠ 2) (hn0 : n ≠ 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    greatestHarmonicMinorant (fun z => fundamentalSolution n (z - x))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) y = ballGreenCorrector n x y := by
  -- The comparison principle needs a nontrivial space.
  have : NeZero n := ⟨hn0⟩
  rw [mem_ball_zero_iff] at hx
  have hcorr : HarmonicOnNhd (ballGreenCorrector n x) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    harmonicOnNhd_ballGreenCorrector hx.le
  -- Off the pole, a minorant of `Φ(· - x)` is a real function below `Φ(z - x) = G(x, z) + φˣ(z)`.
  have hΦ : ∀ z ≠ x, fundamentalSolution n (z - x) =
      ((ballGreenKernel n x z + ballGreenCorrector n x z : ℝ) : EReal) := fun z hz ↦ by
    rw [fundamentalSolution_of_ne_zero hn (sub_ne_zero.2 hz), ballGreenKernel_def, sub_add_cancel]
  refine le_antisymm (greatestHarmonicMinorant_le fun h hh hle ↦ ?_)
    (le_greatestHarmonicMinorant hcorr (fun z hz ↦ ?_) y)
  · -- Comparison principle for `h` against the corrector, with limsup boundary values.
    refine EReal.coe_le_coe_iff.2 (hh.subharmonicOn.le_of_forall_frontier_eventually_le
      isOpen_ball isBounded_ball (by simpa using hcorr.neg.subharmonicOn) (fun ξ hξ δ hδ ↦ ?_)
      y hy)
    have hξ : ‖ξ‖ = 1 := by simpa using frontier_ball_subset_sphere hξ
    have hξx : ξ ≠ x := fun h ↦ by rw [h] at hξ; exact hx.ne hξ
    filter_upwards [nhdsWithin_le_nhds ((tendsto_ballGreenKernel_of_norm_eq_one x hξ).eventually
      (gt_mem_nhds hδ)), nhdsWithin_le_nhds (eventually_ne_nhds hξx), self_mem_nhdsWithin]
      with z hzδ hzx hz
    have := hle z hz
    rw [hΦ z hzx, EReal.coe_le_coe_iff] at this
    linarith
  · rcases eq_or_ne z x with rfl | hzx
    · rw [sub_self, fundamentalSolution_zero]
      exact le_top
    · rw [hΦ z hzx, EReal.coe_le_coe_iff]
      exact le_add_of_nonneg_left (ballGreenKernel_pos hn hx (mem_ball_zero_iff.1 hz) hzx).le

/-- **The Green function of the unit ball**: outside dimension two, `G_{B(0,1)}(x, y)` is the Green
kernel `ballGreenKernel n x y` of the unit ball, for distinct `x` and `y` in the ball. -/
theorem greenFunction_unitBall (hn : n ≠ 2) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hxy : x ≠ y) :
    greenFunction (ball (0 : EuclideanSpace ℝ (Fin n)) 1) x y =
      ENNReal.ofReal (ballGreenKernel n x y) := by
  -- In dimension zero the ball is a single point, so `x = y`.
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hxy (Subsingleton.elim x y)
  rw [greenFunction_def, greatestHarmonicMinorant_unitBall hn hn0 hx hy,
    fundamentalSolution_of_ne_zero hn (sub_ne_zero.2 hxy), ← EReal.coe_sub,
    EReal.real_coe_toENNReal, ballGreenKernel_def, newtonianKernel_sub_comm]

end TauCeti
