/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PointedCover.Extremality
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The pointed conformal radius

The *pointed conformal radius* `R(Ω, a)` of a plane set `Ω` at a point `a ∈ Ω` is the norm of the
derivative at the origin of a pointed holomorphic universal cover `F : 𝔻 → Ω` with `F 0 = a`
(see `TauCeti.Analysis.Complex.Conformal.PointedCover.Basic`). By uniqueness of pointed covers up
to a rotation of the source disc, this number does not depend on `F`: the scalar
`conformalRadius Ω a` is the infimum of `‖F' 0‖` over all pointed covers, and it equals that
common value (`conformalRadius_eq_norm_deriv`), which is positive (`conformalRadius_pos`). On a
set without a pointed cover the infimum is the totalized value `0` (`conformalRadius_of_isEmpty`).

The radius transforms under affine changes of the variable
(`PointedCover.conformalRadius_mapAffine`) and is monotone under inclusion of the set
(`conformalRadius_mono`). The extremality of pointed covers in terms of the radius is recorded in
`norm_deriv_zero_le_conformalRadius` and `norm_deriv_eq_conformalRadius_iff_exists_pointedCover`.

## Main results

* `TauCeti.conformalRadius Ω a`: the pointed conformal radius.
* `TauCeti.conformalRadius_eq_norm_deriv`: `R(Ω, a) = ‖F' 0‖` for every pointed cover `F`.
* `TauCeti.conformalRadius_pos`: `0 < R(Ω, a)` whenever a pointed cover exists.
* `TauCeti.conformalRadius_of_isEmpty`: `R(Ω, a) = 0` when there is no pointed cover.
* `TauCeti.PointedCover.mapAffine`: a pointed cover postcomposed with `z ↦ b * z + c`, `b ≠ 0`.
* `TauCeti.PointedCover.conformalRadius_mapAffine`: the affine change of variables
  `R(b · Ω + c, b * a + c) = ‖b‖ R(Ω, a)`, for every `b`.
* `TauCeti.conformalRadius_mono`: `Ω ⊆ Ω'` implies `R(Ω, a) ≤ R(Ω', a)`.
* `TauCeti.conformalRadius_ball`: `R(ball c r, c) = r` for `0 ≤ r`, so `R(𝔻, 0) = 1`.
* `TauCeti.norm_deriv_zero_le_conformalRadius`,
  `TauCeti.norm_deriv_eq_conformalRadius_iff_exists_pointedCover`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), 627–702, §5.1, p. 668 (discussion preceding Theorem 5.1.4).
-/

public section

open Complex Metric Set Filter
open scoped Topology

namespace TauCeti

/-- The *pointed conformal radius* of `Ω ⊆ ℂ` at `a`: the infimum of `‖F' 0‖` over the pointed
holomorphic universal covers `F` of `Ω` at `a`. When such a cover exists, all of them have the
same derivative norm at the origin (`PointedCover.norm_deriv_toFun_zero_eq`), so the infimum is
that value (`conformalRadius_eq_norm_deriv`); otherwise it is the totalized value `0`
(`conformalRadius_of_isEmpty`). -/
noncomputable def conformalRadius (Ω : Set ℂ) (a : ℂ) : ℝ :=
  sInf {r : ℝ | ∃ F : PointedCover Ω a, r = ‖deriv F.toFun 0‖}

variable {Ω : Set ℂ} {a : ℂ}

/-- The pointed conformal radius is the derivative norm at the origin of any pointed cover. -/
theorem conformalRadius_eq_norm_deriv (F : PointedCover Ω a) :
    conformalRadius Ω a = ‖deriv F.toFun 0‖ := by
  have h : {r : ℝ | ∃ G : PointedCover Ω a, r = ‖deriv G.toFun 0‖} = {‖deriv F.toFun 0‖} := by
    ext r
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨G, rfl⟩
      exact F.norm_deriv_toFun_zero_eq G
    · rintro hr
      obtain rfl := hr
      exact ⟨F, rfl⟩
  rw [conformalRadius, h, sInf_singleton]

/-- The pointed conformal radius of a set that has a pointed cover is positive. -/
theorem conformalRadius_pos (F : PointedCover Ω a) : 0 < conformalRadius Ω a := by
  rw [conformalRadius_eq_norm_deriv F]
  exact norm_pos_iff.mpr (F.deriv_ne_zero (mem_ball_self one_pos))

/-- The pointed conformal radius of a set without a pointed cover is the totalized value `0`. -/
theorem conformalRadius_of_isEmpty [IsEmpty (PointedCover Ω a)] : conformalRadius Ω a = 0 := by
  have h : {r : ℝ | ∃ G : PointedCover Ω a, r = ‖deriv G.toFun 0‖} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun r hr => ?_
    obtain ⟨G, -⟩ := Set.mem_ofPred_eq.mp hr
    exact isEmptyElim G
  rw [conformalRadius, h, Real.sInf_empty]

namespace PointedCover

/-- A set contained in a singleton has no pointed cover: a cover is nonconstant on the disc. -/
theorem isEmpty_of_subset_singleton {S : Set ℂ} {y : ℂ} (hS : S ⊆ {y}) (b : ℂ) :
    IsEmpty (PointedCover S b) := by
  refine ⟨fun G => G.deriv_ne_zero (mem_ball_self one_pos) ?_⟩
  have hEq : G.toFun =ᶠ[𝓝 0] fun _ ↦ y :=
    (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono fun z hz ↦
      Set.mem_singleton_iff.mp (hS (G.mapsTo hz))
  rw [hEq.deriv_eq]
  simp

/-- A pointed cover of `Ω` at `a`, postcomposed with the affine map `z ↦ b * z + c` for `b ≠ 0`:
a pointed cover of the image `b · Ω + c` at `b * a + c`. Off the unit disc it takes the new
base value. -/
def mapAffine (F : PointedCover Ω a) {b : ℂ} (hb : b ≠ 0) (c : ℂ) :
    PointedCover ((fun x ↦ b * x + c) '' Ω) (b * a + c) where
  toFun z := b * F.toFun z + c
  differentiableOn := F.differentiableOn.const_mul b |>.add_const c
  mapsTo z hz := by
    simp only [Set.mem_image]
    exact ⟨F.toFun z, F.mapsTo hz, rfl⟩
  map_zero := by rw [F.map_zero]
  isCoveringMap := by
    have h := F.isCoveringMap.homeomorph_comp ((affineHomeomorph b c hb).image Ω)
    convert h using 1 <;> rfl
  surjOn w hw := by
    obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨z, hz, hzF⟩ := F.surjOn hy
    exact ⟨z, hz, show b * F.toFun z + c = b * y + c by rw [hzF]⟩
  toFun_of_notMem z hz := by rw [F.toFun_of_notMem z hz]

/-- `PointedCover.mapAffine` is `z ↦ b * F z + c`. -/
@[simp]
theorem mapAffine_toFun (F : PointedCover Ω a) {b : ℂ} (hb : b ≠ 0) (c : ℂ) (z : ℂ) :
    (F.mapAffine hb c).toFun z = b * F.toFun z + c :=
  (rfl)

/-- The derivative at the origin of a pointed cover postcomposed with `z ↦ b * z + c`. -/
theorem deriv_mapAffine_zero (F : PointedCover Ω a) {b : ℂ} (hb : b ≠ 0) (c : ℂ) :
    deriv (F.mapAffine hb c).toFun 0 = b * deriv F.toFun 0 := by
  have hF : (F.mapAffine hb c).toFun = fun z ↦ b * F.toFun z + c := rfl
  have hF' : DifferentiableAt ℂ F.toFun 0 :=
    F.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [hF, deriv_add_const, deriv_const_mul b hF']

/-- The pointed conformal radius under an affine change of variables:
`R(b · Ω + c, b * a + c) = ‖b‖ R(Ω, a)`. For `b = 0` the image is a point and both sides are
the totalized value `0`. -/
theorem conformalRadius_mapAffine (F : PointedCover Ω a) {b : ℂ} (c : ℂ) :
    conformalRadius ((fun x ↦ b * x + c) '' Ω) (b * a + c) = ‖b‖ * conformalRadius Ω a := by
  rcases eq_or_ne b 0 with rfl | hb
  · have hsub : (fun x ↦ (0 : ℂ) * x + c) '' Ω ⊆ {c} := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := hy
      simp
    have : IsEmpty (PointedCover ((fun x ↦ (0 : ℂ) * x + c) '' Ω) (0 * a + c)) :=
      isEmpty_of_subset_singleton hsub _
    rw [conformalRadius_of_isEmpty]
    simp
  · rw [conformalRadius_eq_norm_deriv (F.mapAffine hb c), deriv_mapAffine_zero,
    conformalRadius_eq_norm_deriv F, norm_mul]

end PointedCover

variable {Ω' : Set ℂ}

/-- **Monotonicity of the conformal radius.** If `Ω ⊆ Ω'` and both sets have pointed covers at
`a`, then `R(Ω, a) ≤ R(Ω', a)`: the cover of `Ω` is a competitor in the extremal problem
defining `R(Ω', a)`. -/
theorem conformalRadius_mono (F : PointedCover Ω a) (G : PointedCover Ω' a) (h : Ω ⊆ Ω') :
    conformalRadius Ω a ≤ conformalRadius Ω' a := by
  rw [conformalRadius_eq_norm_deriv F, conformalRadius_eq_norm_deriv G]
  exact G.norm_deriv_zero_le_norm_deriv_toFun_zero F.differentiableOn (F.mapsTo.mono_right h)
    F.map_zero

/-- The pointed conformal radius of a disc at its centre is the radius; for `r = 0` the disc is
empty and the radius is the totalized value. In particular `R(𝔻, 0) = 1` and
`R(ball 0 2, 0) = 2`. -/
theorem conformalRadius_ball (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : conformalRadius (ball c r) c = r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · have hE : ball c (0 : ℝ) = (∅ : Set ℂ) := Metric.ball_eq_empty.mpr le_rfl
    have : IsEmpty (PointedCover (∅ : Set ℂ) c) := ⟨fun G => G.base_mem⟩
    rw [hE, conformalRadius_of_isEmpty]
  · rw [conformalRadius_eq_norm_deriv (PointedCover.ofBall c hr)]
    have hEq : (PointedCover.ofBall c hr).toFun =ᶠ[𝓝 0] fun z ↦ c + r * z :=
      (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono fun z hz ↦
        PointedCover.ofBall_toFun c hr hz
    have hz : HasDerivAt (fun z : ℂ ↦ r * z) r 0 := by
      have h1 : HasDerivAt (fun x : ℂ ↦ x) (1 : ℂ) 0 := hasDerivAt_id' 0
      simpa [mul_one] using h1.const_mul (r : ℂ)
    rw [hEq.deriv_eq, deriv_const_add, hz.deriv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr.le]

/-- **Extremality in terms of the radius.** Every holomorphic map `f` of the unit disc into `Ω`
with `f 0 = a` satisfies `‖f' 0‖ ≤ R(Ω, a)`. -/
theorem norm_deriv_zero_le_conformalRadius (F : PointedCover Ω a) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfΩ : MapsTo f (ball 0 1) Ω) (hf₀ : f 0 = a) :
    ‖deriv f 0‖ ≤ conformalRadius Ω a := by
  rw [conformalRadius_eq_norm_deriv F]
  exact F.norm_deriv_zero_le_norm_deriv_toFun_zero hf hfΩ hf₀

/-- Equality in the extremality `‖f' 0‖ ≤ R(Ω, a)` holds exactly when `f` agrees on the unit disc
with a pointed cover. -/
theorem norm_deriv_eq_conformalRadius_iff_exists_pointedCover (F : PointedCover Ω a) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hfΩ : MapsTo f (ball 0 1) Ω) (hf₀ : f 0 = a) :
    ‖deriv f 0‖ = conformalRadius Ω a ↔ ∃ G : PointedCover Ω a, EqOn f G.toFun (ball 0 1) := by
  rw [conformalRadius_eq_norm_deriv F]
  exact F.norm_deriv_zero_eq_iff_exists_pointedCover hf hfΩ hf₀

end TauCeti
