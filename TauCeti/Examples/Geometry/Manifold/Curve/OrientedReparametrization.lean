/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Curve.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Examples of oriented reparametrizations

* `s ↦ s ^ 3` is an oriented change of parameter of `ℝ` whose derivative vanishes at `0`. Composing
  a curve that is differentiable at `0` with it gives a curve with zero velocity at `0`, so regular
  `C¹` curves need the stronger condition of a derivative that is positive everywhere.
* The function `kink`, equal to `s` for `s ≤ 0` and to `2 s` for `s ≥ 0`, is an oriented change of
  parameter. For `v ≠ 0` the curve `s ↦ kink s • v` is an oriented reparametrization of the affine
  line `s ↦ s • v`, is locally absolutely continuous and is not differentiable at `0`. So the
  reparametrization class of an affine geodesic, for example of a null line in Minkowski space,
  contains curves that are not `C¹`.
* For a curve on a bounded open interval `(a, b)` and an oriented reparametrization of it on `ℝ`,
  the limits at `b` and at `+∞` agree.
* Every point is an endpoint limit of a curve on the empty interval `(a, a)`: this is why the
  parameter interval of an inextendible curve has to satisfy `a < b`.
-/

public section

open Filter MeasureTheory Set
open scoped Manifold NNReal Topology

namespace TauCeti.Examples.OrientedReparametrization

/-! ### The cube -/

/-- The function `s ↦ s ^ 3` is an oriented change of parameter of `ℝ`. -/
theorem isOrientedChangeOfParameter_cube :
    IsOrientedChangeOfParameter (fun s : ℝ ↦ s ^ 3) univ univ := by
  have hmono : StrictMono fun s : ℝ ↦ s ^ 3 := Odd.strictMono_pow (by decide)
  have hsurj : Function.Surjective fun s : ℝ ↦ s ^ 3 := fun y ↦ by
    have hy := abs_nonneg y
    refine mem_range_of_exists_le_of_exists_ge (continuous_pow 3) ⟨-(|y| + 1), ?_⟩ ⟨|y| + 1, ?_⟩
    · nlinarith [neg_abs_le y, mul_nonneg hy hy, mul_nonneg hy (mul_nonneg hy hy)]
    · nlinarith [le_abs_self y, mul_nonneg hy hy, mul_nonneg hy (mul_nonneg hy hy)]
  have h := IsOrientedChangeOfParameter.of_monotoneOn ordConnected_univ
    (hmono.monotone.monotoneOn univ)
    (((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 3).locallyLipschitz.locallyLipschitzOn (s := univ)
      |>.locallyAbsolutelyContinuousOn) (by
      filter_upwards [volume.ae_ne (0 : ℝ)] with x hx _
      rw [deriv_pow_field]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx))
  rwa [image_univ, hsurj.range_eq] at h

/-- Composing a curve with the oriented change of parameter `s ↦ s ^ 3` makes its velocity vanish at
`0`. -/
theorem hasDerivAt_comp_cube_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E}
    (hγ : DifferentiableAt ℝ γ 0) : HasDerivAt (γ ∘ fun s : ℝ ↦ s ^ 3) 0 0 := by
  have h : HasDerivAt (fun s : ℝ ↦ s ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
  have h' := HasDerivAt.scomp_of_eq (0 : ℝ) hγ.hasDerivAt h (by simp)
  rwa [zero_smul] at h'

/-! ### A bi-Lipschitz parametrization that is not `C¹` -/

/-- The function equal to `s` for `s ≤ 0` and to `2 s` for `s ≥ 0`. -/
def kink (s : ℝ) : ℝ := max s (2 * s)

/-- On the nonpositive half-line `kink s = s`. -/
theorem kink_of_nonpos {s : ℝ} (hs : s ≤ 0) : kink s = s := max_eq_left (by linarith)

/-- On the nonnegative half-line `kink s = 2 s`. -/
theorem kink_of_nonneg {s : ℝ} (hs : 0 ≤ s) : kink s = 2 * s := max_eq_right (by linarith)

/-- The function `kink` is an oriented change of parameter of `ℝ`. -/
theorem isOrientedChangeOfParameter_kink : IsOrientedChangeOfParameter kink univ univ := by
  have hinv : ∀ s, min (kink s) (kink s / 2) = s := fun s ↦ by
    rcases le_total s 0 with hs | hs
    · rw [kink_of_nonpos hs, min_eq_left (by linarith)]
    · rw [kink_of_nonneg hs, min_eq_right (by linarith)]
      ring
  have hsurj : Function.Surjective kink := fun y ↦ by
    rcases le_total y 0 with hy | hy
    · exact ⟨y, kink_of_nonpos hy⟩
    · exact ⟨y / 2, by rw [kink_of_nonneg (by positivity)]; ring⟩
  have hmono : StrictMono kink := fun x y hxy ↦ max_lt_max hxy (by linarith)
  have hlip : LocallyLipschitz kink :=
    LocallyLipschitz.id.max
      ((contDiff_const (c := (2 : ℝ))).mul (contDiff_id (𝕜 := ℝ))).locallyLipschitz
  have hlip' : LocallyLipschitz fun y : ℝ ↦ min y (y / 2) :=
    LocallyLipschitz.id.min ((contDiff_id (𝕜 := ℝ)).div_const 2).locallyLipschitz
  have h := IsOrientedChangeOfParameter.of_locallyLipschitzOn ordConnected_univ
    (hmono.strictMonoOn univ) (hlip.locallyLipschitzOn (s := univ))
    (hlip'.locallyLipschitzOn (s := kink '' univ)) fun s _ ↦ hinv s
  rwa [image_univ, hsurj.range_eq] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve `s ↦ kink s • v` is an oriented reparametrization of the affine line `s ↦ s • v`. -/
theorem isOrientedReparametrization_kink_smul (v : E) :
    IsOrientedReparametrization (fun s ↦ kink s • v) univ (fun s : ℝ ↦ s • v) univ :=
  isOrientedChangeOfParameter_kink.isOrientedReparametrization_comp fun s : ℝ ↦ s • v

/-- The curve `s ↦ kink s • v` is locally absolutely continuous, because the affine line is. -/
theorem isLocallyAbsolutelyContinuousCurveOn_kink_smul (v : E) :
    Manifold.IsLocallyAbsolutelyContinuousCurveOn 𝓘(ℝ, E) (fun s ↦ kink s • v) univ := by
  refine (isOrientedReparametrization_kink_smul v).isLocallyAbsolutelyContinuousCurveOn_iff.2 ?_
  exact (contDiff_id.smul contDiff_const).contMDiff.contMDiffOn
    |>.isLocallyAbsolutelyContinuousCurveOn ordConnected_univ

/-- For `v ≠ 0` the curve `s ↦ kink s • v` is not differentiable at `0`. -/
theorem not_differentiableAt_kink_smul {v : E} (hv : v ≠ 0) :
    ¬DifferentiableAt ℝ (fun s ↦ kink s • v) 0 := fun h ↦ by
  have hleft : HasDerivWithinAt (fun s ↦ kink s • v) v (Iic 0) 0 := by
    have : HasDerivWithinAt (fun s : ℝ ↦ s • v) v (Iic 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).hasDerivWithinAt
    exact this.congr (fun s hs ↦ by rw [kink_of_nonpos hs]) (by rw [kink_of_nonpos le_rfl])
  have hright : HasDerivWithinAt (fun s ↦ kink s • v) ((2 : ℝ) • v) (Ici 0) 0 := by
    have : HasDerivWithinAt (fun s : ℝ ↦ (2 * s) • v) ((2 : ℝ) • v) (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const v).hasDerivWithinAt
    exact this.congr (fun s hs ↦ by rw [kink_of_nonneg hs]) (by rw [kink_of_nonneg le_rfl])
  have h₁ := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hleft h.hasDerivAt.hasDerivWithinAt
  have h₂ := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hright h.hasDerivAt.hasDerivWithinAt
  rw [← h₁, two_smul] at h₂
  exact hv (add_eq_left.1 h₂)

/-! ### Endpoints -/

/-- Let `γ` on the bounded interval `(a, b)` and `δ` on `ℝ` be oriented reparametrizations of each
other. The limit of `γ` at `b` is the limit of `δ` at `+∞`. -/
theorem tendsto_nhdsLT_iff_tendsto_atTop {X : Type*} {γ δ : ℝ → X} {a b : ℝ} (hab : a < b)
    (h : IsOrientedReparametrization γ (Ioo a b) δ univ) {l : Filter X} :
    Tendsto γ (𝓝[<] b) l ↔ Tendsto δ atTop l := by
  rw [← tendsto_comp_coe_Ioo_atTop hab, h.tendsto_atTop_iff]
  rw [← (OrderIso.Set.univ (α := ℝ)).map_atTop, tendsto_map'_iff]
  rfl

/-- Every filter is an endpoint limit of a curve on the empty interval `(a, a)`. -/
theorem tendsto_atTop_Ioo_self {X : Type*} (γ : ℝ → X) (a : ℝ) (l : Filter X) :
    Tendsto (fun x : Ioo a a ↦ γ x) atTop l := by
  have : IsEmpty (Ioo a a) := isEmpty_coe_sort.2 (Ioo_self a)
  exact tendsto_of_isEmpty

end TauCeti.Examples.OrientedReparametrization
