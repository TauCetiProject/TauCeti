/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Analysis.Calculus.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Topology.Order.IntermediateValue
import TauCeti.Topology.VectorBundle.Smul

/-!
# Reparametrizing integral curves

Let `γ` be an integral curve of a vector field `X` on a manifold, and let
`Y (γ t) = h t • X (γ t)` for a continuous positive function `h`. If `ψ` solves `ψ' = h ∘ ψ`, then
`γ ∘ ψ` is an integral curve of `Y` (`IsMIntegralCurve.comp_of_hasDerivAt`). When `h` is moreover
bounded above, such a `ψ` is an order automorphism of `ℝ`: the inverse of `t ↦ ∫₀ᵗ 1 / h`
(`TauCeti.exists_orderIso_contDiff_inverse_intervalIntegral`). So `γ ∘ ψ` traces the same oriented
orbit as `γ`, with the same limits at `±∞`. This is how the trajectories of a vector field and of a
positive multiple of it correspond: if `h` is also bounded below by a positive constant, the same
argument with the factor `1 / h` goes back.

Let `γ` be a `T`-periodic integral curve of a vector field `X` on a manifold, and let `Y` be a
second vector field which is a nonzero multiple of `X` along `γ`: `Y (γ t) = h t • X (γ t)` with
`h t ≠ 0`, for a continuous `T`-periodic function `h`. Then `γ` traces a periodic integral curve of
`Y` after a change of time. If `h` is positive, the new time is `θ t = ∫₀ᵗ 1 / h`, and `γ ∘ θ⁻¹` is
an integral curve of `Y`, since `(θ⁻¹)' = h ∘ θ⁻¹`. Periodicity of `h` makes
`θ - (θ T / T) • id` periodic, so `θ` is a homeomorphism of `ℝ` and `γ ∘ θ⁻¹` has period `θ T`.
If `h` is negative, the time is reversed.

When `X` does not vanish along `γ`, the factor `h t` is uniquely determined by
`Y (γ t) = h t • X (γ t)`; since `γ (t + T) = γ t`, uniqueness forces `h` to be `T`-periodic. If
moreover `X` and `Y` are continuous along `γ`, then `h` is continuous, so only the pointwise
proportionality has to be checked.

This is how one closed orbit of a line field, the closed characteristic of a hypersurface in a
symplectic manifold, is traced by the periodic orbits of different vector fields spanning the line
field, each with its own period.

## Main results

* `IsMIntegralCurve.comp_of_hasDerivAt`: a change of time solving `ψ' = h ∘ ψ` turns an integral
  curve of `X` into one of `Y`; `IsMIntegralCurveOn.comp_of_hasDerivWithinAt` is the version on
  sets.
* `IsMIntegralCurve.exists_orderIso_isMIntegralCurve_comp`: reparametrization by an order
  automorphism of `ℝ`, for a continuous positive factor which is bounded above.
* `IsMIntegralCurveOn.exists_isMIntegralCurveOn_comp_Icc`: reparametrization of an integral curve on
  a compact interval, for a continuous positive factor.
* `IsMIntegralCurve.exists_homeomorph_isMIntegralCurve_comp_of_abs_le`: reparametrization by a
  homeomorphism of `ℝ`, for a continuous nonvanishing factor which is bounded.
* `IsMIntegralCurve.exists_homeomorph_isMIntegralCurve_comp_of_periodic`: reparametrization by a
  given continuous, periodic, nonvanishing factor.
* `IsMIntegralCurve.exists_homeomorph_isMIntegralCurve_comp`: reparametrization when `Y` is
  pointwise a nonzero multiple of `X` along `γ`, with both fields continuous along `γ`.

## References

* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Section 1.1 (closed characteristics and their parametrizations by Hamiltonian flows).
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {X Y : (x : M) → TangentSpace I x} {T : ℝ} {h : ℝ → ℝ}

/-- **Changing the time of an integral curve on a set.** Let `γ` be an integral curve of `X` on
`s`, and let `Y (γ r) = h r • X (γ r)` for `r ∈ s`. If `ψ` maps `t` into `s` and solves
`ψ' = h ∘ ψ` within `t`, then `γ ∘ ψ` is an integral curve of `Y` on `t`. -/
theorem IsMIntegralCurveOn.comp_of_hasDerivWithinAt {s t : Set ℝ} (hγ : IsMIntegralCurveOn γ X s)
    (hY : ∀ r ∈ s, Y (γ r) = h r • X (γ r)) {ψ : ℝ → ℝ} (hψs : MapsTo ψ t s)
    (hψ : ∀ r ∈ t, HasDerivWithinAt ψ (h (ψ r)) t r) : IsMIntegralCurveOn (γ ∘ ψ) Y t :=
  fun r hr ↦ by
    have hcomp := (hγ (ψ r) (hψs hr)).comp r (hψ r hr).hasFDerivWithinAt.hasMFDerivWithinAt hψs
    have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (Y ((γ ∘ ψ) r)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (X (γ (ψ r))) ∘L .toSpanSingleton ℝ (h (ψ r)) := by
      ext
      simp [hY (ψ r) (hψs hr)]
    rw [heq]
    exact hcomp

namespace IsMIntegralCurve

/-- **Changing the time of an integral curve.** Let `γ` be an integral curve of `X`, and let
`Y (γ t) = h t • X (γ t)` for every `t`. If `ψ` solves `ψ' = h ∘ ψ`, then `γ ∘ ψ` is an integral
curve of `Y`. -/
theorem comp_of_hasDerivAt (hγ : IsMIntegralCurve γ X) (hY : ∀ t, Y (γ t) = h t • X (γ t))
    {ψ : ℝ → ℝ} (hψ : ∀ s, HasDerivAt ψ (h (ψ s)) s) : IsMIntegralCurve (γ ∘ ψ) Y :=
  isMIntegralCurve_iff_isMIntegralCurveOn.2 <|
    (isMIntegralCurve_iff_isMIntegralCurveOn.1 hγ).comp_of_hasDerivWithinAt (fun t _ ↦ hY t)
      (mapsTo_univ _ _) fun s _ ↦ (hψ s).hasDerivWithinAt

/-- **Reparametrizing an integral curve along a positive multiple of the field.** Let `γ` be an
integral curve of `X`, and let `Y (γ t) = h t • X (γ t)` for a continuous function `h` with
`0 < h ≤ c`. Then `γ ∘ ψ` is an integral curve of `Y` for an order automorphism `ψ` of `ℝ` fixing
`0`. In particular `γ ∘ ψ` has the same image as `γ`, run in the same direction, and the same
limits at `±∞` (`OrderIso.tendsto_atTop`, `OrderIso.tendsto_atBot`). -/
theorem exists_orderIso_isMIntegralCurve_comp (hγ : IsMIntegralCurve γ X) (hh : Continuous h)
    (hpos : ∀ t, 0 < h t) {c : ℝ} (hc : ∀ t, h t ≤ c) (hY : ∀ t, Y (γ t) = h t • X (γ t)) :
    ∃ ψ : ℝ ≃o ℝ, ψ 0 = 0 ∧ IsMIntegralCurve (γ ∘ ψ) Y := by
  -- The inverse of the new time `θ t = ∫₀ᵗ 1 / h`, where `1 / h ≥ 1 / c > 0`.
  obtain ⟨ψ, -, -, hψθ, -, hψd⟩ := TauCeti.exists_orderIso_contDiff_inverse_intervalIntegral
    (hh.inv₀ fun t ↦ (hpos t).ne') (inv_pos.2 ((hpos 0).trans_le (hc 0)))
    (fun t ↦ inv_anti₀ (hpos t) (hc t)) 0
  exact ⟨ψ, by simpa using hψθ 0, hγ.comp_of_hasDerivAt hY fun s ↦ by simpa using hψd s⟩

/-- **Reparametrizing an integral curve on a compact interval.** Let `γ` be an integral curve of `X`
on `[a, b]`, `a < b`, and let `Y (γ t) = h t • X (γ t)` there for a continuous positive function
`h`. After a change of time `ψ` taking `0` to `a` and some `T > 0` to `b`, the curve `γ ∘ ψ` is an
integral curve of `Y` on `[0, T]`. -/
theorem _root_.IsMIntegralCurveOn.exists_isMIntegralCurveOn_comp_Icc {a b : ℝ} (hab : a < b)
    (hγ : IsMIntegralCurveOn γ X (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < h t) (hY : ∀ t ∈ Icc a b, Y (γ t) = h t • X (γ t)) :
    ∃ T > 0, ∃ ψ : ℝ → ℝ, ψ 0 = a ∧ ψ T = b ∧ IsMIntegralCurveOn (γ ∘ ψ) Y (Icc 0 T) := by
  -- The new time is `t ↦ ∫ₐᵗ 1 / h`, and `ψ` is its inverse.
  have hh' : ContinuousOn (fun t ↦ (h t)⁻¹) (Icc a b) := hh.inv₀ fun t ht ↦ (hpos t ht).ne'
  obtain ⟨ψ, -, -, hψ, hψd⟩ := TauCeti.exists_contDiff_inverse_intervalIntegral hab.le hh'
    fun t ht ↦ inv_pos.2 (hpos t ht)
  refine ⟨∫ t in a..b, (h t)⁻¹, intervalIntegral.intervalIntegral_pos_of_pos_on
    (hh'.intervalIntegrable_of_Icc hab.le)
    (fun t ht ↦ inv_pos.2 (hpos t (Ioo_subset_Icc_self ht))) hab, ψ,
    by simpa using hψ a (left_mem_Icc.2 hab.le), hψ b (right_mem_Icc.2 hab.le),
    hγ.comp_of_hasDerivWithinAt hY (fun r hr ↦ (hψd r hr).1) fun s hs ↦ ?_⟩
  obtain ⟨-, -, hd⟩ := hψd s hs
  rw [inv_inv] at hd
  exact hd.hasDerivWithinAt

/-- **Reparametrizing an integral curve along a nonvanishing multiple of the field.** Let `γ` be an
integral curve of `X`, and let `Y (γ t) = h t • X (γ t)` for a continuous nowhere vanishing
function `h` with `|h| ≤ c`. Then `γ ∘ ψ` is an integral curve of `Y` for a homeomorphism `ψ` of
`ℝ` fixing `0`. -/
theorem exists_homeomorph_isMIntegralCurve_comp_of_abs_le (hγ : IsMIntegralCurve γ X)
    (hh : Continuous h) (hh0 : ∀ t, h t ≠ 0) {c : ℝ} (hc : ∀ t, |h t| ≤ c)
    (hY : ∀ t, Y (γ t) = h t • X (γ t)) :
    ∃ ψ : ℝ ≃ₜ ℝ, ψ 0 = 0 ∧ IsMIntegralCurve (γ ∘ ψ) Y := by
  -- A continuous nonvanishing function on `ℝ` has the constant sign of its value at `0`.
  have hsign : ∀ t, SignType.sign (h t) = SignType.sign (h 0) := fun t ↦
    isPreconnected_univ.sign_eq_of_continuousOn hh.continuousOn (fun t _ ↦ hh0 t) trivial trivial
  rcases (hh0 0).lt_or_gt with hneg0 | hpos0
  · have hneg (t : ℝ) : h t < 0 := sign_eq_neg_one_iff.1 ((hsign t).trans (sign_neg hneg0))
    -- `γ` run backwards is an integral curve of `-X`, of which `Y` is the positive multiple `-h`.
    obtain ⟨φ, hφ0, hφ⟩ := (hγ.comp_mul (-1)).exists_orderIso_isMIntegralCurve_comp
      (h := fun t ↦ -h (t * -1)) (Y := Y) (hh.comp (continuous_id.mul continuous_const)).neg
      (fun t ↦ neg_pos.2 (hneg _)) (fun t ↦ (neg_le_abs _).trans (hc _)) fun t ↦ by simp [hY]
    refine ⟨φ.toHomeomorph.trans (Homeomorph.neg ℝ), by simp [hφ0], ?_⟩
    convert hφ using 1
    ext t
    simp
  · obtain ⟨φ, hφ0, hφ⟩ := hγ.exists_orderIso_isMIntegralCurve_comp hh
      (fun t ↦ sign_eq_one_iff.1 ((hsign t).trans (sign_pos hpos0)))
      (fun t ↦ (le_abs_self _).trans (hc t)) hY
    exact ⟨φ.toHomeomorph, by simpa using hφ0, hφ⟩

/-- The reparametrization for a positive factor `h`, by the time change
`Function.Periodic.exists_homeomorph_hasDerivAt_of_pos`. -/
private theorem exists_homeomorph_isMIntegralCurve_comp_of_pos (hγ : IsMIntegralCurve γ X)
    (hT : T ≠ 0) (hper : Periodic γ T) (hh : Continuous h) (hpos : ∀ t, 0 < h t)
    (hhT : Periodic h T) (hY : ∀ t, Y (γ t) = h t • X (γ t)) :
    ∃ ψ : ℝ ≃ₜ ℝ, ψ 0 = 0 ∧ ∃ T', T' ≠ 0 ∧ Periodic (γ ∘ ψ) T' ∧
      IsMIntegralCurve (γ ∘ ψ) Y := by
  -- Replacing `T` by `-T` if necessary, the common period of `γ` and `h` is positive.
  obtain ⟨T₀, hT₀, hper₀, hhT₀⟩ : ∃ T₀, 0 < T₀ ∧ Periodic γ T₀ ∧ Periodic h T₀ := by
    rcases hT.lt_or_gt with hT | hT
    exacts [⟨-T, neg_pos.2 hT, hper.neg, hhT.neg⟩, ⟨T, hT, hper, hhT⟩]
  obtain ⟨ψ, hψ0, ⟨T', hT', hψT'⟩, hψd⟩ := hhT₀.exists_homeomorph_hasDerivAt_of_pos hT₀ hh hpos
  exact ⟨ψ, hψ0, T', hT', fun s ↦ by simp only [comp_apply, hψT', hper₀ (ψ s)],
    hγ.comp_of_hasDerivAt hY hψd⟩

/-- **Reparametrizing a periodic integral curve.** Let `γ` be an integral curve of `X` of nonzero
period `T`, and let `Y (γ t) = h t • X (γ t)` for a continuous, `T`-periodic, nowhere vanishing
function `h`. Then, for a homeomorphism `ψ` of `ℝ` fixing `0`, the curve `γ ∘ ψ` is a periodic
integral curve of `Y`, of nonzero period. -/
theorem exists_homeomorph_isMIntegralCurve_comp_of_periodic
    (hγ : IsMIntegralCurve γ X) (hT : T ≠ 0) (hper : Periodic γ T) (hh : Continuous h)
    (hh0 : ∀ t, h t ≠ 0) (hhT : Periodic h T) (hY : ∀ t, Y (γ t) = h t • X (γ t)) :
    ∃ ψ : ℝ ≃ₜ ℝ, ψ 0 = 0 ∧ ∃ T', T' ≠ 0 ∧ Periodic (γ ∘ ψ) T' ∧
      IsMIntegralCurve (γ ∘ ψ) Y := by
  -- A continuous nonvanishing function on `ℝ` is everywhere negative or everywhere positive.
  rcases isPreconnected_univ.forall_lt_or_forall_lt (g := fun _ ↦ (0 : ℝ)) hh.continuousOn
    continuousOn_const fun t _ ↦ hh0 t with hneg | hpos
  swap
  · exact exists_homeomorph_isMIntegralCurve_comp_of_pos hγ hT hper hh (fun t ↦ hpos t trivial)
      hhT hY
  replace hneg (t : ℝ) : h t < 0 := hneg t trivial
  -- For a negative factor, reparametrize along `-Y` with the factor `-h`, then reverse time.
  obtain ⟨ψ, hψ0, T', hT', hper', hψ⟩ :=
    exists_homeomorph_isMIntegralCurve_comp_of_pos (Y := fun x ↦ -Y x) hγ hT hper hh.neg
      (fun t ↦ neg_pos.2 (hneg t)) (fun t ↦ by simp [hhT t])
      fun t ↦ by rw [hY, Pi.neg_apply, neg_smul]
  refine ⟨(Homeomorph.neg ℝ).trans ψ, by simp [hψ0], T', hT', fun s ↦ ?_, ?_⟩
  · have := hper'.sub_eq (-s)
    simp only [comp_apply, Homeomorph.trans_apply, Homeomorph.coe_neg, neg_add,
      ← sub_eq_add_neg] at this ⊢
    exact this
  · have hrev := (isMIntegralCurve_comp_mul_ne_zero (γ := γ ∘ ψ) (v := fun x ↦ -Y x)
      (neg_ne_zero.2 one_ne_zero)).2 hψ
    have hYY : ((-1 : ℝ) • fun x ↦ -Y x) = Y := by
      funext x
      simp
    rw [hYY] at hrev
    convert hrev using 1
    funext s
    simp

/-- **Reparametrizing a periodic integral curve along a proportional field.** Let `γ` be an
integral curve of `X` of nonzero period `T`, along which `X` does not vanish and both `X` and `Y`
are continuous. If `Y (γ t)` is a nonzero multiple of `X (γ t)` for every `t`, then, for a
homeomorphism `ψ` of `ℝ` fixing `0`, the curve `γ ∘ ψ` is a periodic integral curve of `Y`, of
nonzero period. -/
theorem exists_homeomorph_isMIntegralCurve_comp [IsManifold I 1 M] (hγ : IsMIntegralCurve γ X)
    (hT : T ≠ 0) (hper : Periodic γ T) (hX : ∀ t, ContinuousAt (T% X) (γ t))
    (hY : ∀ t, ContinuousAt (T% Y) (γ t)) (hX0 : ∀ t, X (γ t) ≠ 0)
    (hYX : ∀ t, ∃ a : ℝ, a ≠ 0 ∧ Y (γ t) = a • X (γ t)) :
    ∃ ψ : ℝ ≃ₜ ℝ, ψ 0 = 0 ∧ ∃ T', T' ≠ 0 ∧ Periodic (γ ∘ ψ) T' ∧
      IsMIntegralCurve (γ ∘ ψ) Y := by
  choose a ha0 ha using hYX
  have hcont : Continuous a := continuous_iff_continuousAt.2 fun t ↦
    TauCeti.VectorBundle.continuousAt_of_eventually_eq_smul (φ := fun t ↦ T% X (γ t))
      (ψ := fun t ↦ T% Y (γ t)) ((hX t).comp hγ.continuous.continuousAt)
      ((hY t).comp hγ.continuous.continuousAt) (Filter.Eventually.of_forall fun s ↦ by
        simp only [TotalSpace.mk', ha s]) (hX0 t)
  -- The factor is determined by `X (γ t) ≠ 0`, so it inherits the period of `γ`.
  have haT : Periodic a T := fun t ↦ smul_left_injective ℝ (hX0 t) <| by
    have h1 := ha (t + T)
    rw [hper t] at h1
    exact h1.symm.trans (ha t)
  exact hγ.exists_homeomorph_isMIntegralCurve_comp_of_periodic hT hper hcont ha0 haT ha

end IsMIntegralCurve
