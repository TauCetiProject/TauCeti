/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# `C^n` left inverses of immersions

Let `a : A → V` be a `C^n` map, `n ≥ 1`, with `A` complete, whose derivative `Da(x₀)` at a point
`x₀` has a continuous left inverse `π`. If `V` is finite-dimensional, it is enough that `Da(x₀)` is
injective. Then `a` has a `C^n` left inverse near `x₀`, defined on an open subset of `V`. Indeed,
the map `π ∘ a` has derivative close to the identity near `x₀`, so the inverse function theorem
inverts it, and `(π ∘ a)⁻¹ ∘ π` is a left inverse of `a`.

* `ContDiffOn.exists_contDiffOn_leftInvOn`: on an open convex set `s` on which
  `‖π ∘ Da - id‖ ≤ c < 1`, the map `a` has a `C^n` left inverse on an open set containing `a '' s`.
* `TauCeti.exists_ball_forall_exists_contDiffOn_leftInvOn`: if `Da(x₀)` is injective and `V` is
  finite-dimensional, then all `C^n` maps which are `C¹`-close to `a` near `x₀` have `C^n` left
  inverses on one ball around `x₀`, which does not depend on the map.
-/

public section

open Filter Function Metric Set
open scoped NNReal Topology

variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {n : WithTop ℕ∞} {a : A → V}

/-- **A `C^n` left inverse from a nearly invertible derivative.** Let `a` be `C^n` on an open convex
set `s`, and let `π : V →L[ℝ] A` be such that `π ∘ Da(x)` is within `c < 1` of the identity for
all `x ∈ s`. Then `a` has a left inverse on `s` which is `C^n` on an open set containing `a '' s`
and maps it into `s`. The bound on `π ∘ Da` makes `a` differentiable on `s`, even for `n = 0`. -/
theorem ContDiffOn.exists_contDiffOn_leftInvOn [CompleteSpace A] {s : Set A}
    (ha : ContDiffOn ℝ n a s) (hs : IsOpen s) (hsc : Convex ℝ s) (π : V →L[ℝ] A)
    {c : ℝ≥0} (hc : c < 1) (hπ : ∀ x ∈ s, ‖π.comp (fderiv ℝ a x) - .id ℝ A‖ ≤ c) :
    ∃ (R : Set V) (r : V → A), IsOpen R ∧ MapsTo a s R ∧ MapsTo r R s ∧ LeftInvOn r a s ∧
      ContDiffOn ℝ n r R := by
  -- Where `a` is not differentiable, `π ∘ Da = 0` is at distance `1 > c` from the identity.
  have hda (x) (hx : x ∈ s) : DifferentiableAt ℝ a x := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact differentiable_of_subsingleton x
    by_contra h
    have h1 := hπ x hx
    rw [fderiv_zero_of_not_differentiableAt h, ContinuousLinearMap.comp_zero, zero_sub, norm_neg,
      ContinuousLinearMap.norm_id] at h1
    exact (not_le.2 (by exact_mod_cast hc)) h1
  have hd (x) (hx : x ∈ s) : HasFDerivAt (π ∘ a) (π.comp (fderiv ℝ a x)) x :=
    π.hasFDerivAt.comp x (hda x hx).hasFDerivAt
  -- `π ∘ a` approximates the identity on `s`, so it is inverted by the inverse function theorem.
  have happ : ApproximatesLinearOn (π ∘ a)
      ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) s c :=
    hsc.approximatesLinearOn_of_nnnorm_fderiv_sub_le (fun x hx ↦ (hd x hx).differentiableAt)
      fun x hx ↦ by
        rw [(hd x hx).fderiv, ← NNReal.coe_le_coe]
        simpa using hπ x hx
  have hc' : Subsingleton A ∨ c < ‖((ContinuousLinearEquiv.refl ℝ A).symm : A →L[ℝ] A)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial A with h | h
    · exact .inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ A).symm : A →L[ℝ] A)‖₊ = 1 := by
        ext; simp
      rwa [this, inv_one]
  let E := happ.toOpenPartialHomeomorph (π ∘ a) s hc' hs
  have hE : ContDiffOn ℝ n E.symm E.target :=
    happ.contDiffOn_toOpenPartialHomeomorph_symm hc' hs (π.contDiff.comp_contDiffOn ha)
  exact ⟨π ⁻¹' E.target, E.symm ∘ π, E.open_target.preimage π.continuous,
    fun x hx ↦ E.map_source hx, fun v hv ↦ E.map_target hv, fun x hx ↦ E.left_inv hx,
    hE.comp π.contDiff.contDiffOn fun _ h ↦ h⟩

namespace TauCeti

/-- **`C^n` left inverses of all maps `C¹`-close to an immersion.** Let `a : A → V`, with `V`
finite-dimensional, be continuous and have continuous derivative at `x₀`, where its derivative is
injective, and let `N` and `T` be neighbourhoods of `x₀` and `a x₀`. Then there are a ball around
`x₀` inside `N` and `η > 0` such that every map `a'` which is `C^n` on the ball and
`η`-close to `a` there, in value and in first derivative, maps the ball into `T` and has a left
inverse on the ball which is `C^n` on an open set containing the image of the ball. -/
theorem exists_ball_forall_exists_contDiffOn_leftInvOn [FiniteDimensional ℝ V] {x₀ : A}
    {N : Set A} {T : Set V} (hN : N ∈ 𝓝 x₀) (ha : ContinuousAt a x₀)
    (ha' : ContinuousAt (fderiv ℝ a) x₀) (hT : T ∈ 𝓝 (a x₀))
    (hai : Injective (fderiv ℝ a x₀)) :
    ∃ δ > 0, ∃ η > 0, ball x₀ δ ⊆ N ∧ ∀ a' : A → V, ContDiffOn ℝ n a' (ball x₀ δ) →
      (∀ x ∈ ball x₀ δ, ‖a' x - a x‖ ≤ η ∧ ‖fderiv ℝ a' x - fderiv ℝ a x‖ ≤ η) →
      MapsTo a' (ball x₀ δ) T ∧ ∃ (R : Set V) (r : V → A), IsOpen R ∧ MapsTo a' (ball x₀ δ) R ∧
        MapsTo r R (ball x₀ δ) ∧ LeftInvOn r a' (ball x₀ δ) ∧ ContDiffOn ℝ n r R := by
  have : FiniteDimensional ℝ A := .of_injective (fderiv ℝ a x₀).toLinearMap hai
  have := FiniteDimensional.completeSpace ℝ A
  obtain ⟨π, hπ⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hai
  obtain ⟨d, hd, hdT⟩ := Metric.mem_nhds_iff.1 hT
  have hc : 0 < (4 * (‖π‖ + 1))⁻¹ := by positivity
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (inter_mem
    (ha (ball_mem_nhds _ (half_pos hd))) (ha' (ball_mem_nhds _ hc))))
  refine ⟨δ, hδ, min (d / 2) (4 * (‖π‖ + 1))⁻¹, lt_min (half_pos hd) hc,
    fun x hx ↦ (hδN hx).1, fun a' ha'D hclose ↦ ⟨fun x hx ↦ hdT ?_,
    ha'D.exists_contDiffOn_leftInvOn isOpen_ball (convex_ball x₀ δ) π
      (c := 1 / 2) (NNReal.half_lt_self one_ne_zero) fun x hx ↦ ?_⟩⟩
  · -- `a'` stays within `d` of `a x₀` on the ball.
    have h1 := (hclose x hx).1.trans (min_le_left _ _)
    have h2 : ‖a x - a x₀‖ < d / 2 := by simpa [dist_eq_norm] using (hδN hx).2.1
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (a' x) (a x) (a x₀)]
  · -- `π ∘ Da'` stays within `1 / 2` of the identity on the ball.
    have h1 := (hclose x hx).2.trans (min_le_right _ _)
    have h2 : ‖fderiv ℝ a x - fderiv ℝ a x₀‖ < (4 * (‖π‖ + 1))⁻¹ := by
      simpa [dist_eq_norm] using (hδN hx).2.2
    have h3 : π.comp (fderiv ℝ a' x) - .id ℝ A = π.comp (fderiv ℝ a' x - fderiv ℝ a x₀) := by
      ext t; simp [hπ t]
    rw [h3]
    calc _ ≤ ‖π‖ * ‖fderiv ℝ a' x - fderiv ℝ a x₀‖ := π.opNorm_comp_le _
      _ ≤ (‖π‖ + 1) * (2 * (4 * (‖π‖ + 1))⁻¹) := by
          gcongr
          · linarith
          · linarith [norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ a' x) (fderiv ℝ a x)
              (fderiv ℝ a x₀)]
      _ = ((1 / 2 : ℝ≥0) : ℝ) := by push_cast; field_simp; norm_num

end TauCeti
