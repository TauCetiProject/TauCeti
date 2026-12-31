/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Continuous.RegularValue
public import TauCeti.Geometry.Manifold.Morse.Examples.Circle.PseudoGradient
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
public import TauCeti.Geometry.Manifold.Orientation.AddCircle

/-!
# The double cover of the circle as a Morse–Smale map of degree two

On the circle `S¹ = ℝ ⧸ 2πℤ`, let `φ_c` be the double cover `x ↦ 2 • x + c`
(`TauCeti.circleDoubleCover c`). This file proves two facts that are needed to apply the degree
formula `φ_* φ_! = deg(φ) · Id` of DG Morse homology to `φ_c`:

* **The mapping degree is `2`.** For every orientation `o` of the circle, used on both sides,
  `deg(φ_c) = 2` (`TauCeti.continuousDegree_circleDoubleCover`). The point `c` is a regular value
  whose fibre is `{0, π}`, and `φ_c` has derivative `2` everywhere, so it preserves `o` at both
  points.
* **`φ_c` is Morse–Smale for the height function on both sides.** Let `X₀` and `X₁` be
  pseudo-gradients adapted to the height function `circleCos`, with its maximum at `0` and its
  minimum at `π`. When `c ≠ 0`, `φ_c` is a Morse–Smale map for `(X₀, X₁)`
  (`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_circleDoubleCover`). When `c ≠ π`, it is one
  for `(-X₀, -X₁)` (`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_neg_circleDoubleCover`).

  Both conditions hold for `c = π / 2`. Without a rotation, `φ_0` sends the minimum `π` of the
  source to the maximum `0` of the target. There the unstable manifold `{π}` and the stable
  manifold `{0}` are points, and the condition fails.

The proof of the Morse–Smale condition reads off the four stable and unstable manifolds of the
height function. Away from the minimum, `W^u(0)` is open. Its image under `φ_c`, whose derivative is
invertible, then spans the tangent line. At the minimum, `W^u(π) = {π}` is sent to `c`. This point
lies in the open stable manifold `W^s(π) = S¹ ∖ {0}`, and not in `W^s(0) = {0}`. For `(-X₀, -X₁)`
the roles of stable and unstable manifolds are exchanged
(`TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_stableSet_neg`).

## Main results

* `TauCeti.circleDoubleCover`: the double cover `x ↦ 2 • x + c`.
* `TauCeti.continuousDegree_circleDoubleCover`: it has mapping degree `2`.
* `TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_circleDoubleCover` and
  `TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_neg_circleDoubleCover`: it is Morse–Smale for
  the height function on both sides, and for the negated pseudo-gradients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the degree of a map between oriented manifolds).
-/

public section

open Set Real
open scoped Manifold

namespace TauCeti

local instance morseExamplesCircleDoubleCoverTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The **double cover** `x ↦ 2 • x + c` of the circle `ℝ ⧸ 2πℤ`, the doubling map followed by the
rotation by `c`. -/
@[expose] noncomputable def circleDoubleCover (c : AddCircle (2 * π)) :
    C(AddCircle (2 * π), AddCircle (2 * π)) :=
  ⟨fun x ↦ (2 : ℤ) • x + c, (continuous_zsmul 2).add continuous_const⟩

@[simp]
theorem circleDoubleCover_apply (c x : AddCircle (2 * π)) :
    circleDoubleCover c x = (2 : ℤ) • x + c :=
  rfl

/-- The double cover has derivative `2` at every point. -/
theorem mfderiv_circleDoubleCover (c x : AddCircle (2 * π)) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (circleDoubleCover c) x = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- The double cover lifts `u ↦ 2 u + s` on `ℝ`.
  refine (AddCircle.hasMFDerivAt_of_comp_coe_eq (f := fun u : ℝ ↦ (2 : ℝ) • u + s) ?_
    (((hasFDerivAt_id t).const_smul (2 : ℝ)).add_const s)).mfderiv
  funext u
  simp only [Function.comp_apply, circleDoubleCover_apply, two_smul]
  rfl

/-- The derivative of the double cover is surjective at every point. -/
theorem surjective_mfderiv_circleDoubleCover (c x : AddCircle (2 * π)) :
    Function.Surjective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (circleDoubleCover c) x) := by
  rw [mfderiv_circleDoubleCover]
  intro v
  refine ⟨(2 : ℝ)⁻¹ • v, ?_⟩
  change (2 : ℝ) • ((2 : ℝ)⁻¹ • v) = v
  rw [smul_smul]
  norm_num

/-- The fibre of the double cover over `c` is `{0, π}`. -/
theorem circleDoubleCover_eq_iff {c x : AddCircle (2 * π)} :
    circleDoubleCover c x = c ↔ x = 0 ∨ x = (π : ℝ) := by
  rw [circleDoubleCover_apply, add_eq_right]
  exact Real.Angle.two_zsmul_eq_zero_iff

/-- The double cover preserves every orientation of the circle, used on both sides, at every
point. -/
theorem orientationSign_circleDoubleCover
    (o : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin 1))
    (c x : AddCircle (2 * π)) :
    Manifold.Orientation.orientationSign o o (circleDoubleCover c) x = 1 := by
  have h : Manifold.Orientation.orientationSign (AddCircle.orientation (2 * π))
      (AddCircle.orientation (2 * π)) (circleDoubleCover c) x = 1 :=
    Manifold.Orientation.orientationSign_of_isOrientationPreservingAt
      (AddCircle.isOrientationPreservingAt_of_mfderiv_eq_smul two_pos
        (mfderiv_circleDoubleCover c x))
  rcases o.eq_or_eq_neg (AddCircle.orientation (2 * π)) with rfl | rfl
  · exact h
  · rw [Manifold.Orientation.orientationSign_neg_left,
      Manifold.Orientation.orientationSign_neg_right, neg_neg, h]

/-- **The double cover of the circle has mapping degree `2`**, for every orientation `o` of the
circle used on both sides. The point `c` is a regular value with the two preimages `0` and `π`, at
both of which the double cover preserves `o`. -/
theorem continuousDegree_circleDoubleCover
    (o : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin 1)) (c : AddCircle (2 * π)) :
    continuousDegree o o (circleDoubleCover c) = 2 := by
  classical
  rw [continuousDegree_eq_degreeAtRegularValue_of_isRegularValue o o (y := c)
      (isRegularValue_iff.2 fun x _ ↦
        isRegularPoint_iff.2 (surjective_mfderiv_circleDoubleCover c x)),
    degreeAtRegularValue_eq_sum (s := {0, ((π : ℝ) : AddCircle (2 * π))})
      fun x ↦ by simp [circleDoubleCover_eq_iff, -circleDoubleCover_apply]]
  rw [Finset.sum_eq_card_nsmul fun x _ ↦ orientationSign_circleDoubleCover o c x]
  have h0 : (0 : AddCircle (2 * π)) ≠ ((π : ℝ) : AddCircle (2 * π)) := Real.Angle.pi_ne_zero.symm
  simp [Finset.card_insert_of_notMem, h0]

namespace IsAdaptedPseudoGradient

variable {X₀ X₁ : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ}
  (hX₀ : IsAdaptedPseudoGradient circleCos X₀) (hX₁ : IsAdaptedPseudoGradient circleCos X₁)

/-- The image under the derivative of the double cover of a subspace spanning the tangent line
spans the tangent line. -/
private theorem map_mfderiv_circleDoubleCover_eq_top (c x : AddCircle (2 * π))
    {L : Submodule ℝ (TangentSpace 𝓘(ℝ) x)} (hL : L = ⊤) :
    L.map (mfderiv 𝓘(ℝ) 𝓘(ℝ) (circleDoubleCover c) x).toLinearMap = ⊤ := by
  subst hL
  exact (Submodule.map_top _).trans
    (LinearMap.range_eq_top_of_surjective _ (surjective_mfderiv_circleDoubleCover c x))

include hX₀ hX₁ in
/-- **The double cover is Morse–Smale for the height function.** For pseudo-gradients `X₀` and `X₁`
adapted to the height function `circleCos` of the circle, the double cover `x ↦ 2 • x + c` is a
Morse–Smale map for `(X₀, X₁)` when `c ≠ 0`: it does not send the minimum `π`, whose unstable
manifold is a point, to the maximum `0`, whose stable manifold is a point. -/
theorem isMorseSmaleMap_circleDoubleCover {c : AddCircle (2 * π)} (hc : c ≠ 0) :
    IsMorseSmaleMap hX₀ hX₁ (circleDoubleCover c) := by
  rw [isMorseSmaleMap_iff]
  rintro a b y ⟨hya, hyb⟩
  rcases mfderiv_circleCos_eq_zero_iff.1 (hX₀.mfderiv_eq_zero_of_mem_unstableSet hya)
    with rfl | rfl
  · -- Away from the minimum the unstable manifold of the maximum is open.
    have hyπ : y ≠ ((π : ℝ) : AddCircle (2 * π)) := by
      simpa [hX₀.unstableSet_circleCos_zero] using hya
    exact top_unique (le_sup_of_le_left (map_mfderiv_circleDoubleCover_eq_top c y
      (hX₀.span_mtangentConeAt_unstableSet_circleCos_eq_top hya hyπ)).ge)
  · -- The minimum goes to `c`, which lies in the open stable manifold of the minimum.
    rw [hX₀.unstableSet_circleCos_pi, mem_singleton_iff] at hya
    subst hya
    have hφ : circleDoubleCover c ((π : ℝ) : AddCircle (2 * π)) = c :=
      circleDoubleCover_eq_iff.2 (.inr rfl)
    rw [mem_preimage, hφ] at hyb
    rcases mfderiv_circleCos_eq_zero_iff.1 (hX₁.mfderiv_eq_zero_of_mem_stableSet hyb)
      with rfl | rfl
    · rw [hX₁.stableSet_circleCos_zero, mem_singleton_iff] at hyb
      exact absurd hyb hc
    · have hmem : hX₁.flow.stableSet ((π : ℝ) : AddCircle (2 * π)) ∈
          nhds (circleDoubleCover c ((π : ℝ) : AddCircle (2 * π))) := by
        rw [hφ, hX₁.stableSet_circleCos_pi]
        exact isOpen_compl_singleton.mem_nhds hc
      exact top_unique (le_sup_of_le_right (span_mtangentConeAt_eq_top_of_mem_nhds hmem).ge)

include hX₀ hX₁ in
/-- **The double cover is Morse–Smale for the negated pseudo-gradients.** For pseudo-gradients
`X₀` and `X₁` adapted to the height function `circleCos` of the circle, the double cover
`x ↦ 2 • x + c` is a Morse–Smale map for `(-X₀, -X₁)` when `c ≠ π`: it does not send the maximum
`0`, whose stable manifold for `X₀` is a point, to the minimum `π`, whose unstable manifold for `X₁`
is a point. -/
theorem isMorseSmaleMap_neg_circleDoubleCover {c : AddCircle (2 * π)}
    (hc : c ≠ ((π : ℝ) : AddCircle (2 * π))) :
    IsMorseSmaleMap (hX₀.neg isMorse_circleCos) (hX₁.neg isMorse_circleCos)
      (circleDoubleCover c) := by
  rw [isMorseSmaleMap_iff]
  rintro a b y ⟨hya, hyb⟩
  rw [← hX₀.stableSet_eq_unstableSet_neg isMorse_circleCos] at hya ⊢
  rw [mem_preimage, ← hX₁.unstableSet_eq_stableSet_neg isMorse_circleCos] at hyb
  rw [← hX₁.unstableSet_eq_stableSet_neg isMorse_circleCos]
  rcases mfderiv_circleCos_eq_zero_iff.1 (hX₀.mfderiv_eq_zero_of_mem_stableSet hya)
    with rfl | rfl
  · -- The maximum goes to `c`, which lies in the open unstable manifold of the maximum.
    rw [hX₀.stableSet_circleCos_zero, mem_singleton_iff] at hya
    subst hya
    have hφ : circleDoubleCover c 0 = c := circleDoubleCover_eq_iff.2 (.inl rfl)
    rw [hφ] at hyb
    rcases mfderiv_circleCos_eq_zero_iff.1 (hX₁.mfderiv_eq_zero_of_mem_unstableSet hyb)
      with rfl | rfl
    · have hmem : hX₁.flow.unstableSet 0 ∈ nhds (circleDoubleCover c 0) := by
        rw [hφ, hX₁.unstableSet_circleCos_zero]
        exact isOpen_compl_singleton.mem_nhds hc
      exact top_unique (le_sup_of_le_right (span_mtangentConeAt_eq_top_of_mem_nhds hmem).ge)
    · rw [hX₁.unstableSet_circleCos_pi, mem_singleton_iff] at hyb
      exact absurd hyb hc
  · -- Away from the maximum the stable manifold of the minimum is open.
    have hmem : hX₀.flow.stableSet ((π : ℝ) : AddCircle (2 * π)) ∈ nhds y := by
      rw [hX₀.stableSet_circleCos_pi] at hya ⊢
      exact isOpen_compl_singleton.mem_nhds hya
    exact top_unique (le_sup_of_le_left (map_mfderiv_circleDoubleCover_eq_top c y
      (span_mtangentConeAt_eq_top_of_mem_nhds hmem)).ge)

end IsAdaptedPseudoGradient

end TauCeti
