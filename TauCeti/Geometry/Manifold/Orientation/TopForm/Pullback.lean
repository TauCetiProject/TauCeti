/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Orientation.TopForm

/-!
# Pulling back top forms along diffeomorphisms of connected manifolds

Let `Φ : M → M'` be a diffeomorphism and `φ`, `φ'` nowhere-vanishing continuous top forms on `M`
and `M'`. At each point `x` the pullback `Φ^* φ'` is again a nonzero top form, so it is a nonzero
multiple `c x • φ x` of `φ` there. The sign of `c x` says whether `Φ` preserves or reverses the
orientations defined by `φ` and `φ'` at `x`
(`TauCeti.Manifold.Orientation.isOrientationPreservingAt_ofTopForm_of_mpullback_eq_smul`), and on a
connected manifold a diffeomorphism does one of the two everywhere
(`Diffeomorph.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt`). Hence, if
`M` is connected and `Φ^* φ'` is a positive multiple of `φ` at one point, it is a positive multiple
of `φ` at every point (`Diffeomorph.exists_pos_mpullback_eq_smul`).

This is the form in which orientation preservation is used for differential forms: for instance a
diffeomorphism of a connected symplectic manifold `(X, ω)` that pulls `ω` back to itself at one
point pulls the volume form `ωⁿ / n!` back to a positive multiple of itself everywhere.

## Main results

* `Diffeomorph.exists_pos_mpullback_eq_smul`: on a connected manifold, a diffeomorphism pulling a
  nowhere-vanishing top form back to a positive multiple of another one at a single point does so
  at every point.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Proposition 15.13 (orientation-preserving local diffeomorphisms of connected manifolds) and
  Proposition 15.5 (orientations and nonvanishing top forms).
-/

public section

open TauCeti TauCeti.Manifold.Orientation
open scoped ContDiff Manifold

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {n : ℕ∞ω} {k : ℕ}

/-- **A diffeomorphism of a connected manifold pulls top forms back with a constant sign.** Let
`φ` and `φ'` be nowhere-vanishing continuous top forms on `M` and `M'`, and `Φ : M → M'` a `C^n`
diffeomorphism, `n ≠ 0`, of a preconnected manifold `M`. If `Φ^* φ'` is a positive multiple of
`φ` at one point, then it is a positive multiple of `φ` at every point. -/
theorem exists_pos_mpullback_eq_smul [PreconnectedSpace M] (Φ : M ≃ₘ^n⟮I, I'⟯ M') (hn : n ≠ 0)
    (hk : Module.finrank ℝ E = k) (hk' : Module.finrank ℝ E' = k) {φ : RoughForm I M ℝ k}
    (hφ : IsSmoothForm I 0 φ) (h0 : ∀ x, φ x ≠ 0) {φ' : RoughForm I' M' ℝ k}
    (hφ' : IsSmoothForm I' 0 φ') (h0' : ∀ x, φ' x ≠ 0) {x₀ : M} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hx₀ : mpullback I I' Φ φ' x₀ = c₀ • φ x₀) (x : M) :
    ∃ c : ℝ, 0 < c ∧ mpullback I I' Φ φ' x = c • φ x := by
  set o := ofTopForm hk φ hφ h0
  set o' := ofTopForm hk' φ' hφ' h0'
  -- `Φ` preserves the orientations of `φ` and `φ'` at `x₀`, hence everywhere.
  have hpres : ∀ y, IsOrientationPreservingAt o o' Φ y :=
    (Φ.forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt hn o o').resolve_right
      fun hrev ↦ not_isOrientationPreservingAt_and_isOrientationReversingAt o o' Φ x₀
        ⟨isOrientationPreservingAt_ofTopForm_of_mpullback_eq_smul hk hk' hφ h0 hφ' h0' hc₀ hx₀,
          hrev x₀⟩
  -- At `x`, the top form `Φ^* φ'` is the multiple `c • φ x` read off a basis `b`.
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hk
  have hb : φ x b ≠ 0 := ((φ x).map_basis_ne_zero_iff b).mpr (h0 x)
  set c : ℝ := mpullback I I' Φ φ' x b / φ x b
  have hc : mpullback I I' Φ φ' x = c • φ x := by
    ext v
    rw [ContinuousAlternatingMap.apply_eq_det_mul _ b v, _root_.smul_apply,
      smul_eq_mul, ContinuousAlternatingMap.apply_eq_det_mul (φ x) b v, mul_left_comm,
      div_mul_cancel₀ _ hb]
  -- The derivative of `Φ` carries `b` to a basis, on which `φ'` does not vanish.
  have hc0 : c ≠ 0 := by
    obtain ⟨e, he, -⟩ := (isOrientationPreservingAt_iff o o' Φ x).1 (hpres x)
    refine div_ne_zero ?_ hb
    have hmap : (fun i ↦ mfderiv I I' Φ x (b i)) = b.map e.toLinearEquiv := by
      ext i
      rw [Module.Basis.map_apply, ← he, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv]
    rw [mpullback_apply, hmap]
    exact ((φ' (Φ x)).map_basis_ne_zero_iff _).mpr (h0' (Φ x))
  refine ⟨c, hc0.lt_or_gt.resolve_left fun hneg ↦ ?_, hc⟩
  exact not_isOrientationPreservingAt_and_isOrientationReversingAt o o' Φ x
    ⟨hpres x, isOrientationReversingAt_ofTopForm_of_mpullback_eq_smul hk hk' hφ h0 hφ' h0' hneg hc⟩

end Diffeomorph
