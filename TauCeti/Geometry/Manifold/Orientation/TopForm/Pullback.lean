/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Orientation.TopForm
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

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
point pulls the volume form `ωⁿ / n!` back to a positive multiple of itself everywhere
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_wedgePow_mpullback_eq_smul`).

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
  -- The derivative of `Φ` at `x` is an isomorphism, so `Φ^* φ'` does not vanish at `x`.
  obtain ⟨e, he, -⟩ := (isOrientationPreservingAt_iff o o' Φ x).1 (hpres x)
  have hne : mpullback I I' Φ φ' x ≠ 0 := by
    have hpb : mpullback I I' Φ φ' x = (φ' (Φ x)).compContinuousLinearMap
        (e : TangentSpace I x →L[ℝ] TangentSpace I' (Φ x)) := by
      ext v
      rw [mpullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, he]
      simp only [Function.comp_def]
    have h := (EmbeddingLike.map_ne_zero_iff
      (f := e.symm.continuousAlternatingMapCongrLeft (ι := Fin k) (F := ℝ))).2 (h0' (Φ x))
    rwa [ContinuousLinearEquiv.continuousAlternatingMapCongrLeft_apply,
      ContinuousLinearEquiv.symm_symm, ← hpb] at h
  -- Hence it is a nonzero multiple of the top form `φ x`.
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ℝ) (φ x) (h0 x)).1
    (Module.finBasisOfFinrankEq ℝ E hk).finrank_continuousAlternatingMap_eq_one
    (mpullback I I' Φ φ' x)
  replace hc := hc.symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hne (hc.trans (zero_smul ℝ (φ x)))
  refine ⟨c, hc0.lt_or_gt.resolve_left fun hneg ↦ ?_, hc⟩
  exact not_isOrientationPreservingAt_and_isOrientationReversingAt o o' Φ x
    ⟨hpres x, isOrientationReversingAt_ofTopForm_of_mpullback_eq_smul hk hk' hφ h0 hφ' h0' hneg hc⟩

end Diffeomorph
