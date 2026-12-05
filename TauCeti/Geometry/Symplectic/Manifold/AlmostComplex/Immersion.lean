/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# Pulling back compatible two-forms along pseudoholomorphic immersions

Let `u : M → N` be a smooth map that is pseudoholomorphic from an almost complex structure `j` on
`M` to an almost complex structure `J` on `N`, so that its differential commutes with them,
`du (j v) = J (du v)`. Then the pullback `u^* σ` of a two-form `σ` on `N`:

* is invariant under `j` when `σ` is invariant under `J`
  (`TauCeti.SmoothTwoForm.Invariant.mpullback`), since `σ(du (j v), du (j w)) = σ(J du v, J du w)`;
* tames `j` when `σ` tames `J` and the differential of `u` is injective everywhere
  (`TauCeti.SmoothTwoForm.Tames.mpullback`), since `σ(du v, du (j v)) = σ(du v, J du v)` is positive
  for `du v ≠ 0`;
* is therefore compatible with `j` when `σ` is compatible with `J` and `u` is an immersion
  (`TauCeti.SmoothTwoForm.Compatible.mpullback`).

For the inclusion of a complex submanifold of a Kähler manifold this is the classical fact that
the restriction of a Kähler form is a Kähler form. Pullback along diffeomorphisms, which also
moves the almost complex structure, is `TauCeti.SmoothTwoForm.Compatible.pullback`. Injectivity of
the differential cannot be dropped from the taming statement: a constant map is pseudoholomorphic,
and pulls every form back to `0`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0,
  Section 7 (complex submanifolds of Kähler manifolds are Kähler).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {σ : SmoothTwoForm I' N} {j : SmoothAlmostComplexStructure I M}
  {J : SmoothAlmostComplexStructure I' N} {u : M → N}

/-- **Invariance pulls back along pseudoholomorphic maps.** If `σ` is invariant under `J` and `u`
is pseudoholomorphic from `j` to `J`, then `u^* σ` is invariant under `j`. -/
theorem Invariant.mpullback (hσ : σ.Invariant J) (hu : ContMDiff I I' ∞ u)
    (hj : IsPseudoholomorphic j J u) : SmoothTwoForm.Invariant (SmoothForm.mpullback u hu σ) j := by
  rw [invariant_iff]
  intro x v w
  simp only [SmoothForm.eval₂_mpullback, (hj.isPseudoholomorphicAt x).mfderiv_apply_commute]
  exact invariant_iff.1 hσ (u x) _ _

/-- **Tameness pulls back along pseudoholomorphic immersions.** If `σ` tames `J` and `u` is
pseudoholomorphic from `j` to `J` with injective differential at every point, then `u^* σ` tames
`j`. -/
theorem Tames.mpullback (hσ : σ.Tames J) (hu : ContMDiff I I' ∞ u)
    (hj : IsPseudoholomorphic j J u) (hinj : ∀ x, Function.Injective (mfderiv I I' u x)) :
    SmoothTwoForm.Tames (SmoothForm.mpullback u hu σ) j := by
  rw [tames_iff]
  intro x v hv
  rw [SmoothForm.eval₂_mpullback, (hj.isPseudoholomorphicAt x).mfderiv_apply_commute]
  exact tames_iff.1 hσ (u x) _ fun h ↦ hv (hinj x (h.trans (map_zero _).symm))

/-- **Compatibility pulls back along pseudoholomorphic immersions.** If `σ` is compatible with `J`
and `u` is pseudoholomorphic from `j` to `J` with injective differential at every point, then
`u^* σ` is compatible with `j`. For the inclusion of a complex submanifold, the restriction of a
Kähler form is a Kähler form. -/
theorem Compatible.mpullback (hσ : σ.Compatible J) (hu : ContMDiff I I' ∞ u)
    (hj : IsPseudoholomorphic j J u) (hinj : ∀ x, Function.Injective (mfderiv I I' u x)) :
    SmoothTwoForm.Compatible (SmoothForm.mpullback u hu σ) j :=
  ⟨hσ.invariant.mpullback hu hj, hσ.tames.mpullback hu hj hinj⟩

end TauCeti.SmoothTwoForm
