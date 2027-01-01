/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Symplectic.Manifold.Kahler.Connection

/-!
# Kähler metrics and the covariant derivative of the complex structure

A Hermitian metric on a complex manifold is Kähler exactly when the almost complex structure is
parallel for its Levi-Civita connection, and more generally for any torsion-free connection which
preserves the metric. This is the theorem
`TauCeti.SmoothAlmostComplexStructure.hom_eq_zero_iff_isClosed_and_nijenhuis_eq_zero` on orthogonal
almost complex structures, in the case where the almost complex structure is integrable.

## Main results

* `TauCeti.isKahlerMetric_iff_hom_ofComplexManifold_eq_zero`: the criterion for a torsion-free
  metric connection.
* `TauCeti.isKahlerMetric_iff_hom_leviCivitaConnection_ofComplexManifold_eq_zero`: a Hermitian
  metric is Kähler exactly when `∇J = 0` for its Levi-Civita connection.

## References

* W. Ballmann, *Lectures on Kähler Manifolds*, Theorem 4.17, pp. 47–48,
  <https://people.maths.ox.ac.uk/joyce/Nairobi2019/BallmannKahlerManifolds.pdf>.
-/

public section

open Bundle CovariantDerivative
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type _)}

/-- Let `∇` be a torsion-free connection which preserves a Hermitian metric on a complex manifold.
The metric is Kähler exactly when the almost complex structure is parallel for `∇`. -/
theorem isKahlerMetric_iff_hom_ofComplexManifold_eq_zero
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    {cov : _root_.CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)}
    (ht : cov.IsTorsionFree)
    (hm : letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
      haveI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      cov.IsMetricCompatible (M := M) (V := TangentSpace 𝓘(ℝ, E))) :
    IsKahlerMetric g ↔ ∀ x, cov.hom cov (ofComplexManifold E M).toEndomorphism x = 0 := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hJ := g.inner_ofComplexManifold_apply hg
  have h := (ofComplexManifold E M).hom_eq_zero_iff_isClosed_and_nijenhuis_eq_zero hJ ht hm
  rw [and_iff_left SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold,
    ← g.fundamentalForm_eq_kahlerTwoForm hg hJ] at h
  exact ⟨fun hk ↦ h.2 hk.isClosed_fundamentalForm, fun hk ↦ ⟨hg, h.1 hk⟩⟩

/-- **Kähler metrics are those for which the complex structure is parallel.** A Hermitian metric on
a complex manifold is Kähler exactly when the almost complex structure is parallel for its
Levi-Civita connection. -/
theorem isKahlerMetric_iff_hom_leviCivitaConnection_ofComplexManifold_eq_zero
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) :
    IsKahlerMetric g ↔ ∀ x, g.leviCivitaConnection.hom g.leviCivitaConnection
      (ofComplexManifold E M).toEndomorphism x = 0 :=
  isKahlerMetric_iff_hom_ofComplexManifold_eq_zero hg
    (g.isTorsionFree_leviCivitaConnection (by simp))
    (g.isMetricCompatible_leviCivitaConnection (by simp))

end TauCeti
