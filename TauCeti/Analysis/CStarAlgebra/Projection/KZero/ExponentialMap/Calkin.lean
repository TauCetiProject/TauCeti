/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic
import TauCeti.Analysis.CStarAlgebra.CompactOperatorKTheory
import TauCeti.Analysis.CStarAlgebra.Ideal
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.BoundedOperator
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.ExponentialMap.Exact

/-!
# `K₀` of the Calkin algebra

The exponential map of the extension `0 → K(H) → B(H) → Q(H) → 0` of a complex Hilbert space `H` by
its Calkin algebra `Q(H) = B(H) ⧸ K(H)` takes values in `K₁(K(H)) = 0`. By exactness at `K₀(Q(H))`,
the map `K₀(B(H)) → K₀(Q(H))` is surjective. For infinite-dimensional `H` its source is trivial, and
for finite-dimensional `H` the Calkin algebra is zero, so `K₀(Q(H)) = 0` for every `H`
(`TauCeti.CalkinAlgebra.subsingleton_unitizationKZero`).

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Chapter 12.
-/

public section

namespace TauCeti.CalkinAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **`K₀` of the Calkin algebra** of a complex Hilbert space, of any dimension, is trivial. -/
instance subsingleton_unitizationKZero : Subsingleton (UnitizationKZero ℂ (CalkinAlgebra ℂ H)) := by
  by_cases hH : FiniteDimensional ℂ H
  · -- The Calkin algebra is zero, so its identity is the zero homomorphism.
    have h : NonUnitalStarAlgHom.id ℂ (CalkinAlgebra ℂ H) = 0 :=
      NonUnitalStarAlgHom.ext fun _ ↦ Subsingleton.elim _ _
    have h1 := UnitizationKZero.map_id (R := ℂ) (A := CalkinAlgebra ℂ H)
    rw [h, UnitizationKZero.map_zero] at h1
    exact ⟨fun x y ↦ (DFunLike.congr_fun h1 x).symm.trans (DFunLike.congr_fun h1 y)⟩
  · have : Subsingleton (UnitizationKZero ℂ (H →L[ℂ] H)) :=
      UnitizationKZero.subsingleton_continuousLinearMap_iff.2 (.inr hH)
    exact (UnitizationKZero.exponentialMap_injective (compactOperatorIdeal ℂ H).starAlgHom_injective
      (mkStarAlgHom_surjective H) (exact_starAlgHom_mkStarAlgHom H)).subsingleton

end TauCeti.CalkinAlgebra
