/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Topology
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.StrongApproximation

/-!
# Strong approximation for `SLₙ`

Let `R` be a Dedekind domain with fraction field `K`. The special linear groups over `K` have strong
approximation with respect to the infinite places and any set of finite places. This is the density
of `SLₙ(K)` in `SLₙ(𝔸_{K,f})`
(`IsDedekindDomain.FiniteAdeleRing.denseRange_specialLinearGroup_map`).

## Main results

* `TauCeti.AdelicPoints.hasStrongApproximation_specialLinear`: strong approximation for `SLₙ`.

## References

* A. S. Rapinchuk, *On strong approximation for algebraic groups*, MSRI Publications 61 (2014),
  arXiv:1207.4425, §2.1 and Theorem 2.3.
-/

public section

open IsDedekindDomain WithConv

namespace TauCeti.AdelicPoints

universe u

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- **Strong approximation for `SLₙ`** with respect to the infinite places and any set of finite
places. -/
theorem hasStrongApproximation_specialLinear (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] (n : ℕ) (S : Set (HeightOneSpectrum R)) :
    HasStrongApproximation R K (SpecialLinear.coordinateHopfAlgebra K n) S := by
  refine .mono (hasStrongApproximation_empty_iff.2 ?_) S.empty_subset
  let e := SpecialLinear.pointsContinuousMulEquiv K (FiniteAdeleRing R K) n
  -- Under `SLₙ(𝔸_f) ≃ SLₙ(𝔸_f)`, the rational points are the diagonal image of `SLₙ(K)`.
  refine (e.symm.surjective.denseRange.comp
    (FiniteAdeleRing.denseRange_specialLinearGroup_map R K (Fin n)) e.symm.continuous).mono ?_
  rintro _ ⟨γ, rfl⟩
  refine ⟨(SpecialLinear.pointsMulEquiv (R := K) (A := K) n).symm γ, ?_⟩
  rw [finiteDiagonal_def, SpecialLinear.mapValue_pointsMulEquiv_symm_apply]
  exact (SpecialLinear.pointsContinuousMulEquiv_symm_apply n _).symm

end TauCeti.AdelicPoints
