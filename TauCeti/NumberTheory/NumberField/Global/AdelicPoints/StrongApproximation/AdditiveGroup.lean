/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Topology
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.StrongApproximation

/-!
# Strong approximation for `𝔾ₐ`

Let `R` be a Dedekind domain with fraction field `K`. The additive group over `K` has strong
approximation with respect to the infinite places and any set of finite places. This is the density
of `K` in the finite adeles (`IsDedekindDomain.FiniteAdeleRing.denseRange_algebraMap`).

## Main results

* `TauCeti.AdelicPoints.hasStrongApproximation_additiveGroup`: strong approximation for `𝔾ₐ`.

## References

* A. S. Rapinchuk, *On strong approximation for algebraic groups*, MSRI Publications 61 (2014),
  arXiv:1207.4425, §2.1.
-/

public section

open IsDedekindDomain WithConv

namespace TauCeti.AdelicPoints

/-- **Strong approximation for `𝔾ₐ`** with respect to the infinite places and any set of finite
places. -/
theorem hasStrongApproximation_additiveGroup (R : Type*) [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (S : Set (HeightOneSpectrum R)) :
    HasStrongApproximation R K (SymmetricAlgebra K K) S := by
  refine .mono (hasStrongApproximation_empty_iff.2 ?_) S.empty_subset
  let e := AdditiveGroup.gaPointsContinuousMulEquiv K (FiniteAdeleRing R K)
  -- Under `𝔾ₐ(𝔸_f) ≃ 𝔸_f`, the rational point `a` is the diagonal image of `a`.
  refine (e.symm.surjective.denseRange.comp (Multiplicative.ofAdd.surjective.denseRange.comp
    (FiniteAdeleRing.denseRange_algebraMap R K) continuous_ofAdd) e.symm.continuous).mono ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨AdditiveGroup.gaPointsMulEquiv.symm (.ofAdd a), ?_⟩
  rw [finiteDiagonal_def, AdditiveGroup.mapValue_gaPointsMulEquiv_symm_apply, toAdd_ofAdd,
    Function.comp_apply, Function.comp_apply,
    AdditiveGroup.gaPointsContinuousMulEquiv_symm_apply, Algebra.ofId_apply]

end TauCeti.AdelicPoints
