/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex.Frame
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Geometry.Symplectic.CompatibleMetric

/-!
# Conjugacy of compatible complex structures

Any two complex structures `J` and `J'` compatible with the same symplectic form `ω` on a
finite-dimensional real vector space `V` are conjugate under the linear symplectic group of `ω`,
by an element that commutes with every endomorphism commuting with both `J` and `J'`. So the
conjugacy also holds in the group of symplectomorphisms that commute with a given action by
endomorphisms that are complex linear for `J` and `J'`.

The conjugating map is the unitary frame `TauCeti.SymplecticForm.unitaryFrame` of `J'` for the
inner product `ω(·, J ·)`. It is a power of the Riesz operator `-J J'` of the metric `ω(·, J' ·)`,
so it commutes with each operator that commutes with `J` and `J'`.

## Main results

* `TauCeti.SymplecticForm.Compatible.unitaryFrame_apply_of_commute`: when the inner product of `V`
  is `ω(·, J₀ ·)`, the unitary frame of a compatible `J` commutes with every operator that commutes
  with `J₀` and `J`.
* `TauCeti.SymplecticForm.Compatible.exists_isSymplectomorphism_transport_eq`: two
  `ω`-compatible complex structures `J` and `J'` satisfy `J.transport e = J'` for a linear
  symplectomorphism `e` of `ω` that commutes with every endomorphism commuting with `J` and `J'`.

## References

* R. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), Lemma 4.3.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Section 2.5.
-/

public section

noncomputable section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace TauCeti.SymplecticForm

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J J₀ : AlmostComplexStructure V}

/-- If the inner product of `V` is the metric `ω(·, J₀ ·)`, the unitary frame of an
`ω`-compatible `J` commutes with every operator that commutes with `J₀` and `J`. -/
theorem Compatible.unitaryFrame_apply_of_commute (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    (hJ : ω.Compatible J) {A : V →L[ℝ] V} (h₀ : ∀ x, A (J₀ x) = J₀ (A x))
    (h : ∀ x, A (J x) = J (A x)) (v : V) :
    ω.unitaryFrame J (A v) = A (ω.unitaryFrame J v) := by
  have hP : Commute (continuousLinearMapOfBilin (𝕜 := ℝ)
      (ω.associatedBilinForm J).toContinuousBilinearMap) A := by
    rw [continuousLinearMapOfBilin_associatedBilinForm hg hJ.invariant]
    refine (Commute.mul_left ?_ ?_).neg_left <;>
      exact ContinuousLinearMap.ext fun x ↦ by simp [h₀, h]
  rw [unitaryFrame_def, ContinuousLinearMap.metricChangeTransport_def, CFC.rpow_def]
  exact congr($((Commute.cfc_nnreal hP _).eq) v)

end InnerProduct

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J J' : AlmostComplexStructure V}

/-- Two complex structures compatible with the same symplectic form `ω` on a finite-dimensional
real vector space are conjugate by a linear symplectomorphism `e` of `ω`, and `e` commutes with
every endomorphism that commutes with both structures. -/
theorem Compatible.exists_isSymplectomorphism_transport_eq (hJ : ω.Compatible J)
    (hJ' : ω.Compatible J') :
    ∃ e : V ≃ₗ[ℝ] V, IsSymplectomorphism ω ω e ∧ J.transport e = J' ∧
      ∀ A : Module.End ℝ V, (∀ x, A (J x) = J (A x)) → (∀ x, A (J' x) = J' (A x)) →
        ∀ x, e (A x) = A (e x) := by
  let := hJ.innerProductCore.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore hJ.innerProductCore.toCore
  have hg (v w : V) : ω v (J w) = ⟪v, w⟫ := (hJ.innerProductCore_inner v w).symm
  refine ⟨hJ'.unitaryFrameEquiv.toLinearEquiv, hJ'.isSymplectomorphism_unitaryFrameEquiv hg,
    hJ'.transport_unitaryFrameEquiv hg, fun A hA hA' x ↦ ?_⟩
  simpa using hJ'.unitaryFrame_apply_of_commute hg (A := LinearMap.toContinuousLinearMap A)
    (by simpa using hA) (by simpa using hA') x

end TauCeti.SymplecticForm
