/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic

/-!
# Two-operator resolvent and spectral commutation

A pair of resolvents of self-adjoint partial operators commutes if and only if
every pair of their spectral projections commutes. The resolvent points may be
real. The proof uses the existing domain-aware resolvent intertwining criterion
and the spectral commutant criterion, first for one operator, then for the other.

This is the resolvent--spectral-projection part of UnboundedOperators UO-B03,
Section 2.3. It assumes neither separability nor a common invariant core.

## References

G. Teschl, Mathematical Methods in Quantum Mechanics (2009), Lemma 4.5,
p.116, equations (4.24)--(4.25), and Lemma 4.9, p.117. The one-pair version is
specified in UO-B03; the native spectral commutant criterion supplies its
conjugate-resolvent implication.
-/

public section

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : H →ₗ.[ℂ] H}

/-- A pair of resolvents of two self-adjoint operators commutes exactly when all
pairs of their spectral projections commute. Real resolvent points are allowed. -/
theorem commute_resolvent_iff_forall_commute_spectralPVM_proj
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {z w : ℂ}
    (hz : z ∈ A.resolventSet) (hw : w ∈ B.resolventSet) :
    Commute (A.resolvent z) (B.resolvent w) ↔
      ∀ E hE F hF, Commute ((A.spectralPVM hA).proj E hE)
        ((B.spectralPVM hB).proj F hF) := by
  constructor
  · intro h E hE F hF
    have hAR : A.Intertwines A (B.resolvent w) :=
      (LinearPMap.intertwines_iff_comp_resolvent_eq hz hz).mpr
        (by simpa only [ContinuousLinearMap.mul_def] using h.symm.eq)
    have hPA := (hA.intertwines_iff_forall_commute_spectralPVM_proj _).mp hAR E hE
    have hBPA : B.Intertwines B ((A.spectralPVM hA).proj E hE) :=
      (LinearPMap.intertwines_iff_comp_resolvent_eq hw hw).mpr
        (by simpa only [ContinuousLinearMap.mul_def] using hPA.eq)
    exact ((hB.intertwines_iff_forall_commute_spectralPVM_proj _).mp hBPA F hF).symm
  · intro h
    have hAR : A.Intertwines A (B.resolvent w) := by
      apply (hA.intertwines_iff_forall_commute_spectralPVM_proj _).mpr
      intro E hE
      have hBPA : B.Intertwines B ((A.spectralPVM hA).proj E hE) :=
        (hB.intertwines_iff_forall_commute_spectralPVM_proj _).mpr
          (fun F hF ↦ (h E hE F hF).symm)
      simpa only [Commute, SemiconjBy, ContinuousLinearMap.mul_def] using
        (LinearPMap.intertwines_iff_comp_resolvent_eq hw hw).mp hBPA
    simpa only [Commute, SemiconjBy, ContinuousLinearMap.mul_def] using
      ((LinearPMap.intertwines_iff_comp_resolvent_eq hz hz).mp hAR).symm

end IsSelfAdjoint
