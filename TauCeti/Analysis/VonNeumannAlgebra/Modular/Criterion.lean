/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Modular.Data
import TauCeti.Analysis.VonNeumannAlgebra.Modular.Commutation

/-!
# A commutation criterion for the modular conjugation and group

Let `J` and `U` be the modular conjugation and group of the closed self-adjoint orbit of
a cyclic separating vector. The inclusions `U t J M′ J (U t)⁻¹ ⊆ M` at all real times are
equivalent to `J M J = M′` and `U t M (U t)⁻¹ = M` at all times. At time zero,
`VonNeumannAlgebra.IsSeparating.conjOperator_mem_iff` upgrades `J M′ J ⊆ M` to equality.
At opposite times, `VonNeumannAlgebra.IsSeparating.conjStarAlgEquiv_mem_iff` gives invariance.

This is the algebraic step of the bounded Tomita–Takesaki argument. Establishing the
inclusions by weighted integrals is a separate step.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Lemmas 4.8–4.9 and Theorem 4.2.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ω : H}

/-- The modular unitaries carry the conjugated commutant into the algebra at all times
iff modular conjugation takes the commutant onto the algebra and every modular unitary
preserves the algebra by conjugation. -/
public theorem forall_conjStarAlgEquiv_conjOperator_mem_iff (hc : M.IsCyclic Ω)
    (hs : M.IsSeparating Ω) :
    (∀ t y, y ∈ M.commutant → ((standardSubspace hc hs).modularGroup t).conjStarAlgEquiv
      ((standardSubspace hc hs).modularConjugation.conjOperator y) ∈ M) ↔
    (∀ y : H →L[ℂ] H,
      (standardSubspace hc hs).modularConjugation.conjOperator y ∈ M ↔ y ∈ M.commutant) ∧
      ∀ t, Set.MapsTo ((standardSubspace hc hs).modularGroup t).conjStarAlgEquiv
        (M : Set _) (M : Set _) := by
  let S := standardSubspace hc hs
  constructor
  · intro h
    have geo : ∀ v ∈ M.selfAdjointOrbitClosure Ω,
        S.modularConjugation v ∈
          (M.selfAdjointOrbitClosure (S.modularConjugation Ω)).symplComp := by
      rw [modularConjugation_standardSubspace_apply_self hc hs]
      simpa only [S, toClosedSubmodule_standardSubspace] using
        fun v => (S.modularConjugation_mem_symplComp_iff v).mpr
    have incl : ∀ y ∈ M.commutant, S.modularConjugation.conjOperator y ∈ M := by
      have h0 : (standardSubspace hc hs).modularGroup 0 = .refl ℂ H :=
        LinearIsometryEquiv.ext S.modularGroup_zero_apply
      simpa only [h0, LinearIsometryEquiv.conjStarAlgEquiv_refl, StarAlgEquiv.coe_refl, id_eq]
        using h 0
    refine ⟨hs.conjOperator_mem_iff geo incl, ?_⟩
    intro t x hx
    exact (hs.conjStarAlgEquiv_mem_iff geo incl (S.modularGroup t) (h t)
      (by rw [S.modularGroup_symm]; exact h (-t)) x).mpr hx
  · rintro ⟨hj, hu⟩ t y hy
    exact hu t ((hj y).mpr hy)

end VonNeumannAlgebra
