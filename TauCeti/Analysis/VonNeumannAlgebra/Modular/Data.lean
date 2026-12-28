/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.StandardSubspace.Data
public import TauCeti.Analysis.VonNeumannAlgebra.Modular.StandardOrbit

/-!
# Bounded modular data of a cyclic separating vector

The closed self-adjoint orbit of a cyclic separating vector determines a unique
conjugation, bounded resolvent and modular unitary group. The conjugation and
the group fix the vector regardless of its norm.

See M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
Pacific J. Math. 69 (1977), 187–221, §§2–4.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H}

/-- The modular conjugation of the standard orbit subspace fixes the given vector. -/
@[simp] public theorem modularConjugation_standardSubspace_apply_self (hc : M.IsCyclic Ω)
    (hs : M.IsSeparating Ω) : (standardSubspace hc hs).modularConjugation Ω = Ω :=
  (standardSubspace hc hs).modularConjugation_eq_self_of_mem_symplComp (by simp) (by simp)

/-- The modular group of the standard orbit subspace fixes the given vector. -/
@[simp] public theorem modularGroup_standardSubspace_apply_self (hc : M.IsCyclic Ω)
    (hs : M.IsSeparating Ω) (t : ℝ) : (standardSubspace hc hs).modularGroup t Ω = Ω :=
  (standardSubspace hc hs).modularGroup_apply_eq_self_of_mem_symplComp (by simp) (by simp) t

/-- The conjugation and modular unitaries in the unique bounded modular data of a cyclic
separating vector fix that vector. -/
public theorem existsUnique_isBoundedModularData (hc : M.IsCyclic Ω) (hs : M.IsSeparating Ω) :
    ∃! d : (H ≃ₗᵢ⋆[ℂ] H) × (H →L[ℂ] H) × (ℝ → H ≃ₗᵢ[ℂ] H),
      (M.selfAdjointOrbitClosure Ω).IsBoundedModularData d.1 d.2.1 d.2.2 ∧
        d.1 Ω = Ω ∧ ∀ t, d.2.2 t Ω = Ω := by
  have ex := (standardSubspace hc hs).existsUnique_isBoundedModularData
  rw [toClosedSubmodule_standardSubspace] at ex
  refine (existsUnique_congr ?_).mp ex
  intro d
  exact ⟨fun h => ⟨h, h.conj_apply_eq_self_of_mem_symplComp (by simp) (by simp),
    h.apply_eq_self_of_mem_symplComp (by simp) (by simp)⟩, And.left⟩

end VonNeumannAlgebra
