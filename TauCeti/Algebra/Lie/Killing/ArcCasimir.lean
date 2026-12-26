/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.Algebra.Lie.Killing.SymmetricAlgebra
public import TauCeti.RingTheory.JetAlgebra.Derivation
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.RingTheory.MvPolynomial.Triangular
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# The quadratic Casimir element on arcs

Let `L` be a finite-dimensional Lie algebra over a field `K` with nondegenerate Killing form `κ`.
The formal currents `L⟦u⟧` act on the arc algebra of the symmetric algebra `S(L)`, the algebra of
functions on `L*⟦u⟧`. The jet coordinates `Ω⁽ᵏ⁾` of the quadratic Casimir element
`Ω = ∑ᵢ xᵢ yᵢ ∈ S²(L)` (`TauCeti.symmetricCasimir`) are invariants of this action. We show that they
are algebraically independent away from characteristic two.

For the proof, choose `v` in `L` with `κ(v, v) ≠ 0` and a power series `f`. The specialisation
`x⁽ᵏ⁾ ↦ κ(v, x) fₖ` sends `Ω⁽ᵏ⁾` to `κ(v, v)` times the coefficient of `f ²` in degree `k`. Every
power series with nonzero constant coefficient over an algebraically closed field of characteristic
not two is a square, so these coefficients can be made algebraically independent.

## Main results

* `TauCeti.jetCoord_symmetricCasimir_mem_currentInvariants`: the jet coordinates of the quadratic
  Casimir element are invariant under the formal currents.
* `TauCeti.algebraicIndependent_jetCoord_symmetricCasimir`: they are algebraically independent.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.4,
  for invariant functions on arcs as symbols of central elements.
-/

public section

namespace TauCeti

open HasseSchmidtAlgebra

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]

/-- The jet coordinates of the quadratic Casimir element are invariant under the formal currents. -/
theorem jetCoord_symmetricCasimir_mem_currentInvariants (k : ℕ) :
    jetCoord K ⊤ (symmetricCasimir K L) k ∈
      ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) :=
  ArcAlgebra.jetCoord_mem_currentInvariants
    (SymmetricAlgebra.mem_lieInvariants.1 (symmetricCasimir_mem_lieInvariants K L)) k

/-- **The jet coordinates of the quadratic Casimir element are algebraically independent**, away
from characteristic two and for nontrivial `L`. -/
theorem algebraicIndependent_jetCoord_symmetricCasimir [NeZero (2 : K)] [Nontrivial L] :
    AlgebraicIndependent K (jetCoord K ⊤ (symmetricCasimir K L)) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_bilinForm_self_ne_zero
    (LieAlgebra.IsKilling.killingForm_nondegenerate K L).ne_zero (LieModule.traceForm_isSymm K L L)
  obtain ⟨F, _, _, f, hf⟩ := PowerSeries.exists_algebraicIndependent_coeff_pow K (n := 2)
    (by simpa using two_ne_zero (α := K))
  -- the factor `κ(v, v)` does not affect independence
  have htri : MvPolynomial.IsTriangular (fun _ _ ↦ False)
      fun p : ℕ ↦ MvPolynomial.C (killingForm K L v v) * MvPolynomial.X p :=
    MvPolynomial.isTriangular_def.2 fun p ↦ ⟨Units.mk0 _ hv, 0, by simp, by simp⟩
  replace hf := (htri.algebraicIndependent ⟨fun _ ↦ ⟨_, fun _ h ↦ h.elim⟩⟩).map' hf
  -- the arc `κ(v, ·) f`
  let γ : SymmetricAlgebra K L →ₐ[K] PowerSeries F :=
    SymmetricAlgebra.lift ((LinearMap.toSpanSingleton K (PowerSeries F) f) ∘ₗ killingForm K L v)
  refine .of_comp ((ArcAlgebra.homEquiv K _ F).symm γ) ?_
  have hcas : γ (symmetricCasimir K L) = killingForm K L v v • f ^ 2 := by
    have h := LinearMap.sum_apply_smul_apply_dualBasis (killingForm K L)
      (LieAlgebra.IsKilling.killingForm_nondegenerate K L) (Module.finBasis K L) v v
    rw [symmetricCasimir_eq_sum (Module.finBasis K L), ← h, Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [γ, pow_two, smul_smul, killingDualBasis, mul_comm]
  convert hf using 1
  ext k
  simp [hcas, ← Algebra.smul_def]

end TauCeti
