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
`Ω = ∑ᵢ xᵢ yᵢ ∈ S²(L)` (`TauCeti.symmetricCasimir`) are invariants of this action, by
`TauCeti.ArcAlgebra.jetCoord_mem_currentInvariants`. We show that they are
algebraically independent away from characteristic two, for nontrivial `L`.

For the proof, choose `v` in `L` with `κ(v, v) ≠ 0` and a power series `f`. The specialisation
`x⁽ᵏ⁾ ↦ κ(v, x) fₖ` sends `Ω⁽ᵏ⁾` to `κ(v, v)` times the coefficient of `f ²` in degree `k`. Every
power series with nonzero constant coefficient over an algebraically closed field of characteristic
not two is a square, so these coefficients can be made algebraically independent.

Whether the coordinates `Ω⁽ᵏ⁾` generate all invariants depends only on the isomorphism class of `L`.

## Main results

* `TauCeti.algebraicIndependent_jetCoord_symmetricCasimir`: the jet coordinates of the quadratic
  Casimir element are algebraically independent.
* `TauCeti.currentInvariants_le_adjoin_jetCoord_symmetricCasimir_of_lieEquiv`: if they generate the
  invariants on arcs for `L'`, they do so for every Lie algebra isomorphic to `L'`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.4,
  for invariant functions on arcs as symbols of central elements.
-/

public section

namespace TauCeti

open HasseSchmidtAlgebra ArcAlgebra _root_.SymmetricAlgebra TauCeti.SymmetricAlgebra

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]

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
    rw [AlgHom.apply_eq_pow_mul_of_forall_ι_eq
      ((Algebra.ofId K (PowerSeries F)).comp (SymmetricAlgebra.lift (killingForm K L v))) γ f
      (fun m ↦ by simp [γ, Algebra.ofId_apply, Algebra.smul_def, mul_comm])
      (symmetricCasimir_mem_homogeneousSubmodule K L), AlgHom.comp_apply,
      lift_killingForm_symmetricCasimir, Algebra.ofId_apply, Algebra.smul_def, mul_comm]
  convert hf using 1
  ext k
  simp [hcas, ← Algebra.smul_def]

variable {K L} in
/-- If the jet coordinates of the quadratic Casimir element generate the invariants on arcs for one
Lie algebra, then they do so for every isomorphic one. -/
theorem currentInvariants_le_adjoin_jetCoord_symmetricCasimir_of_lieEquiv {L' : Type*} [LieRing L']
    [LieAlgebra K L'] [FiniteDimensional K L'] [LieAlgebra.IsKilling K L'] (e : L ≃ₗ⁅K⁆ L')
    (h : currentInvariants (lieModuleDerivation K L' L') ≤
      Algebra.adjoin K (Set.range (jetCoord K ⊤ (symmetricCasimir K L')))) :
    currentInvariants (lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range (jetCoord K ⊤ (symmetricCasimir K L))) := by
  let φ : SymmetricAlgebra K L →ₐ[K] SymmetricAlgebra K L' := map K e.toLieHom.toLinearMap
  have hφ : Function.Injective (HasseSchmidtAlgebra.map (n := ⊤) φ) :=
    map_injective_of_leftInverse (s := map K e.symm.toLieHom.toLinearMap) <| DFunLike.congr_fun <|
      show (map K e.symm.toLieHom.toLinearMap).comp φ = AlgHom.id K _ by
        ext x
        simp [φ]
  have hrange : Set.range (jetCoord K ⊤ (symmetricCasimir K L')) =
      HasseSchmidtAlgebra.map φ '' Set.range (jetCoord K ⊤ (symmetricCasimir K L)) := by
    rw [← Set.range_comp, ← map_symmetricCasimir e]
    exact congrArg Set.range (funext fun k ↦ (map_jetCoord φ _ k).symm)
  intro G hG
  have hmem := h <| (currentInvariants_comp_of_surjective _ e.surjective).le <|
    map_mem_currentInvariants (φ := φ)
      (ρ' := (lieModuleDerivation K L' L').comp e.toLieHom)
      (fun x p ↦ e.toLieHom.map_apply_lieModuleDerivation x p) hG
  rw [hrange, ← AlgHom.map_adjoin] at hmem
  obtain ⟨G', hG', h'⟩ := hmem
  exact hφ h' ▸ hG'

end TauCeti
