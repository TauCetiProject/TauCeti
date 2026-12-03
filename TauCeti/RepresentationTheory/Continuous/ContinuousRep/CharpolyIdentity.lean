/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly
import TauCeti.Topology.Instances.Matrix

/-!
# Characteristic polynomials of one representation evaluated in another

Let `ρ` and `s` be continuous representations of a topological monoid `Γ` on finite free modules
`M` and `N` with their module topologies over a topological commutative ring `A`. For `g : Γ`,
evaluate the characteristic polynomial `P_ρ(g) = det(X - ρ(g))` at the operator `s(g)`:
`P_ρ(g)(s(g)) ∈ End_A(N)`. In a basis of `N` its matrix is a polynomial in the characteristic
coefficients of `ρ(g)` and the matrix entries of `s(g)`, so it depends continuously on `g`
(`TauCeti.ContinuousRep.continuous_toMatrix_aeval_charpoly`). Hence over a Hausdorff ring, if
`P_ρ(g)(s(g)) = 0` for all `g` in a dense subset of `Γ`, it vanishes for every `g`
(`TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_dense`). This is the continuity half of the
*Frobenius identities* of ArithmeticGaloisRepresentations §5.11; the density of Frobenius
elements supplies the dense subset.

## Main results

* `TauCeti.ContinuousRep.continuous_toMatrix_aeval_charpoly`: `g ↦ P_ρ(g)(s(g))` is continuous in
  matrix form.
* `TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_dense`: vanishing on a dense subset implies
  vanishing everywhere.
-/

public section

open Polynomial

namespace TauCeti.ContinuousRep

variable {Γ A M N : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A]
  [AddCommGroup M] [Module A M] [Module.Free A M] [Module.Finite A M] [TopologicalSpace M]
  [IsModuleTopology A M]
  [AddCommGroup N] [Module A N] [Module.Free A N] [Module.Finite A N] [TopologicalSpace N]
  [IsModuleTopology A N]

omit [Module.Free A N] [Module.Finite A N] in
/-- **Continuity of `g ↦ P_ρ(g)(s(g))`.** In a basis `b` of `N`, the matrix of the characteristic
polynomial of `ρ g` evaluated at `s g` depends continuously on `g`. -/
theorem continuous_toMatrix_aeval_charpoly (ρ : ContinuousRep Γ A M)
    (s : ContinuousRep Γ A N) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A N) :
    Continuous fun g ↦ LinearMap.toMatrix b b (aeval (s g) (ρ g).charpoly) := by
  have hdeg (g : Γ) : (ρ g).charpoly.natDegree < Module.finrank A M + 1 := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · rw [Subsingleton.elim (ρ g).charpoly 0, natDegree_zero]
      exact Nat.succ_pos _
    · rw [LinearMap.charpoly_natDegree]
      exact Nat.lt_succ_self _
  have h (g : Γ) : LinearMap.toMatrix b b (aeval (s g) (ρ g).charpoly) =
      ∑ i ∈ Finset.range (Module.finrank A M + 1),
        (ρ g).charpoly.coeff i • LinearMap.toMatrix b b (s g) ^ i := by
    change LinearMap.toMatrixAlgEquiv b _ = _
    rw [← aeval_algHom_apply, aeval_eq_sum_range' (hdeg g)]
    rfl
  simp_rw [h]
  have hs := s.continuous_toMatrix b
  exact continuous_finsetSum _ fun i _ ↦
    (ρ.continuous_charpoly_coeff i).smul (hs.pow i)

/-- **Vanishing of `P_ρ(g)(s(g))` propagates from a dense subset.** Over a Hausdorff topological
commutative ring, if the characteristic polynomial of `ρ g` annihilates `s g` for every `g` in a
dense subset `D` of `Γ`, then it does so for every `g : Γ`. -/
theorem aeval_charpoly_eq_zero_of_dense [T2Space A] (ρ : ContinuousRep Γ A M)
    (s : ContinuousRep Γ A N) {D : Set Γ} (hD : Dense D)
    (h : ∀ g ∈ D, aeval (s g) (ρ g).charpoly = 0) (g : Γ) : aeval (s g) (ρ g).charpoly = 0 := by
  classical
  let b := Module.Free.chooseBasis A N
  refine (LinearMap.toMatrix b b).injective ?_
  rw [map_zero]
  refine congrFun ((continuous_toMatrix_aeval_charpoly ρ s b).ext_on hD continuous_const
    fun x hx ↦ ?_) g
  simp only [h x hx, map_zero]

end TauCeti.ContinuousRep
