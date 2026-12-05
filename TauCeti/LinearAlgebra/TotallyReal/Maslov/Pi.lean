/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Index
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.LinearAlgebra.Pi

/-!
# The Maslov index of a finite product of loops

For a finite family of loops `Λ i` of maximal totally real subspaces of complex normed spaces
`E i`, the product `t ↦ ∏ᵢ Λ i t` is a loop of maximal totally real subspaces of `∀ i, E i`
(`TauCeti.TotallyRealLoop.pi`). This file proves the finite form of the **direct-sum axiom** of the
Maslov index,

`μ(∏ᵢ Λ i) = ∑ᵢ μ(Λ i)`

(`TauCeti.TotallyRealLoop.maslovIndex_pi`). The two-factor form for `E × E'` is
`TauCeti.TotallyRealLoop.maslovIndex_prod`; the product of a family is the form in which a
boundary condition on `ι → ℂ` splits into one totally real line per coordinate, such as the
diagonal boundary conditions `⊕ᵢ e^{i kᵢ θ / 2} ℝ` of the Cauchy–Riemann operator on the disc.

The proof follows the two-factor case. The Maslov phase is multiplicative: an automorphism carrying
`∏ᵢ L i` to `∏ᵢ L' i` can be chosen block diagonal, with blocks `A i` carrying `L i` to `L' i`, and
the determinant of a block diagonal map is the product of the block determinants
(`LinearMap.det_piMap`), so `ρ(∏ᵢ L i, ∏ᵢ L' i) = ∏ᵢ ρ(L i, L' i)`
(`TauCeti.IsMaximalTotallyReal.maslovPhase_pi`). Hence the sum of continuous angle functions of the
phase loops of the factors is an angle function of the phase loop of the product, and its total
change is the sum of theirs.

## Main declarations

* `TauCeti.IsMaximalTotallyReal.maslovPhase_pi`: the Maslov phase of a product of maximal totally
  real subspaces is the product of the phases.
* `TauCeti.TotallyRealLoop.pi`: the loop of products of a finite family of loops.
* `TauCeti.TotallyRealLoop.maslovPhasePath_pi_apply`: its phase loop is the product of the phase
  loops of the factors.
* `TauCeti.TotallyRealLoop.maslovIndex_pi`: **the direct-sum axiom** for finite products.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), the axioms of
  the Maslov index of a loop of Lagrangian subspaces, one of which is the direct-sum axiom.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix C.3 (the Maslov index of a loop of totally real
  subspaces and its direct-sum property).
-/

public section

open Module
open scoped ComplexConjugate unitInterval

namespace TauCeti

namespace IsMaximalTotallyReal

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, Module ℂ (E i)] [∀ i, IsScalarTower ℝ ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]

/-- **The Maslov phase of a product is the product of the phases:**
`ρ(∏ᵢ L i, ∏ᵢ L' i) = ∏ᵢ ρ(L i, L' i)`. -/
theorem maslovPhase_pi {L L' : ∀ i, Submodule ℝ (E i)}
    (hL : ∀ i, IsMaximalTotallyReal ((LinearMap.lsmul ℂ (E i) Complex.I).restrictScalars ℝ) (L i))
    (hL' : ∀ i,
      IsMaximalTotallyReal ((LinearMap.lsmul ℂ (E i) Complex.I).restrictScalars ℝ) (L' i)) :
    (isMaximalTotallyReal_pi hL).maslovPhase (isMaximalTotallyReal_pi hL') =
      ∏ i, (hL i).maslovPhase (hL' i) := by
  choose A hA using fun i => (hL i).exists_linearEquiv_map_eq (hL' i)
  have hP := isMaximalTotallyReal_pi hL
  let P : (∀ i, E i) ≃ₗ[ℂ] (∀ i, E i) := LinearEquiv.piCongrRight A
  -- The block diagonal `P` of the `A i` carries `∏ᵢ L i` onto `∏ᵢ L' i`.
  have hsub : Submodule.pi Set.univ L' =
      (Submodule.pi Set.univ L).map ((P : (∀ i, E i) →ₗ[ℂ] (∀ i, E i)).restrictScalars ℝ) := by
    have h : (P : (∀ i, E i) →ₗ[ℂ] (∀ i, E i)).restrictScalars ℝ =
        LinearMap.piMap fun i => (A i : E i →ₗ[ℂ] E i).restrictScalars ℝ :=
      congrArg (LinearMap.restrictScalars ℝ) (LinearEquiv.toLinearMap_piCongrRight A)
    rw [h, LinearMap.piMap_map_pi]
    exact congrArg _ (funext fun i => (hA i).symm)
  -- The determinant of the block diagonal is the product of the block determinants.
  have hdet : LinearMap.det (P : (∀ i, E i) →ₗ[ℂ] (∀ i, E i)) =
      ∏ i, LinearMap.det (A i : E i →ₗ[ℂ] E i) := by
    rw [LinearEquiv.toLinearMap_piCongrRight, LinearMap.det_piMap]
  rw [hP.maslovPhase_congr (isMaximalTotallyReal_pi hL') (hP.map_linearEquiv P) hsub,
    hP.maslovPhase_map, hdet, map_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(hL i).maslovPhase_congr (hL' i) ((hL i).map_linearEquiv (A i)) (hA i).symm,
    (hL i).maslovPhase_map]

end IsMaximalTotallyReal

namespace TotallyRealLoop

section

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)]

/-- The loop of products of a finite family of loops of maximal totally real subspaces: the direct
sum `t ↦ ∏ᵢ Λ i t` of the loops `Λ i`, in the product `∀ i, E i` of their ambient spaces. -/
noncomputable def pi (Λ : ∀ i, TotallyRealLoop (E i)) : TotallyRealLoop (∀ i, E i) where
  toFun t := Submodule.pi Set.univ fun i => Λ i t
  exists_frame := by
    classical
    choose L hL A hAc hA using fun i => (Λ i).exists_frame
    refine ⟨Submodule.pi Set.univ L, IsMaximalTotallyReal.isMaximalTotallyReal_pi hL,
      fun t => ContinuousLinearEquiv.piCongrRight fun i => A i t, ?_, fun t => ?_⟩
    · -- The block diagonal frame is the sum of its blocks, each continuous in `t`.
      have h : (fun t => (ContinuousLinearEquiv.piCongrRight (fun i => A i t) :
          (∀ i, E i) →L[ℂ] (∀ i, E i))) = fun t => ∑ i, ContinuousLinearMap.single ℂ E i ∘L
            (A i t : E i →L[ℂ] E i) ∘L ContinuousLinearMap.proj i := by
        funext t
        ext x j
        simp [Finset.sum_apply]
      rw [h]
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.clm_comp ((hAc i).clm_comp continuous_const)
    · have h : ((ContinuousLinearEquiv.piCongrRight fun i => A i t).toLinearEquiv :
          (∀ i, E i) →ₗ[ℂ] (∀ i, E i)).restrictScalars ℝ =
          LinearMap.piMap fun i => ((A i t).toLinearEquiv : E i →ₗ[ℂ] E i).restrictScalars ℝ :=
        congrArg (LinearMap.restrictScalars ℝ)
          (LinearEquiv.toLinearMap_piCongrRight fun i => (A i t).toLinearEquiv)
      rw [h, LinearMap.piMap_map_pi]
      exact congrArg _ (funext fun i => hA i t)
  toFun_zero_eq_toFun_one :=
    congrArg _ (funext fun i => (Λ i).toFun_zero_eq_toFun_one)

@[simp]
theorem pi_apply (Λ : ∀ i, TotallyRealLoop (E i)) (t : I) :
    pi Λ t = Submodule.pi Set.univ fun i => Λ i t :=
  (rfl)

end

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]

/-- **The loop of Maslov phases of a product is the product of the loops of Maslov phases:** read
as a complex number, the phase of the product at `t` is the product of the phases at `t`. -/
/- Not a `simp` lemma, for the reason given at `TauCeti.TotallyRealLoop.maslovPhasePath_prod_apply`:
`maslovPhasePath_apply` normalizes the left-hand side first. -/
theorem maslovPhasePath_pi_apply (Λ : ∀ i, TotallyRealLoop (E i)) (t : I) :
    ((pi Λ).maslovPhasePath t : ℂ) = ∏ i, ((Λ i).maslovPhasePath t : ℂ) := by
  simp only [maslovPhasePath_apply]
  exact IsMaximalTotallyReal.maslovPhase_pi (fun i => (Λ i).isMaximalTotallyReal 0)
    (fun i => (Λ i).isMaximalTotallyReal t)

/-- **The direct-sum axiom of the Maslov index for finite products.** The Maslov index of the
product of a finite family of loops of maximal totally real subspaces is the sum of their Maslov
indices. -/
@[simp]
theorem maslovIndex_pi (Λ : ∀ i, TotallyRealLoop (E i)) :
    (pi Λ).maslovIndex = ∑ i, (Λ i).maslovIndex := by
  -- Continuous angle functions of the phase loops of the factors.
  have hlift (i : ι) : ∃ θ : I → ℝ, Continuous θ ∧
      ∀ t, Complex.exp (θ t * Complex.I) = ((Λ i).maslovPhasePath t : ℂ) := by
    obtain ⟨θ, hθ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
      (Λ i).maslovPhasePath.toContinuousMap (Complex.arg 1) (by simp)
    exact ⟨θ, θ.continuous, fun t => by
      rw [← Circle.coe_exp]
      exact congrArg _ (congr_fun hθ t)⟩
  choose θ hθc hθ using hlift
  -- Their sum is an angle function of the phase loop of the product.
  refine (pi Λ).maslovIndex_eq_of_sub_eq ((pi Λ).isMaximalTotallyReal 0)
    (θ := fun t => ∑ i, θ i t) (continuous_finsetSum _ fun i _ => hθc i) (fun t => ?_) ?_
  · rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, ← maslovPhasePath_apply,
      maslovPhasePath_pi_apply]
    exact Finset.prod_congr rfl fun i _ => hθ i t
  · rw [← Finset.sum_sub_distrib, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ =>
      (Λ i).sub_eq_maslovIndex_mul ((Λ i).isMaximalTotallyReal 0) (hθc i) fun t => by
        rw [hθ i t, maslovPhasePath_apply]

end TotallyRealLoop

end TauCeti
