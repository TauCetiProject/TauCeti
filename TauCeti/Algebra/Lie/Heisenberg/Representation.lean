/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Affine

/-!
# Representations from Heisenberg modes

Extend a linear mode family satisfying the Heisenberg commutator relation to a level-one
representation on any module. The construction and its private modeAction helpers are extracted
from HeisenbergAlgebra.fockRepresentation and its private fockAction helpers in
TauCeti/Algebra/Lie/Heisenberg/Fock/Basic.lean (main 234714a1a489a8e5fb9e014c0882eb7973da31ee).
-/

public section
noncomputable section
open LieAlgebra LieAlgebra.LoopAlgebra LieModule.Cohomology
open LieAlgebra.ofTwoCocycle (centralElement)
namespace TauCeti

namespace HeisenbergAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R H V : Type*} [CommRing R] [HasUniqueDiv R] [LieRing H] [LieAlgebra R H]
  [IsLieAbelian H] [AddCommGroup V] [Module R V] (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
  (a : ℤ → H →ₗ[R] Module.End R V)

/-- The linear extension of the given mode family: a pair `(u, z)` of a Laurent polynomial
`u = ∑ₙ uₙ tⁿ` and a central coordinate `z` acts by `∑ₙ uₙ(n) + z`. -/
private def modeAction : HeisenbergAlgebra B hB →ₗ[R] Module.End R V :=
  (Finsupp.lsum R a ∘ₗ (toFinsupp R ℤ H).toLinearMap) ∘ₗ
      (ofTwoCocycle.proj (heisenbergCocycle B hB)).toLinearMap +
    (LinearMap.smulRight (TrivialLieModule.equiv R (loopAlgebra R ℤ H) R).toLinearMap 1) ∘ₗ
      LinearMap.snd R _ _ ∘ₗ (ofProdLinearEquiv (heisenbergCocycle B hB)).symm.toLinearMap

private theorem modeAction_mode (n : ℤ) (h : H) :
    modeAction B hB a (mode B hB n h) = a n h := by
  simp only [modeAction, LinearMap.add_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
    ofTwoCocycle.proj_apply, LinearEquiv.coe_toLinearMap, coe_ofProdLinearEquiv_symm, mode_apply,
    Equiv.symm_apply_apply, toFinsupp_single_tmul, Finsupp.lsum_single, LinearMap.snd_apply,
    map_zero, add_zero]

private theorem modeAction_centralElement :
    modeAction B hB a (centralElement (heisenbergCocycle B hB)) = 1 := by
  simp [modeAction, ofTwoCocycle.proj_apply, coe_ofProdLinearEquiv_symm]

/-- The mode action takes brackets to commutators. Both sides are bilinear, so it suffices to
compare them on modes and on the central element, where this is the Heisenberg relation. -/
private theorem modeAction_lie
    (hcomm : ∀ m n h k, a m h * a n k - a n k * a m h =
      (if m + n = 0 then (m : R) * B h k else 0) • 1) (x y : HeisenbergAlgebra B hB) :
    modeAction B hB a ⁅x, y⁆ =
      modeAction B hB a x * modeAction B hB a y - modeAction B hB a y * modeAction B hB a x := by
  let F : HeisenbergAlgebra B hB →ₗ[R] HeisenbergAlgebra B hB →ₗ[R]
      Module.End R V :=
    LinearMap.mk₂ R (fun x y ↦ modeAction B hB a ⁅x, y⁆ -
        (modeAction B hB a x * modeAction B hB a y - modeAction B hB a y * modeAction B hB a x))
      (fun x x' y ↦ by simp only [add_lie, map_add, add_mul, mul_add]; abel)
      (fun r x y ↦ by simp only [smul_lie, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
      (fun x y y' ↦ by simp only [lie_add, map_add, add_mul, mul_add]; abel)
      (fun r x y ↦ by simp only [lie_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
  have hK (z : HeisenbergAlgebra B hB) : ⁅z, centralElement (heisenbergCocycle B hB)⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule R _ _ _).mp (ofTwoCocycle.centralElement_mem_center _) z
  have hF : F = 0 := by
    refine linearMap_ext B hB (fun m h ↦ linearMap_ext B hB (fun n k ↦ ?_) ?_)
      (linearMap_ext B hB (fun n k ↦ ?_) ?_)
    · simp only [F, LinearMap.mk₂_apply, lie_mode_mode, modeAction_mode, map_smul,
        modeAction_centralElement, hcomm, sub_self,
        LinearMap.zero_apply]
    · simp [F, hK, modeAction_centralElement]
    · rw [LinearMap.mk₂_apply, ← lie_skew, hK]
      simp [modeAction_centralElement]
    · simp [F]
  simpa [F, sub_eq_zero] using congr($hF x y)

/-- The level-one representation of the Heisenberg Lie algebra: the mode `h(n)` acts by
the given operator `a n h` and the central element `K` acts by `1`. -/
def representationOfModes
    (hcomm : ∀ m n h k, a m h * a n k - a n k * a m h =
      (if m + n = 0 then (m : R) * B h k else 0) • 1) :
    HeisenbergAlgebra B hB →ₗ⁅R⁆ Module.End R V where
  __ := modeAction B hB a
  map_lie' {x y} := by
    rw [LieRing.of_associative_ring_bracket]
    exact modeAction_lie B hB a hcomm x y

/-- The mode `h(n)` acts on the carrier by the mode operator `h(n)`. -/
@[simp]
theorem representationOfModes_mode
    (hcomm : ∀ m n h k, a m h * a n k - a n k * a m h =
      (if m + n = 0 then (m : R) * B h k else 0) • 1) (n : ℤ) (h : H) :
    representationOfModes B hB a hcomm (mode B hB n h) = a n h :=
  modeAction_mode B hB a n h

/-- The central element `K` acts on the carrier by `1`. -/
@[simp]
theorem representationOfModes_centralElement
    (hcomm : ∀ m n h k, a m h * a n k - a n k * a m h =
      (if m + n = 0 then (m : R) * B h k else 0) • 1) :
    representationOfModes B hB a hcomm (centralElement (heisenbergCocycle B hB)) = 1 :=
  modeAction_centralElement B hB a

end HeisenbergAlgebra
end TauCeti
