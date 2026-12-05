/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Symplectic.Coadjoint.Unitary.Stabilizer
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.CriticalOrbit

/-!
# Checks: the degenerate height of `diag(i, i, 0)` on the full flag manifold of `U(3)`

Let `s ∈ ℝ³` have distinct entries, so that the coadjoint orbit of `U(3)` through `i diag(s)` is
the full flag manifold `U(3) / T`, with Euler characteristic `3! = 6`. The element
`X = diag(i, i, 0)` of the Lie algebra is not regular: the root `x₁ - x₂` vanishes on it, and its
centralizer is `U(2) × U(1)` (`TauCeti.Examples.UnitaryThree.centralizerContinuousMulEquiv`). So
the critical set of the height `f_X` is not a finite set of points but a union of orbits of
`U(2) × U(1)`, indexed by `W_X \ W / W_s = S₂ \ S₃`. This file checks the count predicted by
`TauCeti.natCard_doubleCosetQuotient_unitaryTorus_mul_prod` and
`TauCeti.eulerChar_doubleCosetQuotientEquivOrbitCriticalPoints_unitaryTorus`:

* **there are three critical orbits**
  (`TauCeti.Examples.UnitaryThree.natCard_doubleCosetQuotient_eq_three`), as `|S₃| / |S₂| = 3`;
* **each has Euler characteristic `2`**
  (`TauCeti.Examples.UnitaryThree.eulerChar_doubleCosetQuotientEquivOrbitCriticalPoints_eq_two`),
  that of `ℂP¹ = U(2) / T`, and `3 · 2 = 6 = χ(U(3) / T)`.

The multiplicities of the weights `(1, 1, 0)` of `X` are `2` and `1`, so `∏_a m_a! = 2! · 1! = 2`
(`TauCeti.Examples.UnitaryThree.prod_factorial_card_weight`).
-/

public section

noncomputable section

open Manifold Module Matrix
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Examples.UnitaryThree

/-- The weights `(1, 1, 0)` of `X = diag(i, i, 0)` take the value `1` twice and the value `0`
once, so the product of the factorials of their multiplicities is `2! · 1! = 2`. -/
theorem prod_factorial_card_weight :
    ∏ a ∈ Finset.univ.image weight, (Fintype.card {j // weight j = a}).factorial = 2 := by
  have hw₀ : weight 0 = 1 := weight_finSumFinEquiv (Sum.inl 0)
  have hw₁ : weight 1 = 1 := weight_finSumFinEquiv (Sum.inl 1)
  have hw₂ : weight 2 = 0 := weight_finSumFinEquiv (Sum.inr 0)
  have himage : Finset.univ.image weight = {1, 0} := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Finset.mem_insert, Finset.mem_singleton]
    simp [hw₀, hw₁, hw₂, eq_comm]
  have h₁ : Fintype.card {j // weight j = 1} = 2 := by
    rw [Fintype.card_subtype]
    simp [hw₀, hw₁, hw₂, Finset.filter_insert, Fin.univ_succ]
  have h₀ : Fintype.card {j // weight j = 0} = 1 := by
    rw [Fintype.card_subtype]
    simp [hw₀, hw₁, hw₂, Finset.filter_insert, Fin.univ_succ, Finset.filter_singleton]
  rw [himage, Finset.prod_pair one_ne_zero, h₁, h₀]
  rfl

variable {s : Fin 3 → ℝ}

/-- **The height of `diag(i, i, 0)` on the full flag manifold of `U(3)` has three critical
orbits**: for `s ∈ ℝ³` with distinct entries, the double coset space `W_X \ W / W_s`, which indexes
the critical orbits of `X = diag(i, i, 0)` on the coadjoint orbit of `i diag(s)`, has
`|S₃| / |S₂| = 3` elements. -/
theorem natCard_doubleCosetQuotient_eq_three (hs : Function.Injective s) :
    Nat.card (DoubleCoset.Quotient
        (((unitaryTorus (Fin 3)).weylAdjointRepresentation
          (I := Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))).stabilizer
          ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus weight⟩ :
          Set (unitaryTorus (Fin 3)).normalizerQuotient)
        (((unitaryTorus (Fin 3)).weylAdjointRepresentation
          (I := Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))).stabilizer
          ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ :
          Set (unitaryTorus (Fin 3)).normalizerQuotient)) = 3 := by
  have h := natCard_doubleCosetQuotient_unitaryTorus_mul_prod hs weight
  rw [prod_factorial_card_weight] at h
  simp only [Nat.factorial, Nat.succ_eq_add_one] at h
  omega

/-- **Each critical orbit of the height of `diag(i, i, 0)` on the full flag manifold of `U(3)` has
Euler characteristic `2`**, that of `ℂP¹`. Here `s ∈ ℝ³` has distinct entries, the coadjoint orbit
of `i diag(s)` is read through an invariant form `B` with trivial left radical, and the orbit is
that of the centralizer `U(2) × U(1)` of `X` through a Weyl group point. -/
theorem eulerChar_doubleCosetQuotientEquivOrbitCriticalPoints_eq_two (hs : Function.Injective s)
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
      (unitaryGroup (Fin 3) ℂ))}
    (hB : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ
      (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ)) (unitaryGroup (Fin 3) ℂ)) B)
    (hsep : B.SeparatingLeft)
    (d : DoubleCoset.Quotient
      (((unitaryTorus (Fin 3)).weylAdjointRepresentation
        (I := Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))).stabilizer
        ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus weight⟩ :
        Set (unitaryTorus (Fin 3)).normalizerQuotient)
      (((unitaryTorus (Fin 3)).weylAdjointRepresentation
        (I := Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))).stabilizer
        ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ :
        Set (unitaryTorus (Fin 3)).normalizerQuotient)) :
    ∃ _ : FiniteCWType
        (Lie.doubleCosetQuotientEquivOrbitCriticalPoints B isMaximalTorus_unitaryTorus hB hsep
          ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩
          ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus weight⟩ d :
          Set (unitaryGroup (Fin 3) ℂ ⧸
            (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
              (unitaryGroup (Fin 3) ℂ)).stabilizer
              (B (leftInvariantDerivationLieEquivGroupLieAlgebra
                (I := Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
                (G := unitaryGroup (Fin 3) ℂ) BoundarylessManifold.isInteriorPoint
                ((⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ :
                  (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
                    (unitaryTorus (Fin 3))).toSubmodule) : LeftInvariantDerivation _ _))))),
      eulerChar
          (Lie.doubleCosetQuotientEquivOrbitCriticalPoints B isMaximalTorus_unitaryTorus hB hsep
            ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩
            ⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus weight⟩ d :
            Set (unitaryGroup (Fin 3) ℂ ⧸
              (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
                (unitaryGroup (Fin 3) ℂ)).stabilizer
                (B (leftInvariantDerivationLieEquivGroupLieAlgebra
                  (I := Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
                  (G := unitaryGroup (Fin 3) ℂ) BoundarylessManifold.isInteriorPoint
                  ((⟨_, symm_symm_unitaryTorusLieMap_mem_lieSubalgebraOfSubgroup_unitaryTorus s⟩ :
                    (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix (Fin 3) (Fin 3) ℂ))
                      (unitaryTorus (Fin 3))).toSubmodule) : LeftInvariantDerivation _ _))))) =
        2 := by
  obtain ⟨hd, h⟩ :=
    eulerChar_doubleCosetQuotientEquivOrbitCriticalPoints_unitaryTorus hs weight hB hsep d
  refine ⟨hd, ?_⟩
  rw [h]
  exact_mod_cast prod_factorial_card_weight

end TauCeti.Examples.UnitaryThree
