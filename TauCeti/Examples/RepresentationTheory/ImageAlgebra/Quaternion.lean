/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Quaternion.ComplexMatrix
public import TauCeti.RepresentationTheory.ImageAlgebra
import TauCeti.RepresentationTheory.Irreducible

/-!
# The image algebra of the two-dimensional representation of `Q₈` over `ℝ`

Let `ρ : Q₈ → GL₂(ℂ)` be the two-dimensional irreducible representation of the quaternion group
(`TauCeti.quaternionGroupTwoRep`) and `k = ℝ`. Its character takes the values `2`, `-2` and `0`, so
its character field `k(ρ)` is `ℝ` itself. In quaternion coordinates `ρ(g)` is the complex matrix
of a unit quaternion (`TauCeti.quaternionGroupTwoMatrix_eq_toComplexMatrix`), and `1, i, j, k` are
images of group elements, so the image algebra `B(ρ)`, the `ℝ`-span of `ρ(Q₈)`, is the image of
Hamilton's quaternions `ℍ` under the injective algebra map `ℍ → M₂(ℂ)`. Hence `B(ρ) ≅ ℍ`, a
division algebra, which is not a matrix algebra over `k(ρ)`: the Schur index is `s(ρ) = 2` and
the Brauer class `β(ρ)` is nontrivial although all traces are real. So a definition of `β` that
is trivial whenever the traces are real would be wrong.

## Main results

* `TauCeti.Examples.QuaternionImageAlgebra.characterField_eq_bot`: `k(ρ) = ℝ`.
* `TauCeti.Examples.QuaternionImageAlgebra.restrictScalars_imageAlgebra_eq_range`: over `ℝ`,
  `B(ρ)` is the image of `ℍ`.
* `TauCeti.Examples.QuaternionImageAlgebra.imageAlgebraEquivQuaternion`: `B(ρ) ≃ₐ[ℝ] ℍ`.
* `TauCeti.Examples.QuaternionImageAlgebra.schurIndex_eq_two`: `s(ρ) = 2`.
* `TauCeti.Examples.QuaternionImageAlgebra.brauerClass_ne_one`: `β(ρ) ≠ 1`.
-/

public section

open QuaternionGroup
open scoped Quaternion

namespace TauCeti.Examples.QuaternionImageAlgebra

/-- The image of `ρ` spans `End_ℂ(ℂ²)`, since `ρ` is irreducible over the algebraically closed
field `ℂ`. -/
instance instFactSpanRangeQuaternionGroupTwoRep :
    Fact (Submodule.span ℂ (Set.range quaternionGroupTwoRep) = ⊤) :=
  ⟨Representation.span_range_eq_top_of_isIrreducible isIrreducible_quaternionGroupTwoRep⟩

/-- **The character field is `ℝ`**: the character values `2`, `-2`, `0` are real. -/
theorem characterField_eq_bot : quaternionGroupTwoRep.characterField ℝ = ⊥ := by
  refine le_bot_iff.mp ((Representation.characterField_le_iff _ _ _).mpr fun g ↦ ?_)
  rw [character_quaternionGroupTwoRep_apply, quaternionGroupTwoMatrix_eq_toComplexMatrix,
    Quaternion.trace_toComplexMatrix]
  exact ⟨_, rfl⟩

/-- **Over `ℝ`, the image algebra is the image of `ℍ`.** -/
theorem restrictScalars_imageAlgebra_eq_range :
    (quaternionGroupTwoRep.imageAlgebra ℝ).restrictScalars ℝ = Quaternion.toComplexEnd.range := by
  apply le_antisymm
  · -- `B(ρ)` is the `k(ρ)`-span of the `ρ(g)`, and `k(ρ) = ℝ`.
    intro x hx
    have hx' : x ∈ Submodule.span (quaternionGroupTwoRep.characterField ℝ)
        (Set.range quaternionGroupTwoRep) := by
      rw [← Representation.toSubmodule_imageAlgebra, Subalgebra.mem_toSubmodule]
      exact (Subalgebra.mem_restrictScalars _).mp hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      exact ⟨_, toComplexEnd_quaternionGroupTwoToQuaternion g⟩
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy =>
      have hc : (c : ℂ) ∈ (⊥ : IntermediateField ℝ ℂ) := characterField_eq_bot ▸ c.property
      obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hc
      rw [← algebraMap_smul ℂ c y, IntermediateField.algebraMap_apply, ← hr, algebraMap_smul]
      exact Subalgebra.smul_mem _ hy r
  · intro x hx
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp hx
    have hmem (g : QuaternionGroup 2) :
        Quaternion.toComplexEnd (quaternionGroupTwoToQuaternion g) ∈
          (quaternionGroupTwoRep.imageAlgebra ℝ).restrictScalars ℝ := by
      rw [toComplexEnd_quaternionGroupTwoToQuaternion]
      exact Representation.apply_mem_imageAlgebra _ _ g
    -- `q = re + imI i + imJ j + imK k`, and `i`, `j`, `k` are the images of `a 1`, `xa 0`, `xa 3`.
    have hq : q = algebraMap ℝ ℍ[ℝ] q.re + q.imI • quaternionGroupTwoToQuaternion (a 1) +
        q.imJ • quaternionGroupTwoToQuaternion (xa 0) +
        q.imK • quaternionGroupTwoToQuaternion (xa 3) := by
      have h1 : (1 : ZMod (2 * 2)).val = 1 := by decide
      have h3 : (3 : ZMod (2 * 2)).val = 3 := by decide
      ext <;> simp [quaternionGroupTwoToQuaternion_a, quaternionGroupTwoToQuaternion_xa, h1, h3,
        Quaternion.coe_ofComplex, Quaternion.coeComplex, pow_succ]
    rw [hq, map_add, map_add, map_add, map_smul, map_smul, map_smul, AlgHom.commutes]
    exact add_mem (add_mem (add_mem (algebraMap_mem _ _) (Subalgebra.smul_mem _ (hmem _) _))
      (Subalgebra.smul_mem _ (hmem _) _)) (Subalgebra.smul_mem _ (hmem _) _)

/-- **The image algebra is Hamilton's quaternions**: `B(ρ) ≃ₐ[ℝ] ℍ`. -/
noncomputable def imageAlgebraEquivQuaternion :
    (quaternionGroupTwoRep.imageAlgebra ℝ).restrictScalars ℝ ≃ₐ[ℝ] ℍ[ℝ] :=
  (Subalgebra.equivOfEq _ _ restrictScalars_imageAlgebra_eq_range).trans
    (AlgEquiv.ofInjective Quaternion.toComplexEnd Quaternion.toComplexEnd_injective).symm

/-- The inverse of `imageAlgebraEquivQuaternion` sends `q` to `Quaternion.toComplexEnd q`. -/
@[simp]
theorem coe_imageAlgebraEquivQuaternion_symm_apply (q : ℍ[ℝ]) :
    ((imageAlgebraEquivQuaternion.symm q : _) : Module.End ℂ (Fin 2 → ℂ)) =
      Quaternion.toComplexEnd q := by
  simp [imageAlgebraEquivQuaternion]

/-- `imageAlgebraEquivQuaternion x` is the quaternion whose image in `End_ℂ(ℂ²)` is `x`. -/
@[simp]
theorem toComplexEnd_imageAlgebraEquivQuaternion
    (x : (quaternionGroupTwoRep.imageAlgebra ℝ).restrictScalars ℝ) :
    Quaternion.toComplexEnd (imageAlgebraEquivQuaternion x) = x := by
  rw [← coe_imageAlgebraEquivQuaternion_symm_apply, AlgEquiv.symm_apply_apply]

/-- The image algebra has no zero divisors, being a copy of `ℍ`. -/
instance instNoZeroDivisorsImageAlgebra :
    NoZeroDivisors (quaternionGroupTwoRep.imageAlgebra ℝ) :=
  -- `B(ρ)` and its restriction of scalars to `ℝ` have the same elements.
  MulEquiv.noZeroDivisors (A := quaternionGroupTwoRep.imageAlgebra ℝ) ℍ[ℝ]
    imageAlgebraEquivQuaternion.toMulEquiv

/-- **The Schur index is `2`**: `B(ρ)` is a division algebra, not a matrix algebra over `k(ρ)`. -/
theorem schurIndex_eq_two : quaternionGroupTwoRep.schurIndex ℝ = 2 := by
  have hdvd : quaternionGroupTwoRep.schurIndex ℝ ∣ 2 := by
    simpa using Representation.schurIndex_dvd_finrank ℝ quaternionGroupTwoRep
  refine ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left fun h ↦ ?_
  obtain ⟨n, ⟨e⟩⟩ := (TauCeti.Algebra.isSplittingField_self_iff _ _).mp
    ((Representation.schurIndex_eq_one_iff ℝ quaternionGroupTwoRep).mp h)
  -- Comparing dimensions, `n = 2`, and `M₂(k(ρ))` has zero divisors.
  have hn : n = 2 := by
    have h4 := e.toLinearEquiv.finrank_eq
    rw [Representation.finrank_imageAlgebra (Fact.out), Module.finrank_matrix,
      Module.finrank_self, Fintype.card_fin, Module.finrank_fin_fun] at h4
    nlinarith
  subst hn
  let E (i : Fin 2) : Matrix (Fin 2) (Fin 2) (quaternionGroupTwoRep.characterField ℝ) :=
    Matrix.single i i 1
  have hE (i : Fin 2) : e.symm (E i) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ e.symm.injective]
    intro h
    simpa [E] using congrFun (congrFun h i) i
  have h01 : e.symm (E 0) * e.symm (E 1) = 0 := by
    rw [← map_mul]
    simp [E]
  exact (mul_eq_zero.mp h01).elim (hE 0) (hE 1)

/-- **The Brauer class is nontrivial** although every trace of `ρ` is real. -/
theorem brauerClass_ne_one : quaternionGroupTwoRep.brauerClass ℝ ≠ 1 := by
  rw [ne_eq, Representation.brauerClass_eq_one_iff_schurIndex_eq_one, schurIndex_eq_two]
  decide

end TauCeti.Examples.QuaternionImageAlgebra
