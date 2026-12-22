/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Fuchsian.Discrete
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Arithmetic Fuchsian groups

An arithmetic Fuchsian group is conjugate to a group commensurable with the projective
norm-one image of a quaternion order over a totally real number field. This allows all
orders, but one can always choose a maximal order, as needed for covolume computations.
Discreteness follows from the corresponding result for norm-one images.

The name `Subgroup.IsArithmeticFuchsian` distinguishes this condition from Mathlib's
`Subgroup.IsArithmetic` for subgroups of the real general linear group commensurable with
the integral special linear group.

## References

* J. Voight, *Quaternion Algebras*, Chapter 38.
-/

public section

open scoped Quaternion MatrixGroups NumberField Pointwise
open TauCeti ConjAct

namespace Subgroup

/-- Arithmeticity in the real projective special linear group, allowing conjugation
and passage to commensurable subgroups. The splitting singles out the unique split
real place. -/
def IsArithmeticFuchsian (Γ : Subgroup PSL(2, ℝ)) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : NumberField k) (_ : NumberField.IsTotallyReal k)
    (a b : k) (S : RealSplitting k a b) (alg : Algebra (𝓞 k) ℍ[k,a,b])
    (_ : @IsScalarTower (𝓞 k) k ℍ[k,a,b] _ _ alg.toSMul)
    (Λ : Subalgebra (𝓞 k) ℍ[k,a,b]) (hΛ : IntegralOrder.IsOrder k Λ) (g : PSL(2, ℝ)),
    Commensurable (toConjAct g • Γ) (S.normOneImage hΛ)

variable {Γ Δ : Subgroup PSL(2, ℝ)}

/-- Witnesses for arithmeticity, with the scalar action of the order retained. -/
theorem isArithmeticFuchsian_iff :
    Γ.IsArithmeticFuchsian ↔
      ∃ (k : Type) (_ : Field k) (_ : NumberField k) (_ : NumberField.IsTotallyReal k)
        (a b : k) (S : RealSplitting k a b) (alg : Algebra (𝓞 k) ℍ[k,a,b])
        (_ : @IsScalarTower (𝓞 k) k ℍ[k,a,b] _ _ alg.toSMul)
        (Λ : Subalgebra (𝓞 k) ℍ[k,a,b]) (hΛ : IntegralOrder.IsOrder k Λ) (g : PSL(2, ℝ)),
        Commensurable (toConjAct g • Γ) (S.normOneImage hΛ) :=
  Iff.rfl

/-- A maximal order suffices to witness arithmeticity. -/
theorem isArithmeticFuchsian_iff_exists_isMaximalOrder :
    Γ.IsArithmeticFuchsian ↔
      ∃ (k : Type) (_ : Field k) (_ : NumberField k) (_ : NumberField.IsTotallyReal k)
        (a b : k) (S : RealSplitting k a b) (alg : Algebra (𝓞 k) ℍ[k,a,b])
        (_ : @IsScalarTower (𝓞 k) k ℍ[k,a,b] _ _ alg.toSMul)
        (Λ : Subalgebra (𝓞 k) ℍ[k,a,b]) (hΛ : IntegralOrder.IsMaximalOrder k Λ) (g : PSL(2, ℝ)),
        Commensurable (toConjAct g • Γ) (S.normOneImage hΛ.isOrder) := by
  rw [isArithmeticFuchsian_iff]
  constructor
  · rintro ⟨k, f, n, r, a, b, S, alg, ht, Λ, hΛ, g, h⟩
    have hd : b * QuadraticAlgebra.discr a 0 ≠ 0 := by
      simp [QuadraticAlgebra.discr_def, S.a_ne_zero, S.b_ne_zero]
    obtain ⟨M, -, hM⟩ := hΛ.exists_le_isMaximalOrder
      (TauCeti.QuaternionAlgebra.nondegenerate_regularTraceForm_of_j_sq_mul_discr_ne_zero hd)
    exact ⟨k, f, n, r, a, b, S, alg, ht, M, hM, g,
      h.trans (S.normOneImage_commensurable hΛ hM.isOrder)⟩
  · rintro ⟨k, f, n, r, a, b, S, alg, ht, Λ, hΛ, g, h⟩
    exact ⟨k, f, n, r, a, b, S, alg, ht, Λ, hΛ.isOrder, g, h⟩

/-- Arithmeticity is invariant under commensurability. -/
theorem Commensurable.isArithmeticFuchsian_iff (h : Γ.Commensurable Δ) :
    Γ.IsArithmeticFuchsian ↔ Δ.IsArithmeticFuchsian := by
  simp only [Subgroup.isArithmeticFuchsian_iff]
  repeat' apply exists_congr; intro
  exact ⟨(h.symm.smul _).trans, (h.smul _).trans⟩

/-- Every finite-index subgroup of an arithmetic Fuchsian group is arithmetic. -/
theorem IsArithmeticFuchsian.of_isFiniteRelIndex (hΓ : Γ.IsArithmeticFuchsian)
    (hle : Δ ≤ Γ) [Δ.IsFiniteRelIndex Γ] : Δ.IsArithmeticFuchsian := by
  have h : Δ.Commensurable Γ := ⟨inferInstance, isFiniteRelIndex_of_le_left Δ hle⟩
  exact h.isArithmeticFuchsian_iff.mpr hΓ

/-- Arithmeticity is invariant under conjugation in the projective special linear group. -/
@[simp]
theorem isArithmeticFuchsian_conjAct_smul_iff (g : PSL(2, ℝ)) :
    (toConjAct g • Γ : Subgroup PSL(2, ℝ)).IsArithmeticFuchsian ↔ Γ.IsArithmeticFuchsian := by
  simp only [isArithmeticFuchsian_iff, smul_smul, ← map_mul]
  -- Right multiplication reindexes the conjugating element.
  have reindex (H : Subgroup PSL(2, ℝ)) := (mul_right_surjective g).exists
    (p := fun c => Commensurable (toConjAct c • Γ) H)
  simp only [← reindex]

/-- Every arithmetic Fuchsian group is discrete. -/
theorem IsArithmeticFuchsian.discreteTopology (hΓ : Γ.IsArithmeticFuchsian) :
    DiscreteTopology Γ := by
  obtain ⟨k, _, _, _, a, b, S, alg, ht, Λ, hΛ, g, h⟩ := isArithmeticFuchsian_iff.mp hΓ
  have : DiscreteTopology (toConjAct g • Γ : Subgroup PSL(2, ℝ)) :=
    h.discreteTopology_iff.mpr (S.discreteTopology_normOneImage hΛ)
  exact discreteTopology_of_conjAct_smul_eq (H := toConjAct g • Γ) (g := g⁻¹) (by simp)

end Subgroup

/-- The projective norm-one image of any order over a totally real number field is arithmetic. -/
theorem TauCeti.RealSplitting.isArithmeticFuchsian_normOneImage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {a b : k} (S : RealSplitting k a b) [alg : Algebra (𝓞 k) ℍ[k,a,b]]
    [ht : @IsScalarTower (𝓞 k) k ℍ[k,a,b] _ _ alg.toSMul]
    {Λ : Subalgebra (𝓞 k) ℍ[k,a,b]} (hΛ : IntegralOrder.IsOrder k Λ) :
    (S.normOneImage hΛ).IsArithmeticFuchsian :=
  Subgroup.isArithmeticFuchsian_iff.mpr
    ⟨k, _, inferInstance, inferInstance, a, b, S, alg, ht, Λ, hΛ, 1,
      by simp [Subgroup.Commensurable.refl]⟩
