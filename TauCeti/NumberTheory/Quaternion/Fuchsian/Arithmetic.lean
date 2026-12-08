/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.NumberTheory.Quaternion.Fuchsian.NormOneImage
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral
import TauCeti.NumberTheory.Quaternion.Fuchsian.Discrete
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Arithmetic Fuchsian groups and integral traces

A subgroup of `PSL(2, ℝ)` is arithmetic if some conjugate is commensurable with the
projective norm-one group of a quaternion order over a totally real number field, with
the quaternion algebra split at exactly one real place. Arithmeticity is invariant under
commensurability and conjugacy, and implies discreteness.

Every determinant-one lift of an element of an arithmetic subgroup is integral as a matrix
over `ℤ`. A positive power of a conjugate of the lift comes from the quaternion order,
up to a central sign. Integrality then descends from the power to the matrix itself, so
its trace and the traces of its powers are algebraic integers.

## References

* J. Voight, *Quaternion Algebras*, §38.3, for arithmetic Fuchsian groups.
* C. Maclachlan and A. W. Reid, *The Arithmetic of Hyperbolic 3-Manifolds*, §8.3, for
  the use of integral traces in arithmeticity criteria.
-/

public section

open Matrix NumberField TauCeti
open scoped MatrixGroups NumberField Pointwise Quaternion

namespace Subgroup

/-- A subgroup of `PSL(2, ℝ)` is arithmetic Fuchsian if a conjugate is commensurable with
the projective norm-one image of an order in a quaternion algebra over a totally real
number field split at exactly one real place. -/
def IsArithmeticFuchsian (Γ : Subgroup PSL(2, ℝ)) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : NumberField k), IsTotallyReal k ∧
    ∃ (a b : k) (S : RealSplitting k a b) (O : Subalgebra (𝓞 k) ℍ[k,a,b])
      (hO : IntegralOrder.IsOrder k O) (c : PSL(2, ℝ)),
        (ConjAct.toConjAct c • Γ).Commensurable (S.normOneImage hO)

variable {Γ Δ : Subgroup PSL(2, ℝ)}

/-- Arithmeticity is witnessed by a totally real number field, a real splitting, a quaternion
order, and a conjugacy to a group commensurable with the order's projective norm-one group. -/
theorem isArithmeticFuchsian_iff : Γ.IsArithmeticFuchsian ↔
    ∃ (k : Type) (_ : Field k) (_ : NumberField k), IsTotallyReal k ∧
      ∃ (a b : k) (S : RealSplitting k a b) (O : Subalgebra (𝓞 k) ℍ[k,a,b])
        (hO : IntegralOrder.IsOrder k O) (c : PSL(2, ℝ)),
          (ConjAct.toConjAct c • Γ).Commensurable (S.normOneImage hO) :=
  (Iff.rfl)

/-- Commensurable subgroups of `PSL(2, ℝ)` have the same arithmeticity. -/
theorem Commensurable.isArithmeticFuchsian_iff (h : Γ.Commensurable Δ) :
    Γ.IsArithmeticFuchsian ↔ Δ.IsArithmeticFuchsian := by
  have transfer {H K : Subgroup PSL(2, ℝ)} (hHK : H.Commensurable K) :
      H.IsArithmeticFuchsian → K.IsArithmeticFuchsian := by
    rintro ⟨k, hField, hNumberField, hReal, a, b, S, O, hO, c, hΓ⟩
    exact ⟨k, hField, hNumberField, hReal, a, b, S, O, hO, c,
      (hHK.symm.smul (ConjAct.toConjAct c)).trans hΓ⟩
  exact ⟨transfer h, transfer h.symm⟩

/-- Conjugation in `PSL(2, ℝ)` preserves arithmeticity. -/
@[simp]
theorem isArithmeticFuchsian_conjAct_smul_iff (c : PSL(2, ℝ)) :
    (ConjAct.toConjAct c • Γ).IsArithmeticFuchsian ↔ Γ.IsArithmeticFuchsian := by
  have transfer (H : Subgroup PSL(2, ℝ)) (g : PSL(2, ℝ)) :
      H.IsArithmeticFuchsian → (ConjAct.toConjAct g • H).IsArithmeticFuchsian := by
    rintro ⟨k, hField, hNumberField, hReal, a, b, S, O, hO, d, hd⟩
    refine ⟨k, hField, hNumberField, hReal, a, b, S, O, hO, d * g⁻¹, ?_⟩
    simpa only [smul_smul, ← map_mul, inv_mul_cancel_right] using hd
  exact ⟨fun h => by simpa [smul_smul, ← map_mul] using transfer _ c⁻¹ h, transfer _ c⟩

/-- A finite-index subgroup of an arithmetic Fuchsian group is arithmetic. -/
theorem IsArithmeticFuchsian.of_isFiniteRelIndex (hΓ : Γ.IsArithmeticFuchsian) (hle : Δ ≤ Γ)
    [Δ.IsFiniteRelIndex Γ] : Δ.IsArithmeticFuchsian := by
  have h : Δ.Commensurable Γ := ⟨inferInstance, isFiniteRelIndex_of_le_left Δ hle⟩
  exact h.isArithmeticFuchsian_iff.mpr hΓ

/-- Arithmetic Fuchsian subgroups are discrete. -/
theorem IsArithmeticFuchsian.discreteTopology (hΓ : Γ.IsArithmeticFuchsian) :
    DiscreteTopology Γ := by
  obtain ⟨k, hField, hNumberField, hReal, a, b, S, O, hO, c, hc⟩ := hΓ
  have : DiscreteTopology (ConjAct.toConjAct c • Γ : Subgroup PSL(2, ℝ)) :=
    hc.discreteTopology_iff.mpr (S.discreteTopology_normOneImage hO)
  have heq : ConjAct.toConjAct c⁻¹ • (ConjAct.toConjAct c • Γ) = Γ := by
    rw [map_inv, inv_smul_smul]
  exact discreteTopology_of_conjAct_smul_eq heq

end Subgroup

namespace TauCeti.RealSplitting

variable {k : Type*} [Field k] [NumberField k] {a b : k} (S : RealSplitting k a b)
  {O : Subalgebra (𝓞 k) ℍ[k,a,b]}

/-- Either determinant-one lift of a class in the projective norm-one image of a quaternion
order is integral over `ℤ` as a real matrix. -/
theorem isIntegral_coe_of_mem_liftSL_normOneImage (hO : IntegralOrder.IsOrder k O)
    {g : SL(2, ℝ)} (hg : g ∈ (S.normOneImage hO).liftSL) :
    IsIntegral ℤ (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨x, hx, heq⟩ := (S.mem_normOneImage hO).mp (Subgroup.mem_liftSL.mp hg)
  have hxℤ : IsIntegral ℤ (x : ℍ[k,a,b]) :=
    @isIntegral_trans ℤ (𝓞 k) ℍ[k,a,b] _ _ _ _ _ _
      (IsScalarTower.of_algebraMap_eq fun i => by simp) _ x (hO.isIntegral hx)
  have hxint := hxℤ.map S.splitting.toIntAlgHom
  rcases ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp heq with h | h
  · rwa [h, coe_unitaryToSpecialLinear_apply]
  · rw [h, SpecialLinearGroup.coe_neg, coe_unitaryToSpecialLinear_apply]
    exact hxint.neg

/-- The projective norm-one image of a quaternion order over a totally real number field
is arithmetic Fuchsian. -/
theorem isArithmeticFuchsian_normOneImage {K : Type} [Field K] [NumberField K]
    [IsTotallyReal K] {a b : K} (S : RealSplitting K a b) {O : Subalgebra (𝓞 K) ℍ[K,a,b]}
    (hO : IntegralOrder.IsOrder K O) : (S.normOneImage hO).IsArithmeticFuchsian :=
  ⟨K, inferInstance, inferInstance, inferInstance, a, b, S, O, hO, 1,
    by simpa only [map_one, one_smul] using Subgroup.Commensurable.refl (S.normOneImage hO)⟩

end TauCeti.RealSplitting

namespace Subgroup.IsArithmeticFuchsian

variable {Γ : Subgroup PSL(2, ℝ)}

/-- Every determinant-one lift of an element of an arithmetic Fuchsian subgroup is integral
over `ℤ` as a real matrix. -/
theorem isIntegral_coe_of_mem_liftSL (hΓ : Γ.IsArithmeticFuchsian) {g : SL(2, ℝ)}
    (hg : g ∈ Γ.liftSL) : IsIntegral ℤ (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨k, hField, hNumberField, _, a, b, S, O, hO, c, hc⟩ := hΓ
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective c
  let D := S.normOneImage hO
  have hindex : D.liftSL.IsFiniteRelIndex (ConjAct.toConjAct p • Γ.liftSL) := by
    rw [← liftSL_conjAct_smul, liftSL_def, liftSL_def]
    exact (hc.comap (QuotientGroup.mk' _)).2
  have hmem := smul_mem_pointwise_smul g (ConjAct.toConjAct p) Γ.liftSL hg
  obtain ⟨m, hm, -, hmD⟩ := D.liftSL.exists_pow_mem_of_relIndex_ne_zero
    hindex.relIndex_ne_zero hmem
  have hint := S.isIntegral_coe_of_mem_liftSL_normOneImage hO hmD.1
  -- Undo conjugation by mapping the integral power through the inverse ring automorphism.
  let f := (MulSemiringAction.toRingHom (ConjAct SL(2, ℝ)) (Matrix (Fin 2) (Fin 2) ℝ)
    (ConjAct.toConjAct p⁻¹)).toIntAlgHom
  apply IsIntegral.of_pow hm
  have heq : f (((ConjAct.toConjAct p • g) ^ m : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) ^ m := by
    calc
      _ = ((ConjAct.toConjAct p⁻¹ • (ConjAct.toConjAct p • g) ^ m : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ) := by
        simp only [f, RingHom.toIntAlgHom_apply, MulSemiringAction.toRingHom_apply,
          ConjAct.smul_def, ConjAct.specialLinearGroup_smul_def, SpecialLinearGroup.coe_mul]
      _ = _ := by rw [← smul_pow', map_inv, inv_smul_smul, SpecialLinearGroup.coe_pow]
  exact heq ▸ hint.map f

/-- For each determinant-one lift of an element of an arithmetic Fuchsian subgroup, the
trace of any natural power is an algebraic integer. Power one gives the ordinary trace,
and power two gives the squared trace. -/
theorem isIntegral_trace_pow_of_mem_liftSL (hΓ : Γ.IsArithmeticFuchsian) {g : SL(2, ℝ)}
    (hg : g ∈ Γ.liftSL) (n : ℕ) : IsIntegral ℤ (((g : Matrix (Fin 2) (Fin 2) ℝ) ^ n).trace) :=
  Matrix.isIntegral_trace ((hΓ.isIntegral_coe_of_mem_liftSL hg).pow n)

end Subgroup.IsArithmeticFuchsian
