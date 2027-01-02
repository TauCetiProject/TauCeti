/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Oper.Coordinate
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.FirstOrder
import Mathlib.Algebra.CharZero.Infinite

/-!
# The action of formal coordinates on functions of opers

Let `(h, e, f)` be an `sl₂` triple in a finite-dimensional Lie algebra `𝔤` over a field `K` of
characteristic zero, and suppose that `𝔤` is the direct sum of the eigenspaces of `ad ρ`, for
`ρ = h / 2`, at the integers. Fix a basis `p` of `ker (ad e)`. The connections
`d/dX + f + ∑ j, q j ⊗ p j` in Drinfeld–Sokolov normal form are given by tuples `q` of Laurent
series, and the functions of these tuples form the topological algebra
`TauCeti.LaurentCoordinateAlgebra ν K`. For a principal triple in the Lie algebra of a group of
adjoint type it is the algebra of functions on the opers on the trivial torsor over the punctured
disc (`TauCeti.Algebra.AlgebraicGroup.Oper.FunctionAlgebra`).

The group of formal coordinates acts on tuples from the right by the change of coordinate
`q ↦ q^φ` (`IsSl2Triple.operCoordinatesChange`), naturally in the coefficient algebra. This file
defines the resulting left action `u ↦ u(q^φ)` on functions, by automorphisms of topological
algebras.

## Main definitions

* `IsSl2Triple.operFunctionCoordChange`: the automorphism `u ↦ u(q^φ)` of the algebra of functions.

## Main results

* `IsSl2Triple.operFunctionCoordChange_mul`: the composition law.
* `IsSl2Triple.eval_operFunctionCoordChange_map`: the values of the action on functions.
* `IsSl2Triple.evalFirstOrder_operFunctionCoordChange`: the differential of the action.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.3 and §4.2.4.
-/

public section

noncomputable section

open HahnSeries LieAlgebra Module TauCeti TauCeti.LaurentCoordinateAlgebra TrivSqZeroExt
open scoped LaurentSeries

-- The coefficientwise `K`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace IsSl2Triple

variable {K 𝔤 ν : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [Fintype ν] {h e f : 𝔤} (t : IsSl2Triple h e f)
  (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K))
  (p : Basis ν K (ad K 𝔤 e).ker)

/-! ### The action on functions -/

/-- The change of coordinate on functions, as a homomorphism. -/
private def functionSubst (φ : FormalCoordinate K) :
    LaurentCoordinateAlgebra ν K →ₐ[K] LaurentCoordinateAlgebra ν K :=
  pullback (fun N ↦ t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K _) φ)
      (genericTuple ν K N)) (fun _ ↦ exists_isPoleBound _) fun N j ↦ by
    rw [map_operCoordinatesChange, ← FormalCoordinate.map_comp, AlgHom.comp_algebraMap]
    simp only [map_stageRestrict_genericTuple]

private theorem eval_functionSubst (φ : FormalCoordinate K) {S : Type*} [CommRing S] [Algebra K S]
    (q : ν → S⸨X⸩) (hq : ∃ N, IsPoleBound q N) (u : LaurentCoordinateAlgebra ν K) :
    eval q hq (t.functionSubst hρ p φ u) =
      eval (t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K S) φ) q)
        (exists_isPoleBound _) u := by
  obtain ⟨N, hN⟩ := id hq
  rw [functionSubst, eval_pullback _ _ _ hq hN]
  simp only [map_operCoordinatesChange, ← FormalCoordinate.map_comp, AlgHom.comp_algebraMap,
    map_stageEval_genericTuple hN]

private theorem functionSubst_one (u : LaurentCoordinateAlgebra ν K) :
    t.functionSubst hρ p 1 u = u :=
  ext_of_forall_eval_eq fun q hq ↦ by
    simp only [eval_functionSubst, map_one, operCoordinatesChange_one]

private theorem functionSubst_mul (φ ψ : FormalCoordinate K) (u : LaurentCoordinateAlgebra ν K) :
    t.functionSubst hρ p (φ * ψ) u = t.functionSubst hρ p φ (t.functionSubst hρ p ψ u) :=
  ext_of_forall_eval_eq fun q hq ↦ by
    simp only [eval_functionSubst, map_mul, operCoordinatesChange_mul]

/-- **The action of formal coordinates on functions of opers**: the automorphism `u ↦ u(q^φ)` of the
topological algebra of functions of the Drinfeld–Sokolov coordinates `q`, where `q^φ` is
`IsSl2Triple.operCoordinatesChange`. Its values are given by
`IsSl2Triple.eval_operFunctionCoordChange_map`. -/
def operFunctionCoordChange (φ : FormalCoordinate K) :
    LaurentCoordinateAlgebra ν K ≃A[K] LaurentCoordinateAlgebra ν K where
  __ := t.functionSubst hρ p φ
  invFun := t.functionSubst hρ p φ⁻¹
  left_inv u := (t.functionSubst_mul hρ p φ⁻¹ φ u).symm.trans <| by
    rw [inv_mul_cancel, functionSubst_one]
  right_inv u := (t.functionSubst_mul hρ p φ φ⁻¹ u).symm.trans <| by
    rw [mul_inv_cancel, functionSubst_one]
  continuous_toFun := continuous_pullback _ _ _
  continuous_invFun := continuous_pullback _ _ _

/-- **The values of the action**: over a commutative `K`-algebra `S`, the value at `q` of the
function `u` moved by `φ` is the value of `u` at `q^φ`. -/
theorem eval_operFunctionCoordChange_map (φ : FormalCoordinate K) {S : Type*} [CommRing S]
    [Algebra K S] (q : ν → S⸨X⸩) (hq : ∃ N, IsPoleBound q N) (u : LaurentCoordinateAlgebra ν K) :
    eval q hq (t.operFunctionCoordChange hρ p φ u) =
      eval (t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K S) φ) q)
        (exists_isPoleBound _) u :=
  t.eval_functionSubst hρ p φ q hq u

/-- The values of the action at the tuples of Laurent series over `K`. -/
@[simp]
theorem eval_operFunctionCoordChange (φ : FormalCoordinate K) (q : ν → K⸨X⸩)
    (hq : ∃ N, IsPoleBound q N) (u : LaurentCoordinateAlgebra ν K) :
    eval q hq (t.operFunctionCoordChange hρ p φ u) =
      eval (t.operCoordinatesChange hρ p φ q) (exists_isPoleBound _) u := by
  simpa using t.eval_operFunctionCoordChange_map hρ p φ q hq u

/-- **The differential of the action of formal coordinates on functions**: if `φ u` is the function
`q ↦ u(q^φ)`, then `(φ u)(q + ε w) = u(q^φ + ε (w^φ - 0^φ))`. -/
theorem evalFirstOrder_operFunctionCoordChange (φ : FormalCoordinate K) {S : Type*} [CommRing S]
    [Algebra K S] (q w : ν → S⸨X⸩) (u : LaurentCoordinateAlgebra ν K) :
    evalFirstOrder q w (exists_isPoleBound _) (exists_isPoleBound _)
        (t.operFunctionCoordChange hρ p φ u) =
      evalFirstOrder (t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K S) φ) q)
        (t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K S) φ) w -
          t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K S) φ) 0)
        (exists_isPoleBound _) (exists_isPoleBound _) u := by
  have hd (q w : ν → S⸨X⸩) :
      (fun j ↦ (dualNumberEquiv (A := S) S).symm (inl (q j) + inr (w j))) =
        fun j ↦ (q j).map (inlAlgHom K S S) +
          HahnSeries.C (DualNumber.eps : DualNumber S) * (w j).map (inlAlgHom K S S) := by
    ext j n <;> simp
  have hφ : FormalCoordinate.map (algebraMap K (DualNumber S)) φ =
      FormalCoordinate.map (inlAlgHom K S S : S →+* DualNumber S)
        (FormalCoordinate.map (algebraMap K S) φ) := by
    rw [← FormalCoordinate.map_comp, AlgHom.comp_algebraMap]
  have h0 (j : ν) := t.map_operCoordinatesChange hρ p (inlAlgHom K S S)
    (FormalCoordinate.map (algebraMap K S) φ) 0 j
  rw [evalFirstOrder_eq_eval _ _ (exists_isPoleBound _), eval_operFunctionCoordChange_map,
    evalFirstOrder_eq_eval _ _ (exists_isPoleBound _)]
  simp only [hd, hφ, operCoordinatesChange_add_C_mul, ← map_operCoordinatesChange]
  congr 2
  ext1 j
  simp only [← mapAlgHom_apply] at h0 ⊢
  rw [Pi.sub_apply, map_sub, h0]
  simp [Pi.zero_def]

@[simp]
theorem operFunctionCoordChange_one : t.operFunctionCoordChange hρ p 1 = .refl K _ :=
  ContinuousAlgEquiv.ext <| funext <| t.functionSubst_one hρ p

/-- **Formal coordinates act on functions of opers from the left**: `φ ∘ ψ` acts by `ψ` followed by
`φ`. -/
@[simp]
theorem operFunctionCoordChange_mul (φ ψ : FormalCoordinate K) :
    t.operFunctionCoordChange hρ p (φ * ψ) =
      (t.operFunctionCoordChange hρ p ψ).trans (t.operFunctionCoordChange hρ p φ) :=
  ContinuousAlgEquiv.ext <| funext <| t.functionSubst_mul hρ p φ ψ

@[simp]
theorem operFunctionCoordChange_symm (φ : FormalCoordinate K) :
    (t.operFunctionCoordChange hρ p φ).symm = t.operFunctionCoordChange hρ p φ⁻¹ :=
  ContinuousAlgEquiv.ext <| funext fun _ ↦ (rfl)

@[simp]
theorem operFunctionCoordChange_inv_apply_self (φ : FormalCoordinate K)
    (u : LaurentCoordinateAlgebra ν K) :
    t.operFunctionCoordChange hρ p φ⁻¹ (t.operFunctionCoordChange hρ p φ u) = u := by
  rw [← operFunctionCoordChange_symm, ContinuousAlgEquiv.symm_apply_apply]

@[simp]
theorem operFunctionCoordChange_apply_inv_self (φ : FormalCoordinate K)
    (u : LaurentCoordinateAlgebra ν K) :
    t.operFunctionCoordChange hρ p φ (t.operFunctionCoordChange hρ p φ⁻¹ u) = u := by
  rw [← operFunctionCoordChange_symm, ContinuousAlgEquiv.apply_symm_apply]

end IsSl2Triple
