/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import TauCeti.Algebra.Vertex.Comparison.Fields
public import TauCeti.Algebra.Vertex.Module.Identities

/-!
# Smooth affine current actions as local fields

We use the purely even presentation of the affine current algebra in Li,
*Local Systems of Vertex Operators, Vertex Superalgebras and Modules*,
§4.3, equations (4.3.4) and (4.3.10). A smooth action in this presentation
gives native fields on its original carrier. The two singular products are
the current of the bracket and the scalar central term.

The truncation is pointwise in the Lie element and action vector. The coefficient
conversion uses the same carrier as the given representation. The passage
through two-variable formal distributions adapts the
current calculation in `VOA/Maintained/Examples/AffineGeneral/Currents.lean`
at the Apache-2.0 revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1 of
jcguu95/Lean_VOA, by Fedor K. Popov and Leonardo Rastelli.
The source Claude disclosure is retained.
-/

public section

open scoped VertexOperator

namespace TauCeti

/-- Smooth affine Lie algebra action, given on the loop generators and with
the central generator acting by the specified level. -/
structure SmoothAffineAction {𝔤 M : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [AddCommGroup M] [Module ℂ M] (κ : LinearMap.BilinForm ℂ 𝔤) (level : ℂ) where
  /-- The operator on the module corresponding to the loop generator at an integer mode. -/
  mode : ℤ → 𝔤 →ₗ[ℂ] Module.End ℂ M
  /-- High modes vanish for each fixed Lie element and module vector. -/
  smooth : ∀ a x, ∃ N : ℤ, ∀ n, N ≤ n → mode n a x = 0
  /-- The signed affine commutator with the scalar action of the center. -/
  lie_mode : ∀ a b m n,
    ⁅mode m a, mode n b⁆ = mode (m + n) ⁅a, b⁆ +
      if m + n = 0 then m • ((level * κ a b) • LinearMap.id) else 0

namespace SmoothAffineAction

variable {𝔤 M : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [AddCommGroup M] [Module ℂ M]
  {κ : LinearMap.BilinForm ℂ 𝔤} {level : ℂ} (J : SmoothAffineAction (M := M) κ level)

open VertexOperator

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An actual representation of a Lie algebra with affine loop generators gives a
smooth current action when high loop modes vanish and the center acts by the level. -/
def ofRepresentation {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (loop : ℤ → 𝔤 →ₗ[ℂ] L) (center : L) (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (hloop : ∀ a b m n, ⁅loop m a, loop n b⁆ =
      loop (m + n) ⁅a, b⁆ + if m + n = 0 then m • (κ a b • center) else 0)
    (hcenter : ρ center = level • LinearMap.id)
    (hsmooth : ∀ a x, ∃ N : ℤ, ∀ n, N ≤ n → ρ (loop n a) x = 0) :
    SmoothAffineAction (M := M) κ level where
  mode n := ρ.toLinearMap.comp (loop n)
  smooth := hsmooth
  lie_mode a b m n := by
    change ⁅ρ (loop m a), ρ (loop n b)⁆ = _
    rw [← ρ.map_lie, hloop, map_add]
    change ρ (loop (m + n) ⁅a, b⁆) + _ = ρ (loop (m + n) ⁅a, b⁆) + _
    by_cases h : m + n = 0
    · simp [h, hcenter, smul_smul, mul_comm]
    · simp [h]

/-- The native current field of each Lie algebra element. -/
noncomputable def field : 𝔤 →ₗ[ℂ] VertexOperator ℂ M :=
  VertexCoefficientComparison.toNativeFields (LinearMap.pi fun k ↦ J.mode (-k - 1)) <| by
    rw [VertexCoefficientComparison.isRegular_iff]
    intro a x
    obtain ⟨N, hN⟩ := J.smooth a x
    exact ⟨N, fun n hn ↦ by
      simpa only [LinearMap.pi_apply, neg_sub, sub_neg_eq_add, add_sub_cancel_left] using hN n hn⟩

/-- The normalized coefficients are the original affine modes on the same carrier. -/
@[simp]
theorem ncoeff_field (a : 𝔤) (n : ℤ) : (J.field a)[[n]] = J.mode n a := by
  rw [field, VertexCoefficientComparison.ncoeff_toNativeFields]
  simp only [LinearMap.pi_apply, neg_sub, sub_neg_eq_add, add_sub_cancel_left]

/-- The extracted action mode is the given operator of the loop generator. -/
@[simp]
theorem mode_ofRepresentation {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (loop : ℤ → 𝔤 →ₗ[ℂ] L) (center : L) (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (hloop : ∀ a b m n, ⁅loop m a, loop n b⁆ =
      loop (m + n) ⁅a, b⁆ + if m + n = 0 then m • (κ a b • center) else 0)
    (hcenter : ρ center = level • LinearMap.id)
    (hsmooth : ∀ a x, ∃ N : ℤ, ∀ n, N ≤ n → ρ (loop n a) x = 0) (a : 𝔤) (n : ℤ) :
    (ofRepresentation loop center ρ hloop hcenter hsmooth).mode n a = ρ (loop n a) := by
  rw [ofRepresentation]
  rfl

/-- The two terms are the residue fields of orders zero and one. -/
theorem commutatorDistribution_field (a b : 𝔤) :
    (J.field a).commutatorDistribution (J.field b) =
      FormalDistribution.deltaTerm 0 (fun n ↦ (J.field ⁅a, b⁆)[[n]]) +
      FormalDistribution.deltaTerm 1 (fun n ↦ ((level * κ a b) • idField)[[n]]) := by
  funext m n
  simp only [commutatorDistribution_apply, ncoeff_field, Pi.add_apply,
    FormalDistribution.deltaTerm_apply, Ring.choose_zero_right, one_smul, Int.ofNat_zero, sub_zero]
  rw [← Ring.lie_def, J.lie_mode]
  simp only [Ring.choose_one_right, map_smul, Pi.smul_apply, ncoeff_idField, Int.ofNat_one]
  change J.mode (m + n) ⁅a, b⁆ +
      (if m + n = 0 then m • ((level * κ a b) • (1 : Module.End ℂ M)) else 0) = _
  by_cases h : m + n = 0
  · simp [h]
  · simp [h, show m + n - 1 ≠ -1 by omega]

/-- Any pair of currents is local of order at most two on the original smooth module. -/
theorem field_isLocalOfOrder (a b : 𝔤) : (J.field a).IsLocalOfOrder (J.field b) 2 := by
  rw [isLocalOfOrder_iff_mulSub_pow_eq_zero, J.commutatorDistribution_field, map_add,
    FormalDistribution.mulSub_pow_deltaTerm_eq_zero (by decide : 0 < 2),
    FormalDistribution.mulSub_pow_deltaTerm_eq_zero (by decide : 1 < 2), add_zero]

/-- The zero product is the current of the Lie bracket. -/
theorem nthProduct_zero_field (a b : 𝔤) :
    nthProduct 0 (J.field a) (J.field b) = J.field ⁅a, b⁆ := by
  apply ext_ncoeff
  intro n
  rw [nthProduct_zero, ncoeff_nonnegResidueProduct_eq_residue,
    J.commutatorDistribution_field, map_add]
  simp

/-- The first product is precisely the scalar central term. -/
theorem nthProduct_one_field (a b : 𝔤) :
    nthProduct 1 (J.field a) (J.field b) = (level * κ a b) • idField := by
  apply ext_ncoeff
  intro n
  rw [nthProduct_one, ncoeff_nonnegResidueProduct_eq_residue, J.commutatorDistribution_field,
    map_add, pow_one, map_add, FormalDistribution.mulSub_deltaTerm_zero,
    FormalDistribution.mulSub_deltaTerm_succ]
  simp

/-- All remaining singular products vanish. -/
theorem nthProduct_field_eq_zero (a b : 𝔤) {n : ℤ} (hn : 2 ≤ n) :
    nthProduct n (J.field a) (J.field b) = 0 :=
  (J.field_isLocalOfOrder a b).nthProduct_eq_zero hn

/-- A single locality factor suffices exactly when the central field acts as zero. -/
theorem field_isLocalOfOrder_one_iff (a b : 𝔤) :
    (J.field a).IsLocalOfOrder (J.field b) 1 ↔ (level * κ a b) • (idField : VertexOperator ℂ M) = 0 := by
  constructor
  · intro hloc
    rw [← J.nthProduct_one_field a b]
    exact hloc.nthProduct_eq_zero (by decide)
  · intro h
    rw [isLocalOfOrder_iff_mulSub_pow_eq_zero, J.commutatorDistribution_field, pow_one, map_add,
      FormalDistribution.mulSub_deltaTerm_zero, FormalDistribution.mulSub_deltaTerm_succ]
    simp only [zero_add, h, map_zero, Pi.zero_apply]
    exact map_zero (FormalDistribution.deltaTerm 0)

/-- At a nonzero central coefficient on a nonzero carrier, order two is sharp. -/
theorem not_field_isLocalOfOrder_one [Nontrivial M] (a b : 𝔤)
    (h : level * κ a b ≠ 0) : ¬ (J.field a).IsLocalOfOrder (J.field b) 1 := by
  intro hloc
  have hz := (J.field_isLocalOfOrder_one_iff a b).1 hloc
  have hn : (level * κ a b) • (1 : Module.End ℂ M) = 0 := by
    simpa only [map_smul, Pi.smul_apply, ncoeff_idField, ite_true, map_zero, Pi.zero_apply]
      using congrArg (fun F : VertexOperator ℂ M ↦ F[[-1]]) hz
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hv : (level * κ a b) • x = 0 := congrArg (fun f : Module.End ℂ M ↦ f x) hn
  exact hx ((smul_eq_zero.mp hv).resolve_left h)

section WeakModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
  (B : A.WeakModule M) (current : 𝔤 →ₗ[ℂ] V)

/-- Restrict a native weak-module action to states with the affine singular products. -/
def ofWeakModule
    (hzero : ∀ a b, ((A.field (current a))[[0]]) (current b) = current ⁅a, b⁆)
    (hone : ∀ a b, ((A.field (current a))[[1]]) (current b) = (level * κ a b) • A.vacuum)
    (hhigh : ∀ a b (j : ℕ), 2 ≤ j → ((A.field (current a))[[(j : ℤ)]]) (current b) = 0) :
    SmoothAffineAction (M := M) κ level where
  mode n := (LinearMap.proj n).comp (ncoeff.comp (B.field.comp current))
  smooth a x := by
    obtain ⟨N, hN⟩ := (B.field (current a)).exists_forall_ncoeff_apply_eq_zero x
    exact ⟨N, hN⟩
  lie_mode a b m n := by
    change ⁅(B.field (current a))[[m]], (B.field (current b))[[n]]⁆ =
      (B.field (current ⁅a, b⁆))[[m + n]] +
        (if m + n = 0 then m • ((level * κ a b) • (1 : Module.End ℂ M)) else 0)
    rw [B.lie_ncoeff_field_eq_sum (current a) (current b) m n (hhigh a b)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.cast_zero, Nat.cast_one, hzero, hone,
      Ring.choose_zero_right, one_smul, sub_zero, Ring.choose_one_right,
      map_smul, Pi.smul_apply, B.ncoeff_field_vacuum]
    by_cases h : m + n = 0
    · simp [h]
    · simp [h, show m + n - 1 ≠ -1 by omega]

/-- The currents extracted from the affine modes of a weak module are the original
restricted fields of that same module. -/
theorem field_ofWeakModule
    (hzero : ∀ a b, ((A.field (current a))[[0]]) (current b) = current ⁅a, b⁆)
    (hone : ∀ a b, ((A.field (current a))[[1]]) (current b) = (level * κ a b) • A.vacuum)
    (hhigh : ∀ a b (j : ℕ), 2 ≤ j → ((A.field (current a))[[(j : ℤ)]]) (current b) = 0)
    (a : 𝔤) :
    (ofWeakModule B current hzero hone hhigh).field a = B.field (current a) := by
  apply ext_ncoeff
  intro n
  rw [ncoeff_field]
  rfl

end WeakModule

end SmoothAffineAction
end TauCeti
