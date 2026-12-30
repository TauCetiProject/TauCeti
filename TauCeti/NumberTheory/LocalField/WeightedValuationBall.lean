/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.NumberTheory.LocalField.RealAddValuation
import TauCeti.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Order.Preorder.Chain

/-!
# Weighted valuation balls in a basis

The closed balls of a split norm give the lattices of a chain in the building of `GL(V)`.

## Main results

For an irreducible element of the valuation ring,
`TauCeti.mem_integer_inv_zpow_mul_iff_le_normalizedRealAddVal_of_irreducible` tests a real
valuation bound by integrality. For a finite basis over a nonarchimedean local field,
`Module.Basis.weightedValuationBall`
uses arbitrary real weights. Given a uniformizer, `Module.Basis.weightedValuationBall_eq_span`
gives the generators of each ball. Each ball is a full lattice. The theorems
`Module.Basis.smul_weightedValuationBall` and `Module.Basis.isChain_range_weightedValuationBall`
give scalar stability and the chain property.

## References

* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local II*, §§1.1, 1.4–1.5.
* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  §1.1.9.
-/

public section

open ValuativeRel IsNonarchimedeanLocalField TauCeti
open scoped Pointwise

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- For an irreducible `π` in the valuation ring, dividing by `π ^ ⌈s⌉` gives an integral element
exactly when the normalized valuation is at least `s`. -/
theorem mem_integer_inv_zpow_mul_iff_le_normalizedRealAddVal_of_irreducible
    {π : 𝒪[K]} (hπ : Irreducible π) (a : K) (s : ℝ) :
    ((π : K) ^ ⌈s⌉)⁻¹ * a ∈ 𝒪[K] ↔ (s : WithTop ℝ) ≤ (valuation K).normalizedRealAddVal a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [mul_zero, AddValuation.map_zero]
    exact iff_of_true (zero_mem _) le_top
  have hπ0 : (π : K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  rw [mem_integer_iff_normalizedRealAddVal_valuation_nonneg, ← zpow_neg, AddValuation.map_mul,
    normalizedRealAddVal_valuation_zpow_of_ne_zero hπ0,
    normalizedRealAddVal_valuation_irreducible hπ]
  simp only [normalizedRealAddVal_valuation_of_ne_zero ha, WithTop.untop₀_one, mul_one,
    Int.cast_neg, ← WithTop.coe_add, WithTop.coe_nonneg, WithTop.coe_le_coe]
  rw [add_comm, ← sub_eq_add_neg, sub_nonneg, Int.cast_le, Int.ceil_le]

end TauCeti

namespace Module.Basis

variable {K : Type*} {V : Type*} {ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  (b : Basis ι K V) (w : ι → ℝ) (r : ℝ)

/-- The ceiling exponents scale the basis by units when `π` is nonzero. -/
private theorem zpow_smul_eq_unitsSMul {π : K} (hπ0 : π ≠ 0) :
    (fun i => π ^ ⌈r - w i⌉ • b i) =
      b.unitsSMul (fun i => Units.mk0 π hπ0 ^ ⌈r - w i⌉) := by
  funext i
  rw [Basis.unitsSMul_apply, Units.smul_def, Units.val_zpow_eq_zpow_val, Units.val_mk0]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Module 𝒪[K] V] [IsScalarTower 𝒪[K] K V] [Fintype ι]

/-- The closed ball at level `r` for the minimum of the coordinate valuations shifted by
the weights `w`. Its membership criterion is `mem_weightedValuationBall`. -/
noncomputable def weightedValuationBall : Submodule 𝒪[K] V :=
  Submodule.span 𝒪[K] {x | (r : WithTop ℝ) ≤ Finset.univ.inf fun i =>
    (valuation K).normalizedRealAddVal (b.repr x i) + w i}

/-- At level `r`, the weighted coordinate bound cuts out the span of the basis scaled by the
powers of a uniformizer `π` with exponents `⌈r - w i⌉`. -/
theorem coe_span_range_zpow_smul_eq_setOf_le_inf {π : 𝒪[K]} (hπ : Irreducible π) :
    (Submodule.span 𝒪[K] (Set.range fun i => (π : K) ^ ⌈r - w i⌉ • b i) : Set V) =
      {x | (r : WithTop ℝ) ≤ Finset.univ.inf fun i =>
        (valuation K).normalizedRealAddVal (b.repr x i) + w i} := by
  have hπ0 : (π : K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  rw [b.zpow_smul_eq_unitsSMul w r hπ0]
  ext x
  rw [SetLike.mem_coe, Basis.mem_span_iff_repr_mem, Set.mem_ofPred_eq, Finset.le_inf_iff]
  simp only [Finset.mem_univ, true_implies, Basis.repr_unitsSMul, Units.smul_def,
    Units.val_inv_eq_inv_val, smul_eq_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  refine forall_congr' fun i => ?_
  have hmem : ∀ a : K, a ∈ Set.range (algebraMap 𝒪[K] K) ↔ a ∈ 𝒪[K] :=
    fun _ => ⟨fun ⟨a, h⟩ => h ▸ a.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rw [hmem, mem_integer_inv_zpow_mul_iff_le_normalizedRealAddVal_of_irreducible hπ,
    ← WithTop.add_le_add_iff_right (z := (w i : WithTop ℝ)) WithTop.coe_ne_top,
    ← WithTop.coe_add, sub_add_cancel]

/-- For an irreducible `π` of the valuation ring, the weighted ball is the integral span of the
vectors `π ^ ⌈r - w i⌉ • b i`. -/
theorem weightedValuationBall_eq_span {π : 𝒪[K]} (hπ : Irreducible π) :
    b.weightedValuationBall w r =
      Submodule.span 𝒪[K] (Set.range fun i => (π : K) ^ ⌈r - w i⌉ • b i) := by
  rw [weightedValuationBall, ← b.coe_span_range_zpow_smul_eq_setOf_le_inf w r hπ,
    Submodule.span_eq]

/-- Membership in the weighted ball is the lower bound on the weighted coordinate minimum. -/
@[simp]
theorem mem_weightedValuationBall {x : V} :
    x ∈ b.weightedValuationBall w r ↔ (r : WithTop ℝ) ≤ Finset.univ.inf fun i =>
      (valuation K).normalizedRealAddVal (b.repr x i) + w i := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [b.weightedValuationBall_eq_span w r hπ, ← SetLike.mem_coe,
    b.coe_span_range_zpow_smul_eq_setOf_le_inf w r hπ, Set.mem_ofPred_eq]

/-- Each weighted ball for a finite basis is a full lattice, including for the empty basis. -/
instance isFullLattice_weightedValuationBall : (b.weightedValuationBall w r).IsFullLattice K := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hπ0 : (π : K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  rw [b.weightedValuationBall_eq_span w r hπ, b.zpow_smul_eq_unitsSMul w r hπ0]
  infer_instance

/-- Multiplication by a field unit shifts the level by its normalized additive valuation. -/
theorem smul_weightedValuationBall (t : Kˣ) :
    t • b.weightedValuationBall w r =
      b.weightedValuationBall w (r + (normalizedValuation K t).toAdd) := by
  ext x
  obtain ⟨y, rfl⟩ := MulAction.surjective t x
  refine Iff.trans (Submodule.smul_mem_pointwise_smul_iff₀ t.ne_zero (b.weightedValuationBall w r)
    y) ?_
  rw [mem_weightedValuationBall, mem_weightedValuationBall]
  simp only [Finset.le_inf_iff, Units.smul_def, map_smul, smul_apply, smul_eq_mul,
    AddValuation.map_mul, normalizedRealAddVal_valuation_coe_unit, WithTop.coe_add]
  simp only [add_comm (r : WithTop ℝ), add_assoc, WithTop.add_le_add_iff_left WithTop.coe_ne_top]

/-- The weighted balls shrink as the level increases. -/
theorem weightedValuationBall_antitone : Antitone (fun r => b.weightedValuationBall w r) :=
  fun _ _ h _ hx => (b.mem_weightedValuationBall w _).mpr
    ((WithTop.coe_le_coe.mpr h).trans ((b.mem_weightedValuationBall w _).mp hx))

/-- The weighted balls form a chain under inclusion. -/
theorem isChain_range_weightedValuationBall :
    IsChain (· ≤ ·) (Set.range (fun r => b.weightedValuationBall w r)) :=
  (b.weightedValuationBall_antitone w).isChain_range

end Module.Basis
