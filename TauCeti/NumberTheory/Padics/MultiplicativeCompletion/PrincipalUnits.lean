/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.TensorProduct
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Principal units in the kernel of the multiplicative tensor comparison

For a nonarchimedean local field `K` of residue characteristic different from `p`,
every principal unit is a `p^m`-th power for every `m`. Thus the entire algebraic tensor
product of the principal units with `ℤ_[p]` embeds in the kernel of
`TauCeti.padicCompletionUnitsOfTensorProduct`.

This tensor product is nonzero even in equal characteristic. The indices of deeper unit
groups grow beyond the order of the finite group of roots of unity, so the principal
units contain an infinite cyclic subgroup. Tensoring with `ℤ_[p]` preserves its inclusion.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  arXiv:2309.15692v2, §10.5, (10.8), for the multiplicative completion comparison.
-/

public section

open scoped TensorProduct
open ValuativeRel

open TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {p : ℕ} [Fact p.Prime]

/-- The algebraic tensor product of any unit filtration subgroup with the p-adic integers
is nonzero for every prime, independently of the residue characteristic. -/
instance TauCeti.nontrivial_tensorProduct_unitFiltration (i : ℕ) :
    Nontrivial (ℤ_[p] ⊗[ℤ] Additive (unitFiltration K i)) := by
  have h : ¬ unitFiltration K i ≤ CommGroup.torsion Kˣ := by
    intro hle
    let n := Nat.card (CommGroup.torsion Kˣ)
    have hd : Nat.card 𝓀[K] ^ n ∣ n := by
      rw [← relIndex_unitFiltration_add_succ_succ i n]
      exact (Subgroup.relIndex_dvd_card _ _).trans
        (Subgroup.card_dvd_of_le ((unitFiltration_antitone i.le_succ).trans hle))
    exact (Nat.lt_pow_self Finite.one_lt_card).not_ge (Nat.le_of_dvd Nat.card_pos hd)
  obtain ⟨u, hu, ht⟩ := Set.not_subset.mp h
  let x : Additive (unitFiltration K i) := Additive.ofMul ⟨u, hu⟩
  apply TensorProduct.nontrivial_of_linearMap_injective_of_flat_left ℤ _ _
    (LinearMap.toSpanSingleton ℤ _ x)
  intro a b hab
  apply injective_zpow_iff_not_isOfFinOrder.mpr (mt (CommGroup.mem_torsion u).mpr ht)
  simpa [x] using congrArg (fun y ↦ (y.toMul : Kˣ)) hab

omit [Fact p.Prime] in
/-- Away from the residue characteristic every principal unit dies in the
multiplicative p-adic completion. -/
theorem IsUnit.padicCompletionUnitsOf_eq_one_of_mem_unitFiltration_one
    (hp : IsUnit (p : 𝒪[K])) {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    padicCompletionUnitsOf p K u = 1 := by
  ext m
  rw [padicCompletionUnitsOf_apply, QuotientGroup.mk'_apply]
  exact (QuotientGroup.eq_one_iff _).mpr
    (unitFiltration_one_le_range_powMonoidHom_of_isUnit (by
      rw [Nat.cast_pow]
      exact hp.pow m) hu)

/-- Extension of scalars to the p-adic integers preserves subgroup inclusions. -/
theorem Subgroup.injective_baseChange_subtype_padicInt {G : Type*} [CommGroup G]
    (H : Subgroup G) :
    Function.Injective (H.subtype.toAdditive.toIntLinearMap.baseChange ℤ_[p]) := by
  rw [LinearMap.baseChange_eq_lTensor]
  apply Module.Flat.lTensor_preserves_injective_linearMap
  exact Additive.ofMul.injective.comp (H.subtype_injective.comp Additive.toMul.injective)

/-- Away from the residue characteristic the tensor product of every positive-depth unit
subgroup with the p-adic integers lies in the kernel of the algebraic tensor comparison. -/
theorem IsUnit.range_baseChange_unitFiltration_subtype_le_ker_padicCompletionUnitsOfTensorProduct
    (hp : IsUnit (p : 𝒪[K])) {i : ℕ} (hi : 0 < i) :
    LinearMap.range ((unitFiltration K i).subtype.toAdditive.toIntLinearMap.baseChange ℤ_[p]) ≤
      LinearMap.ker (padicCompletionUnitsOfTensorProduct p K) := by
  rintro _ ⟨z, rfl⟩
  rw [LinearMap.mem_ker]
  induction z with
  | tmul a u =>
    rw [LinearMap.baseChange_tmul, padicCompletionUnitsOfTensorProduct_tmul]
    simp [hp.padicCompletionUnitsOf_eq_one_of_mem_unitFiltration_one
      (unitFiltration_antitone hi u.toMul.property)]
  | add x y hx hy => simp [hx, hy]
