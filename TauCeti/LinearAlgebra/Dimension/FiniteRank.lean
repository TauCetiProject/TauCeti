/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.GroupTheory.Torsion

import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Flat.Localization

/-!
# Abelian groups of finite rational rank

An abelian group `G` has finite rank when `ℚ ⊗[ℤ] G` is a finite-dimensional `ℚ`-vector space.
Torsion is allowed, so a group of finite rank need not be finitely generated. This file shows
that a subgroup has finite rank exactly when it lies in the division hull of one of its finitely
generated subgroups, and that the usual constructions keep finite rank.

## Main definitions

* `AddSubgroup.divisionHull`: the elements of `G` with a nonzero integer multiple in a subgroup.
* `AddCommGroup.HasFiniteRank`: the group `G` has finite rational rank.

## Main results

* `AddCommGroup.hasFiniteRank_iff_exists_isAddFG_divisionHull_eq_top`: `G` has finite rank
  exactly when the division hull of a finitely generated subgroup is all of `G`.
* `AddSubgroup.hasFiniteRank_iff_exists_isAddFG_le_divisionHull`: a subgroup `Γ` has finite
  rank exactly when `Γ` lies in the division hull of a finitely generated subgroup of `Γ`.
* `AddCommGroup.HasFiniteRank.of_isAddFG`, `AddCommGroup.HasFiniteRank.of_injective`,
  `AddCommGroup.HasFiniteRank.of_surjective`, `AddCommGroup.HasFiniteRank.sup` and
  `AddCommGroup.HasFiniteRank.divisionHull`: finitely generated groups have finite rank, and
  subgroups, images, sums and division hulls keep it.

## References

* B. Poonen, *Mordell–Lang plus Bogomolov*, Invent. Math. 137 (1999), §2.
-/

public section

open scoped nonZeroDivisors TensorProduct

namespace AddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- The division hull of `Δ`: the elements of `G` with a nonzero integer multiple in `Δ`. -/
def divisionHull (Δ : AddSubgroup G) : AddSubgroup G :=
  (AddCommGroup.torsion (G ⧸ Δ)).comap (QuotientAddGroup.mk' Δ)

/-- An element lies in the division hull of `Δ` exactly when a nonzero integer multiple of it
lies in `Δ`. -/
@[simp]
theorem mem_divisionHull {Δ : AddSubgroup G} {x : G} :
    x ∈ Δ.divisionHull ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Δ := by
  simp [divisionHull, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_zsmul_eq_zero,
    ← QuotientAddGroup.mk_zsmul]

/-- A subgroup lies in its division hull. -/
theorem le_divisionHull (Δ : AddSubgroup G) : Δ ≤ Δ.divisionHull :=
  fun x hx ↦ mem_divisionHull.2 ⟨1, one_ne_zero, by simpa using hx⟩

/-- The division hull is monotone. -/
theorem divisionHull_mono : Monotone (divisionHull (G := G)) := fun _ _ h _ hx ↦ by
  obtain ⟨n, hn, hx⟩ := mem_divisionHull.1 hx
  exact mem_divisionHull.2 ⟨n, hn, h hx⟩

/-- The division hull of the division hull is the division hull. -/
@[simp]
theorem divisionHull_divisionHull (Δ : AddSubgroup G) :
    Δ.divisionHull.divisionHull = Δ.divisionHull := by
  refine le_antisymm (fun x hx ↦ ?_) (le_divisionHull _)
  obtain ⟨n, hn, hx⟩ := mem_divisionHull.1 hx
  obtain ⟨m, hm, hx⟩ := mem_divisionHull.1 hx
  exact mem_divisionHull.2 ⟨m * n, mul_ne_zero hm hn, by rwa [mul_smul]⟩

end AddSubgroup

namespace AddCommGroup

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

variable (G) in
/-- The abelian group `G` has finite rational rank: `ℚ ⊗[ℤ] G` is finite-dimensional over `ℚ`.
Torsion elements of `G` are allowed. -/
def HasFiniteRank : Prop :=
  FiniteDimensional ℚ (ℚ ⊗[ℤ] G)

/-- `G` has finite rank exactly when `ℚ ⊗[ℤ] G` is finite-dimensional over `ℚ`. -/
theorem hasFiniteRank_iff : HasFiniteRank G ↔ FiniteDimensional ℚ (ℚ ⊗[ℤ] G) :=
  Iff.rfl

/-- The group `G` has finite rank exactly when the division hull of some finitely generated
subgroup is all of `G`. -/
theorem hasFiniteRank_iff_exists_isAddFG_divisionHull_eq_top :
    HasFiniteRank G ↔ ∃ Δ : AddSubgroup G, IsAddFG Δ ∧ Δ.divisionHull = ⊤ := by
  rw [hasFiniteRank_iff, FiniteDimensional,
    IsLocalizedModule.finite_iff_exists_fg_isTorsion'_quotient ℤ⁰ (TensorProduct.mk ℤ ℚ G 1)]
  simp only [Submodule.isTorsion'_quotient_iff, mem_nonZeroDivisors_iff_ne_zero,
    AddSubgroup.eq_top_iff', AddSubgroup.mem_divisionHull]
  constructor
  · rintro ⟨P, hP, h⟩
    exact ⟨P.toAddSubgroup, P.fg_iff_addSubgroup_fg.1 hP, h⟩
  · rintro ⟨Δ, hΔ, h⟩
    exact ⟨Δ.toIntSubmodule, Δ.fg_toIntSubmodule_iff.2 hΔ, h⟩

/-- A subgroup `Γ` has finite rank exactly when it has a finitely generated subgroup `Δ` such
that every element of `Γ` has a nonzero integer multiple in `Δ`. -/
theorem _root_.AddSubgroup.hasFiniteRank_iff_exists_isAddFG_le_divisionHull
    (Γ : AddSubgroup G) :
    HasFiniteRank Γ ↔ ∃ Δ ≤ Γ, IsAddFG Δ ∧ Γ ≤ Δ.divisionHull := by
  rw [hasFiniteRank_iff_exists_isAddFG_divisionHull_eq_top]
  constructor
  · rintro ⟨Δ, hΔ, h⟩
    refine ⟨Δ.map Γ.subtype, AddSubgroup.map_subtype_le _, inferInstance, fun x hx ↦ ?_⟩
    obtain ⟨n, hn, hx⟩ := AddSubgroup.mem_divisionHull.1 (h ▸ AddSubgroup.mem_top (⟨x, hx⟩ : Γ))
    exact AddSubgroup.mem_divisionHull.2 ⟨n, hn, ⟨_, hx, by simp⟩⟩
  · rintro ⟨Δ, hΔΓ, hΔ, h⟩
    refine ⟨Δ.addSubgroupOf Γ, (isAddFG_congr (AddSubgroup.addSubgroupOfEquivOfLe hΔΓ)).2 hΔ,
      (AddSubgroup.eq_top_iff' _).2 fun x ↦ ?_⟩
    obtain ⟨n, hn, hx⟩ := AddSubgroup.mem_divisionHull.1 (h x.property)
    exact AddSubgroup.mem_divisionHull.2 ⟨n, hn, AddSubgroup.mem_addSubgroupOf.2 (by simpa)⟩

namespace HasFiniteRank

/-- A finitely generated abelian group has finite rank. -/
theorem of_isAddFG [IsAddFG G] : HasFiniteRank G := by
  have := Module.Finite.iff_addGroup_fg.2 ‹_›
  rw [hasFiniteRank_iff]
  infer_instance

/-- If an injective homomorphism `G →+ H` exists and `H` has finite rank, then `G` has finite
rank. -/
theorem of_injective (f : G →+ H) (hf : Function.Injective f) (h : HasFiniteRank H) :
    HasFiniteRank G := by
  rw [hasFiniteRank_iff] at *
  have := IsLocalization.flat ℚ ℤ⁰
  exact Module.Finite.of_injective (f.toIntLinearMap.baseChange ℚ)
    (Module.Flat.lTensor_preserves_injective_linearMap _ hf)

/-- If a surjective homomorphism `G →+ H` exists and `G` has finite rank, then `H` has finite
rank. -/
theorem of_surjective (f : G →+ H) (hf : Function.Surjective f) (h : HasFiniteRank G) :
    HasFiniteRank H := by
  rw [hasFiniteRank_iff] at *
  exact Module.Finite.of_surjective (f.toIntLinearMap.baseChange ℚ)
    (LinearMap.lTensor_surjective _ hf)

/-- The sum of two subgroups of finite rank has finite rank. -/
theorem sup {Γ₁ Γ₂ : AddSubgroup G} (h₁ : HasFiniteRank Γ₁) (h₂ : HasFiniteRank Γ₂) :
    HasFiniteRank ↥(Γ₁ ⊔ Γ₂) := by
  obtain ⟨Δ₁, hΔ₁Γ, hΔ₁, h₁⟩ := (Γ₁.hasFiniteRank_iff_exists_isAddFG_le_divisionHull).1 h₁
  obtain ⟨Δ₂, hΔ₂Γ, hΔ₂, h₂⟩ := (Γ₂.hasFiniteRank_iff_exists_isAddFG_le_divisionHull).1 h₂
  exact (AddSubgroup.hasFiniteRank_iff_exists_isAddFG_le_divisionHull _).2
    ⟨Δ₁ ⊔ Δ₂, sup_le_sup hΔ₁Γ hΔ₂Γ, inferInstance,
      sup_le (h₁.trans (AddSubgroup.divisionHull_mono le_sup_left))
        (h₂.trans (AddSubgroup.divisionHull_mono le_sup_right))⟩

/-- The division hull of a subgroup of finite rank has finite rank. -/
theorem divisionHull {Δ : AddSubgroup G} (h : HasFiniteRank Δ) :
    HasFiniteRank Δ.divisionHull := by
  obtain ⟨Δ₀, hle, hfg, h⟩ := (Δ.hasFiniteRank_iff_exists_isAddFG_le_divisionHull).1 h
  exact (AddSubgroup.hasFiniteRank_iff_exists_isAddFG_le_divisionHull _).2
    ⟨Δ₀, hle.trans Δ.le_divisionHull, hfg,
      (AddSubgroup.divisionHull_mono h).trans_eq Δ₀.divisionHull_divisionHull⟩

end HasFiniteRank

end AddCommGroup
