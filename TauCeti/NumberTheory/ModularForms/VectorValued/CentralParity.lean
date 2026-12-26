/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Algebra.Ring.Parity
public import TauCeti.RepresentationTheory.Subrepresentation.Covariance
public import TauCeti.RepresentationTheory.Subrepresentation.GenEigenspace

/-!
# Central parity of vector-valued automorphic functions

For a subgroup of `SL(2, ℤ)` containing `-I`, covariance of weight `k` puts every value of the
function, and hence the span of the values, in the `(-1)^k`-eigenspace of `ρ(-I)`.
The function is covariant for the subrepresentation on that eigenspace.
-/

public section

namespace TauCeti.VectorValued

open scoped MatrixGroups UpperHalfPlane

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The scalar `(-1)^k` attached to an integral weight. -/
noncomputable def weightSign (k : ℤ) : ℂ := (-1 : ℂ) ^ k

/-- The weight sign is the integral power of `-1`. -/
theorem weightSign_def (k : ℤ) : weightSign k = (-1 : ℂ) ^ k := (rfl)

/-- Weight zero has positive sign. -/
@[simp] theorem weightSign_zero : weightSign 0 = 1 := by simp [weightSign_def]

/-- Weight one has negative sign. -/
@[simp] theorem weightSign_one : weightSign 1 = -1 := by simp [weightSign_def]

/-- The weight sign squares to one. -/
@[simp] theorem weightSign_mul_self (k : ℤ) : weightSign k * weightSign k = 1 := by
  simpa only [weightSign_def] using TauCeti.neg_one_zpow_mul_neg_one_zpow (β := ℂ) k

/-- Adding an even integer leaves the weight sign unchanged. -/
@[simp] theorem weightSign_add_two_mul (k j : ℤ) : weightSign (k + 2 * j) = weightSign k := by
  simp [weightSign_def, zpow_add₀, zpow_mul]

/-- After normalizing the automorphy factor at `-I`, its weight-`k` power is the weight sign. -/
@[simp] theorem denom_neg_one_zpow (k : ℤ) : (-1 : ℂ) ^ k = weightSign k := by
  rw [weightSign_def]

variable {Γ : Subgroup SL(2, ℤ)} {ρ : Representation ℂ Γ V} {F : ℍ → V}

/-- The values of a weight-`k` covariant function lie in the `(-1)^k`-eigenspace of `ρ(-I)`. -/
theorem mem_eigenspace_neg_one (k : ℤ) (hΓ : -1 ∈ Γ)
    (hF : ρ.IsCovariant (fun γ (τ : ℍ) ↦ UpperHalfPlane.denom (γ : SL(2, ℤ)) τ ^ k) F) (τ : ℍ) :
    F τ ∈ Module.End.eigenspace (ρ ⟨-1, hΓ⟩) (weightSign k) := by
  have hfix : (⟨-1, hΓ⟩ : Γ) • τ = τ := by
    simp only [Subgroup.mk_smul, ModularGroup.SL_neg_smul, one_smul]
  have hsign :
      UpperHalfPlane.denom ((⟨-1, hΓ⟩ : Γ) : SL(2, ℤ)) τ ^ k = weightSign k := by
    calc
      UpperHalfPlane.denom ((⟨-1, hΓ⟩ : Γ) : SL(2, ℤ)) τ ^ k = (-1 : ℂ) ^ k := by
        simp [UpperHalfPlane.denom]
      _ = weightSign k := denom_neg_one_zpow k
  exact hF.mem_eigenspace hfix (by simp only [hsign, weightSign_mul_self])

/-- The span of the values of a weight-`k` covariant function lies in the
`(-1)^k`-eigenspace of `ρ(-I)`. -/
theorem span_range_le_eigenspace_neg_one (k : ℤ) (hΓ : -1 ∈ Γ)
    (hF : ρ.IsCovariant (fun γ (τ : ℍ) ↦ UpperHalfPlane.denom (γ : SL(2, ℤ)) τ ^ k) F) :
    Submodule.span ℂ (Set.range F) ≤ Module.End.eigenspace (ρ ⟨-1, hΓ⟩) (weightSign k) :=
  Submodule.span_le.2 (Set.range_subset_iff.2 (mem_eigenspace_neg_one k hΓ hF))

/-- Codomain restriction to the `(-1)^k`-eigenspace of `ρ(-I)` is covariant for the
associated subrepresentation. -/
theorem isCovariant_codRestrict_eigenspace_neg_one (k : ℤ) (hΓ : -1 ∈ Γ)
    (hF : ρ.IsCovariant (fun γ (τ : ℍ) ↦ UpperHalfPlane.denom (γ : SL(2, ℤ)) τ ^ k) F) :
    let S := ρ.genEigenspaceSubrepresentation
      (S := ρ ⟨-1, hΓ⟩)
      (fun γ ↦ (show Commute (⟨-1, hΓ⟩ : Γ) γ from
        Subtype.ext (Commute.neg_one_left (γ : SL(2, ℤ))).eq).map ρ)
      (weightSign k) 1
    ∃ hmem : ∀ τ, F τ ∈ S.toSubmodule,
      S.toRepresentation.IsCovariant (fun γ (τ : ℍ) ↦ UpperHalfPlane.denom (γ : SL(2, ℤ)) τ ^ k)
        (Set.codRestrict F S.toSubmodule hmem) := by
  dsimp only
  refine ⟨fun τ ↦ ?_, ?_⟩
  · simpa only [Representation.toSubmodule_genEigenspaceSubrepresentation] using
      mem_eigenspace_neg_one k hΓ hF τ
  · exact (Subrepresentation.isCovariant_codRestrict_iff _ _).2 hF

end TauCeti.VectorValued
