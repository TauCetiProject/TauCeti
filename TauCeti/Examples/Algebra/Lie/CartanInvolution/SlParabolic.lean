/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Parabolic.Levi
public import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Parabolic

/-!
# The standard parabolic subalgebras of `𝔰𝔩₂(ℝ)` and `𝔰𝔩₃(ℝ)`

Worked examples for the Cartan involution `X ↦ -Xᵀ`, the trace-zero diagonal matrices `𝔞` and the
simple restricted roots `α₁ = e₀ - e₁`, `α₂ = e₁ - e₂` (indexed by `0` and `1`).

* On `𝔰𝔩₃(ℝ)`: `𝔮_∅` is the upper triangular matrices, `𝔮_{α₁}` is block upper triangular of type
  `(2, 1)`, `𝔮_{α₂}` of type `(1, 2)`, and `𝔮_Π` is everything.
* On `𝔰𝔩₃(ℝ)`, the sum of the eigenspaces of `ad X` with nonnegative eigenvalue is `𝔮_∅` for
  `X = diag(1, 0, -1)`, `𝔮_{α₁}` for `X = diag(1, 1, -2) / 3` and everything for `X = 0`.
* On `𝔰𝔩₂(ℝ)`: `𝔮_∅` is the upper triangular matrices, with `𝔫_∅ = ℝ E₁₂` and `𝔩_∅ = 𝔞`; `𝔮_Π` and
  `𝔩_Π` are everything, and `𝔞_Π = 𝔫_Π = 0`.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear LieEquiv.IsCartanInvolution Module Submodule

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section SlThree

variable {X : sl (Fin 3) ℝ}

/-- **`𝔮_∅` in `𝔰𝔩₃(ℝ)`** is the upper triangular matrices. -/
example : X ∈ specialLinearStandardParabolic 2 ∅ ↔
    X.val 1 0 = 0 ∧ X.val 2 0 = 0 ∧ X.val 2 1 = 0 := by
  rw [mem_specialLinearStandardParabolic_iff]
  simp [Fin.forall_fin_succ, Fin.le_def]

/-- **`𝔮_{α₁}` in `𝔰𝔩₃(ℝ)`** has zero `(3, 1)` and `(3, 2)` entries: block type `(2, 1)`. -/
example : X ∈ specialLinearStandardParabolic 2 {0} ↔ X.val 2 0 = 0 ∧ X.val 2 1 = 0 := by
  rw [mem_specialLinearStandardParabolic_iff]
  simp [Fin.forall_fin_succ, Fin.le_def]

/-- **`𝔮_{α₂}` in `𝔰𝔩₃(ℝ)`** has zero `(2, 1)` and `(3, 1)` entries: block type `(1, 2)`. -/
example : X ∈ specialLinearStandardParabolic 2 {1} ↔ X.val 1 0 = 0 ∧ X.val 2 0 = 0 := by
  rw [mem_specialLinearStandardParabolic_iff]
  simp [Fin.forall_fin_succ, Fin.le_def]

/-- **`𝔮_Π = 𝔰𝔩₃(ℝ)`.** -/
example : specialLinearStandardParabolic 2 Set.univ = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_specialLinearStandardParabolic_iff.mpr (by simp)

/-- **`X = diag(1, 0, -1)` gives `𝔮_∅`.** -/
example : (specialLinearStandardParabolic 2 ∅).toSubmodule =
    (ad ℝ (sl (Fin 3) ℝ) (singleSubSingle 0 2 1)).nonnegEigenspaces := by
  refine toSubmodule_specialLinearStandardParabolic_eq_nonnegEigenspaces
    (H := ⟨_, singleSubSingle_mem_specialLinearDiagonal 2 ℝ 0 2 1⟩) ?_ ?_ <;>
  simp [Fin.forall_fin_succ, Matrix.single_apply]

/-- **`X = diag(1, 1, -2) / 3` gives `𝔮_{α₁}`.** -/
example : (specialLinearStandardParabolic 2 {0}).toSubmodule =
    (ad ℝ (sl (Fin 3) ℝ)
      (singleSubSingle 0 2 (1 / 3) + singleSubSingle 1 2 (1 / 3))).nonnegEigenspaces := by
  refine toSubmodule_specialLinearStandardParabolic_eq_nonnegEigenspaces
    (H := ⟨_, add_mem (singleSubSingle_mem_specialLinearDiagonal 2 ℝ 0 2 (1 / 3))
      (singleSubSingle_mem_specialLinearDiagonal 2 ℝ 1 2 (1 / 3))⟩) ?_ ?_ <;>
  norm_num [Fin.forall_fin_succ, Matrix.single_apply]

/-- **`X = 0` gives `𝔤₀`.** -/
example : (ad ℝ (sl (Fin 3) ℝ) 0).nonnegEigenspaces = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ End.ker_le_nonnegEigenspaces _ (by simp)

end SlThree

section SlTwo

/-- The base `{α}` of the restricted roots of `𝔰𝔩₂(ℝ)`. -/
local notation "b₂" => specialLinearIndivisibleRestrictedRootBase 1

/-- **`𝔮_∅` in `𝔰𝔩₂(ℝ)`** is the upper triangular matrices. -/
example {X : sl (Fin 2) ℝ} : X ∈ specialLinearStandardParabolic 1 ∅ ↔ X.val 1 0 = 0 := by
  rw [mem_specialLinearStandardParabolic_iff]
  simp [Fin.forall_fin_succ, Fin.le_def]

/-- **`𝔫_∅ = ℝ E₁₂` in `𝔰𝔩₂(ℝ)`.** -/
theorem standardNilradical_slTwo_empty :
    standardNilradical b₂ ∅ = span ℝ {single (0 : Fin 2) 1 zero_ne_one (1 : ℝ)} := by
  have h (j : (b₂).support) : 0 < (specialLinearRestrictedRootPairing 1).indivisible.root j
      ⟨singleSubSingle 0 1 1, singleSubSingle_mem_specialLinearDiagonal 1 ℝ 0 1 1⟩ := by
    obtain ⟨k, rfl⟩ := specialLinearSimpleRoot_bijective.surjective j
    rw [root_specialLinearSimpleRoot]
    fin_cases k
    norm_num [Matrix.single_apply]
  rw [standardNilradical_eq_positiveRestrictedRootSpace (fun j ↦ (h j).le)
    fun j ↦ by simpa using (h j).ne']
  ext X
  rw [mem_positiveRestrictedRootSpace_specialLinearDiagonal_iff, mem_span_singleton]
  refine ⟨fun hX ↦ ⟨X.val 0 1, ?_⟩, ?_⟩
  · ext i j
    have h00 := hX 0 0 (by simp)
    have h10 := hX 1 0 (by norm_num [Matrix.single_apply])
    have _h11 := hX 1 1 (by simp)
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.single_apply]
  · rintro ⟨c, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.single_apply]

/-- **`𝔩_∅ = 𝔞` in `𝔰𝔩₂(ℝ)`**, since `𝔪 = 0`. -/
example : (standardLevi b₂ ∅).toSubmodule = specialLinearDiagonal 1 ℝ := by
  rw [toSubmodule_standardLevi_empty, restrictedRootSpace_zero_specialLinearDiagonal]

/-- **`𝔮_Π = 𝔤₀`, `𝔞_Π = 0`, `𝔩_Π = 𝔤₀` and `𝔫_Π = 0` in `𝔰𝔩₂(ℝ)`.** -/
example : standardParabolic b₂ Set.univ = ⊤ ∧ splitComponent b₂ Set.univ = ⊥ ∧
    standardLevi b₂ Set.univ = ⊤ ∧ standardNilradical b₂ Set.univ = ⊥ := by
  simp

end SlTwo

end TauCeti
