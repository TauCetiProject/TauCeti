/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Finitely supported functions and all functions

A function `α → M` lies in the range of the linear coercion
`Finsupp.lcoeFun : (α →₀ M) →ₗ[R] α → M` exactly when its support is finite
(`Finsupp.mem_range_lcoeFun_iff`).

A linear map `ψ : X^F → X` on the functions on a finite set `F ⊆ Γ`, written as the
`End_R X`-valued finitely supported function `∑_{j ∈ F} δ_j ⬝ (ψ ∘ ι_j)` on `Γ`, sends a
function `c : Γ → X` to `ψ (c|_F)` under `Finsupp.linearCombination`
(`Finsupp.linearCombination_sum_single_comp_single`).
-/

public section

namespace Finsupp

variable {α M R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A function lies in the range of `Finsupp.lcoeFun` exactly when its support is finite. -/
theorem mem_range_lcoeFun_iff {x : α → M} :
    x ∈ LinearMap.range (lcoeFun (R := R)) ↔ x.support.Finite := by
  refine ⟨?_, fun h ↦ ⟨ofSupportFinite x h, rfl⟩⟩
  rintro ⟨f, rfl⟩
  simp [fun_support_eq]

/-- A linear map `ψ : X^F → X` on the functions on a finite set `F ⊆ Γ`, written as the
`End_R X`-valued finitely supported function `∑_{j ∈ F} δ_j ⬝ (ψ ∘ ι_j)` on `Γ`, sends a
function `c : Γ → X` to `ψ (c|_F)` under `Finsupp.linearCombination`. -/
theorem linearCombination_sum_single_comp_single {Γ X : Type*} [AddCommMonoid X] [Module R X]
    [DecidableEq Γ] (F : Finset Γ) (ψ : (F → X) →ₗ[R] X) (c : Γ → X) :
    linearCombination (Module.End R X) c
      (∑ j : F, single (j : Γ) (ψ ∘ₗ LinearMap.single R (fun _ ↦ X) j)) =
        ψ (LinearMap.funLeft R X (↑) c) := by
  calc _ = ∑ j : F, ψ (Pi.single j (c j)) := by simp [linearCombination_single]
    _ = ψ (LinearMap.funLeft R X (↑) c) := by
      rw [← map_sum]
      congr 1
      ext j
      simp [LinearMap.funLeft_apply]

end Finsupp
