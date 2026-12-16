/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Finitely supported functions and all functions

A function `α → M` lies in the range of the linear coercion
`Finsupp.lcoeFun : (α →₀ M) →ₗ[R] α → M` exactly when its support is finite
(`Finsupp.mem_range_lcoeFun_iff`). On a finite type, the linear combination of the standard basis
`Pi.basisFun` with coefficients `c` is `c` itself (`Finsupp.linearCombination_basisFun`).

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

/-- On a finite type, the linear combination of the standard basis vectors `Pi.single i 1` with
coefficients `c` is the function `c`. -/
@[simp]
theorem linearCombination_basisFun [Finite α] (c : α →₀ R) :
    linearCombination R (Pi.basisFun R α) c = c := by
  conv_lhs => rw [show c = (Pi.basisFun R α).repr c from
    Finsupp.ext fun x ↦ (Pi.basisFun_repr R α c x).symm]
  exact (Pi.basisFun R α).linearCombination_repr _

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
