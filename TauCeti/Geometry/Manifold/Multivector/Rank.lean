/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Curry
public import TauCeti.Geometry.Manifold.Multivector.Basic
import TauCeti.LinearAlgebra.Alternating.Curry
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The rank of a multivector field at a point

The rank of a multivector field `P` of positive degree at a point `x` is the rank of the linear map
`α ↦ P_x(α, ·, …, ·)` on covectors at `x` (`TauCeti.MultivectorField.rank`). For a bivector field
`π` it is the rank of the alternating bilinear form `π_x` on the cotangent space, which is the
dimension of the image of `π♯_x`. It is even (`TauCeti.MultivectorField.even_rank`), at most the
dimension of the manifold, which it attains exactly where `π` is nondegenerate
(`TauCeti.MultivectorField.rank_eq_finrank_iff`), and it is zero exactly where `π` vanishes
(`TauCeti.MultivectorField.rank_eq_zero_iff`).

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), §2.3.
-/

public section

noncomputable section

open Manifold Module
open scoped ContDiff

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ}

/-- The rank at `x` of a multivector field `P` of positive degree: the rank of the linear map
`α ↦ P_x(α, ·, …, ·)` on covectors at `x`. -/
def rank (P : MultivectorField I M (k + 1)) (x : M) : ℕ :=
  finrank ℝ (LinearMap.range (P x).toAlternatingMap.curryLeft)

/-- The definition of the rank of a multivector field at a point. -/
theorem rank_def (P : MultivectorField I M (k + 1)) (x : M) :
    P.rank x = finrank ℝ (LinearMap.range (P x).toAlternatingMap.curryLeft) :=
  (rfl)

/-- A multivector field has rank zero at a point where it vanishes. -/
theorem rank_eq_zero_of_apply_eq_zero {P : MultivectorField I M (k + 1)} {x : M} (h : P x = 0) :
    P.rank x = 0 := by
  have h0 : (P x).toAlternatingMap.curryLeft = 0 := by
    rw [h]
    exact AlternatingMap.curryLeft_zero
  rw [rank_def, h0, LinearMap.range_zero, finrank_bot]

/-- The zero multivector field has rank zero everywhere. -/
@[simp]
theorem rank_zero (x : M) : (0 : MultivectorField I M (k + 1)).rank x = 0 :=
  rank_eq_zero_of_apply_eq_zero rfl

/-- A covector `α` is in the kernel of `α ↦ π_x(α, ·)` exactly when `π_x(α, β) = 0` for every
covector `β`. -/
theorem mem_ker_curryLeft_iff {π : MultivectorField I M 2} {x : M}
    {α : TangentSpace I x →L[ℝ] ℝ} :
    α ∈ LinearMap.ker (π x).toAlternatingMap.curryLeft ↔
      ∀ β : TangentSpace I x →L[ℝ] ℝ, π x ![α, β] = 0 :=
  AlternatingMap.mem_ker_curryLeft_iff

/-- **The rank of a bivector field is even.** -/
theorem even_rank (π : MultivectorField I M 2) (x : M) : Even (π.rank x) :=
  (π x).toAlternatingMap.even_finrank_range_curryLeft

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The dimension of the space of covectors `α` at `x` with `P_x(α, ·, …, ·) = 0` and the rank of
`P` at `x` add up to the dimension of the manifold. -/
theorem finrank_ker_curryLeft_add_rank (P : MultivectorField I M (k + 1)) (x : M) :
    finrank ℝ (LinearMap.ker (P x).toAlternatingMap.curryLeft) + P.rank x = finrank ℝ E := by
  have : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    inferInstanceAs (FiniteDimensional ℝ (E →L[ℝ] ℝ))
  rw [rank_def, add_comm, LinearMap.finrank_range_add_finrank_ker]
  exact ContinuousLinearMap.dual_finrank_eq (𝕜 := ℝ) (E := E)

/-- The rank is at most the dimension of the manifold. -/
theorem rank_le_finrank (P : MultivectorField I M (k + 1)) (x : M) : P.rank x ≤ finrank ℝ E := by
  have := P.finrank_ker_curryLeft_add_rank x
  omega

/-- The rank of a multivector field is zero exactly where it vanishes. -/
@[simp]
theorem rank_eq_zero_iff {P : MultivectorField I M (k + 1)} {x : M} : P.rank x = 0 ↔ P x = 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    inferInstanceAs (FiniteDimensional ℝ (E →L[ℝ] ℝ))
  refine ⟨fun h ↦ ?_, rank_eq_zero_of_apply_eq_zero⟩
  rw [rank_def, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, ← AlternatingMap.curryLeft_zero,
    AlternatingMap.curryLeft_injective.eq_iff] at h
  exact ContinuousAlternatingMap.toAlternatingMap_injective h

/-- The rank of a multivector field at `x` is the dimension of the manifold exactly when no nonzero
covector at `x` contracts it to zero. For a bivector field this is nondegeneracy at `x`. -/
theorem rank_eq_finrank_iff {P : MultivectorField I M (k + 1)} {x : M} :
    P.rank x = finrank ℝ E ↔
      ∀ α : TangentSpace I x →L[ℝ] ℝ, (∀ v, P x (Matrix.vecCons α v) = 0) → α = 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    inferInstanceAs (FiniteDimensional ℝ (E →L[ℝ] ℝ))
  have h := P.finrank_ker_curryLeft_add_rank x
  rw [show P.rank x = finrank ℝ E ↔
    finrank ℝ (LinearMap.ker (P x).toAlternatingMap.curryLeft) = 0 by omega,
    Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  refine forall_congr' fun α ↦ imp_congr_left ?_
  simp only [LinearMap.mem_ker, AlternatingMap.ext_iff, AlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.coe_toAlternatingMap, zero_apply]

end FiniteDimensional

end TauCeti.MultivectorField
