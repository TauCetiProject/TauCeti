/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Curry
public import TauCeti.Geometry.Manifold.Multivector.Basic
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
      ∀ β : TangentSpace I x →L[ℝ] ℝ, π x ![α, β] = 0 := by
  rw [LinearMap.mem_ker, AlternatingMap.ext_iff]
  refine ⟨fun h β ↦ h ![β], fun h v ↦ ?_⟩
  have hv : v = ![v 0] := funext fun i ↦ by rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
  rw [hv]
  exact h (v 0)

/-- **The rank of a bivector field is even.** -/
theorem even_rank (π : MultivectorField I M 2) (x : M) : Even (π.rank x) := by
  let f := (π x).toAlternatingMap.curryLeft
  -- The bilinear form `(α, β) ↦ π_x(α, β)`, which has the same kernel as `f`.
  let B : LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    LinearMap.mk₂ ℝ (fun α β ↦ f α ![β])
      (fun α α' β ↦ by rw [map_add, add_apply])
      (fun c α β ↦ by rw [map_smul, smul_apply])
      (fun α β β' ↦ (f α).map_vecCons_add ![] β β') (fun c α β ↦ (f α).map_vecCons_smul ![] c β)
  have hB (α β : TangentSpace I x →L[ℝ] ℝ) : B α β = π x ![α, β] := LinearMap.mk₂_apply ..
  have hker : LinearMap.ker B = LinearMap.ker f := by
    ext α
    rw [mem_ker_curryLeft_iff, LinearMap.mem_ker, LinearMap.ext_iff]
    exact forall_congr' fun β ↦ by rw [hB, LinearMap.zero_apply]
  have halt : B.IsAlt := fun α ↦ by
    rw [hB]
    exact (π x).map_eq_zero_of_eq ![α, α] (i := 0) (j := 1) rfl Fin.zero_ne_one
  have hrank : π.rank x = finrank ℝ (LinearMap.range f) := π.rank_def x
  rw [hrank, ← f.quotKerEquivRange.finrank_eq, ← hker, B.quotKerEquivRange.finrank_eq]
  exact halt.even_finrank_range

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
  rw [rank_def, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext α
  rw [← Matrix.cons_head_tail α]
  exact congr($h (Matrix.vecHead α) (Matrix.vecTail α))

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
  rw [LinearMap.mem_ker, AlternatingMap.ext_iff]
  -- `curryLeft` evaluates by inserting the first argument, by definition.
  rfl

end FiniteDimensional

end TauCeti.MultivectorField
