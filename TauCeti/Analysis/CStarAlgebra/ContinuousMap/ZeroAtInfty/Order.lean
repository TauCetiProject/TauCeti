/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star

/-!
# The order of `C₀(X, A)`

For a topological space `X` and a C⋆-algebra `A`, the order of the C⋆-algebra `C₀(X, A)` is the
pointwise one: `0 ≤ f` iff `0 ≤ f x` for every `x` (`ZeroAtInftyContinuousMap.nonneg_iff`), and
`f ≤ g` iff `f x ≤ g x` for every `x` (`ZeroAtInftyContinuousMap.le_iff`). There is no instance
of this order on `C₀(X, A)`; the statements hold for every partial order that makes `C₀(X, A)` a
`StarOrderedRing`, for instance `CStarAlgebra.spectralOrder`.

The absolute value of a function and the positive and negative parts of a self-adjoint function are
computed pointwise as well (`ZeroAtInftyContinuousMap.abs_apply`,
`ZeroAtInftyContinuousMap.posPart_apply`, `ZeroAtInftyContinuousMap.negPart_apply`), and so are the
powers of a positive function (`ZeroAtInftyContinuousMap.nnrpow_apply`) and, for complex functions,
of the absolute value (`ZeroAtInftyContinuousMap.abs_nnrpow_apply`).

On a locally compact regular space a compact set and a closed set which are disjoint are separated
by a positive function with compact support (`ZeroAtInftyContinuousMap.exists_nonneg_eqOn`).
-/

public section

open scoped CStarAlgebra ComplexOrder NNReal ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable {X A : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A] {f g : C₀(X, A)}

/-- The positive part of a self-adjoint function in `C₀(X, A)` is computed pointwise. -/
@[simp]
theorem posPart_apply (hf : IsSelfAdjoint f) (x : X) : f⁺ x = (f x)⁺ := by
  rw [CFC.posPart_def, CFC.posPart_def]
  simpa using (evalNonUnitalStarAlgHom ℂ A x).map_cfcₙ (·⁺ : ℝ → ℝ) f (by fun_prop) (by simp)
    (map_continuous _) hf (hf.map _)

/-- The negative part of a self-adjoint function in `C₀(X, A)` is computed pointwise. -/
@[simp]
theorem negPart_apply (hf : IsSelfAdjoint f) (x : X) : f⁻ x = (f x)⁻ := by
  rw [CFC.negPart_def, CFC.negPart_def]
  simpa using (evalNonUnitalStarAlgHom ℂ A x).map_cfcₙ (·⁻ : ℝ → ℝ) f (by fun_prop) (by simp)
    (map_continuous _) hf (hf.map _)

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)]

/-- A function in `C₀(X, A)` is positive iff all its values are. -/
theorem nonneg_iff : 0 ≤ f ↔ ∀ x, 0 ≤ f x := by
  refine ⟨fun h x ↦ by simpa using map_nonneg (evalNonUnitalStarAlgHom ℂ A x) h, fun h ↦ ?_⟩
  have hf : IsSelfAdjoint f := ext fun x ↦ (h x).isSelfAdjoint
  refine (CFC.negPart_eq_zero_iff f hf).1 (ext fun x ↦ ?_)
  rw [negPart_apply hf, (CFC.negPart_eq_zero_iff (f x) (h x).isSelfAdjoint).2 (h x), zero_apply]

/-- The order of `C₀(X, A)` is the pointwise one. -/
theorem le_iff : f ≤ g ↔ ∀ x, f x ≤ g x := by
  rw [← sub_nonneg, nonneg_iff]
  simp [sub_nonneg]

/-- The absolute value of a function in `C₀(X, A)` is computed pointwise. -/
@[simp]
theorem abs_apply (f : C₀(X, A)) (x : X) : CFC.abs f x = CFC.abs (f x) := by
  simpa [CFC.abs] using
    CFC.map_sqrt (evalNonUnitalStarAlgHom ℂ A x) (star_mul_self_nonneg f)

/-- The powers of a positive function in `C₀(X, A)` are computed pointwise. -/
theorem nnrpow_apply (hf : 0 ≤ f) (p : ℝ≥0) (x : X) : (f ^ p) x = f x ^ p := by
  rcases eq_zero_or_pos p with rfl | hp
  · rw [CFC.nnrpow_zero, CFC.nnrpow_zero, zero_apply]
  rw [CFC.nnrpow_def, CFC.nnrpow_def]
  simpa using (evalNonUnitalStarAlgHom ℂ A x).map_cfcₙ _ f (hf₀ := by simp [hp.ne'])
    (hφ := map_continuous _) (ha := hf) (hφa := map_nonneg _ hf)

section Complex

variable [PartialOrder C₀(X, ℂ)] [StarOrderedRing C₀(X, ℂ)]

/-- The powers `|f|^p` in `C₀(X, ℂ)` with positive exponents are computed pointwise. -/
theorem abs_nnrpow_apply {p : ℝ≥0} (hp : 0 < p) (f : C₀(X, ℂ)) (x : X) :
    (CFC.abs f ^ p) x = ((‖f x‖ ^ (p : ℝ) : ℝ) : ℂ) := by
  have habs : CFC.abs (f x) = algebraMap ℝ≥0 ℂ ‖f x‖₊ := by
    simpa [IsScalarTower.algebraMap_apply ℝ≥0 ℝ ℂ] using CFC.abs_algebraMap (A := ℂ) (f x)
  rw [nnrpow_apply (CFC.abs_nonneg f), abs_apply, habs, CFC.nnrpow_eq_rpow hp,
    CFC.rpow_algebraMap]
  simp [IsScalarTower.algebraMap_apply ℝ≥0 ℝ ℂ]

/-- **Urysohn functions as positive elements of `C₀(X, ℂ)`.** On a locally compact regular space, a
compact set `K` and a closed set `t` which are disjoint are separated by a positive function with
compact support which is `1` on `K` and `0` on `t`. -/
theorem exists_nonneg_eqOn [LocallyCompactSpace X] [RegularSpace X] {K t : Set X}
    (hK : IsCompact K) (ht : IsClosed t) (hd : Disjoint K t) :
    ∃ u : C₀(X, ℂ), 0 ≤ u ∧ HasCompactSupport u ∧ Set.EqOn u 1 K ∧ Set.EqOn u 0 t := by
  obtain ⟨φ, hφK, hφt, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact hK ht hd
  let ψ : C₀(X, ℝ) := ⟨⟨φ, φ.continuous⟩, hφc.is_zero_at_infty⟩
  refine ⟨ψ.smulConst 1, nonneg_iff.2 fun x ↦ ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [ψ] using (hφ01 x).1
  · exact hφc.mono fun x hx ↦ by simpa [ψ] using hx
  · simp [ψ, hφK hx]
  · simp [ψ, hφt hx]

end Complex

end ZeroAtInftyContinuousMap
