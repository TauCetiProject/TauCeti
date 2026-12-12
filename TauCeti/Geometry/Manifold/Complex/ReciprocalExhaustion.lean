/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Geometry.Manifold.Complex.SquaredDistance
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Morse.SquaredDistance

/-!
# Morse indices of reciprocal plurisubharmonic exhaustions

At a nondegenerate critical point of a strictly plurisubharmonic function ρ on a complex
n-manifold, the Morse index of `(1 + ρ)⁻¹` is at least n, provided `ρ ≠ -1` at that point.
Indeed, its index is `2n` minus the index of ρ, which is at most n.

Together with `TauCeti.IsMorse.inv_one_add` and preservation of critical points under scalar
reparametrization, this supplies the local high-index condition for reversed handle attachments
near a compactifying hyperplane. Properness, extension across that hyperplane and the handle
attachments themselves are separate topological questions.

For a holomorphic immersion `ψ : M → ℂⁿ` of a finite-dimensional complex manifold, the squared
Euclidean distance `‖ψ z - c‖²` is strictly plurisubharmonic, and it is a Morse function for almost
every centre `c`. So for some centre `c` the reciprocal transform
`z ↦ (1 + dist (ψ z, c)²)⁻¹` is a Morse function all of whose critical points have index at least
`dim_ℂ M` (`TauCeti.exists_isMorse_inv_one_add_dist_sq`).

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Section 7.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) 2 M] {f : M → ℝ} {x : M}

/-- The reciprocal of one plus a strictly plurisubharmonic function has index at least the
complex dimension at every nondegenerate critical point of the original function where the
denominator is nonzero.
The complementary-index formula is
`manifoldMorseIndex_inv_one_add_add_manifoldMorseIndex_eq_finrank` in the
`IsManifoldNondegenerateCriticalPoint` namespace. -/
theorem IsManifoldStrictlyPlurisubharmonicAt.le_manifoldMorseIndex_inv_one_add
    (h : IsManifoldStrictlyPlurisubharmonicAt E f x)
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x) (hf : 1 + f x ≠ 0) :
    Module.finrank ℂ E ≤ manifoldMorseIndex 𝓘(ℝ, E) (fun y ↦ (1 + f y)⁻¹) x := by
  have hbound := h.manifoldMorseIndex_le hc.contMDiffAt
    (mvfderiv_eq_zero_iff.mp (mem_criticalPoints.1 hc.mem_criticalPoints))
  have hsum := hc.manifoldMorseIndex_inv_one_add_add_manifoldMorseIndex_eq_finrank hf
  have hdim : Module.finrank ℝ E = 2 * Module.finrank ℂ E :=
    finrank_real_eq_two_mul_finrank_complex
  omega

section GenericCentre

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n : ℕ}

open Function in
/-- **The reciprocal squared distance from a generic centre is a high-index Morse function.** Let
`ψ : M → ℂⁿ` be a holomorphic immersion of a finite-dimensional complex manifold. For some centre
`c`, the reciprocal transform `z ↦ (1 + dist (ψ z, c)²)⁻¹` of the squared Euclidean distance from
`c` is a Morse function on `M` all of whose critical points have Morse index at least
`dim_ℂ M`. -/
theorem exists_isMorse_inv_one_add_dist_sq {ψ : M → Fin n → ℂ}
    (hψ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ ψ)
    (hinj : ∀ z, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ψ z)) :
    have : IsManifold 𝓘(ℝ, E) ∞ M := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M).restrictScalars ℝ
    ∃ c : EuclideanSpace ℂ (Fin n),
      IsMorse 𝓘(ℝ, E) (fun z ↦ (1 + dist (WithLp.toLp 2 (ψ z)) c ^ 2)⁻¹) ∧
      ∀ p ∈ criticalPoints 𝓘(ℝ, E) (fun z ↦ (1 + dist (WithLp.toLp 2 (ψ z)) c ^ 2)⁻¹),
        Module.finrank ℂ E ≤
          manifoldMorseIndex 𝓘(ℝ, E) (fun z ↦ (1 + dist (WithLp.toLp 2 (ψ z)) c ^ 2)⁻¹) p := by
  have : IsManifold 𝓘(ℝ, E) ∞ M := (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M).restrictScalars ℝ
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  -- Step 1: compose `ψ` with the linear equivalence onto `EuclideanSpace ℂ (Fin n)` and restrict
  -- scalars from `ℂ` to `ℝ`, preserving derivative injectivity.
  let eL := (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin n ↦ ℂ).symm
  let ι : M → EuclideanSpace ℂ (Fin n) := eL ∘ ψ
  have hιC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ∞ ι :=
    eL.contDiff.contMDiff.comp hψ
  have hιR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ ι := by
    simpa using hιC.restrictScalars ℝ
  have hinj_mvC (z : M) : Injective (mvfderiv 𝓘(ℂ, E) ι z) := by
    intro v w hvw
    simp only [ι, mvfderiv_comp_apply_of_differentiableAt eL.differentiableAt
      ((hψ z).mdifferentiableAt (by simp)), eL.fderiv,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply] at hvw
    exact hinj z (eL.injective hvw)
  have hinj_mfR (z : M) : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ι z) := by
    have h := injective_mfderiv_restrictScalars ℝ (injective_mvfderiv_iff.1 (hinj_mvC z))
    rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h
  -- Step 2: choose a centre `c` for which `ρ(z) = ‖ι z - c‖²` is Morse; then `(1 + ρ)⁻¹` is Morse,
  -- and strict plurisubharmonicity of `ρ` bounds its indices from below.
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.rclikeToReal ℂ _
  obtain ⟨c, hc_morse⟩ :=
    (ae_isMorse_norm_sq_sub_comp
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℂ (Fin n)))
      hιR hinj_mfR).exists
  let ρ : M → ℝ := fun z ↦ ‖ι z - c‖ ^ 2
  have hρ : (fun z ↦ (1 + dist (WithLp.toLp 2 (ψ z)) c ^ 2)⁻¹) = fun z ↦ (1 + ρ z)⁻¹ := by
    ext z
    simp [ρ, ι, eL, dist_eq_norm]
  have hρ_denom (z : M) : 1 + ρ z ≠ 0 := by
    dsimp only [ρ]; positivity
  refine ⟨c, hρ ▸ hc_morse.inv_one_add hρ_denom, fun p hp ↦ ?_⟩
  rw [hρ] at hp ⊢
  have hφ' : deriv (fun t : ℝ ↦ (1 + t)⁻¹) (ρ p) ≠ 0 := by
    rw [deriv_fun_inv'' (differentiableAt_id.const_add 1) (hρ_denom p)]
    simp [hρ_denom p]
  have hp_ρ : p ∈ criticalPoints 𝓘(ℝ, E) ρ :=
    (mem_criticalPoints_scalar_comp_iff (f := ρ) (φ := fun t ↦ (1 + t)⁻¹)
      ((hc_morse.contMDiff p).mdifferentiableAt (by simp)) hφ').1 hp
  exact ((isManifoldStrictlyPlurisubharmonicAt_norm_sq_sub_comp_iff
    ((hιC p).of_le (by simp))).2 (hinj_mvC p)).le_manifoldMorseIndex_inv_one_add
      (hc_morse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hp_ρ) (hρ_denom p)

end GenericCentre

end TauCeti
