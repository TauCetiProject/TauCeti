/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph

/-!
# The zero section and the fibres of a cotangent bundle as Lagrangian embeddings

Let `M` be a finite-dimensional manifold without boundary and let `T*M` carry its canonical
symplectic form. The zero section `M → T*M` is a Lagrangian embedding
(`TauCeti.CotangentBundle.isLagrangianEmbedding_zeroSection`), and so is the inclusion
`T*_q M → T*M` of each fibre (`TauCeti.CotangentBundle.isLagrangianEmbedding_fiber`).

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 3.
-/

public noncomputable section

open Bundle Manifold Topology
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The zero section is Lagrangian.** The zero section is a Lagrangian embedding into the
cotangent bundle. -/
theorem isLagrangianEmbedding_zeroSection :
    (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsLagrangianEmbedding I
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) :=
  (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding
    (isSmoothEmbedding_zeroSection _ (by simp))).2 isLagrangianMap_zeroSection

/-- **Cotangent fibres are Lagrangian.** The inclusion of a fibre is a Lagrangian embedding into the
cotangent bundle. -/
theorem isLagrangianEmbedding_fiber (q : M) :
    (isSymplectic_symplecticForm
      (I := I) (M := M)).isNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, E →L[ℝ] ℝ) (fun p : E →L[ℝ] ℝ ↦
        (TotalSpace.mk' (E →L[ℝ] ℝ) q p : CotangentBundle I M)) := by
  -- Give the fibres of the cotangent bundle the norm of the model fibre `E →L[ℝ] ℝ`.
  let (x : M) : NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
    inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
  let (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))
  have hi : IsImmersion 𝓘(ℝ, TangentSpace I q →L[ℝ] ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun p ↦ (⟨q, p⟩ : CotangentBundle I M)) :=
    (TauCeti.Manifold.contMDiff_totalSpaceMk (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
      (n := ∞) q).isImmersion_of_injective_mfderiv (by simp)
      (TauCeti.Manifold.injective_mfderiv_totalSpaceMk
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q)
  have he : IsEmbedding (fun p ↦ (⟨q, p⟩ : CotangentBundle I M)) :=
    FiberBundle.totalSpaceMk_isEmbedding (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q
  have hf := IsSmoothEmbedding.mk hi he
  have h := (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding
    (hσ := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate) hf).2
    (SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.2 fun p ↦ by
      rw [← TauCeti.Manifold.ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)]
      exact isLagrangian_ker_mfderiv_proj _)
  -- `TangentSpace I q →L[ℝ] ℝ` carries here the norm of `E →L[ℝ] ℝ`, by the definitions above.
  exact h

end TauCeti.CotangentBundle
