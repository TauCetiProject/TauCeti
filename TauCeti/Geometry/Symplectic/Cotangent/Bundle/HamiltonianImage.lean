/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
public import TauCeti.Geometry.Symplectic.Lagrangian.Hamiltonian

/-!
# Hamiltonian images of the zero section and of exact graphs

On a finite-dimensional manifold `M`, the zero section of the cotangent bundle `T*M` is an exact
Lagrangian map for the Liouville form `λ`, with primitive `0`, and so is the graph of the
differential `dk` of a smooth function `k`, with primitive `k`
(`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph`). A Hamiltonian diffeomorphism `φ` of the
canonical symplectic form `ω = -dλ` pulls `λ` back to `λ + dg` for a smooth function `g` on `T*M`,
so it carries these to exact Lagrangian maps: the image `φ ∘ 0_M` of the zero section has
primitive `g ∘ 0_M`
(`TauCeti.CotangentBundle.exists_isExactLagrangianMap_comp_zeroSection_of_mem_hamiltonianGroup`),
and the image of the graph of `dk` has primitive `k + g ∘ s_{dk}`
(`TauCeti.CotangentBundle.exists_isExactLagrangianMap_comp_section_of_mem_hamiltonianGroup`).

The zero section of a closed manifold and its Hamiltonian images are the basic pairs of exact
Lagrangian Floer theory: the Floer homology of `(0_M, φ(0_M))` computes the homology of `M`.

## Main results

* `TauCeti.CotangentBundle.exists_isExactLagrangianMap_comp_zeroSection_of_mem_hamiltonianGroup`:
  Hamiltonian images of the zero section are exact Lagrangian.
* `TauCeti.CotangentBundle.exists_isExactLagrangianMap_comp_section_of_mem_hamiltonianGroup`:
  Hamiltonian images of graphs of exact one-forms are exact Lagrangian.

## References

* Denis Auroux, *A beginner's introduction to Fukaya categories*, arXiv:1301.7056, Section 1.2
  and Proposition 1.13.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  {φ : CotangentBundle I M ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯
    CotangentBundle I M}

/-- **Hamiltonian images of the zero section are exact Lagrangian.** On a finite-dimensional
manifold `M`, for a Hamiltonian diffeomorphism `φ` of the canonical symplectic form of `T*M`, the
image `φ ∘ 0_M` of the zero section is an exact Lagrangian map for the Liouville form, with
primitive `g ∘ 0_M` for a smooth function `g` on `T*M` depending only on `φ`. -/
theorem exists_isExactLagrangianMap_comp_zeroSection_of_mem_hamiltonianGroup
    (hφ : φ ∈ SmoothForm.hamiltonianGroup (symplecticForm I M)) :
    ∃ g : CotangentBundle I M → ℝ, ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ g ∧
      (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsExactLagrangianMap I
        (liouvilleForm I M)
        (φ ∘ zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
        (g ∘ zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) := by
  obtain ⟨g, hg, hL⟩ := isExactLagrangianMap_zeroSection.exists_comp_of_mem_hamiltonianGroup
    (contMDiff_zeroSection _ _) symplecticForm_eq_neg_mextDerivₗ hφ
  exact ⟨g, hg, by rwa [zero_add] at hL⟩

/-- **Hamiltonian images of graphs of exact one-forms are exact Lagrangian.** On a
finite-dimensional manifold `M`, for a smooth function `k` on `M` and a Hamiltonian
diffeomorphism `φ` of the canonical symplectic form of `T*M`, the image under `φ` of the graph of
`dk` is an exact Lagrangian map for the Liouville form, with primitive `k + g ∘ s_{dk}` for a
smooth function `g` on `T*M` depending only on `φ`. -/
theorem exists_isExactLagrangianMap_comp_section_of_mem_hamiltonianGroup
    (k : SmoothForm I M ℝ 0) (hφ : φ ∈ SmoothForm.hamiltonianGroup (symplecticForm I M)) :
    ∃ g : CotangentBundle I M → ℝ, ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ g ∧
      (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsExactLagrangianMap I
        (liouvilleForm I M)
        (φ ∘ fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 k) x))
        ((fun x ↦ k.val x 0) + g ∘ fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 k) x)) := by
  have hk := k.isSmoothForm
  rw [RoughForm.eq_ofFunction k.val, isSmoothForm_ofFunction_iff] at hk
  have hL := (isExactLagrangianMap_section_iff (mextDerivₗ I 0 k)).2
    ⟨hk, by rw [mextDerivₗ_apply, ← RoughForm.eq_ofFunction]⟩
  exact hL.exists_comp_of_mem_hamiltonianGroup (SmoothForm.degreeOneEquiv _).contMDiff
    symplecticForm_eq_neg_mextDerivₗ hφ

end CotangentBundle

end TauCeti
