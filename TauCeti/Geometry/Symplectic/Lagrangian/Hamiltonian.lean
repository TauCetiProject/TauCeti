/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian.Exact
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact

/-!
# Hamiltonian images of exact Lagrangian maps

Let `σ` be a nondegenerate two-form on `M` with primitive `θ`, `σ = -dθ`. A Hamiltonian
diffeomorphism `φ ∈ Ham(M, σ)` preserves `σ` and pulls `θ` back to `θ + dg` for a smooth function
`g` on `M` (`TauCeti.SmoothForm.mpullback_sub_mem_exactForms_of_mem_hamiltonianGroup`). So it
carries exact Lagrangian maps to exact Lagrangian maps: for every smooth `f : N → M`, the image
`φ ∘ f` is an exact Lagrangian map with primitive `h + g ∘ f` exactly when `f` is one with
primitive `h` (`exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). The function `g` depends only on `φ`, not on
`f`. For a compactly supported Hamiltonian diffeomorphism `φ ∈ Ham_c(M, σ)`, `g` can be chosen
with compact support, so the primitive of the image agrees with that of `f` wherever `f` maps
outside a compact set; this keeps the primitives of exact Lagrangians fixed near infinity, for
instance on the cylindrical end of a Liouville manifold.

In exact Lagrangian Floer theory the generators of the complex of an exact Lagrangian `L` and its
Hamiltonian image `φ(L)` are the points of `L ∩ φ(L)`, and their actions are computed from the
primitives of `L` and `φ(L)`; this file supplies the exactness of `φ(L)` and its primitive. The
cotangent examples, Hamiltonian images of the zero section and of graphs of exact one-forms, are in
`TauCeti.Geometry.Symplectic.Cotangent.Bundle.HamiltonianImage`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup`: Hamiltonian
  diffeomorphisms carry exact Lagrangian maps with primitive `h` to exact Lagrangian maps with
  primitive `h + g ∘ f`, for a smooth `g` depending only on the diffeomorphism.
* `exists_forall_isExactLagrangianMap_comp_iff_of_mem_compactHamiltonianGroup`: the same for
  compactly supported Hamiltonian diffeomorphisms, with a compactly supported `g`.
* `IsExactLagrangianMap.exists_comp_of_mem_hamiltonianGroup`: the Hamiltonian image of an exact
  Lagrangian map is exact Lagrangian.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Sections 9.2 and 10.2.
* Paul Seidel, *Fukaya categories and Picard–Lefschetz theory*, Zurich Lectures in Advanced
  Mathematics, EMS, 2008, Section 7a.
* Denis Auroux, *A beginner's introduction to Fukaya categories*, arXiv:1301.7056, Section 1.2.
-/

public section

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsNondegenerate

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {θ : SmoothForm I M ℝ 1}
  {φ : M ≃ₘ⟮I, I⟯ M}

/-- The common transport step: if `φ` is a Hamiltonian diffeomorphism of `σ` and `dg = φ^* θ - θ`,
then `φ ∘ f` is an exact Lagrangian map with primitive `h + g ∘ f` exactly when `f` is one with
primitive `h`. -/
private theorem isExactLagrangianMap_comp_iff_of_mextDeriv_eq
    (hφ : φ ∈ SmoothForm.hamiltonianGroup σ) {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hdg : mextDeriv (RoughForm.ofFunction I g) =
      ((SmoothForm.mpullback φ φ.contMDiff θ - θ : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1))
    {f : N → M} {h : N → ℝ} (hf : ContMDiff J I ∞ f) :
    hσ.IsExactLagrangianMap J θ (φ ∘ f) (h + g ∘ f) ↔ hσ.IsExactLagrangianMap J θ f h :=
  φ.isExactLagrangianMap_comp_iff (SmoothForm.mpullback_eq_of_mem_hamiltonianGroup hφ) hg
    (by rw [hdg, Submodule.coe_sub, SmoothForm.coe_mpullback, add_sub_cancel]) hf

/-- **Hamiltonian images of exact Lagrangian maps.** Let `σ = -dθ` and let `φ` be a Hamiltonian
diffeomorphism of `σ`. There is a smooth function `g` on `M` such that, for every smooth map
`f : N → M`, the image `φ ∘ f` is an exact Lagrangian map with primitive `h + g ∘ f` exactly when
`f` is an exact Lagrangian map with primitive `h`. -/
theorem exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup
    (hθ : σ = -mextDerivₗ I 1 θ) (hφ : φ ∈ SmoothForm.hamiltonianGroup σ) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ ∀ {f : N → M} {h : N → ℝ}, ContMDiff J I ∞ f →
      (hσ.IsExactLagrangianMap J θ (φ ∘ f) (h + g ∘ f) ↔ hσ.IsExactLagrangianMap J θ f h) := by
  obtain ⟨g, hg, hdg⟩ := exists_contMDiff_mextDeriv_eq_of_mem_exactForms I
    (SmoothForm.mpullback_sub_mem_exactForms_of_mem_hamiltonianGroup hθ hφ)
  exact ⟨g, hg, isExactLagrangianMap_comp_iff_of_mextDeriv_eq hφ hg hdg⟩

/-- **Compactly supported Hamiltonian images of exact Lagrangian maps.** Let `σ = -dθ` and let `φ`
be a compactly supported Hamiltonian diffeomorphism of `σ`. There is a smooth compactly supported
function `g` on `M` such that, for every smooth map `f : N → M`, the image `φ ∘ f` is an exact
Lagrangian map with primitive `h + g ∘ f` exactly when `f` is an exact Lagrangian map with
primitive `h`. In particular the two primitives agree at every point that `f` maps outside the
support of `g`. -/
theorem exists_forall_isExactLagrangianMap_comp_iff_of_mem_compactHamiltonianGroup [R1Space M]
    (hθ : σ = -mextDerivₗ I 1 θ) (hφ : φ ∈ SmoothForm.compactHamiltonianGroup σ) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧
      ∀ {f : N → M} {h : N → ℝ}, ContMDiff J I ∞ f →
        (hσ.IsExactLagrangianMap J θ (φ ∘ f) (h + g ∘ f) ↔ hσ.IsExactLagrangianMap J θ f h) := by
  obtain ⟨g, hg, hgc, hdg⟩ :=
    exists_contMDiff_hasCompactSupport_mextDeriv_eq_of_mem_exactCompactlySupportedForms I
      (SmoothForm.mpullback_sub_mem_exactCompactlySupportedForms_of_mem_compactHamiltonianGroup
        hθ hφ)
  exact ⟨g, hg, hgc, isExactLagrangianMap_comp_iff_of_mextDeriv_eq
    (SmoothForm.compactHamiltonianGroup_le_hamiltonianGroup hφ) hg hdg⟩

/-- **The Hamiltonian image of an exact Lagrangian map is exact Lagrangian.** If `σ = -dθ`, `φ` is
a Hamiltonian diffeomorphism of `σ` and the smooth map `f` is an exact Lagrangian map with
primitive `h`, then `φ ∘ f` is an exact Lagrangian map with primitive `h + g ∘ f` for a smooth
function `g` on `M`. A choice of `g` that works for every `f` at once is given by
`exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup`. -/
theorem IsExactLagrangianMap.exists_comp_of_mem_hamiltonianGroup {f : N → M} {h : N → ℝ}
    (hL : hσ.IsExactLagrangianMap J θ f h) (hf : ContMDiff J I ∞ f) (hθ : σ = -mextDerivₗ I 1 θ)
    (hφ : φ ∈ SmoothForm.hamiltonianGroup σ) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ hσ.IsExactLagrangianMap J θ (φ ∘ f) (h + g ∘ f) := by
  obtain ⟨g, hg, hφf⟩ :=
    exists_forall_isExactLagrangianMap_comp_iff_of_mem_hamiltonianGroup (N := N) (J := J)
      (hσ := hσ) hθ hφ
  exact ⟨g, hg, (hφf hf).2 hL⟩

end IsNondegenerate

end SmoothTwoForm

end TauCeti
