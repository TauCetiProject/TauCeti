/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.TestFunction
public import TauCeti.Geometry.Manifold.SmoothEmbedding.GraphNeighborhood
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.ChainRule

/-!
# Hamiltonians on a manifold embedded in a vector space

Transversality for the Floer equation varies the Hamiltonian perturbation along a separable Banach
space of smooth functions. On a manifold `M` such a space comes from an embedding `e : M → V` in a
finite-dimensional vector space: a function `h` on `P × V`, for a space `P` of parameters, gives the
family of Hamiltonians `h(z, e x)` on `M`, and the smooth `h` supported in a compact set
`C ⊆ P × V` have the separable Banach carrier `TauCeti.SupportedInCarrier (P × V) ℝ ⊤ C`.

* The Hamiltonian vector field of `h(z, e ·)` at `x` is a combination of the finitely many vector
  fields of the coordinates of `e`, with coefficients the partial derivatives of `h(z, ·)` at `e x`
  (`TauCeti.SmoothTwoForm.hamiltonianVectorField_comp_eq_sum`). So it is controlled by the first
  derivatives of `h`.
* The families `h(z, e x)` depend smoothly on `h` in the carrier and on `(z, x)` together
  (`TauCeti.contMDiff_supportedInCarrierMap_comp`).
* Every smooth family `K` of Hamiltonians on `M` with compact support, such that `(z, e x)` is in
  the interior of `C` for `(z, x)` in the support, is of the form `h(z, e x)` with `h` supported in
  `C` (`Manifold.IsSmoothEmbedding.exists_contDiffMapSupportedIn_comp_eq`).
* If `M` is compact and boundaryless and `O ⊆ P` is open and nonempty, there are such an embedding
  and a compact `C ⊆ O × V` whose interior contains `{z} × e(M)` for some `z ∈ O`
  (`TauCeti.exists_isSmoothEmbedding_compacts_forall_mem_interior`). So one separable Banach space
  of perturbations over `O` serves all maps to `M` at the same time.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Sections 3.2 and 8.1.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Lemma 5.34 (extension from
  embedded submanifolds).
-/

public section

open Function Set TopologicalSpace
open scoped Distributions Manifold

namespace TauCeti

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : M → V}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞} {C : Compacts (P × V)}

/-- **The Hamiltonians of the carrier are jointly smooth on the manifold.** For a `C^n` map
`e : M → V`, the value at `(z, e x)` of an element `h` of the separable Banach carrier of the `C^n`
functions supported in the compact set `C ⊆ P × V` is a `C^n` function of `h`, `z ∈ P` and `x ∈ M`
together. -/
theorem contMDiff_supportedInCarrierMap_comp (he : ContMDiff I 𝓘(ℝ, V) n e) :
    ContMDiff (𝓘(ℝ, SupportedInCarrier (P × V) ℝ n C × P).prod I) 𝓘(ℝ) n
      (uncurry fun (q : SupportedInCarrier (P × V) ℝ n C × P) (x : M) ↦
        supportedInCarrierMap (P × V) ℝ n C q.1 (q.2, e x)) :=
  (contDiff_supportedInCarrierMap_apply (P × V) ℝ n C).contMDiff.comp
    ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk_space
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk_space (he.comp contMDiff_snd)))

end TauCeti
