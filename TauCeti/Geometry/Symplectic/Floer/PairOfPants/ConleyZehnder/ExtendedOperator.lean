/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.ExtendedOperator
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants

/-!
# The index of the extended operator along a Floer pair of pants

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, and let `(K_p, J_p)` be data on the pair of pants `S = ℂ ∖ {0, 1}` that depend on a
parameter `p` in a finite-dimensional space `P`. This file proves that the extended operator
`(ξ, μ) ↦ D_{p,v} ξ + S μ : W^{1,2}_0(S) × P → L²(S)` at a Floer pair of pants `v` for the data at
`p`, with nondegenerate end orbits `y_r`, is Fredholm of index `∑ r, CZ(y_r) - dim_ℂ F + dim P`.
When the family is regular this is the dimension of the kernel, which is the expected dimension of
the space of pairs `(p, v)`.

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `isFredholm_floerPairOfPantsExtendedOperator_and_index_eq`: the index of the extended operator.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator and on homotopies of the data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on the parametrized moduli spaces and their dimension.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.Floer
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : P → ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **The index of the extended operator.** Let the data `(K_p, J_p)` on `S = ℂ ∖ {0, 1}` depend on
a parameter `p` in a finite-dimensional space `P`, and let the datum at `p₀` satisfy the hypotheses
of the index theorem for one datum,
`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants` in this
namespace:
`K_{p₀}` is equal to `H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`,
the structures `J_{p₀}(z, x)` are compatible with `ω = Im ⟪·, ·⟫` and depend only on `t` and `x`
beyond `T₀` on the ends, both are smooth on `S × F`, the suspended Hamiltonian vector fields of the
end Hamiltonians `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) are globally Lipschitz, and the
`1`-periodic orbits of the `H'_r` in the compact set `B` are nondegenerate.

Let `v` be a Floer pair of pants in `B` for the datum at `p₀`, whose loops along every end `r`
converge uniformly to the orbit `y_r` of `H'_r`. Then the extended operator at `(p₀, v)`
(`TauCeti.SymplecticForm.floerPairOfPantsExtendedOperator`) is Fredholm of index
`∑ r, CZ(y_r) - dim_ℂ F + dim P`. The hypothesis `hHs` follows from the smoothness of the
perturbation; it is there because the Conley–Zehnder indices in the statement refer to it. -/
theorem isFredholm_floerPairOfPantsExtendedOperator_and_index_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {p₀ : P}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p₀ w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p₀ (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p₀ p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p₀ z x))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → F}
    (hv : v ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E a) {y : Puncture → ℝ → F}
    (hy : ∀ r t, HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hvy : ∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    (ω.floerPairOfPantsExtendedOperator K J p₀ v).IsFredholm ∧
      ((ω.floerPairOfPantsExtendedOperator K J p₀ v).index : ℝ) =
        ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) - Module.finrank ℂ F +
            Module.finrank ℝ P := by
  obtain ⟨hfred, hind⟩ :=
    isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω hKH hH hHs
      hB hJeq hL hnd hKs hKt hJ hJc hv hy hvy
  have := hfred.finite_ker
  have := hfred.finite_coker
  rw [floerPairOfPantsExtendedOperator_def]
  refine ⟨hfred.coprod_of_finiteDimensional _, ?_⟩
  rw [ContinuousLinearMap.index_coprod, Int.cast_add, hind, Int.cast_natCast]

end TauCeti.SymplecticForm
