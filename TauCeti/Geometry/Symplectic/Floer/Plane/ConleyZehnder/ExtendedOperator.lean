/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.ExtendedOperator
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.FiniteEnergy

/-!
# The index of the extended operator along a Floer plane

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, and let `(K_p, J_p)` be data on the plane `ℂ` that depend on a parameter `p` in a
finite-dimensional space `P`. This file proves that the extended operator
`(ξ, μ) ↦ D_{p,v} ξ + S μ : W^{1,2}(ℂ, F) × P → L²(ℂ, F)` at a Floer plane `v` for the data at `p`,
with nondegenerate end orbit `y`, is Fredholm of index `dim_ℂ F + CZ(y) + dim P`. When the family is
regular this is the dimension of the kernel, which is the expected dimension of the space of pairs
`(p, v)`.

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `isFredholm_floerPlaneExtendedOperator_and_index_eq`: the index of the extended operator.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  index of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on the parametrized moduli spaces and their dimension.
-/

public section

open Filter Set Function Topology
open TauCeti.Complex (realChart)
open TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : P → ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
  {B : Set F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **The index of the extended operator.** Let the data `(K_p, J_p)` on `ℂ` depend on a parameter
`p` in a finite-dimensional space `P`, and let the datum at `p₀` satisfy the hypotheses of the index
theorem for one datum,
`isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes` in this namespace:
`K_{p₀}` is `C⁴` and equal to `H(t) dt` beyond the height `T₀` of the end, for a `1`-periodic
Hamiltonian `H`, the structures `J_{p₀}(z, x)` are `C³`, compatible with `ω = Im ⟪·, ·⟫`, and equal
to `J_e(t, x)` beyond `T₀` in the end lift, the suspended Hamiltonian vector field of `H` is
globally Lipschitz, and the `1`-periodic orbits of `H` in the compact set `B` are nondegenerate.

Let `v` be a Floer plane in `B` for the datum at `p₀`, whose loops along the end converge pointwise
to the loop `y`. Then the extended operator at `(p₀, v)`
(`TauCeti.SymplecticForm.floerPlaneExtendedOperator`) is Fredholm of index
`dim_ℂ F + CZ(y) + dim P`. The hypothesis `hHs` follows from the smoothness of the perturbation; it
is there because the Conley–Zehnder index in the statement refers to it. -/
theorem isFredholm_floerPlaneExtendedOperator_and_index_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {p₀ : P}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p₀ w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p₀ (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ 4 (uncurry fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 4 (uncurry fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 3
      (fun p : (ℝ × ℝ) × F ↦ (J p₀ p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J p₀ z x)) {E a : ℝ} {v : ℝ × ℝ → F}
    (hv : v ∈ ω.floerPlanes (K p₀) (J p₀) H B E a) {y : ℝ → F} (hy : Continuous y)
    (hvy : ∀ t, Tendsto (fun s ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
      (𝓝 (y t))) :
    (ω.floerPlaneExtendedOperator K J p₀ v).IsFredholm ∧
      ((ω.floerPlaneExtendedOperator K J p₀ v).index : ℝ) =
        Module.finrank ℂ F + ω.orbitConleyZehnderIndex hHs hy + Module.finrank ℝ P := by
  obtain ⟨hfred, hind⟩ :=
    isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes hω hKH hH hHs hB
      hJeq hL hnd hKs hKt hJ hJc hv hy hvy
  have := hfred.finite_ker
  have := hfred.finite_coker
  rw [floerPlaneExtendedOperator_def]
  refine ⟨hfred.coprod_of_finiteDimensional _, ?_⟩
  rw [ContinuousLinearMap.index_coprod, Int.cast_add, hind, Int.cast_natCast]

end TauCeti.SymplecticForm
