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
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.FiniteEnergy
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.FloerPlanes
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Height
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p

/-!
# The index of the extended operator along a Floer plane

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, and let `(K_p, J_p)` be data on the plane `ℂ` that depend on a parameter `p` in a
finite-dimensional space `P`. This file proves that the extended operator
`(ξ, μ) ↦ D_{p,v} ξ + S μ : W^{1,2}(ℂ, F) × P → L²(ℂ, F)` at a Floer plane `v` for the data at `p`,
with nondegenerate end orbit `y`, is Fredholm of index `dim_ℂ F + CZ(y) + dim P`. When the family is
regular this is the dimension of the kernel, which is the expected dimension of the space of pairs
`(p, v)`.

The norms of `W^{1,2}` and `L²` may be replaced by those of `W^{1,q}` and `L^q`, for `2 ≤ q < ∞`:
for a smooth family whose data on the end do not depend on the parameter, the extended operator is
onto for one of these exponents if and only if it is onto for `q = 2`. The Floer operator is
differentiable on `W^{1,q}` for `q > 2` only, so this is used to apply transversality theorems.

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `isFredholm_floerPlaneExtendedOperator_and_index_eq`: the index of the extended operator.
* In the same namespace, `surjective_floerConformalExtendedOperator_iff_of_mem_floerPlanes`: the
  extended operator is onto on `W^{1,q}` if and only if it is onto on `W^{1,2}`.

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
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Index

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
  rw [floerPlaneExtendedOperator_def]
  refine (isFredholm_floerConformalSobolevExtendedOperator_and_index_eq _ _ ω ?_).imp_right
    fun h ↦ ?_
  · exact hfred
  · rw [h, Int.cast_add, hind, Int.cast_natCast]

end Index

section Exponent

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- **Regularity of a pair of a parameter and a Floer plane does not depend on the exponent.** Let
the data `(K_p, J_p)` on `ℂ` depend smoothly on a parameter `p` in an open set `O`, and let them be
`H(t) dt` and `J_e(t, x)` beyond the height `T₀` of the end, for a `1`-periodic Hamiltonian `H` and
structures `J_e(t, x)`, tamed by `ω` for `x` in the compact set `B`, which do not depend on `p`.
Suppose that the suspended Hamiltonian vector field of `H` is globally Lipschitz, and that every
`1`-periodic orbit of `H` in `B` is nondegenerate.

Let `v` be a Floer plane in `B` for the data at `p₀ ∈ O` with `D_{p₀,v}` Fredholm on `W^{1,2}`. Then
for `2 ≤ q < ∞` the extended operator `(ξ, μ) ↦ D_{p₀,v} ξ + S μ` is onto as an operator
`W^{1,q}(ℂ, V) × P → L^q(ℂ, V)`, for the norms of the cylindrical metric, if and only if it is onto
as an operator `W^{1,2}(ℂ, V) × P → L²(ℂ, V)`. -/
theorem surjective_floerConformalExtendedOperator_iff_of_mem_floerPlanes {O : Set P}
    (hO : IsOpen O) {p₀ : P} (hp₀ : p₀ ∈ O)
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    {E a : ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes (K p₀) (J p₀) H B E a)
    {q : ℝ≥0∞} (hq : 2 ≤ q) (hqt : q ≠ ∞) [Fact (1 ≤ q)]
    (hF : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v).IsFredholm) :
    Surjective (ω.floerConformalExtendedOperator univ cylindricalWeight q
        (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) v p₀) ↔
      Surjective (ω.floerPlaneExtendedOperator K J p₀ v) := by
  -- The parameter derivative vanishes off a disc.
  have hS := ω.memLp_inv_sqrt_smul_floerParameterDeriv isWeight_cylindricalWeight
    (isCompact_setOf_norm_equivRealProdCLM_symm_le
      (Real.exp (2 * Real.pi * max T₀ 2)))
    (subset_univ _)
    (fun z _ ↦ hJ.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) (v z) (by simp))
    (fun z _ ↦ hKs.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) (v z) (by simp))
    (fun z _ ↦ hKt.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) (v z) (by simp))
    (fun _ _ ↦ (contDiff_one_of_mem_floerPlanes hv).contDiffAt)
    fun z _ hz ↦ floerParameterDeriv_eq_zero_of_exp_lt_norm hO hKH hJeq hp₀ v (not_le.1 hz)
  rw [floerPlaneExtendedOperator_def]
  exact ω.surjective_floerConformalExtendedOperator_iff
    (isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPlanes (hKH p₀ hp₀) hH hB hJet
      (hJeq p₀ hp₀) hL hnd (hKs.contDiff_slice hp₀) (hKt.contDiff_slice hp₀)
      (hJ.contDiff_slice hp₀) hv) hasBoundedGeometry_cylindricalWeight isHeight_cylindricalHeight hq
    hqt hF (hS 2) (hS q)

end Exponent

end TauCeti.SymplecticForm
