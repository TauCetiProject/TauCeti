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
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Height
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p

/-!
# The index of the extended operator along a Floer pair of pants

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, and let `(K_p, J_p)` be data on the pair of pants `S = ℂ ∖ {0, 1}` that depend on a
parameter `p` in a finite-dimensional space `P`. The data at `p` are smooth, the almost complex
structures are compatible with `ω`, and on the ends the data are given by one-periodic Hamiltonians,
whose suspended Hamiltonian vector fields are globally Lipschitz, and by almost complex structures
that depend only on `t` and the target point. Let `B` be a compact set in which the one-periodic
orbits of the end Hamiltonians are nondegenerate. This file proves that the extended operator
`(ξ, μ) ↦ D_{p,v} ξ + S μ : W^{1,2}_0(S) × P → L²(S)` at a Floer pair of pants `v` in `B` for the
data at `p`, with end orbits `y_r`, is Fredholm of index `∑ r, CZ(y_r) - dim_ℂ F + dim P`. When the
family is regular this is the dimension of the kernel, which is the expected dimension of the space
of pairs `(p, v)`.

It also shows that regularity does not depend on the exponent. Here the data take values in any
finite-dimensional real inner product space with a symplectic form, and the family is smooth in
`(p, z, x)`, for `p` in an open subset of a normed space, with the same ends for all `p`. The ends
and `B` are as above, except that the almost complex structures need not be compatible with the
symplectic form: those of the ends are only assumed to be tamed by it over `B`. Let `v` be a Floer
pair of pants in `B` for the data at `p` whose linearized operator `D_{p,v}` is Fredholm on
`W^{1,2}_0(S)`. Then the extended operator at `(p, v)` is onto if and only if the extended operator
`W^{1,q}_0(S) × P → L^q(S)` is, for any `2 ≤ q < ∞`. That `D_{p,v}` is Fredholm is a hypothesis in
this generality; for the compatible data of the index theorem, with `ω = Im ⟪·, ·⟫`, it always
holds. So for such data the regularity of a family may be studied on `W^{1,q}`, `q > 2`, where the
Floer operator is a smooth section.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `isFredholm_floerPairOfPantsExtendedOperator_and_index_eq`: the index of the extended operator.
* `surjective_floerConformalExtendedOperator_iff_of_mem_floerPairsOfPants`: surjectivity of the
  extended operator at a Floer pair of pants in `B` does not depend on the exponent, if `D_{p,v}` is
  Fredholm on `W^{1,2}_0(S)`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator and on homotopies of the data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on the parametrized moduli spaces and their dimension.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.Floer
open TauCeti.ConformalSobolev
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Index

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
  rw [floerPairOfPantsExtendedOperator_def]
  refine (isFredholm_floerConformalSobolevExtendedOperator_and_index_eq _ _ ω ?_).imp_right
    fun h ↦ ?_
  · exact hfred
  · rw [h, Int.cast_add, hind, Int.cast_natCast]

end Index

section Exponent

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **Regularity of a pair of a parameter and a Floer pair of pants does not depend on the
exponent.** Let the data `(K_p, J_p)` depend smoothly on a parameter `p` in an open set `O`, with
the same Hamiltonians `H_q` and structures `J_r` beyond the height `T₀` on the ends, and let the
data at `p₀ ∈ O` and the Floer pair of pants `v` for them be as in
`surjective_floerConformalW1pOperator_iff_of_mem_floerPairsOfPants`, in this namespace, but with
values in a real inner product space `V` with any symplectic form, and with `D_{p₀,v}` Fredholm on
`W^{1,2}_0(S)`. Then for `2 ≤ q < ∞` the extended operator `(ξ, μ) ↦ D_{p₀,v} ξ + S μ` is onto as an
operator `W^{1,q}_0(S) × P → L^q(S)`, for the norms of the cylindrical metric, if and only if it is
onto as an operator `W^{1,2}_0(S) × P → L²(S)`. -/
theorem surjective_floerConformalExtendedOperator_iff_of_mem_floerPairsOfPants {O : Set P}
    (hO : IsOpen O) {p₀ : P} (hp₀ : p₀ ∈ O)
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V}
    (hv : v ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E a)
    {q : ℝ≥0∞} (hq : 2 ≤ q) (hqt : q ≠ ∞) [Fact (1 ≤ q)]
    (hF : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v).IsFredholm) :
    Surjective (ω.floerConformalExtendedOperator thricePuncturedSphereReal cylindricalWeight q
        (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) v p₀) ↔
      Surjective (ω.floerPairOfPantsExtendedOperator K J p₀ v) := by
  have hs : MapsTo (Prod.mk p₀) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod hp₀
  have hTS := preimage_truncation_subset_thricePuncturedSphereReal (max T₀ 2)
  have hn (z : ℝ × ℝ) (hz : z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)) :
      (O ×ˢ thricePuncturedSphereReal) ×ˢ (univ : Set V) ∈ 𝓝 ((p₀, z), v z) :=
    ((hO.prod isOpen_thricePuncturedSphereReal).prod isOpen_univ).mem_nhds
      ⟨⟨hp₀, hTS hz⟩, mem_univ _⟩
  -- The parameter derivative vanishes off the compact core of `S`.
  have hS := ω.memLp_inv_sqrt_smul_floerParameterDeriv
    isWeight_cylindricalWeight (isCompact_preimage_truncation (max T₀ 2)) hTS
    (fun z hz ↦ (hJ.contDiffAt (hn z hz)).of_le (by simp))
    (fun z hz ↦ (hKs.contDiffAt (hn z hz)).of_le (WithTop.coe_le_coe.2 le_top))
    (fun z hz ↦ (hKt.contDiffAt (hn z hz)).of_le (WithTop.coe_le_coe.2 le_top))
    (fun z hz ↦ (contDiffOn_one_of_mem_floerPairsOfPants hv).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (hTS hz)))
    fun z hz hzT ↦ floerParameterDeriv_eq_zero_of_notMem_truncation hO hKH hJeq hp₀ v hz hzT
  rw [floerPairOfPantsExtendedOperator_def]
  exact ω.surjective_floerConformalExtendedOperator_iff
    (ω.isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPairsOfPants (hKH p₀ hp₀) hH hB hJet
      (hJeq p₀ hp₀) hL hnd (hKs.comp_prodMap_prodMk_right hs) (hKt.comp_prodMap_prodMk_right hs)
      (hJ.comp_prodMap_prodMk_right hs) hv) hasBoundedGeometry_cylindricalWeight
    isHeight_cylindricalHeight hq hqt hF (hS 2) (hS q)

end Exponent

end TauCeti.SymplecticForm
