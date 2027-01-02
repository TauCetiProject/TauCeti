/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.ExtendedOperator
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Data.ENNReal.Inv
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence.SameEnds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.ExtendedOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Truncation
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Ends

/-!
# Regular families of data on the pair of pants

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, and let `(K_p, J_p)` be a smooth family of data on the pair of pants
`S = ℂ ∖ {0, 1}`, for `p` in an open subset `O` of a finite-dimensional space `P`: perturbations
`K_p` and almost complex structures `J_p(z, x)` compatible with `ω`, with the same ends for all `p`.
On the ends `K_p` is `H_q(t) dt` for one-periodic Hamiltonians `H_q`, whose suspended Hamiltonian
vector fields are assumed to be globally Lipschitz. Let `B ⊆ F` be a compact set in which all
one-periodic orbits of the end Hamiltonians are nondegenerate.

The data at a parameter `p` are regular for `B` if the linearized operator
`D_{p,u} : W^{1,2}_0(S) → L²(S)` is onto for every Floer pair of pants `u` in `B` for these data.
The family is regular for `B` if at every pair of a parameter `p ∈ O` and a Floer pair of pants `u`
in `B` for the data at `p` the extended operator
`(ξ, μ) ↦ D_{p,u} ξ + S μ : W^{1,2}_0(S) × P → L²(S)` is onto. This is weaker than regularity of the
data at every `p`: the extended operator can be onto at `(p, u)` when `D_{p,u}` is not. This file
proves that, under these assumptions, a family becomes regular after an arbitrarily small
perturbation, which may be required to vanish at parameters where the data are already regular.

* **Density.** Let the family and `B` be as above, let `C ⊆ S × F` be a compact set whose interior
  contains `{z₀} × B` for some `z₀ ∈ S`, and let `χ` be a smooth function on `O` such that the data
  at every zero of `χ` are regular, which means that the operators `D_{p,u}` themselves are onto
  there. Arbitrarily close to `0` in the `C^∞` topology there are functions `h` supported in `C` for
  which the family `(K_p + χ(p) h ds, J_p)` is regular
  (`frequently_nhds_zero_forall_surjective_floerPairOfPantsExtendedOperator`, in the namespace
  `TauCeti.SymplecticForm`). One `h` serves for all parameters, all asymptotic orbits, all energies
  and all indices.
* **Ends.** The perturbed families are smooth, and have the same ends beyond a height `T₁ ≥ T₀` that
  is the same for all `h` supported in `C` and all parameters, where `T₀` is a height beyond which
  the `K_p` are `H_q(t) dt`. This is
  `exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn`, in the
  namespace `TauCeti.Floer`, in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore`.

**The proof.** The Sard–Smale theorem for conformal Floer solutions on a domain with ends
(`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Ends`) treats finitely or countably
many classes of solutions, such that two solutions in one class are at finite `W^{1,q}` distance,
`q > 2`, and the index is bounded on each class. Here a class consists of the Floer pairs of pants
with given asymptotic orbits in `B`, of which there are finitely many triples.

* Two Floer pairs of pants with the same asymptotic orbits, for any perturbations and any
  parameters, are at finite `W^{1,q}` distance, since both converge exponentially.
* The index of the linearized operator depends only on the orbits.
* The extended operator on `W^{1,q}`, `q > 2`, is onto if and only if the operator on `W^{1,2}` is
  (`surjective_floerConformalExtendedOperator_iff_of_mem_floerPairsOfPants`).

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, on generic regularity by Hamiltonian perturbations.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1, Section 3.2 and Section 8.3.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of pairs of pants.
-/

public section

noncomputable section

open Filter Set Function Topology MeasureTheory TopologicalSpace
open TauCeti.ThricePuncturedSphere TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold Distributions

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace TauCeti.SymplecticForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : Puncture → ℝ → F → ℝ} {T₀ T₁ : ℝ}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {L : Puncture → ℝ≥0}

/-! ### Floer pairs of pants for one datum -/

section Solutions

variable {K₁ K₂ : ℂ → F → ℂ →L[ℝ] ℝ} {J J₂ : ℝ × ℝ → F → AlmostComplexStructure F}

variable
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₁ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
  (hKH₁ : ∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
    K₁ w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hKs₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt₁ : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))

include hH hB hJeq hL hnd hJ hJc hKH₁ hKs₁ hKt₁

/-- The derivative of a Floer pair of pants in the orthonormal frame is bounded in the direction
`∂t`. -/
private theorem exists_forall_norm_inv_sqrt_smul_fderiv_apply_le {E : ℝ} {a : Puncture → ℝ}
    {u : ℝ × ℝ → F} (hu : u ∈ ω.floerPairsOfPants K₁ J H B E a) :
    ∃ C, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPairsOfPants hKH₁ hH hB
      (fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames
        (fun z hz x _ ↦ (hJc z hz x).tames) (hJeq r)) hJeq hL hnd hKs₁ hKt₁ hJ hu
  refine ⟨C, fun z hz ↦ (ContinuousLinearMap.le_opNorm
    ((√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) (0, 1)).trans ?_⟩
  simpa using hC z hz

/-- A Floer pair of pants `u` in `B` for the data `(J, K₁)` is a conformal Floer solution of these
data at finite `W^{1,p}` distance from a Floer pair of pants `w` for a second datum `(J₂, K₂)` with
the same ends and the same asymptotic orbits. -/
private theorem isConformalFloerSolution_of_mem_floerPairsOfPants
    (hJeq₂ : ∀ r, ∀ ζ : ℝ × ℝ, T₁ ≤ ζ.1 → J₂ (positiveEndChart r ζ) = Je r ζ.2)
    (hJ₂ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc₂ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J₂ z x))
    (hKH₂ : ∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
      K₂ w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKs₂ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K₂ (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt₂ : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K₂ (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {E E' : ℝ} {a a' : Puncture → ℝ} {u w : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPairsOfPants K₁ J H B E a) (hw : w ∈ ω.floerPairsOfPants K₂ J₂ H B E' a')
    {y : Puncture → ℝ → F}
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    ω.IsConformalFloerSolution thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) w u := by
  have hle : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hu₂ := (contDiffOn_of_mem_floerPairsOfPants (hKs₁.of_le (by simp)) (hKt₁.of_le (by simp)) hJ
    hu).of_le hle
  have hw₂ := (contDiffOn_of_mem_floerPairsOfPants (hKs₂.of_le (by simp)) (hKt₂.of_le (by simp)) hJ₂
    hw).of_le hle
  have hj := memLp_orthonormalJet_sub_of_mem_floerPairsOfPants hKH₁ hKH₂ hH hB
    (fun z hz x _ ↦ (hJc z hz x).tames) (fun z hz x _ ↦ (hJc₂ z hz x).tames) hJeq hJeq₂ hL hnd hKs₁
    hKt₁ hKs₂ hKt₂ hJ hJ₂ hpt hu hw huy hwy
  exact
    { contDiffAt := fun z hz ↦ hu₂.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
      exists_ae_eq_orthonormalJet := ⟨⟨_, toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt
        (hu₂.sub hw₂) hj⟩, hj.coeFn_toLp⟩
      exists_bound := exists_forall_norm_inv_sqrt_smul_fderiv_apply_le hH hB hJeq hL hnd hJ hJc hKH₁
        hKs₁ hKt₁ hu
      floerOperator_eq_zero := fun z hz ↦ (ω.floerOperator_eq_zero_iff J _ _ u z).2
        (isComplexLinearMap_of_mem_floerPairsOfPants hu hz) }

/-- Along the ends, a Floer pair of pants converges to one-periodic orbits in `B`. -/
private theorem exists_periodicOrbitsIn_tendstoUniformly_of_mem_floerPairsOfPants {E : ℝ}
    {a : Puncture → ℝ} {u : ℝ × ℝ → F} (hu : u ∈ ω.floerPairsOfPants K₁ J H B E a) :
    ∃ y : ∀ r, ω.periodicOrbitsIn (positiveEndHamiltonian H r) B, ∀ r,
      TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r).val atTop := by
  choose y hyp hyd hyB hyu _ using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH₁ r) (hH r) hB
      (forall_apply_of_forall_positiveEndChart_eq ω.Tames
        (fun z hz x _ ↦ (hJc z hz x).tames) (hJeq r)) (hJeq r) (hL r) (hnd r) hKs₁ hKt₁ hJ hu).1
  exact ⟨fun r ↦ ⟨y r, mem_periodicOrbitsIn.2 ⟨hyp r, hyd r, hyB r⟩⟩, hyu⟩

end Solutions

/-! ### Families of data -/

section Families

variable {O : Set P} {K : P → ℂ → F → ℂ →L[ℝ] ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
  (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJc : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x))
include hω hO hKH hH hB hJeq hL hnd hKs hKt hJ hJc

/-- The linearized operator on `W^{1,q}` of a Floer pair of pants in `B` is Fredholm, with an index
that is bounded by a number depending on the asymptotic orbits only, and the extended operator is
onto on `W^{1,q}` if and only if it is onto on `W^{1,2}`. -/
private theorem isFredholm_and_index_add_le_and_surjective_iff_of_mem_floerPairsOfPants
    (hHs : ∀ r, ContDiff ℝ 2 (uncurry (H r))) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞)
    {p : P} (hp : p ∈ O) {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPairsOfPants (K p) (J p) H B E a)
    (y : ∀ r, ω.periodicOrbitsIn (positiveEndHamiltonian H r) B)
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r).val atTop) :
    (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u).IsFredholm ∧
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u).index +
          Module.finrank ℝ P ≤
        (⌈∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (periodicOrbitsIn.continuous (y r)) - (Module.finrank ℂ F : ℝ) +
            Module.finrank ℝ P⌉₊ : ℤ) ∧
      (Surjective (ω.floerConformalExtendedOperator thricePuncturedSphereReal cylindricalWeight q
          (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p) ↔
        Surjective (ω.floerPairOfPantsExtendedOperator K J p u)) := by
  have hKs' := hKs.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp
  have hKt' := hKt.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp
  have hJ' := hJ.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp
  have hy (r t) := (mem_periodicOrbitsIn.1 (y r).property).2.1 t
  obtain ⟨hf, hi⟩ := isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPairsOfPants hω
    (hKH p hp) hH hHs hB (hJeq p hp) hL hnd hKs' hKt' hJ' (hJc p hp) hu hy huy hq hqt
  refine ⟨hf, (Int.cast_le (R := ℝ)).1 ?_,
    surjective_floerConformalExtendedOperator_iff_of_mem_floerPairsOfPants hO hp hKH hH hB
      (fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames
        (fun z hz x _ ↦ (hJc p hp z hz x).tames) (hJeq p hp r)) hJeq hL hnd hKs hKt hJ hu hq hqt
      (isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω
        (hKH p hp) hH hHs hB (hJeq p hp) hL hnd hKs' hKt' hJ' (hJc p hp) hu hy huy).1⟩
  push_cast
  rw [hi]
  exact Nat.le_ceil _

variable [FiniteDimensional ℝ P] {χ : P → ℝ} (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ O)
  {C : Compacts ((ℝ × ℝ) × F)} (hCS : (C : Set ((ℝ × ℝ) × F)) ⊆ thricePuncturedSphereReal ×ˢ univ)
  {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ thricePuncturedSphereReal)
  (hC : ∀ y ∈ B, (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F)))
include hχ hCS hz₀ hC

/-- The density of regular families at the parameters where the cutoff `χ` does not vanish, for the
extended operators on `W^{1,4}`. The perturbed families `K_h = K + χ h ds` have the same ends as `K`
beyond the height `T₀`. -/
private theorem frequently_nhds_zero_forall_surjective_four_of_ne_zero
    (hOne : O.Nonempty) (hHs : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (H r)))
    {Kh : 𝓓_{C}((ℝ × ℝ) × F, ℝ) → P → ℂ → F → ℂ →L[ℝ] ℝ}
    (hKh₁ : ∀ h, (fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x 1) =
      fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1 + χ p * h (z, x))
    (hKhI : ∀ h, (fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x Complex.I) =
      fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hKHh : ∀ h, ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      Kh h p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKsh : ∀ h, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKth : ∀ h, ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ)) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ p ∈ O, χ p ≠ 0 → ∀ E a,
      ∀ u ∈ ω.floerPairsOfPants (Kh h p) (J p) H B E a,
      ∀ y : ∀ r, ω.periodicOrbitsIn (positiveEndHamiltonian H r) B,
        (∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r).val atTop) →
        Surjective (ω.floerConformalExtendedOperator thricePuncturedSphereReal cylindricalWeight 4
          (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x 1)
          (fun p z x ↦ Kh h p (Complex.equivRealProdCLM.symm z) x Complex.I) u p) := by
  obtain ⟨p₀, hp₀⟩ := hOne
  have hJ' {p : P} (hp : p ∈ O) := hJ.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp
  have hKs' (h) {p} (hp : p ∈ O) := (hKsh h).comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp
  have hKt' (h) {p} (hp : p ∈ O) := (hKth h).comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp
  have hJeq' (p) (hp : p ∈ O) (r) (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :=
    congrArg (fun A y ↦ (A y).toLinearMap.toContinuousLinearMap) (hJeq p hp r ζ hζ)
  have hHs₂ (r) := (hHs r).of_le (show (2 : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)
  -- The classes of solutions are given by the triples of asymptotic orbits.
  have := fun r ↦ (ω.finite_periodicOrbitsIn (hL r) hB (hnd r)).to_subtype
  have h4 : (4 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  refine (frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator_of_classes
    (ω := ω) (S := fun h p (y : ∀ r, ω.periodicOrbitsIn (positiveEndHamiltonian H r) B) ↦
      {u | (∃ E a, u ∈ ω.floerPairsOfPants (Kh h p) (J p) H B E a) ∧
        ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r).val atTop})
    (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
    (Je := fun r t y ↦ (Je r t y).toLinearMap.toContinuousLinearMap)
    (n := fun y ↦ ⌈∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs₂ r))
      (periodicOrbitsIn.continuous (y r)) - (Module.finrank ℂ F : ℝ) + Module.finrank ℝ P⌉₊)
    (p := 4) hO hχ hCS hasBoundedGeometry_cylindricalWeight contDiffOn_cylindricalWeight
    isConnected_thricePuncturedSphereReal.isPreconnected finite_compl_thricePuncturedSphereReal
    (by norm_num) h4 hJ hKs hKt (fun p _ z _ y ↦ (J p z y).toContinuousLinearMap_mul_self)
    (isCompact_preimage_truncation T₀) (preimage_truncation_subset_thricePuncturedSphereReal T₀) hHs
    (fun r ↦ contDiff_uncurry_of_forall_positiveEndChart_eq
      (J := fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap) (hJ' hp₀) (hJeq' p₀ hp₀ r))
    (fun z ↦ exists_forall_pairOfPantsFamily_eq_mul_of_notMem_truncation hKH hH
      (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) hJeq')
    hB hz₀ hC
    (fun h p _ y u hu ↦ mapsTo_of_mem_floerPairsOfPants hu.1.choose_spec.choose_spec)
    (fun h h' p hp p' hp' y u ⟨⟨E, a, hu⟩, huy⟩ w ⟨⟨E', a', hw⟩, hwy⟩ ↦ ?_)
    fun h p hp y u ⟨⟨E, a, hu⟩, huy⟩ ↦ ?_).mono fun h hh p hp hχp E a u hu y huy ↦ ?_
  · rw [← congrFun (hKh₁ h) p, ← congrFun (hKhI h) p]
    exact isConformalFloerSolution_of_mem_floerPairsOfPants hH hB (hJeq p hp) hL hnd (hJ' hp)
      (hJc p hp) (hKHh h p hp) (hKs' h hp) (hKt' h hp) (hJeq p' hp') (hJ' hp') (hJc p' hp')
      (hKHh h' p' hp') (hKs' h' hp') (hKt' h' hp') h4 hu hw huy hwy
  · rw [← congrFun (hKh₁ h) p, ← congrFun (hKhI h) p]
    have h := isFredholm_and_index_add_le_and_surjective_iff_of_mem_floerPairsOfPants hω hO (hKHh h)
      hH hB hJeq hL hnd (hKsh h) (hKth h) hJ hJc hHs₂ (q := 4) (by norm_num) h4 hp hu y huy
    exact ⟨h.1, h.2.1⟩
  · rw [hKh₁ h, hKhI h]
    exact hh p hp hχp y u ⟨⟨E, a, hu⟩, huy⟩

/-- The density of regular families at the parameters where the cutoff `χ` does not vanish. -/
private theorem frequently_nhds_zero_forall_surjective_of_ne_zero :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ p ∈ O, χ p ≠ 0 → ∀ E a, ∀ u ∈ ω.floerPairsOfPants
      (fun w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) (J p) H B E a,
        Surjective (ω.floerPairOfPantsExtendedOperator
          (fun p w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x)
          J p u) := by
  obtain rfl | ⟨p₀, hp₀⟩ := O.eq_empty_or_nonempty
  · simp
  obtain ⟨T₁, hT, hT₁⟩ :=
    exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn hKH hKs hKt
      hχ hCS
  let Kh (h : 𝓓_{C}((ℝ × ℝ) × F, ℝ)) : P → ℂ → F → ℂ →L[ℝ] ℝ := fun p w x ↦
    K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x
  choose hKHh hKsh hKth using fun h ↦ hT₁ h (Kh h) fun _ _ _ ↦ rfl
  have hJeq₁ (p) (hp : p ∈ O) (r) (ζ : ℝ × ℝ) (hζ : T₁ ≤ ζ.1) := hJeq p hp r ζ (hT.trans hζ)
  have hKs₁ (h) {p} (hp : p ∈ O) := (hKsh h).comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp
  have hKt₁ (h) {p} (hp : p ∈ O) := (hKth h).comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp
  have hHs (r) := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKHh 0 p₀ hp₀ r) (hH r)
    (hKs₁ 0 hp₀) (hKt₁ 0 hp₀)
  refine (frequently_nhds_zero_forall_surjective_four_of_ne_zero hω hO
    (fun p hp q w x hs ↦ hKH p hp q w x (hT.trans hs)) hH hB hJeq₁ hL hnd hKs hKt hJ hJc hχ hCS hz₀
    hC ⟨p₀, hp₀⟩ hHs (Kh := Kh) (fun h ↦ by funext p z x; simp [Kh])
    (fun h ↦ by funext p z x; simp [Kh]) hKHh hKsh hKth).mono fun h hh p hp hχp E a u hu ↦ ?_
  obtain ⟨y, huy⟩ := exists_periodicOrbitsIn_tendstoUniformly_of_mem_floerPairsOfPants hH hB
    (hJeq₁ p hp) hL hnd (hJ.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp) (hJc p hp)
    (hKHh h p hp) (hKs₁ h hp) (hKt₁ h hp) hu
  exact (isFredholm_and_index_add_le_and_surjective_iff_of_mem_floerPairsOfPants hω hO (hKHh h) hH
    hB hJeq₁ hL hnd (hKsh h) (hKth h) hJ hJc (fun r ↦ (hHs r).of_le (WithTop.coe_le_coe.2 le_top))
    (q := 4) (by norm_num) ENNReal.ofNat_ne_top hp hu y huy).2.2.1 (hh p hp hχp E a u hu y huy)

/-- **Regular families of data on the pair of pants exist arbitrarily close to given families.** Let
`(K_p, J_p)` be a smooth family of data on the pair of pants `S = ℂ ∖ {0, 1}`, for `p` in an open
subset `O` of a finite-dimensional space `P`, with the same ends for all `p`: beyond the height `T₀`
the perturbation `K_p` is `H_q(t) dt` on every end `q`, for one-periodic Hamiltonians `H_q` on a
complex inner product space `F` with `ω = Im ⟪·, ·⟫`, and the almost complex structures `J_p(z, x)`,
which are compatible with `ω`, are `J_r(t, x)` in the positive end charts. Suppose that the
suspended Hamiltonian vector fields of the end Hamiltonians are globally Lipschitz, and that their
one-periodic orbits in the compact set `B` are nondegenerate.

Let `C ⊆ S × F` be a compact set whose interior contains `{z₀} × B` for a point `z₀ ∈ S`, and let
`χ` be a smooth function on `O`. Suppose that the data are regular at the parameters where `χ`
vanishes: there the linearized operator `D_u` on `W^{1,2}` of every Floer pair of pants `u` in `B`
is onto. Then every neighbourhood of `0` in the space of smooth functions supported in `C`, for the
`C^∞` topology, contains an `h` such that the family `(K_p + χ(p) h ds, J_p)` is regular: for every
`p ∈ O` and every Floer pair of pants `u` in `B` for the data at `p`, of any energy, with any
actions at the ends and of any index, the extended operator `(ξ, μ) ↦ D_{p,u} ξ + S μ` is onto. The
data at the zeros of `χ` are not changed. -/
theorem frequently_nhds_zero_forall_surjective_floerPairOfPantsExtendedOperator
    (hreg : ∀ p ∈ O, χ p = 0 → ∀ E a, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E a,
      Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ p ∈ O, ∀ E a, ∀ u ∈ ω.floerPairsOfPants
      (fun w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) (J p) H B E a,
        Surjective (ω.floerPairOfPantsExtendedOperator
          (fun p w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x)
          J p u) := by
  refine (frequently_nhds_zero_forall_surjective_of_ne_zero hω hO hKH hH hB hJeq hL hnd hKs hKt hJ
    hJc hχ hCS hz₀ hC).mono fun h hh p hp E a u hu ↦ ?_
  by_cases hχp : χ p = 0
  · have h0 : (fun w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) =
        K p := by
      ext w x : 2
      rw [perturbationOfComponents_eq (L := 0) (by simp [hχp]) (by simp), add_zero]
    rw [floerPairOfPantsExtendedOperator_def]
    refine ω.surjective_floerConformalSobolevExtendedOperator_of_surjective ?_
    simp only [congrFun₂ h0]
    exact hreg p hp hχp E a u (by rwa [h0] at hu)
  · exact hh p hp hχp E a u hu

end Families

end TauCeti.SymplecticForm
