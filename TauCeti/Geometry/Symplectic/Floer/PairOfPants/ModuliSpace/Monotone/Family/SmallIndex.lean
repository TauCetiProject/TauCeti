/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ContractibleOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Index
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Index
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Fin.Chain
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.BrokenLimit
import TauCeti.Topology.ContinuousMap.CompactConvergence.Sequential

/-!
# Families of Floer pairs of pants of small index do not bubble in monotone manifolds

Let `(M, σ)` be a closed connected symplectic manifold that is positively spherically monotone:
`σ = τ c₁` on spherical classes, with `τ > 0`. Let `K_p` and `J_p` be a family of Floer data on the
pair of pants `S = ℂ ∖ {0, 1}`, smooth in the parameter `p` of an open subset `O` of a
finite-dimensional space, with `J_p` tamed by `σ`. Over a compact set `C ⊆ O` the data are equal to
`H_q(t) dt` and `J_q(t)` far out on every end `q`, for fixed `H_q` and `J_q`, and the one-periodic
orbits of the `H_q` are nondegenerate. The solutions of the family are the pairs `(p, u)` of a
parameter `p ∈ C` and a Floer pair of pants `u` for the data at `p`.

This file shows that no holomorphic spheres occur in the limits of the solutions of a family with
`j` parameters whose index is `-j` or `1 - j`, which are the solutions that move in moduli spaces of
dimension `0` and `1`. So the solutions of index `-j` form a compact set, and a sequence of
solutions of index `1 - j` breaks at most once, at one of the ends. For `j = 1` these are the
solutions that define a chain homotopy between the operations at the two ends of a path of data,
and those that prove its chain homotopy identity. The case of fixed data is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone.SmallIndex`.

The assumption on the data for excluding spheres is that the Floer pairs of pants for the data at
`p ∈ C` have index at least `-j`, and the Floer trajectories of every end nonnegative index. The
results on index `-j` and `1 - j` assume moreover that trajectories of index `0` have equal ends.
These hold for regular families: then the solutions `(p, u)` near a given one form a manifold of
dimension `ind(u) + j`. The number `j` enters only through these assumptions; it need not be the
dimension of the parameter space. Nothing is assumed of the holomorphic spheres of the `J_p(z, ·)`.

**The proof** compares energies instead of dimensions. By monotonicity the energy of a pair of pants
`u` for the data at `p` with orbits `x_q` is `(τ / 2) ind(u) - ∫_S R_p(u)` plus a constant that
depends only on the `x_q`, where `R_p` is the curvature of `K_p`
(`setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub` in the namespace
`TauCeti.SmoothTwoForm.IsFloerPairOfPants`). The constants for the limit pair of pants and for the
trajectories add up to that for the sequence. The curvature integrals converge along convergent
parameters, since the bubbling points form a null set. So the indices of the pieces of the limit add
up to at most the index `d` of the sequence, and the difference is `2 / τ` times the energy of the
spheres. The sum has the parity of `d`, and it is at least `-j`. So it is `d` if `d + j ≤ 1`, and
there are no spheres.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `exists_subseq_isFloerPairOfPants_family_index_add_sum_index_le`: solutions of any index `d` have
  a subsequence with a limit configuration, for the data at one parameter, of total index at most
  `d` and of the parity of `d`, and the convergence is without bubbles if the total index is `d`.
  This does not use the assumption on the indices of solutions.
* `exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_le_one`: solutions of index at most
  `1 - j` have a subsequence which converges without bubbles to a configuration of the same total
  index.
* `exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_eq_zero`: solutions of index `-j`
  have a subsequence which converges to a solution of index `-j` with the same orbits.
* `isCompact_setOf_isFloerPairOfPants_family_index_add_eq_zero`: the solutions of index `-j` form a
  compact set.
* `exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_eq_one`: solutions of index `1 - j`
  converge to a solution of index `1 - j`, or break into one of index `-j` and one trajectory of
  index `1`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the relation between energy and index in monotone manifolds and the exclusion of
  bubbles for solutions of small index.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants and their homotopies.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 12.1, on Floer homology of monotone manifolds.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup TopologicalSpace
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {T₀ τ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
  (hτ : 0 < τ) (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)

section Datum

variable {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)

section Levels

/-! ### The chains of levels along an end -/

variable {q : Puncture} {m : ℕ} {γ : Fin (m + 1) → contractiblePeriodicSolutions
    (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1}
  {w : Fin m → ℝ × ℝ → M}
  (hw : ∀ i, IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) (γ i.castSucc).val
    (γ i.succ).val (w i))
  {y₀ y₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  (hγ₀ : γ 0 = positiveEndOrbit σ H q y₀) (hγ₁ : γ (Fin.last m) = positiveEndOrbit σ H q y₁)

include hH hnd hw hγ₀ hγ₁

omit [PathConnectedSpace M] in
include hJ hJt hJe hmon in
/-- The energies of a chain of Floer trajectories along the end `q`, from the orbit `y₀` of `H_q` to
the orbit `y₁`, add up to `τ / 2` times the sum of their indices plus the difference of the
augmented actions of `y₁` and `y₀`, with the sign of the end. -/
private theorem sum_setIntegral_floerEnergyDensity_level (κ : ∀ j, OrbitCapClass a c (γ j)) :
    ∑ i, ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (w i) z =
      τ / 2 * ∑ i, (hw i).index hσ hc (contMDiff_uncurry_positiveEndHamiltonian (hHs q))
          (κ i.castSucc) (κ i.succ) +
        q.endSign * augmentedAction τ hσ ha hc (hHs q) y₁ -
        q.endSign * augmentedAction τ hσ ha hc (hHs q) y₀ := by
  obtain ⟨hJq, hJqt, hJqp⟩ :=
    hσ.isNondegenerate.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
  have hnd' (y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) :=
    hnd q _ (contractiblePeriodicSolutions_subset y.property)
  rw [IsFloerTrajectory.sum_setIntegral_floerEnergyDensity_eq_mul_sum_index_add_augmentedAction_sub
    hσ ha hc _ (periodic_positiveEndHamiltonian (hH q)) (hJq q) (hJqp q) (hJqt q) hmon hw κ,
    hγ₀, hγ₁, augmentedAction_positiveEndOrbit hσ (hH q) (hHs q) (hnd' y₀) ha hc hmon,
    augmentedAction_positiveEndOrbit hσ (hH q) (hHs q) (hnd' y₁) ha hc hmon]

omit [PathConnectedSpace M] in
/-- The sum of the indices of a chain of Floer trajectories along the end `q`, from the orbit `y₀`
of `H_q` to the orbit `y₁`, has the parity of the difference of the gradings. -/
private theorem even_sum_index_level_sub (κ : ∀ j, OrbitCapClass a c (γ j))
    (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁) :
    Even (∑ i, (hw i).index hσ hc (contMDiff_uncurry_positiveEndHamiltonian (hHs q))
        (κ i.castSucc) (κ i.succ) -
      (CappedOrbit.hamiltonianGrading hσ hc (hHs q) ⟨y₁, κ₁⟩ -
        CappedOrbit.hamiltonianGrading hσ hc (hHs q) ⟨y₀, κ₀⟩)) := by
  have key {γ' : contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1}
      {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
      (h : γ' = positiveEndOrbit σ H q y) (k : OrbitCapClass a c γ') (κ : OrbitCapClass a c y) :
      Even (CappedOrbit.hamiltonianGrading hσ hc
        (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) ⟨γ', k⟩ -
          CappedOrbit.hamiltonianGrading hσ hc (hHs q) ⟨y, κ⟩) := by
    subst h
    exact even_hamiltonianGrading_positiveEndOrbit_sub hσ (hH q) (hHs q)
      (hnd q _ (contractiblePeriodicSolutions_subset y.property)) hc k κ
  have h₀ := key hγ₀ (κ 0) κ₀
  have h₁ := key hγ₁ (κ (Fin.last m)) κ₁
  have h := IsFloerTrajectory.even_sum_index_sub hσ hc
    (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) hw κ
  rw [Int.even_iff] at *
  lia

end Levels

section Configuration

/-! ### Broken configurations without spheres -/

variable {y : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  {v : ℝ × ℝ → M} (hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) v)
  {m : Puncture → ℕ} {γ : ∀ q, Fin (m q + 1) → contractiblePeriodicSolutions
    (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1}
  {w : ∀ q, Fin (m q) → ℝ × ℝ → M}
  (hw : ∀ q i, IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) (γ q i.castSucc).val
    (γ q i.succ).val (w q i))
  (hγ₀ : ∀ q, γ q 0 = positiveEndOrbit σ H q (y q))
  (hγ₁ : ∀ q, γ q (Fin.last (m q)) = positiveEndOrbit σ H q (x q))
  (κ' : ∀ q, OrbitCapClass a c (y q)) (k : ∀ q j, OrbitCapClass a c (γ q j))

include hH hnd hγ₀ hγ₁

include hK hKH hJ hJt hJe hmon in
/-- The energy of a Floer pair of pants `v` with chains of levels up to the orbits `x_q` is
`(τ / 2) (ind + n) + Â(x_0) + Â(x_1) - Â(x_∞) - ∫_S R_K(v)`, where `ind` is the sum of the indices
of `v` and of the levels: the augmented actions of all other orbits cancel. -/
private theorem setIntegral_floerEnergyDensity_add_sum_level :
    (∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) +
      ∑ q, ∑ i, ∫ z in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) z =
      τ / 2 * ((hv.index hσ hc hHs κ' + ∑ q, ∑ i, (hw q i).index hσ hc
          (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (k q i.castSucc) (k q i.succ) : ℤ) +
          (Module.finrank ℝ E / 2 : ℕ)) +
        ∑ q, q.endSign * augmentedAction τ hσ ha hc (hHs q) (x q) -
        ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (v z) := by
  rw [hv.setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub hσ hc hHs ha hmon
      hK hKH hH hJ hJt hJe κ',
    Finset.sum_congr rfl fun q _ ↦ sum_setIntegral_floerEnergyDensity_level hσ ha hc hH hHs hnd hmon
      hJ hJt hJe (hw q) (hγ₀ q) (hγ₁ q) (k q), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Int.cast_add, Int.cast_sum]
  ring

omit [PathConnectedSpace M] in
/-- The sum of the indices of a Floer pair of pants with chains of levels up to the orbits `x_q` has
the parity of the index of any Floer pair of pants with the orbits `x_q`, also for other data. -/
private theorem even_index_add_sum_index_sub {K' : ℂ → M → ℂ →L[ℝ] ℝ}
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
    (hu : IsFloerPairOfPants σ K' J' (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    Even (hv.index hσ hc hHs κ' + ∑ q, ∑ i, (hw q i).index hσ hc
      (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (k q i.castSucc) (k q i.succ) -
        hu.index hσ hc hHs κ) := by
  have h₁ := hv.even_index_sub hσ hc hHs κ' κ'
  have h₂ := hu.even_index_sub hσ hc hHs κ κ
  have h₃ (q : Puncture) := even_sum_index_level_sub hσ hc hH hHs hnd (hw q) (hγ₀ q) (hγ₁ q) (k q)
    (κ' q) (κ q)
  have h₄ := h₃ .zero
  have h₅ := h₃ .one
  have h₆ := h₃ .inf
  rw [Puncture.sum_univ]
  rw [Int.even_iff] at *
  lia

end Configuration

end Datum

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : P → ℂ → M → ℂ →L[ℝ] ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {O C : Set P} (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
  (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
  (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
  (hJt : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J p z x))
  (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] in
include hK in
/-- The perturbations of a family over the open set `O`, as a family over the manifold `O`. -/
private theorem contMDiffAt_opens (p : (⟨O, hO⟩ : Opens P)) (z : ℝ × ℝ)
    (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : ((⟨O, hO⟩ : Opens P) × (ℝ × ℝ)) × M ↦
        K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x) :=
  ((hK p p.property z hz x v).of_le (by simp)).comp ((p, z), x)
    (((contMDiff_subtypeVal.comp (contMDiff_fst.comp contMDiff_fst)).prodMk
      (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd).contMDiffAt

omit [I.Boundaryless] [T2Space M] [PathConnectedSpace M] in
include hσ hO hC hCO hK hKH hH hHs in
/-- Along a subsequence of any sequence of maps `S → M` the integrated curvatures of a compact
family of perturbations converge to some `ρ`, and are all greater than `ρ - η`, for a given
`η > 0`. -/
private theorem exists_strictMono_tendsto_setIntegral_hamiltonianCurvature {p : ℕ → P}
    (hp : ∀ n, p n ∈ C) (u : ℕ → ℝ × ℝ → M) {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ℝ,
      Tendsto (fun k ↦ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K (p (φ k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p (φ k)) (equivRealProdCLM.symm z) x Complex.I) z (u (φ k) z)) atTop (𝓝 ρ) ∧
      ∀ k, ρ - η < ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K (p (φ k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p (φ k)) (equivRealProdCLM.symm z) x Complex.I) z (u (φ k) z) := by
  obtain ⟨B, -, hB⟩ := hσ.isNondegenerate
    |>.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_of_isCompact
      (N := (⟨O, hO⟩ : Opens P)) (H := fun _ ↦ H) (contMDiffAt_opens hO hK) (A := Subtype.val ⁻¹' C)
      (IsInducing.subtypeVal.isCompact_preimage' hC (by simpa using hCO)) (fun p hp ↦ hKH p hp)
      (fun _ _ ↦ hH) (fun _ _ q ↦ (hHs q).of_le (by simp)) isCompact_univ
  obtain ⟨ρ, -, φ, hφ, hρ⟩ := (isCompact_Icc (a := -B) (b := B)).tendsto_subseq
    fun k ↦ abs_le.1 (hB ⟨p k, hCO (hp k)⟩ (hp k) (u k) (mapsTo_univ _ _))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hρ.eventually_const_lt (sub_lt_self ρ hη))
  exact ⟨fun k ↦ φ (k + k₀), hφ.comp (strictMono_id.add_const k₀), ρ,
    hρ.comp (tendsto_add_atTop_nat k₀), fun k ↦ hk₀ (k + k₀) (Nat.le_add_left _ _)⟩

omit [I.Boundaryless] [T2Space M] [PathConnectedSpace M] in
include hσ hO hCO hK hKH hH hHs in
/-- The integrated curvatures of a family converge along convergent parameters and maps which
converge pointwise off a finite set of bubbling points. -/
private theorem tendsto_setIntegral_hamiltonianCurvature_off_finset {p : ℕ → P}
    (hp : ∀ n, p n ∈ C) {p₀ : P} (hp₀ : p₀ ∈ C) (hpp₀ : Tendsto p atTop (𝓝 p₀))
    {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M} (hu : ∀ n, ContinuousOn (u n) thricePuncturedSphereReal)
    {Z : Finset (ℝ × ℝ)}
    (huv : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    Tendsto (fun n ↦ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x Complex.I) z (u n z)) atTop
      (𝓝 (∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) z (v z))) :=
  hσ.isNondegenerate.tendsto_setIntegral_hamiltonianCurvature_of_eq_smul_endAngularForm
    (N := (⟨O, hO⟩ : Opens P)) (H := fun _ ↦ H) (contMDiffAt_opens hO hK)
    (A := Subtype.val ⁻¹' C) (fun p hp ↦ hKH p hp) (fun _ _ ↦ hH)
    (fun _ _ q ↦ (hHs q).of_le (by simp)) (p := fun n ↦ ⟨p n, hCO (hp n)⟩)
    (p₀ := ⟨p₀, hCO hp₀⟩) hp hp₀ (tendsto_subtype_rng.2 hpp₀) hu <| by
      filter_upwards [ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet,
        ae_restrict_of_ae (Z.finite_toSet.countable.ae_notMem volume)] with z hz hzZ
      exact huv z ⟨hz, hzZ⟩

variable [FiniteDimensional ℝ P]

include hσ ha hO hC hCO hK hKH hH hJ hJt hJe hnd hτ hmon

/-- **The index can only drop in the limit of Floer pairs of pants in a monotone manifold, by an
even number, and spheres can only bubble off if it does.** Let `σ` be positively spherically
monotone, `σ = τ c₁` on spherical classes with `τ > 0`, and let the one-periodic orbits of the `H_q`
be nondegenerate. Let `u_n` be Floer pairs of pants for the data at parameters `p_n` in the compact
set `C`, with orbits `x_q`, of any index `d`. Then there are a subsequence `φ` along which the
parameters converge to some `p₀ ∈ C`, a Floer pair of pants `v` for the data at `p₀` with orbits
`y_q`, and at every end `q` heights `s q i n → ∞` which drift apart and Floer trajectories `w q i`
of `H'_q` forming a chain from `y_q` to `x_q`, read in the positive end chart, such that the indices
of `v` and of all the `w q i` add up to at most `d` and to a number of the parity of `d`, for every
choice of cap classes. If they add up to `d`, then `u_(φ n)` converges to `v` locally uniformly on
`S`, and the translates of the end `q` by `s q i n` converge to `w q i` locally uniformly on the
whole plane.

If the indices add up to less than `d`, nothing is asserted here about convergence of the maps. No
sign of the indices is assumed. -/
theorem exists_subseq_isFloerPairOfPants_family_index_add_sum_index_le {d : ℤ}
    {p : ℕ → P} (hp : ∀ n, p n ∈ C) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, IsFloerPairOfPants σ (K (p n)) (J (p n)) (fun q t ↦ (x q).val (q.endSign * t)) (u n))
    (κ : ∀ q, OrbitCapClass a c (x q)) (hud : ∀ n, (hu n).index hσ hc hHs κ = d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (p ∘ φ) atTop (𝓝 p₀) ∧
      ∃ (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (v : ℝ × ℝ → M)
        (hv : IsFloerPairOfPants σ (K p₀) (J p₀) (fun q t ↦ (y q).val (q.endSign * t)) v)
        (m : Puncture → ℕ) (s : ∀ q, Fin (m q) → ℕ → ℝ)
        (γ : ∀ q, Fin (m q + 1) → contractiblePeriodicSolutions
          (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1)
        (w : ∀ q, Fin (m q) → ℝ × ℝ → M)
        (hw : ∀ q i, IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) (γ q i.castSucc).val
          (γ q i.succ).val (w q i)),
        (∀ q, γ q 0 = positiveEndOrbit σ H q (y q)) ∧
        (∀ q, γ q (Fin.last (m q)) = positiveEndOrbit σ H q (x q)) ∧
        (∀ q i, Tendsto (s q i) atTop atTop) ∧
        (∀ q i j, i < j → Tendsto (fun n ↦ s q j n - s q i n) atTop atTop) ∧
        ∀ (κ' : ∀ q, OrbitCapClass a c (y q)) (k : ∀ q j, OrbitCapClass a c (γ q j)),
          hv.index hσ hc hHs κ' + ∑ q, ∑ i, (hw q i).index hσ hc
            (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (k q i.castSucc) (k q i.succ) ≤ d ∧
          Even (hv.index hσ hc hHs κ' + ∑ q, ∑ i, (hw q i).index hσ hc
            (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (k q i.castSucc) (k q i.succ) - d) ∧
          (hv.index hσ hc hHs κ' + ∑ q, ∑ i, (hw q i).index hσ hc
            (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (k q i.castSucc) (k q i.succ) = d →
            (∀ z ∈ thricePuncturedSphereReal,
              Tendsto (fun r : ℕ × (ℝ × ℝ) ↦ u (φ r.1) r.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
            ∀ q i z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦
              u (φ r.1) (positiveEndChart q (r.2 + (s q i r.1, 0)))) (atTop ×ˢ 𝓝 z)
              (𝓝 (w q i z))) := by
  have hJ' {p} (hp : p ∈ C) (α : M) := contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
    (S := thricePuncturedSphereReal ×ˢ (extChartAt I α).target) fun _ h ↦ ⟨⟨hCO hp, h.1⟩, h.2⟩
  obtain ⟨ε, hε, key⟩ := exists_pos_forall_exists_strictMono_levels_isFloerPairOfPants_family
    hσ.isNondegenerate hO hC hCO hK hKH hH hHs hJ hJt hJe hnd
  obtain ⟨η, hη, hηε, hητ⟩ : ∃ η > 0, η < ε ∧ η < τ / 2 := by
    simpa only [lt_min_iff] using exists_between (lt_min hε (half_pos hτ))
  -- Pass to a subsequence along which the integrated curvatures converge, to `ρ`, so that the
  -- energies are at most their limit plus the small `η`.
  obtain ⟨φ₀, hφ₀, ρ, hρ, hρη⟩ := exists_strictMono_tendsto_setIntegral_hamiltonianCurvature
    hσ hH hHs hO hC hCO hK hKH hp u hη
  obtain ⟨φ₁, hφ₁, p₀, hp₀, hpp₀, y, v, m, s, γ, w, hv, hw, hγ₀, hγ₁, htop, hs, ⟨Z, hZ⟩, hle,
      hconv⟩ :=
    key (u := fun n ↦ u (φ₀ n)) (A := τ / 2 * (d + (Module.finrank ℝ E / 2 : ℕ)) +
      ∑ q, q.endSign * augmentedAction τ hσ ha hc (hHs q) (x q) - ρ + η) (fun _ ↦ hp _)
      (fun _ ↦ hu _) fun n ↦ by
        rw [(hu _).setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub
          (K := K (p _)) hσ hc hHs ha hmon (fun z hz x v ↦
            (hK _ (hCO (hp _)) z hz x v).contMDiffAt_prod_prod_slice_right) (hKH _ (hp _)) hH
          (hJ' (hp _)) (hJt _ (hCO (hp _))) (hJe _ (hp _)) κ, hud]
        linarith [hρη n]
  -- The curvature integral of the limit is `ρ`, since the bubbling points form a null set.
  have hRv := tendsto_nhds_unique (tendsto_setIntegral_hamiltonianCurvature_off_finset hσ hH hHs hO
    hCO hK hKH (fun _ ↦ hp _) hp₀ hpp₀ (fun n ↦ (hu (φ₀ (φ₁ n))).contMDiffOn_one.continuousOn) hZ)
    (hρ.comp hφ₁.tendsto_atTop)
  refine ⟨_, hφ₀.comp hφ₁, p₀, hp₀, hpp₀, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, hs,
    fun κ' k ↦ ?_⟩
  rw [setIntegral_floerEnergyDensity_add_sum_level (K := K p₀) hσ ha hc hH hHs hnd hmon
    (fun z hz x v ↦ (hK p₀ (hCO hp₀) z hz x v).contMDiffAt_prod_prod_slice_right) (hKH p₀ hp₀)
    (hJ' hp₀) (hJt p₀ (hCO hp₀)) (hJe p₀ hp₀) hv hw hγ₀ hγ₁ κ' k, hRv] at hle hconv
  have hpar := even_index_add_sum_index_sub hσ hc hH hHs hnd hv hw hγ₀ hγ₁ κ' k (hu 0) κ
  rw [hud] at hpar
  set D := hv.index hσ hc hHs κ' + ∑ q, ∑ i, (hw q i).index hσ hc
    (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (k q i.castSucc) (k q i.succ)
  refine ⟨?_, hpar, fun h ↦ hconv ?_⟩
  · have h : τ / 2 * (D - d : ℝ) < τ / 2 * 1 := by linarith
    have h' : ((D - d : ℤ) : ℝ) < (1 : ℤ) := by
      push_cast
      exact lt_of_mul_lt_mul_left h (half_pos hτ).le
    have := Int.cast_lt.1 h'
    lia
  · rw [h]
    linarith

variable {j : ℤ}
  (hpants : ∀ p ∈ C, ∀ ⦃y : ∀ q, contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (H q t)) 1⦄ ⦃v : ℝ × ℝ → M⦄
    (hv : IsFloerPairOfPants σ (K p) (J p) (fun q t ↦ (y q).val (q.endSign * t)) v)
    (κ : ∀ q, OrbitCapClass a c (y q)), 0 ≤ hv.index hσ hc hHs κ + j)
  (hind : ∀ q ⦃y₀ y₁ : contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1⦄ ⦃w : ℝ × ℝ → M⦄
    (hw : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) y₀.val y₁.val w)
    (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
    0 ≤ hw.index hσ hc (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁)
  (hind_eq : ∀ q ⦃y₀ y₁ : contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1⦄ ⦃w : ℝ × ℝ → M⦄
    (hw : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) y₀.val y₁.val w)
    (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
    hw.index hσ hc (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁ = 0 → y₀ = y₁)

include hpants hind

/-- **Families of Floer pairs of pants of small index do not bubble in a monotone manifold.** Let
`σ` be positively spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, and let the
one-periodic orbits of the `H_q` be nondegenerate. Suppose that the Floer pairs of pants for the
data at the parameters in the compact set `C` have index at least `-j`, and the Floer trajectories
of the `H'_q` nonnegative index, as for a regular family with `j` parameters. Let `u_n` be Floer
pairs of pants for the data at `p_n ∈ C` with orbits `x_q`, of index `d` with `d + j ≤ 1`. Then
there are a subsequence `φ` along which `p_n` converges to some `p₀ ∈ C` and `u_n` converges locally
uniformly on `S` to a Floer pair of pants `v` for the data at `p₀`, and at every end `q` heights
`s q i n → ∞` which drift apart such that the translates of the end by `s q i n` converge, locally
uniformly on the whole plane, to Floer trajectories `w q i` of `H'_q`, which form a chain from the
orbit of `v` to `x_q`. The indices of `v` and of the `w q i` add up to `d`, for every choice of cap
classes. -/
theorem exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_le_one {d : ℤ}
    (hd : d + j ≤ 1)
    {p : ℕ → P} (hp : ∀ n, p n ∈ C) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, IsFloerPairOfPants σ (K (p n)) (J (p n)) (fun q t ↦ (x q).val (q.endSign * t)) (u n))
    (κ : ∀ q, OrbitCapClass a c (x q)) (hud : ∀ n, (hu n).index hσ hc hHs κ = d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (p ∘ φ) atTop (𝓝 p₀) ∧
      ∃ (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (v : ℝ × ℝ → M)
        (hv : IsFloerPairOfPants σ (K p₀) (J p₀) (fun q t ↦ (y q).val (q.endSign * t)) v)
        (m : Puncture → ℕ) (s : ∀ q, Fin (m q) → ℕ → ℝ)
        (γ : ∀ q, Fin (m q + 1) → contractiblePeriodicSolutions
          (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1)
        (w : ∀ q, Fin (m q) → ℝ × ℝ → M)
        (hw : ∀ q i, IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) (γ q i.castSucc).val
          (γ q i.succ).val (w q i)),
        (∀ q, γ q 0 = positiveEndOrbit σ H q (y q)) ∧
        (∀ q, γ q (Fin.last (m q)) = positiveEndOrbit σ H q (x q)) ∧
        (∀ q i, Tendsto (s q i) atTop atTop) ∧
        (∀ q i j, i < j → Tendsto (fun n ↦ s q j n - s q i n) atTop atTop) ∧
        (∀ z ∈ thricePuncturedSphereReal,
          Tendsto (fun r : ℕ × (ℝ × ℝ) ↦ u (φ r.1) r.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
        (∀ q i z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦
          u (φ r.1) (positiveEndChart q (r.2 + (s q i r.1, 0)))) (atTop ×ˢ 𝓝 z)
          (𝓝 (w q i z))) ∧
        ∀ (κ' : ∀ q, OrbitCapClass a c (y q)) (k : ∀ q j, OrbitCapClass a c (γ q j)),
          hv.index hσ hc hHs κ' + ∑ q, ∑ i, (hw q i).index hσ hc
            (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (k q i.castSucc) (k q i.succ) =
              d := by
  obtain ⟨φ, hφ, p₀, hp₀, hpp₀, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, hs, key⟩ :=
    exists_subseq_isFloerPairOfPants_family_index_add_sum_index_le hσ ha hc hH hHs hnd hτ hmon hO hC
      hCO hK hKH hJ hJt hJe hp hu κ hud
  -- The total index is at least `-j`, at most `d ≤ 1 - j`, and of the parity of `d`, so it is `d`.
  have hd' (κ' : ∀ q, OrbitCapClass a c (y q)) (k : ∀ q j, OrbitCapClass a c (γ q j)) :
      hv.index hσ hc hHs κ' + ∑ q, ∑ i, (hw q i).index hσ hc
        (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (k q i.castSucc) (k q i.succ) = d := by
    obtain ⟨hle, hpar, -⟩ := key κ' k
    have h₀ := hpants p₀ hp₀ hv κ'
    have h₁ := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ Finset.sum_nonneg
      fun i (_ : i ∈ Finset.univ) ↦ hind q (hw q i) (k q i.castSucc) (k q i.succ)
    rw [Int.even_iff] at hpar
    lia
  let κ' (q : Puncture) : OrbitCapClass a c (y q) := Classical.arbitrary _
  let k (q : Puncture) (i : Fin (m q + 1)) : OrbitCapClass a c (γ q i) := Classical.arbitrary _
  obtain ⟨hconv, hlev⟩ := (key κ' k).2.2 (hd' κ' k)
  exact ⟨φ, hφ, p₀, hp₀, hpp₀, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, hs, hconv, hlev, hd'⟩

include hind_eq

/-- **Rigid Floer pairs of pants of a family converge in a monotone manifold.** Under the
assumptions of `exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_le_one`, and if
moreover Floer trajectories of the `H'_q` of index `0` have equal ends, as for regular data, let
`u_n` be Floer pairs of pants of index `-j` for the data at `p_n ∈ C`, with orbits `x_q`. Along a
subsequence `p_n` converges to some `p₀ ∈ C` and `u_n` converges, locally uniformly on `S`, to a
Floer pair of pants of index `-j` for the data at `p₀` with the same orbits: neither can a sphere
bubble off, nor can a trajectory break off at an end. -/
theorem exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_eq_zero
    {p : ℕ → P} (hp : ∀ n, p n ∈ C) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, IsFloerPairOfPants σ (K (p n)) (J (p n)) (fun q t ↦ (x q).val (q.endSign * t)) (u n))
    (κ : ∀ q, OrbitCapClass a c (x q))
    (hu₀ : ∀ n, (hu n).index hσ hc hHs κ + j = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (p ∘ φ) atTop (𝓝 p₀) ∧ ∃ (v : ℝ × ℝ → M)
      (hv : IsFloerPairOfPants σ (K p₀) (J p₀) (fun q t ↦ (x q).val (q.endSign * t)) v),
      hv.index hσ hc hHs κ + j = 0 ∧ ∀ z ∈ thricePuncturedSphereReal,
        Tendsto (fun r : ℕ × (ℝ × ℝ) ↦ u (φ r.1) r.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z)) := by
  obtain ⟨φ, hφ, p₀, hp₀, hpp₀, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, -, -, hconv, -, hsum⟩ :=
    exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_le_one hσ ha hc hH hHs hnd hτ hmon
      hO hC hCO hK hKH hJ hJt hJe hpants hind (d := -j) (by lia) hp hu κ fun n ↦ by
        linarith [hu₀ n]
  let k (q : Puncture) (i : Fin (m q + 1)) : OrbitCapClass a c (γ q i) := Classical.arbitrary _
  have hnn (q : Puncture) (i : Fin (m q)) := hind q (hw q i) (k q i.castSucc) (k q i.succ)
  have hnn' (q : Puncture) := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hnn q i
  have h₁ := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ hnn' q
  -- All trajectories have index `0`, so they do not change the orbits.
  obtain rfl : y = x := funext fun q ↦ (positiveEndOrbit σ H q).injective <| by
    have h := hsum (fun _ ↦ Classical.arbitrary _) k
    have h₀ := hpants p₀ hp₀ hv fun _ ↦ Classical.arbitrary _
    have hq := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hnn' q).1 (by lia) q (Finset.mem_univ q)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn q i).1 hq
    rw [← hγ₀, ← hγ₁]
    exact Fin.induction rfl (fun i h ↦ h.trans (hind_eq q (hw q i) _ _ (hi i (Finset.mem_univ i))))
      (Fin.last (m q))
  exact ⟨φ, hφ, p₀, hp₀, hpp₀, v, hv, by linarith [hsum κ k, hpants p₀ hp₀ hv κ], hconv⟩

/-- **The rigid solutions of a family of data form a compact set in a monotone manifold.** Under
the assumptions of `exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_eq_zero`, the pairs
`(p, u)` of a parameter `p ∈ C` and a Floer pair of pants `u : S → M` of index `-j` for the data at
`p`, with orbits `x_q`, form a compact subset of `P × C(S, M)`. For a regular family with `j`
parameters this set is also discrete, so it is finite. For `j = 1` its elements are counted by the
chain homotopy between the operations at the two ends of a path of data. -/
theorem isCompact_setOf_isFloerPairOfPants_family_index_add_eq_zero
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    IsCompact {r : P × C(thricePuncturedSphereReal, M) | r.1 ∈ C ∧ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ (K r.1) (J r.1) (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.index hσ hc hHs κ + j = 0 ∧ ∀ z, r.2 z = u z} := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  have h := isOpen_thricePuncturedSphereReal.isCompact_setOf_prod_exists_forall_apply_eq
    (P := fun (p : P) (u : ℝ × ℝ → M) ↦ p ∈ C ∧
      ∃ hu : IsFloerPairOfPants σ (K p) (J p) (fun q t ↦ (x q).val (q.endSign * t)) u,
        hu.index hσ hc hHs κ + j = 0) fun p u hu ↦ by
    choose hp hu hu₀ using hu
    obtain ⟨φ, hφ, p₀, hp₀, hpp₀, v, hv, hv₀, hconv⟩ :=
      exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_eq_zero hσ ha hc hH hHs hnd hτ
        hmon hO hC hCO hK hKH hJ hJt hJe hpants hind hind_eq hp hu κ hu₀
    exact ⟨φ, hφ, p₀, hpp₀, v, ⟨hp₀, hv, hv₀⟩, hconv⟩
  simpa only [and_assoc, exists_and_left, exists_and_right] using h

/-- **One-dimensional families of Floer pairs of pants break at most once in a monotone
manifold.** Under the assumptions of
`exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_eq_zero`, let `u_n` be Floer pairs of
pants of index `1 - j` for the data at `p_n ∈ C`, with orbits `x_q`. Along a subsequence `φ` the
parameters converge to some `p₀ ∈ C` and `u_n` converges, locally uniformly on `S`, to a Floer pair
of pants `v` for the data at `p₀`, and

* either `v` has index `1 - j` and the same orbits `x_q`,
* or `v` has index `-j`, its orbits `y_r` are those of the sequence at all ends `r` but one, `q`,
  and the translates of the end `q` by suitable heights `s n → ∞` converge, locally uniformly on the
  whole plane, to a Floer trajectory of `H'_q` of index `1` from `y_q` to `x_q`, read in the
  positive end chart. -/
theorem exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_eq_one
    {p : ℕ → P} (hp : ∀ n, p n ∈ C) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, IsFloerPairOfPants σ (K (p n)) (J (p n)) (fun q t ↦ (x q).val (q.endSign * t)) (u n))
    (κ : ∀ q, OrbitCapClass a c (x q))
    (hu₁ : ∀ n, (hu n).index hσ hc hHs κ + j = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (p ∘ φ) atTop (𝓝 p₀) ∧
      ∃ (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (v : ℝ × ℝ → M)
        (hv : IsFloerPairOfPants σ (K p₀) (J p₀) (fun q t ↦ (y q).val (q.endSign * t)) v),
        (∀ z ∈ thricePuncturedSphereReal,
          Tendsto (fun r : ℕ × (ℝ × ℝ) ↦ u (φ r.1) r.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
        ((y = x ∧ ∀ κ', hv.index (a := a) hσ hc hHs κ' + j = 1) ∨
          (∀ κ', hv.index (a := a) hσ hc hHs κ' + j = 0) ∧ ∃ q, (∀ r ≠ q, y r = x r) ∧
            ∃ (s : ℕ → ℝ) (w : ℝ × ℝ → M)
              (hw : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q)
                (positiveEndOrbit σ H q (y q)).val (positiveEndOrbit σ H q (x q)).val w),
              (∀ κ₀ κ₁, hw.index (a := a) hσ hc
                (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁ = 1) ∧
              Tendsto s atTop atTop ∧
              ∀ z, Tendsto (fun r : ℕ × (ℝ × ℝ) ↦
                u (φ r.1) (positiveEndChart q (r.2 + (s r.1, 0)))) (atTop ×ˢ 𝓝 z) (𝓝 (w z))) := by
  obtain ⟨φ, hφ, p₀, hp₀, hpp₀, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, -, hconv, hlev, hsum⟩ :=
    exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_le_one hσ ha hc hH hHs hnd hτ hmon
      hO hC hCO hK hKH hJ hJt hJe hpants hind (d := 1 - j) (by lia) hp hu κ fun n ↦ by
        linarith [hu₁ n]
  refine ⟨φ, hφ, p₀, hp₀, hpp₀, y, v, hv, hconv, ?_⟩
  let κ₀ (q : Puncture) : OrbitCapClass a c (y q) := Classical.arbitrary _
  let k (q : Puncture) (i : Fin (m q + 1)) : OrbitCapClass a c (γ q i) := Classical.arbitrary _
  -- The levels of all ends, indexed together, and their indices.
  let ν (p : Σ q, Fin (m q)) : ℤ := (hw p.1 p.2).index hσ hc
    (contMDiff_uncurry_positiveEndHamiltonian (hHs p.1)) (k p.1 p.2.castSucc) (k p.1 p.2.succ)
  have hν (p) : 0 ≤ ν p := hind _ (hw p.1 p.2) _ _
  have hν₀ {p} (h : ν p = 0) : γ p.1 p.2.castSucc = γ p.1 p.2.succ := hind_eq _ (hw p.1 p.2) _ _ h
  have htot : hv.index hσ hc hHs κ₀ + j + ∑ p, ν p = 1 := by
    rw [Fintype.sum_sigma]
    linarith [hsum κ₀ k]
  -- An end all of whose levels have index `0` has the orbit of the sequence.
  have hend {q : Puncture} (h : ∀ i, ν ⟨q, i⟩ = 0) : y q = x q :=
    (positiveEndOrbit σ H q).injective <| by
      rw [← hγ₀, ← hγ₁]
      exact Fin.induction rfl (fun i hi ↦ hi.trans (hν₀ (h i))) (Fin.last (m q))
  obtain ⟨hv₁, h⟩ | ⟨hv₀, ⟨q, i⟩, hi₁, hother⟩ :=
    Fintype.eq_one_or_exists_eq_one_of_add_sum_eq_one (hpants p₀ hp₀ hv κ₀) hν htot
  · exact .inl ⟨funext fun q ↦ hend fun i ↦ h _, fun κ' ↦
      (congrArg (· + j) (hv.index_eq_index hσ hc hHs κ' κ₀)).trans hv₁⟩
  obtain ⟨hs₀, hs₁⟩ := Fin.apply_castSucc_eq_apply_zero_and_apply_succ_eq_apply_last
    (γ := γ q) fun l hl ↦ hν₀ (hother ⟨q, l⟩ fun h ↦ hl (by simpa using h))
  -- Read the level as a trajectory between the orbits of `v` and of the sequence.
  have hcast {z₀ z₁} (h₀ : γ q i.castSucc = z₀) (h₁ : γ q i.succ = z₁) :
      ∃ hw' : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) z₀.val z₁.val (w q i),
        ∀ κ₀ κ₁, hw'.index (a := a) hσ hc
          (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁ = 1 := by
    subst h₀ h₁
    exact ⟨hw q i, fun κ₀ κ₁ ↦ ((hw q i).index_eq_index hσ hc _ _ _ _ _).trans hi₁⟩
  obtain ⟨hwi, hwi₁⟩ := hcast (hs₀.trans (hγ₀ q)) (hs₁.trans (hγ₁ q))
  exact .inr ⟨fun κ' ↦ (congrArg (· + j) (hv.index_eq_index hσ hc hHs κ' κ₀)).trans hv₀, q,
    fun r hr ↦ hend fun _ ↦ hother _ fun h ↦ hr (congrArg Sigma.fst h), s q i, w q i, hwi, hwi₁,
    htop q i, hlev q i⟩

end Family

end TauCeti.SmoothTwoForm
