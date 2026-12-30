/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ContractibleOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Index
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone.Family.SmallIndex

/-!
# Floer pairs of pants of small index do not bubble in monotone manifolds

Let `(M, σ)` be a closed connected symplectic manifold that is positively spherically monotone:
`σ = τ c₁` on spherical classes, with `τ > 0`. Let `K` and `J` be smooth Floer data on the pair of
pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out on every end `q`, with `J` tamed
by `σ` and nondegenerate one-periodic orbits of the `H_q`. A sequence of Floer pairs of pants with
fixed orbits and index converges along a subsequence to a pair of pants with chains of Floer
trajectories along its ends and trees of holomorphic spheres attached. This file shows that no
spheres occur in the limits of pairs of pants of index `0`, which are counted by the pair-of-pants
product, and of index `1`, which show that the product is a chain map
(`TauCeti.SmoothTwoForm.exists_subseq_tendsto_isFloerPairOfPants_of_index_le_one`). It follows that
the moduli spaces of index `0` are compact, and that a sequence of index `1` breaks at most once, at
one of the ends.

The assumption on the data for excluding spheres is that Floer pairs of pants and Floer
trajectories of every end have nonnegative index. The compactness in index `0` and the breaking in
index `1` assume moreover that trajectories of index `0` have equal ends. Both hold for regular
data: then the solutions near a given one form a manifold of dimension the index, on which
translations act freely in the case of nonstationary trajectories. Nothing is assumed of
the holomorphic spheres of the `J(z, ·)`: neither that the simple ones are regular, nor anything
about multiply covered or constant components of the trees.

The results are the case of a constant family of data of those of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone.Family.SmallIndex`, where the
proof is explained.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `exists_subseq_isFloerPairOfPants_index_add_sum_index_le`: pairs of pants of any index `d` have a
  subsequence with a limit configuration of total index at most `d` and of the parity of `d`, and
  the convergence is without bubbles if the total index is `d`. This does not use the assumption on
  the indices of solutions.
* `exists_subseq_tendsto_isFloerPairOfPants_of_index_le_one`: pairs of pants of index at most `1`
  have a subsequence which converges without bubbles to a configuration of the same total index.
* `exists_subseq_tendsto_isFloerPairOfPants_of_index_eq_zero`: pairs of pants of index `0` have a
  subsequence which converges to a pair of pants of index `0` with the same orbits.
* `isCompact_setOf_isFloerPairOfPants_index_eq_zero`: the pairs of pants of index `0` form a compact
  set.
* `exists_subseq_tendsto_isFloerPairOfPants_of_index_eq_one`: pairs of pants of index `1` converge
  to a pair of pants of index `1`, or break into one of index `0` and one trajectory of index `1`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the relation between energy and index in monotone manifolds and the exclusion of
  bubbles for solutions of small index.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants of dimension at most one.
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
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ τ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
    (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
  (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
  (hτ : 0 < τ) (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)

/-! ### The constant family

Fixed data are the values of a constant family of data over the real line, at the parameter `0`. -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] [PathConnectedSpace M] in
include hK in
private theorem contMDiffAt_const_family (p : ℝ) (_ : p ∈ univ) (z : ℝ × ℝ)
    (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (fun r : (ℝ × (ℝ × ℝ)) × M ↦ K (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x) :=
  (hK z hz x v).comp ((p, z), x) (contMDiff_fst.snd.prodMk contMDiff_snd).contMDiffAt

omit [I.Boundaryless] [CompactSpace M] [T2Space M] [PathConnectedSpace M] in
include hJ in
private theorem contDiffOn_almostComplexInChartAt_const_family (α : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry fun _ : ℝ ↦ J))
      ((univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target) :=
  contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ h ↦ ⟨h.1.2, h.2⟩

variable
  (hpants : ∀ ⦃y : ∀ q, contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (H q t)) 1⦄ ⦃v : ℝ × ℝ → M⦄
    (hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) v)
    (κ : ∀ q, OrbitCapClass a c (y q)), 0 ≤ hv.index hσ hc hHs κ)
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

omit [PathConnectedSpace M] in
include hpants in
private theorem index_add_zero_nonneg_const_family (p : ℝ) (_ : p ∈ ({0} : Set ℝ))
    ⦃y : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1⦄
    ⦃v : ℝ × ℝ → M⦄ (hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) v)
    (κ : ∀ q, OrbitCapClass a c (y q)) : 0 ≤ hv.index hσ hc hHs κ + 0 := by
  rw [add_zero]
  exact hpants hv κ

include hσ ha hK hKH hH hJ hJt hJe hnd hτ hmon

/-- **The index can only drop in the limit of Floer pairs of pants in a monotone manifold, by an
even number, and spheres can only bubble off if it does.** Let `σ` be positively spherically
monotone, `σ = τ c₁` on spherical classes with `τ > 0`, and let the one-periodic orbits of the `H_q`
be nondegenerate. Let `u_k` be Floer pairs of pants with orbits `x_q`, of any index `d`. Then there
are a subsequence `φ`, a Floer pair of pants `v` with orbits `y_q`, and at every end `q` heights
`s q i n → ∞` which drift apart and Floer trajectories `w q i` of `H'_q` forming a chain from `y_q`
to `x_q`, read in the positive end chart, such that the indices of `v` and of all the `w q i` add up
to at most `d` and to a number of the parity of `d`, for every choice of cap classes. If they add up
to `d`, then `u_(φ n)` converges to `v` locally uniformly on `S`, and the translates of the end `q`
by `s q i n` converge to `w q i` locally uniformly on the whole plane.

If the indices add up to less than `d`, nothing is asserted here about convergence. No sign of the
indices is assumed. -/
theorem exists_subseq_isFloerPairOfPants_index_add_sum_index_le {d : ℤ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) (u k))
    (κ : ∀ q, OrbitCapClass a c (x q)) (hud : ∀ k, (hu k).index hσ hc hHs κ = d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (v : ℝ × ℝ → M) (hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) v)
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
              Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
            ∀ q i z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦
              u (φ p.1) (positiveEndChart q (p.2 + (s q i p.1, 0)))) (atTop ×ˢ 𝓝 z)
              (𝓝 (w q i z))) := by
  obtain ⟨φ, hφ, -, -, -, h⟩ :=
    exists_subseq_isFloerPairOfPants_family_index_add_sum_index_le (O := univ)
      (C := {(0 : ℝ)}) (K := fun _ ↦ K) (J := fun _ ↦ J) hσ ha hc hH hHs hnd hτ hmon isOpen_univ
      isCompact_singleton (subset_univ _) (contMDiffAt_const_family hK) (fun _ _ ↦ hKH)
      (contDiffOn_almostComplexInChartAt_const_family hJ)
      (fun _ _ ↦ hJt) (fun _ _ ↦ hJe)
      (p := fun _ ↦ 0) (fun _ ↦ rfl) hu κ hud
  exact ⟨φ, hφ, h⟩

include hpants hind

/-- **Floer pairs of pants of index at most one do not bubble in a monotone manifold.** Let `σ` be
positively spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, let the one-periodic
orbits of the `H_q` be nondegenerate, and suppose that all Floer pairs of pants, and all Floer
trajectories of the `H'_q`, have nonnegative index, as for regular data. Let `u_k` be Floer pairs
of pants with orbits `x_q`, of index `d ≤ 1`. Then there are a subsequence `φ` such that `u_(φ n)`
converges locally uniformly on `S` to a Floer pair of pants `v`, and at every end `q` heights
`s q i n → ∞` which drift apart such that the translates of the end by `s q i n` converge, locally
uniformly on the whole plane, to Floer trajectories `w q i` of `H'_q`, which form a chain from the
orbit of `v` to `x_q`. The indices of `v` and of the `w q i` add up to `d`, for every choice of cap
classes. -/
theorem exists_subseq_tendsto_isFloerPairOfPants_of_index_le_one {d : ℤ} (hd : d ≤ 1)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) (u k))
    (κ : ∀ q, OrbitCapClass a c (x q)) (hud : ∀ k, (hu k).index hσ hc hHs κ = d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (v : ℝ × ℝ → M) (hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) v)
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
          Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
        (∀ q i z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦
          u (φ p.1) (positiveEndChart q (p.2 + (s q i p.1, 0)))) (atTop ×ˢ 𝓝 z)
          (𝓝 (w q i z))) ∧
        ∀ (κ' : ∀ q, OrbitCapClass a c (y q)) (k : ∀ q j, OrbitCapClass a c (γ q j)),
          hv.index hσ hc hHs κ' + ∑ q, ∑ i, (hw q i).index hσ hc
            (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (k q i.castSucc) (k q i.succ) =
              d := by
  obtain ⟨φ, hφ, -, -, -, h⟩ :=
    exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_le_one (O := univ)
      (C := {(0 : ℝ)}) (K := fun _ ↦ K) (J := fun _ ↦ J) hσ ha hc hH hHs hnd hτ hmon isOpen_univ
      isCompact_singleton (subset_univ _) (contMDiffAt_const_family hK) (fun _ _ ↦ hKH)
      (contDiffOn_almostComplexInChartAt_const_family hJ)
      (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) (j := 0)
      (index_add_zero_nonneg_const_family hσ hc hHs hpants) hind
      (by rwa [add_zero]) (p := fun _ ↦ 0) (fun _ ↦ rfl) hu κ hud
  exact ⟨φ, hφ, h⟩

include hind_eq

/-- **Floer pairs of pants of index zero converge in a monotone manifold.** Under the assumptions of
`exists_subseq_tendsto_isFloerPairOfPants_of_index_le_one`, and if moreover Floer trajectories of
the `H'_q` of index `0` have equal ends, as for regular data, a sequence of Floer pairs of pants of
index `0` with orbits `x_q` has a subsequence that converges locally uniformly on `S` to a Floer
pair of pants of index `0` with the same orbits: neither can a sphere bubble off, nor can a
trajectory break off at an end. -/
theorem exists_subseq_tendsto_isFloerPairOfPants_of_index_eq_zero {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) (u k))
    (κ : ∀ q, OrbitCapClass a c (x q)) (hu₀ : ∀ k, (hu k).index hσ hc hHs κ = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (v : ℝ × ℝ → M)
      (hv : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) v),
      hv.index hσ hc hHs κ = 0 ∧ ∀ z ∈ thricePuncturedSphereReal,
        Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z)) := by
  obtain ⟨φ, hφ, -, -, -, h⟩ :=
    exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_eq_zero (O := univ)
      (C := {(0 : ℝ)}) (K := fun _ ↦ K) (J := fun _ ↦ J) hσ ha hc hH hHs hnd hτ hmon isOpen_univ
      isCompact_singleton (subset_univ _) (contMDiffAt_const_family hK) (fun _ _ ↦ hKH)
      (contDiffOn_almostComplexInChartAt_const_family hJ)
      (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) (j := 0)
      (index_add_zero_nonneg_const_family hσ hc hHs hpants) hind hind_eq
      (p := fun _ ↦ 0) (fun _ ↦ rfl) hu κ (by simpa only [add_zero] using hu₀)
  exact ⟨φ, hφ, by simpa only [add_zero] using h⟩

/-- **The Floer pairs of pants of index zero form a compact set in a monotone manifold.** Under the
assumptions of `exists_subseq_tendsto_isFloerPairOfPants_of_index_eq_zero`, the maps `S → M` which
are Floer pairs of pants of index `0` with orbits `x_q` form a compact subset of `C(S, M)`,
contained in the moduli space `TauCeti.SmoothTwoForm.floerPairOfPantsSpace`. For regular data this
set is also discrete, so it is finite: its elements are counted by the pair-of-pants product. -/
theorem isCompact_setOf_isFloerPairOfPants_index_eq_zero (κ : ∀ q, OrbitCapClass a c (x q)) :
    IsCompact {f : C(thricePuncturedSphereReal, M) | ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.index hσ hc hHs κ = 0 ∧ ∀ z, f z = u z} := by
  have h := (isCompact_setOf_isFloerPairOfPants_family_index_add_eq_zero (O := univ)
      (C := {(0 : ℝ)}) (K := fun _ ↦ K) (J := fun _ ↦ J) hσ ha hc hH hHs hnd hτ hmon isOpen_univ
      isCompact_singleton (subset_univ _) (contMDiffAt_const_family hK) (fun _ _ ↦ hKH)
      (contDiffOn_almostComplexInChartAt_const_family hJ)
      (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) (j := 0)
      (index_add_zero_nonneg_const_family hσ hc hHs hpants) hind hind_eq
      κ).image continuous_snd
  convert h using 1
  ext f
  constructor
  · intro hf
    exact ⟨(0, f), ⟨rfl, by simpa only [mem_ofPred_eq, add_zero] using hf⟩, rfl⟩
  · rintro ⟨⟨p, g⟩, ⟨-, hu⟩, rfl⟩
    simpa only [mem_ofPred_eq, add_zero] using hu

/-- **Floer pairs of pants of index one break at most once in a monotone manifold.** Under the
assumptions of `exists_subseq_tendsto_isFloerPairOfPants_of_index_eq_zero`, a sequence of Floer
pairs of pants `u_k` of index `1` with orbits `x_q` has a subsequence `φ` that converges locally
uniformly on `S` to a Floer pair of pants `v`, and

* either `v` has index `1` and the same orbits `x_q`,
* or `v` has index `0`, its orbits `y_r` are those of the sequence at all ends `r` but one, `q`, and
  the translates of the end `q` by suitable heights `s n → ∞` converge, locally uniformly on the
  whole plane, to a Floer trajectory of `H'_q` of index `1` from `y_q` to `x_q`, read in the
  positive end chart.

These are the broken configurations at the boundary of the one-dimensional moduli spaces of pairs of
pants, which show that the pair-of-pants product is a chain map. -/
theorem exists_subseq_tendsto_isFloerPairOfPants_of_index_eq_one {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) (u k))
    (κ : ∀ q, OrbitCapClass a c (x q)) (hu₁ : ∀ k, (hu k).index hσ hc hHs κ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (v : ℝ × ℝ → M) (hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) v),
        (∀ z ∈ thricePuncturedSphereReal,
          Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
        ((y = x ∧ ∀ κ', hv.index (a := a) hσ hc hHs κ' = 1) ∨
          (∀ κ', hv.index (a := a) hσ hc hHs κ' = 0) ∧ ∃ q, (∀ r ≠ q, y r = x r) ∧
            ∃ (s : ℕ → ℝ) (w : ℝ × ℝ → M)
              (hw : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q)
                (positiveEndOrbit σ H q (y q)).val (positiveEndOrbit σ H q (x q)).val w),
              (∀ κ₀ κ₁, hw.index (a := a) hσ hc
                (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁ = 1) ∧
              Tendsto s atTop atTop ∧
              ∀ z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦
                u (φ p.1) (positiveEndChart q (p.2 + (s p.1, 0)))) (atTop ×ˢ 𝓝 z) (𝓝 (w z))) := by
  obtain ⟨φ, hφ, -, -, -, h⟩ :=
    exists_subseq_tendsto_isFloerPairOfPants_family_of_index_add_eq_one (O := univ)
      (C := {(0 : ℝ)}) (K := fun _ ↦ K) (J := fun _ ↦ J) hσ ha hc hH hHs hnd hτ hmon isOpen_univ
      isCompact_singleton (subset_univ _) (contMDiffAt_const_family hK) (fun _ _ ↦ hKH)
      (contDiffOn_almostComplexInChartAt_const_family hJ)
      (fun _ _ ↦ hJt) (fun _ _ ↦ hJe) (j := 0)
      (index_add_zero_nonneg_const_family hσ hc hHs hpants) hind hind_eq
      (p := fun _ ↦ 0) (fun _ ↦ rfl) hu κ (by simpa only [add_zero] using hu₁)
  exact ⟨φ, hφ, by simpa only [add_zero] using h⟩

end TauCeti.SmoothTwoForm
