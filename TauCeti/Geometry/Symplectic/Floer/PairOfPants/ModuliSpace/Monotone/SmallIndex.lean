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
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Data.Fin.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.BrokenLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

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

The assumption on the data is that Floer pairs of pants have nonnegative index, that Floer
trajectories of every end have nonnegative index, and that those of index `0` have equal ends. It
holds for regular data: then the solutions near a given one form a manifold of dimension the index,
on which translations act freely in the case of nonstationary trajectories. Nothing is assumed of
the holomorphic spheres of the `J(z, ·)`: neither that the simple ones are regular, nor anything
about multiply covered or constant components of the trees.

**The proof** compares energies instead of dimensions, as for Floer trajectories in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Monotone`. By monotonicity the energy of a pair of
pants `u` with orbits `x_q` is `(τ / 2) ind(u) - ∫_S R_K(u)` plus a constant that depends only on
the `x_q`, where `R_K` is the curvature of `K`
(`setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub` in the namespace
`TauCeti.SmoothTwoForm.IsFloerPairOfPants`). The constants for the limit pair of pants and for the
trajectories add up to that for the sequence, and the curvature integrals converge, since bubbling
points form a null set. So the indices of the pieces of the limit add up to at most the index `d` of
the sequence, and the difference is `2 / τ` times the energy of the spheres. The sum has the parity
of `d` (`TauCeti.SmoothTwoForm.exists_subseq_isFloerPairOfPants_index_add_sum_index_le`), and it is
nonnegative. So it is `d` if `d ≤ 1`, and there are no spheres.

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
    contDiffOn_and_tames_and_periodic_of_positiveEndChart hσ.isNondegenerate hJ hJt hJe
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
    Finset.sum_congr rfl fun q _ ↦ sum_setIntegral_floerEnergyDensity_level hσ ha hc hH hHs hJ hJt
      hJe hnd hmon (hw q) (hγ₀ q) (hγ₁ q) (k q), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Int.cast_add, Int.cast_sum]
  ring

omit [PathConnectedSpace M] in
/-- The sum of the indices of a Floer pair of pants with chains of levels up to the orbits `x_q` has
the parity of the index of any Floer pair of pants with the orbits `x_q`. -/
private theorem even_index_add_sum_index_sub {u : ℝ × ℝ → M}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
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

omit [I.Boundaryless] [T2Space M] [PathConnectedSpace M] in
include hσ hK hKH hH hHs in
/-- Along a subsequence of any sequence of maps `S → M` the integrated curvatures converge to some
`ρ`, and are all greater than `ρ - η`, for a given `η > 0`. -/
private theorem exists_strictMono_tendsto_setIntegral_hamiltonianCurvature (u : ℕ → ℝ × ℝ → M)
    {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : ℝ,
      Tendsto (fun k ↦ ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u (φ k) z)) atTop (𝓝 ρ) ∧
      ∀ k, ρ - η < ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u (φ k) z) := by
  obtain ⟨C, -, hC⟩ := hσ.isNondegenerate
    |>.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm
      (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH fun q ↦ (hHs q).of_le (by simp)
  obtain ⟨ρ, -, φ, hφ, hρ⟩ := (isCompact_Icc (a := -C) (b := C)).tendsto_subseq
    fun k ↦ abs_le.1 (hC (u k))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hρ.eventually_const_lt (sub_lt_self ρ hη))
  exact ⟨fun k ↦ φ (k + k₀), hφ.comp (strictMono_id.add_const k₀), ρ,
    hρ.comp (tendsto_add_atTop_nat k₀), fun k ↦ hk₀ (k + k₀) (Nat.le_add_left _ _)⟩

/-- If a nonnegative integer `b` and finitely many nonnegative integers `ν p` add up to `1`, then
either `b` is `1`, or one of the `ν p` is, and the others are `0`. -/
private theorem eq_one_or_exists_eq_one_of_add_sum_eq_one {ι : Type*} [Fintype ι] {b : ℤ}
    {ν : ι → ℤ} (hb : 0 ≤ b) (hν : ∀ p, 0 ≤ ν p) (h : b + ∑ p, ν p = 1) :
    (b = 1 ∧ ∀ p, ν p = 0) ∨ (b = 0 ∧ ∃ p, ν p = 1 ∧ ∀ r ≠ p, ν r = 0) := by
  classical
  by_cases h₀ : ∀ p, ν p = 0
  · exact .inl ⟨by simpa [h₀] using h, h₀⟩
  obtain ⟨p, hp⟩ := not_forall.1 h₀
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at h
  have hs := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ.erase p) ↦ hν r
  have hp₀ := hν p
  refine .inr ⟨by lia, p, by lia, fun r hr ↦ ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hν r).1 (by lia) r
    (Finset.mem_erase.2 ⟨hr, Finset.mem_univ r⟩)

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
  have hω := hσ.isNondegenerate
  obtain ⟨ε, hε, key⟩ := exists_pos_forall_exists_strictMono_levels_isFloerPairOfPants
    hω hK hKH hH hHs hJ hJt hJe hnd
  obtain ⟨η, hη, hηε, hητ⟩ : ∃ η > 0, η < ε ∧ η < τ / 2 :=
    ⟨min ε (τ / 2) / 2, by positivity,
      (half_lt_self (by positivity)).trans_le (min_le_left _ _),
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)⟩
  -- Pass to a subsequence along which the integrated curvatures `R` converge, to `ρ`, so that the
  -- energies are at most their limit plus the small `η`.
  let R (w : ℝ × ℝ → M) : ℝ := ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
    (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (w z)
  obtain ⟨φ₀, hφ₀, ρ, hρ, hρη⟩ :=
    exists_strictMono_tendsto_setIntegral_hamiltonianCurvature hσ hK hKH hH hHs u hη
  obtain ⟨φ₁, hφ₁, y, v, m, s, γ, w, hv, hw, hγ₀, hγ₁, htop, hs, ⟨Z, hZ⟩, hle, hconv⟩ :=
    key (u := fun k ↦ u (φ₀ k)) (A := τ / 2 * (d + (Module.finrank ℝ E / 2 : ℕ)) +
      ∑ q, q.endSign * augmentedAction τ hσ ha hc (hHs q) (x q) - ρ + η) (fun k ↦ hu _) fun k ↦ by
        rw [(hu _).setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub hσ hc hHs
          ha hmon hK hKH hH hJ hJt hJe κ, hud]
        linarith [hρη k]
  -- The curvature integral of the limit is `ρ`, since the bubbling points form a null set.
  have hRv : R v = ρ := tendsto_nhds_unique
    (hω.tendsto_setIntegral_hamiltonianCurvature_of_eq_smul_endAngularForm
      (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH (fun q ↦ (hHs q).of_le (by simp))
      (fun n ↦ (hu (φ₀ (φ₁ n))).contMDiffOn_one.continuousOn) <| by
        filter_upwards [ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet,
          ae_restrict_of_ae (Z.finite_toSet.countable.ae_notMem volume)] with z hz hzZ
        exact hZ z ⟨hz, hzZ⟩)
    (hρ.comp hφ₁.tendsto_atTop)
  refine ⟨_, hφ₀.comp hφ₁, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, hs, fun κ' k ↦ ?_⟩
  rw [setIntegral_floerEnergyDensity_add_sum_level hσ ha hc hK hKH hH hHs hJ hJt hJe hnd hmon hv hw
    hγ₀ hγ₁ κ' k] at hle hconv
  change _ - R v ≤ _ at hle
  change _ < _ - R v → _ at hconv
  rw [hRv] at hle hconv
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

variable
  (hpants : ∀ ⦃y : ∀ q, contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (H q t)) 1⦄ ⦃v : ℝ × ℝ → M⦄
    (hv : IsFloerPairOfPants σ K J (fun q t ↦ (y q).val (q.endSign * t)) v)
    (κ : ∀ q, OrbitCapClass a c (y q)), 0 ≤ hv.index hσ hc hHs κ)
  (hind : ∀ q ⦃y₀ y₁ : contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1⦄ ⦃w : ℝ × ℝ → M⦄
    (hw : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) y₀.val y₁.val w)
    (κ₀ : OrbitCapClass a c y₀) (κ₁ : OrbitCapClass a c y₁),
    0 ≤ hw.index hσ hc (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁ ∧
      (hw.index hσ hc (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁ = 0 → y₀ = y₁))

include hpants hind

/-- **Floer pairs of pants of index at most one do not bubble in a monotone manifold.** Let `σ` be
positively spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, let the one-periodic
orbits of the `H_q` be nondegenerate, and suppose that all Floer pairs of pants, and all Floer
trajectories of the `H'_q`, have nonnegative index, and that trajectories of index `0` have equal
ends, as for regular data. Let `u_k` be Floer pairs of pants with orbits `x_q`, of index `d ≤ 1`.
Then there are a subsequence `φ` such that `u_(φ n)` converges locally uniformly on `S` to a Floer
pair of pants `v`, and at every end `q` heights `s q i n → ∞` which drift apart such that the
translates of the end by `s q i n` converge, locally uniformly on the whole plane, to Floer
trajectories `w q i` of `H'_q`, which form a chain from the orbit of `v` to `x_q`. The indices of
`v` and of the `w q i` add up to `d`, for every choice of cap classes. -/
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
  obtain ⟨φ, hφ, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, hs, key⟩ :=
    exists_subseq_isFloerPairOfPants_index_add_sum_index_le hσ ha hc hK hKH hH hHs hJ hJt hJe hnd hτ
      hmon hu κ hud
  -- The total index is nonnegative, at most `1`, and of the parity of `d ≤ 1`, so it is `d`.
  have hd' (κ' : ∀ q, OrbitCapClass a c (y q)) (k : ∀ q j, OrbitCapClass a c (γ q j)) :
      hv.index hσ hc hHs κ' + ∑ q, ∑ i, (hw q i).index hσ hc
        (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (k q i.castSucc) (k q i.succ) = d := by
    obtain ⟨hle, hpar, -⟩ := key κ' k
    have h₀ := hpants hv κ'
    have h₁ := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ Finset.sum_nonneg
      fun i (_ : i ∈ Finset.univ) ↦ (hind q (hw q i) (k q i.castSucc) (k q i.succ)).1
    rw [Int.even_iff] at hpar
    lia
  let κ' (q : Puncture) : OrbitCapClass a c (y q) := Classical.arbitrary _
  let k (q : Puncture) (j : Fin (m q + 1)) : OrbitCapClass a c (γ q j) := Classical.arbitrary _
  obtain ⟨hconv, hlev⟩ := (key κ' k).2.2 (hd' κ' k)
  exact ⟨φ, hφ, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, hs, hconv, hlev, hd'⟩

/-- **Floer pairs of pants of index zero converge in a monotone manifold.** Under the assumptions of
`exists_subseq_tendsto_isFloerPairOfPants_of_index_le_one`, a sequence of Floer pairs of pants of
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
  obtain ⟨φ, hφ, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, -, -, hconv, -, hsum⟩ :=
    exists_subseq_tendsto_isFloerPairOfPants_of_index_le_one hσ ha hc hK hKH hH hHs hJ hJt hJe hnd
      hτ hmon hpants hind zero_le_one hu κ hu₀
  let k (q : Puncture) (j : Fin (m q + 1)) : OrbitCapClass a c (γ q j) := Classical.arbitrary _
  have hnn (q : Puncture) (i : Fin (m q)) := (hind q (hw q i) (k q i.castSucc) (k q i.succ)).1
  have hnn' (q : Puncture) := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hnn q i
  have h₁ := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ hnn' q
  -- All trajectories have index `0`, so they do not change the orbits.
  obtain rfl : y = x := funext fun q ↦ (positiveEndOrbit σ H q).injective <| by
    have h := hsum (fun _ ↦ Classical.arbitrary _) k
    have h₀ := hpants hv fun _ ↦ Classical.arbitrary _
    have hq := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hnn' q).1 (by lia) q (Finset.mem_univ q)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn q i).1 hq
    rw [← hγ₀, ← hγ₁]
    exact Fin.induction rfl (fun i h ↦ h.trans ((hind q (hw q i) _ _).2 (hi i (Finset.mem_univ i))))
      (Fin.last (m q))
  exact ⟨φ, hφ, v, hv, by linarith [hsum κ k, hpants hv κ], hconv⟩

/-- **The Floer pairs of pants of index zero form a compact set in a monotone manifold.** Under the
assumptions of `exists_subseq_tendsto_isFloerPairOfPants_of_index_le_one`, the maps `S → M` which
are Floer pairs of pants of index `0` with orbits `x_q` form a compact subset of `C(S, M)`,
contained in the moduli space `TauCeti.SmoothTwoForm.floerPairOfPantsSpace`. For regular data this
set is also discrete, so it is finite: its elements are counted by the pair-of-pants product. -/
theorem isCompact_setOf_isFloerPairOfPants_index_eq_zero (κ : ∀ q, OrbitCapClass a c (x q)) :
    IsCompact {f : C(thricePuncturedSphereReal, M) | ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
      hu.index hσ hc hHs κ = 0 ∧ ∀ z, f z = u z} := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  let := metrizableSpaceMetric M
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  refine isCompact_iff_isSeqCompact.2 fun f hf ↦ ?_
  choose u hu hu₀ hfu using hf
  obtain ⟨φ, hφ, v, hv, hv₀, hconv⟩ := exists_subseq_tendsto_isFloerPairOfPants_of_index_eq_zero hσ
    ha hc hK hKH hH hHs hJ hJt hJe hnd hτ hmon hpants hind hu κ hu₀
  refine ⟨⟨thricePuncturedSphereReal.domRestrict v, hv.contMDiffOn_one.continuousOn.domRestrict⟩,
    ⟨v, hv, hv₀, fun _ ↦ rfl⟩, φ, hφ, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 ?_⟩
  exact (tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.1 <|
    (isOpen_thricePuncturedSphereReal.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      hv.contMDiffOn_one.continuousOn).2 hconv).congr fun n z ↦ (hfu (φ n) z).symm

/-- **Floer pairs of pants of index one break at most once in a monotone manifold.** Under the
assumptions of `exists_subseq_tendsto_isFloerPairOfPants_of_index_le_one`, a sequence of Floer pairs
of pants `u_k` of index `1` with orbits `x_q` has a subsequence `φ` that converges locally uniformly
on `S` to a Floer pair of pants `v`, and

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
  obtain ⟨φ, hφ, y, v, hv, m, s, γ, w, hw, hγ₀, hγ₁, htop, -, hconv, hlev, hsum⟩ :=
    exists_subseq_tendsto_isFloerPairOfPants_of_index_le_one hσ ha hc hK hKH hH hHs hJ hJt hJe hnd
      hτ hmon hpants hind le_rfl hu κ hu₁
  refine ⟨φ, hφ, y, v, hv, hconv, ?_⟩
  let κ₀ (q : Puncture) : OrbitCapClass a c (y q) := Classical.arbitrary _
  let k (q : Puncture) (j : Fin (m q + 1)) : OrbitCapClass a c (γ q j) := Classical.arbitrary _
  -- The levels of all ends, indexed together, and their indices.
  let ν (p : Σ q, Fin (m q)) : ℤ := (hw p.1 p.2).index hσ hc
    (contMDiff_uncurry_positiveEndHamiltonian (hHs p.1)) (k p.1 p.2.castSucc) (k p.1 p.2.succ)
  have hν (p) : 0 ≤ ν p := (hind _ (hw p.1 p.2) _ _).1
  have hν₀ {p} (h : ν p = 0) : γ p.1 p.2.castSucc = γ p.1 p.2.succ := (hind _ (hw p.1 p.2) _ _).2 h
  have htot : hv.index hσ hc hHs κ₀ + ∑ p, ν p = 1 := by
    rw [Fintype.sum_sigma]
    exact hsum κ₀ k
  -- An end all of whose levels have index `0` has the orbit of the sequence.
  have hend {q : Puncture} (h : ∀ i, ν ⟨q, i⟩ = 0) : y q = x q :=
    (positiveEndOrbit σ H q).injective <| by
      rw [← hγ₀, ← hγ₁]
      exact Fin.induction rfl (fun i hi ↦ hi.trans (hν₀ (h i))) (Fin.last (m q))
  obtain ⟨hv₁, h⟩ | ⟨hv₀, ⟨q, i⟩, hi₁, hother⟩ :=
    eq_one_or_exists_eq_one_of_add_sum_eq_one (hpants hv κ₀) hν htot
  · exact .inl ⟨funext fun q ↦ hend fun i ↦ h _, fun κ' ↦
      (hv.index_eq_index hσ hc hHs κ' κ₀).trans hv₁⟩
  obtain ⟨hs₀, hs₁⟩ := Fin.apply_castSucc_eq_apply_zero_and_apply_succ_eq_apply_last
    (γ := γ q) fun j hj ↦ hν₀ (hother ⟨q, j⟩ fun h ↦ hj (by simpa using h))
  -- Read the level as a trajectory between the orbits of `v` and of the sequence.
  have hcast {z₀ z₁} (h₀ : γ q i.castSucc = z₀) (h₁ : γ q i.succ = z₁) :
      ∃ hw' : IsFloerTrajectory σ (positiveEndHamiltonian H q) (Jq q) z₀.val z₁.val (w q i),
        ∀ κ₀ κ₁, hw'.index (a := a) hσ hc
          (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) κ₀ κ₁ = 1 := by
    subst h₀ h₁
    exact ⟨hw q i, fun κ₀ κ₁ ↦ ((hw q i).index_eq_index hσ hc _ _ _ _ _).trans hi₁⟩
  obtain ⟨hwi, hwi₁⟩ := hcast (hs₀.trans (hγ₀ q)) (hs₁.trans (hγ₁ q))
  exact .inr ⟨fun κ' ↦ (hv.index_eq_index hσ hc hHs κ' κ₀).trans hv₀, q,
    fun r hr ↦ hend fun j ↦ hother _ fun h ↦ hr (congrArg Sigma.fst h), s q i, w q i, hwi, hwi₁,
    htop q i, hlev q i⟩

end TauCeti.SmoothTwoForm
