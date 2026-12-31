/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Index
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Fin.Chain
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.TotalEnergy
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Floer trajectories of small index do not bubble in monotone manifolds

Let `(M, σ)` be a closed symplectic manifold that is positively spherically monotone: `σ = τ c₁` on
spherical classes, with `τ > 0`. Let `H` be a Hamiltonian of period one with nondegenerate orbits,
and `J_t` a smooth family of almost complex structures tamed by `σ`. A sequence of Floer
trajectories with fixed ends and bounded energy converges along a subsequence to a chain of Floer
trajectories with trees of holomorphic spheres attached. This file shows that no spheres occur in
the limits of trajectories of index `1`, which matter for the differential of the Floer complex, and
of index `2` between distinct orbits, which matter for the off-diagonal part of its square
(`exists_subseq_tendsto_isFloerTrajectory_of_index_le_one_or_eq_two_of_ne` in the
namespace `TauCeti.SmoothTwoForm`). Trajectories of index `2` from an orbit to itself, which matter
for the diagonal part of the square, are not treated.

The assumption on `J` is that Floer trajectories have nonnegative index, and that those of index `0`
have equal ends. It holds for regular `J`: then the trajectories near a given one form a manifold of
dimension the index, on which the translations act freely unless the trajectory is stationary.
Nothing is assumed of the holomorphic spheres of the `J_t`: neither that the simple ones are
regular, nor anything about multiply covered or constant components of the trees.

**The proof** compares energies instead of dimensions. By monotonicity the energy of a trajectory
`u` from `x₀` to `x₁` is `(τ / 2) ind(u)` plus a constant that depends only on `x₀` and `x₁`
(`setIntegral_floerEnergyDensity_eq_mul_index_add_augmentedAction_sub` in the namespace
`TauCeti.SmoothTwoForm.IsFloerTrajectory`), and the same identity holds for a chain of trajectories
from `x₀` to `x₁`, with the sum of its indices. The limit of trajectories of index `d` has at most
their energy, so the indices of its levels add up to at most `d`. They add up to a number of the
parity of `d`, which is determined by `x₀` and `x₁`
(`TauCeti.SmoothTwoForm.exists_subseq_isFloerTrajectory_sum_index_le`). So the sum is `d - 2j` with
`j ≥ 0`, and as it is nonnegative, `j = 0` if `d ≤ 1`. If `d = 2` the sum could be `0`, but then
every level has index `0` and `x₀ = x₁`. So no energy is lost in the limit, whereas a sphere would
carry away at least a fixed amount of it
(`TauCeti.SmoothTwoForm.exists_pos_forall_exists_strictMono_levels_isFloerTrajectory`).

The exception is real: a sphere of Chern number `1` attached to a stationary trajectory has index
`2` in total. Its exclusion requires that the orbits avoid these spheres, for generic `J`.

A chain of trajectories of total index `1` has a single level of positive index. So trajectories of
index `1` cannot break either, and they form a compact subset of the moduli space of trajectories up
to translation (`TauCeti.SmoothTwoForm.isCompact_setOf_index_eq_one`). For regular `J` this set is
also discrete, so it is finite: its elements are the trajectories counted by the differential.

## Main results

* `TauCeti.SmoothTwoForm.exists_subseq_isFloerTrajectory_sum_index_le`: trajectories of any index
  `d` have a subsequence with a limit chain of trajectories of total index at most `d` and of the
  parity of `d`, and the convergence is without bubbles if the total index is `d`. This does not use
  the assumption on `J`.
* `exists_subseq_tendsto_isFloerTrajectory_of_index_le_one_or_eq_two_of_ne` in the namespace
  `TauCeti.SmoothTwoForm`: trajectories of index at most `1`, or of index `2` between distinct
  orbits, have a subsequence which converges without bubbles to a chain of trajectories of the same
  total index.
* `TauCeti.SmoothTwoForm.exists_subseq_tendsto_isFloerTrajectory_of_index_eq_one`: trajectories of
  index `1` have a subsequence which converges, after translations, to a trajectory of index `1`
  between the same orbits.
* `TauCeti.SmoothTwoForm.isCompact_setOf_index_eq_one`: the trajectories of index `1` form a compact
  set up to translation.
* `TauCeti.SmoothTwoForm.finite_setOf_index_eq_one`: there are finitely many trajectories of index
  `1` up to translation, if they are isolated.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the relation between energy and index in monotone manifolds and the exclusion of
  bubbles for trajectories of small index.
* H. Hofer and D. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, on compactness for trajectories of index at most `2`.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 12.1, on Floer homology of monotone manifolds.
-/

public section

open Filter Function MeasureTheory Set Topology AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ} {τ : ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x₀ x₁ : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J t x))
  (hnd : ∀ x ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x 0))
  (hτ : 0 < τ) (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)

include hσ ha hH hHper hJ hJper hJt hnd hτ hmon

/-- **The index can only drop in the limit of Floer trajectories in a monotone manifold, by an even
number, and spheres can only bubble off if it does.** Let `σ` be positively spherically monotone,
`σ = τ c₁` on spherical classes with `τ > 0`, and let the one-periodic orbits of `H` be
nondegenerate. Let `u_k` be Floer trajectories from `x₀` to `x₁` of any index `d`. Then there are a
subsequence `φ`, heights `s i n` which drift apart, and Floer trajectories `w i` forming a chain
from `x₀` to `x₁`, whose indices add up to at most `d` and to a number of the parity of `d`, for
every choice of cap classes of the orbits. If they add up to `d`, then the translates of `u_(φ n)`
by `s i n` converge to `w i`, locally uniformly on the whole plane, for every `i`.

If the indices add up to less than `d`, nothing is asserted here about convergence. No sign of the
indices is assumed; if Floer trajectories have nonnegative index, then so does the chain. -/
theorem exists_subseq_isFloerTrajectory_sum_index_le {d : ℤ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerTrajectory σ H J x₀.val x₁.val (u k)) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) (hud : ∀ k, (hu k).index hσ hc hH κ₀ κ₁ = d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (m : ℕ) (s : Fin m → ℕ → ℝ) (γ : Fin (m + 1) → contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (H t)) 1) (w : Fin m → ℝ × ℝ → M)
        (hw : ∀ i, IsFloerTrajectory σ H J (γ i.castSucc).val (γ i.succ).val (w i)),
        γ 0 = x₀ ∧ γ (Fin.last m) = x₁ ∧
        (∀ i j, i < j → Tendsto (fun n ↦ s j n - s i n) atTop atTop) ∧
        ∀ κ : ∀ j, OrbitCapClass a c (γ j),
          ∑ i, (hw i).index hσ hc hH (κ i.castSucc) (κ i.succ) ≤ d ∧
          Even (∑ i, (hw i).index hσ hc hH (κ i.castSucc) (κ i.succ) - d) ∧
          (∑ i, (hw i).index hσ hc hH (κ i.castSucc) (κ i.succ) = d →
            ∀ i z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) (p.2 + (s i p.1, 0)))
              (atTop ×ˢ 𝓝 z) (𝓝 (w i z))) := by
  obtain ⟨ε, hε, key⟩ := exists_pos_forall_exists_strictMono_levels_isFloerTrajectory
    hσ.isNondegenerate hH hHper hJ hJper hJt hnd
  have hE (k : ℕ) := (hu k).setIntegral_floerEnergyDensity_eq_mul_index_add_augmentedAction_sub
    hσ ha hc hH hHper hJ hJper hJt hmon κ₀ κ₁
  simp only [hud] at hE
  obtain ⟨φ, hφ, m, s, γ, w, rfl, rfl, hw, hs, hle, hconv⟩ := key hu fun k ↦ (hE k).le
  refine ⟨φ, hφ, m, s, γ, w, hw, rfl, rfl, hs, fun κ ↦ ?_⟩
  -- The chain has at most the energy of the sequence, and energies are determined by indices.
  rw [IsFloerTrajectory.sum_setIntegral_floerEnergyDensity_eq_mul_sum_index_add_augmentedAction_sub
    hσ ha hc hH hHper hJ hJper hJt hmon hw κ] at hle hconv
  refine ⟨Int.cast_le.1 (le_of_mul_le_mul_left (by linarith) (half_pos hτ) :
    ((∑ i, (hw i).index hσ hc hH (κ i.castSucc) (κ i.succ) : ℤ) : ℝ) ≤ d), ?_,
    fun h ↦ hconv (by rw [h]; linarith)⟩
  have h₁ := IsFloerTrajectory.even_sum_index_sub hσ hc hH hw κ
  have h₂ := (hu 0).even_index_sub hσ hc hH (κ 0) (κ (Fin.last m))
  have h₃ := (hu 0).even_index_sub hσ hc hH κ₀ κ₁
  have h₄ := CappedOrbit.even_hamiltonianGrading_sub hσ hc hH κ₀ (κ 0)
  have h₅ := CappedOrbit.even_hamiltonianGrading_sub hσ hc hH κ₁ (κ (Fin.last m))
  rw [hud] at h₃
  rw [Int.even_iff] at *
  lia

variable (hind : ∀ ⦃y₀ y₁ : contractiblePeriodicSolutions
      (fun t ↦ σ.hamiltonianVectorField (H t)) 1⦄ ⦃w : ℝ × ℝ → M⦄
    (hw : IsFloerTrajectory σ H J y₀.val y₁.val w) (κ₀ : OrbitCapClass a c y₀)
    (κ₁ : OrbitCapClass a c y₁),
    0 ≤ hw.index hσ hc hH κ₀ κ₁ ∧ (hw.index hσ hc hH κ₀ κ₁ = 0 → y₀ = y₁))

include hind

/-- **Floer trajectories of small index do not bubble in a monotone manifold.** Let `σ` be
positively spherically monotone, `σ = τ c₁` on spherical classes with `τ > 0`, let the one-periodic
orbits of `H` be nondegenerate, and suppose that all Floer trajectories have nonnegative index, and
equal ends if the index is `0`, as for regular data. Let `u_k` be Floer trajectories from `x₀` to
`x₁` of index `d`, where `d ≤ 1`, or `d = 2` and `x₀ ≠ x₁`. Then there are a subsequence `φ` and
heights `s i n` which drift apart such that the translates of `u_(φ n)` by `s i n` converge, locally
uniformly on the whole plane, to Floer trajectories `w i`, which form a chain from `x₀` to `x₁`. The
indices of the `w i` add up to `d`, for every choice of cap classes of the intermediate orbits. -/
theorem exists_subseq_tendsto_isFloerTrajectory_of_index_le_one_or_eq_two_of_ne {d : ℤ}
    (hd : d ≤ 1 ∨ d = 2 ∧ x₀ ≠ x₁) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerTrajectory σ H J x₀.val x₁.val (u k)) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) (hud : ∀ k, (hu k).index hσ hc hH κ₀ κ₁ = d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (m : ℕ) (s : Fin m → ℕ → ℝ) (γ : Fin (m + 1) → contractiblePeriodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (H t)) 1) (w : Fin m → ℝ × ℝ → M)
        (hw : ∀ i, IsFloerTrajectory σ H J (γ i.castSucc).val (γ i.succ).val (w i)),
        γ 0 = x₀ ∧ γ (Fin.last m) = x₁ ∧
        (∀ i j, i < j → Tendsto (fun n ↦ s j n - s i n) atTop atTop) ∧
        (∀ i z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) (p.2 + (s i p.1, 0)))
          (atTop ×ˢ 𝓝 z) (𝓝 (w i z))) ∧
        ∀ κ : ∀ j, OrbitCapClass a c (γ j),
          ∑ i, (hw i).index hσ hc hH (κ i.castSucc) (κ i.succ) = d := by
  obtain ⟨φ, hφ, m, s, γ, w, hw, rfl, rfl, hs, key⟩ :=
    exists_subseq_isFloerTrajectory_sum_index_le hσ ha hc hH hHper hJ hJper hJt hnd hτ hmon hu
      κ₀ κ₁ hud
  have hd' (κ : ∀ j, OrbitCapClass a c (γ j)) :
      ∑ i, (hw i).index hσ hc hH (κ i.castSucc) (κ i.succ) = d := by
    obtain ⟨hled, hpar, -⟩ := key κ
    have hnn (i : Fin m) := (hind (hw i) (κ i.castSucc) (κ i.succ)).1
    have h₀ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hnn i
    -- If the total index is `0`, all orbits of the chain are equal.
    have hzero (h : ∑ i, (hw i).index hσ hc hH (κ i.castSucc) (κ i.succ) = 0) (j : Fin (m + 1)) :
        γ 0 = γ j := Fin.induction rfl (fun i hi ↦ hi.trans <| (hind (hw i) _ _).2 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).1 h i (Finset.mem_univ i)) j
    rw [Int.even_iff] at hpar
    rcases hd with hd | ⟨rfl, hne⟩
    · lia
    · have := mt (fun h ↦ hzero h (Fin.last m)) hne
      lia
  have κ (j : Fin (m + 1)) : OrbitCapClass a c (γ j) := Classical.arbitrary _
  exact ⟨φ, hφ, m, s, γ, w, hw, rfl, rfl, hs, (key κ).2.2 (hd' κ), hd'⟩

/-- **Floer trajectories of index one converge up to translation in a monotone manifold.** Under the
assumptions of `exists_subseq_tendsto_isFloerTrajectory_of_index_le_one_or_eq_two_of_ne`, a
sequence of Floer trajectories of index `1` from `x₀` to `x₁` has a subsequence whose translates, by
suitable heights, converge locally uniformly to a Floer trajectory of index `1` from `x₀` to `x₁`:
neither can a sphere bubble off, nor can the trajectories break. -/
theorem exists_subseq_tendsto_isFloerTrajectory_of_index_eq_one {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerTrajectory σ H J x₀.val x₁.val (u k)) (κ₀ : OrbitCapClass a c x₀)
    (κ₁ : OrbitCapClass a c x₁) (hu₁ : ∀ k, (hu k).index hσ hc hH κ₀ κ₁ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (s : ℕ → ℝ) (w : ℝ × ℝ → M)
      (hw : IsFloerTrajectory σ H J x₀.val x₁.val w), hw.index hσ hc hH κ₀ κ₁ = 1 ∧
      ∀ z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) (p.2 + (s p.1, 0))) (atTop ×ˢ 𝓝 z)
        (𝓝 (w z)) := by
  obtain ⟨φ, hφ, m, s, γ, w, hw, rfl, rfl, -, hconv, hsum⟩ :=
    exists_subseq_tendsto_isFloerTrajectory_of_index_le_one_or_eq_two_of_ne hσ ha hc hH hHper hJ
      hJper hJt hnd hτ hmon hind (.inl le_rfl) hu κ₀ κ₁ hu₁
  -- Exactly one of the indices of the chain is `1`, and the others vanish.
  have key (κ : ∀ j, OrbitCapClass a c (γ j)) :
      ∃ i, (hw i).index hσ hc hH (κ i.castSucc) (κ i.succ) = 1 ∧
        ∀ j ≠ i, (hw j).index hσ hc hH (κ j.castSucc) (κ j.succ) = 0 := by
    obtain ⟨h, -⟩ | ⟨-, h⟩ := Fintype.eq_one_or_exists_eq_one_of_add_sum_eq_one le_rfl
      (fun i ↦ (hind (hw i) (κ i.castSucc) (κ i.succ)).1) ((zero_add _).trans (hsum κ))
    · exact absurd h zero_ne_one
    · exact h
  -- The other steps of the chain do not change the orbit.
  obtain ⟨i, hi₁, hi⟩ := key fun _ ↦ Classical.arbitrary _
  obtain ⟨h₀, h₁⟩ := Fin.apply_castSucc_eq_apply_zero_and_apply_succ_eq_apply_last fun j hj ↦
    (hind (hw j) _ _).2 (hi j hj)
  have hcast {y₀ y₁} (hy₀ : y₀ = γ 0) (hy₁ : y₁ = γ (Fin.last m))
      (hv : IsFloerTrajectory σ H J y₀.val y₁.val (w i)) {κ : OrbitCapClass a c y₀}
      {κ' : OrbitCapClass a c y₁} (hv₁ : hv.index hσ hc hH κ κ' = 1) :
      ∃ hv' : IsFloerTrajectory σ H J (γ 0).val (γ (Fin.last m)).val (w i),
        hv'.index hσ hc hH κ₀ κ₁ = 1 := by
    subst hy₀ hy₁
    exact ⟨hv, (hv.index_eq_index hσ hc hH _ _ _ _).trans hv₁⟩
  obtain ⟨hwi, hwi₁⟩ := hcast h₀ h₁ (hw i) hi₁
  exact ⟨φ, hφ, s i, w i, hwi, hwi₁, hconv i⟩

/-- **The Floer trajectories of index one form a compact set up to translation in a monotone
manifold.** Under the assumptions of
`exists_subseq_tendsto_isFloerTrajectory_of_index_le_one_or_eq_two_of_ne`, the classes of the Floer
trajectories of index `1` from `x₀` to `x₁` form a compact subset of the moduli space
`TauCeti.SmoothTwoForm.FloerModuliSpace`: the classes of index `1`
(`TauCeti.SmoothTwoForm.FloerModuliSpace.index`). -/
theorem isCompact_setOf_index_eq_one (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁) :
    IsCompact {q : FloerModuliSpace σ H J x₀.val x₁.val |
      FloerModuliSpace.index hσ hc hH κ₀ κ₁ q = 1} := by
  -- The moduli space is second countable, so it is enough to consider sequences.
  have : SecondCountableTopology G := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact G M
  have : SecondCountableTopology (FloerModuliSpace σ H J x₀.val x₁.val) :=
    TopologicalSpace.Quotient.secondCountableTopology
      (Flow.isOpenMap_quotient_mk_orbitRelOn isInvariant_translationFlow_floerTrajectorySpace)
  refine IsLindelof.isCompact (IsSeqCompact.isCountablyCompact fun q hq ↦ ?_)
    (HereditarilyLindelofSpace.isLindelof _)
  choose f hfq using fun n ↦ Quotient.exists_rep (q n)
  have hf (n : ℕ) : (mem_floerTrajectorySpace.1 (f n).property).index hσ hc hH κ₀ κ₁ = 1 := by
    rw [← FloerModuliSpace.index_mk, hfq]
    exact hq n
  obtain ⟨φ, hφ, s, w, hw, hw₁, hconv⟩ :=
    exists_subseq_tendsto_isFloerTrajectory_of_index_eq_one hσ ha hc hH hHper hJ hJper hJt hnd
      hτ hmon hind (fun k ↦ mem_floerTrajectorySpace.1 (f k).property) κ₀ κ₁ hf
  let g : floerTrajectorySpace σ H J x₀.val x₁.val :=
    ⟨⟨w, hw.contMDiff_one.continuous⟩, mem_floerTrajectorySpace.2 hw⟩
  refine ⟨Quotient.mk _ g, (FloerModuliSpace.index_mk hσ hc hH g κ₀ κ₁).trans hw₁, φ, hφ, ?_⟩
  -- Translating a representative does not change its class.
  have hq' (n : ℕ) : q (φ n) = Quotient.mk _ ((translationFlow ((1, 0) : ℝ × ℝ)).restrict
      isInvariant_translationFlow_floerTrajectorySpace (s n) (f (φ n))) := by
    rw [← hfq, Flow.quotient_mk_restrict_apply]
  simp only [comp_def, hq']
  refine (continuous_quotient_mk'.tendsto g).comp (tendsto_subtype_rng.2 ?_)
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let := TopologicalSpace.metrizableSpaceMetric M
  refine ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 (tendstoLocallyUniformlyOn_univ.1 <|
    (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      g.val.continuous.continuousOn).2 fun z _ ↦ (hconv z).congr fun p ↦ ?_)
  simp

/-- **Finiteness of the Floer trajectories of index one in a monotone manifold.** Under the
assumptions of `TauCeti.SmoothTwoForm.isCompact_setOf_index_eq_one`, if the points of index `1` of
the moduli space of Floer trajectories from `x₀` to `x₁` are isolated, as for regular data, then
there are finitely many of them. -/
theorem finite_setOf_index_eq_one (κ₀ : OrbitCapClass a c x₀) (κ₁ : OrbitCapClass a c x₁)
    (hiso : IsDiscrete {q : FloerModuliSpace σ H J x₀.val x₁.val |
      FloerModuliSpace.index hσ hc hH κ₀ κ₁ q = 1}) :
    {q : FloerModuliSpace σ H J x₀.val x₁.val |
      FloerModuliSpace.index hσ hc hH κ₀ κ₁ q = 1}.Finite :=
  (isCompact_setOf_index_eq_one hσ ha hc hH hHper hJ hJper hJt hnd hτ hmon hind κ₀ κ₁).finite hiso

end TauCeti.SmoothTwoForm
