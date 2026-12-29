/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ContractibleOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Contractible
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Broken limits of Floer pairs of pants in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K` and `J` be smooth Floer
data on the pair of pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out on every end
`q`, where the one-periodic orbits of the `H_q` are nondegenerate and `J` is tamed by `ω`. A
sequence of Floer pairs of pants with fixed contractible orbits and bounded energy has a subsequence
that converges to a broken configuration: a Floer pair of pants, a chain of Floer trajectories along
every end, and trees of holomorphic spheres attached at finitely many points
(`TauCeti.SmoothTwoForm.IsNondegenerate`, in the theorem
`exists_pos_forall_exists_strictMono_levels_and_isAttachedBubbleTree_of_cylindrical`).

This file extracts the part of that statement which index arguments use. All pieces of the limit
which are not spheres are again Floer pairs of pants and Floer trajectories between contractible
orbits, their energies add up to at most the energy bound, and if less than a fixed amount `ε` of
energy is lost, then no spheres occur at all and the convergence is locally uniform everywhere
(`TauCeti.SmoothTwoForm.exists_pos_forall_exists_strictMono_levels_isFloerPairOfPants`). Unlike
`TauCeti.SmoothTwoForm.exists_subseq_tendsto_isFloerPairOfPants` it does not assume that `ω` is
weakly exact. It is the counterpart for pairs of pants of
`TauCeti.SmoothTwoForm.exists_pos_forall_exists_strictMono_levels_isFloerTrajectory`.

## Main results

* `TauCeti.SmoothTwoForm.exists_pos_forall_exists_strictMono_levels_isFloerPairOfPants`: Floer pairs
  of pants converge to a broken configuration without spheres if less than `ε` of the energy is
  lost.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on compactness for pairs of pants up to breaking at the ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.7 and 12.1, on bubbling.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
/-- The structures `J(z, ·)`, `z ∈ S`, of a family which is smooth in the charts of `M` are smooth
almost complex structures. -/
private theorem exists_smoothAlmostComplexStructure_of_mem
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v :=
  exists_smoothAlmostComplexStructure_apply_eq (J := fun _ : ℝ × ℝ ↦ J z)
    (contDiffOn_almostComplexInChartAt_of_contDiff_comp (Jq := fun _ ↦ J z) hJ contDiff_const
      (fun _ ↦ hz) fun _ _ ↦ rfl) 0

omit [T2Space M] [I.Boundaryless] in
/-- Smooth Floer data on `S × M`, for a closed manifold `M`, are uniformly tame over the compact
parts of `S`, and the Hamiltonian vector fields of the perturbation are bounded there, both read
through a `C¹` map `e` to a normed space. -/
private theorem exists_uniform_bounds_of_isCompact (hω : ω.IsNondegenerate)
    (hX : ∀ w α, ContDiffOn ℝ (⊤ : ℕ∞)
      (ω.hamiltonianVectorFieldInChartAt α fun z x ↦ K (equivRealProdCLM.symm z) x w)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    (∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v)) ∧
    ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B := by
  have h {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) :=
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le hD isCompact_univ
      (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono hDS subset_rfl))
      (fun α _ ↦ (hX 1 α).continuousOn.mono (prod_mono hDS subset_rfl))
      (fun α _ ↦ (hX Complex.I α).continuousOn.mono (prod_mono hDS subset_rfl))
      (fun z hz x _ ↦ hJt z (hDS hz) x) he
  refine ⟨fun D hD hDS ↦ ?_, fun D hD hDS ↦ ?_⟩
  · obtain ⟨c, hc, -, h, -⟩ := h hD hDS
    exact ⟨c, hc, fun z hz x ↦ h z hz x (mem_univ x)⟩
  · obtain ⟨-, -, B, -, h⟩ := h hD hDS
    exact ⟨B, fun z hz x ↦ h z hz x (mem_univ x)⟩

/-- **Masses of at least `ε` vanish if less than `ε` is lost.** Let the energies `V` of a limit on
`S` and `W q i` of its levels, and the masses of the bubbles on `S` and on the levels, add up to at
most `A`, and let every mass be at least `ε > 0`. Then `V` and the `W q i` add up to at most `A`,
and if they add up to more than `A - ε`, there are no bubbles. -/
private theorem add_sum_le_and_eq_empty_of_masses {ε V A : ℝ} (hε : 0 < ε) {k : Puncture → ℕ}
    {Z : Finset (ℝ × ℝ)} {m : ℝ × ℝ → ℝ} {Zq : ∀ q, Fin (k q) → Finset (ℝ × ℝ)}
    {μ : ∀ q, Fin (k q) → ℝ × ℝ → ℝ} {W : ∀ q, Fin (k q) → ℝ} (hm : ∀ z ∈ Z, ε ≤ m z)
    (hμ : ∀ q i, ∀ z ∈ Zq q i, ε ≤ μ q i z)
    (h : V + ∑ z ∈ Z, m z + ∑ q, ∑ i, (W q i + ∑ z ∈ Zq q i, μ q i z) ≤ A) :
    V + ∑ q, ∑ i, W q i ≤ A ∧
      (A - ε < V + ∑ q, ∑ i, W q i → Z = ∅ ∧ ∀ q i, Zq q i = ∅) := by
  have hsum {f : ℝ × ℝ → ℝ} {S : Finset (ℝ × ℝ)} (hf : ∀ z ∈ S, ε ≤ f z) :
      0 ≤ ∑ z ∈ S, f z ∧ (∑ z ∈ S, f z < ε → S = ∅) := by
    have h₀ (z) (hz : z ∈ S) := hε.le.trans (hf z hz)
    exact ⟨Finset.sum_nonneg h₀, fun h ↦ Finset.eq_empty_of_forall_notMem fun z hz ↦
      ((hf z hz).trans (Finset.single_le_sum h₀ hz)).not_gt h⟩
  obtain ⟨hZ₀, hZ⟩ := hsum hm
  have hq (q : Puncture) (i : Fin (k q)) := hsum (hμ q i)
  have hqi (q : Puncture) := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hq q i).1
  have hqs := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ hqi q
  simp only [Finset.sum_add_distrib] at h
  refine ⟨by linarith, fun hlt ↦ ⟨hZ (by linarith), fun q i ↦ (hq q i).2 ?_⟩⟩
  have hle := (Finset.single_le_sum (fun i _ ↦ (hq q i).1) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (fun q _ ↦ hqi q) (Finset.mem_univ q))
  linarith

/-- **The pieces of a broken limit run between contractible orbits.** Let `v` be a solution of
finite energy on `S`, and let `w q i` be Floer cylinders of `H'_q` of finite energy which at every
end `q` form a chain between orbits `γ q j` of `H'_q`, starting at the limit of `v` along the end
and ending at a contractible orbit. The limits are uniform when read through an embedding `e`. Then
all `γ q j` are contractible, the `w q i` are Floer trajectories, and `v` is a Floer pair of pants,
whose orbits `y q` are read in the positive end charts as `γ q 0`. -/
private theorem exists_orbits_of_chains (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    {F : Type*} [NormedAddCommGroup F] {e : M → F} (he : IsEmbedding e) {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal)
    (hvfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v) thricePuncturedSphereReal)
    {m : Puncture → ℕ} {γ : ∀ q, Fin (m q + 1) → ℝ → M} {w : ∀ q, Fin (m q) → ℝ × ℝ → M}
    (hvu : ∀ q, TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ q 0) atTop)
    (hw : ∀ q i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (w q i))
    (hwper : ∀ q i s t, w q i (s, t + 1) = w q i (s, t))
    (hwfl : ∀ q i z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q z.2 (w q i z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (w q i) z).toLinearMap)
    (hwint : ∀ q i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2) (w q i)) (univ ×ˢ Ico 0 1))
    (hγ : ∀ q j, γ q j ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1)
    (hbot : ∀ q i, TendstoUniformly (fun s t ↦ e (w q i (s, t))) (e ∘ γ q i.castSucc) atBot)
    (htop : ∀ q i, TendstoUniformly (fun s t ↦ e (w q i (s, t))) (e ∘ γ q i.succ) atTop)
    (hlast : ∀ q, γ q (Fin.last (m q)) ∈ contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) :
    ∃ (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1)
      (γ' : ∀ q, Fin (m q + 1) → contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1),
      (∀ q j, (γ' q j).val = γ q j) ∧ (∀ q, γ' q 0 = positiveEndOrbit ω H q (y q)) ∧
      (∀ q i, IsFloerTrajectory ω (positiveEndHamiltonian H q) (Jq q) (γ' q i.castSucc).val
        (γ' q i.succ).val (w q i)) ∧
      IsFloerPairOfPants ω K J (fun q t ↦ (y q).val (q.endSign * t)) v := by
  obtain ⟨hJq, hJqt, hJqp⟩ := contDiffOn_and_tames_and_periodic_of_positiveEndChart hω hJ hJt hJe
  have hend {q : Puncture} {f : ℝ × ℝ → M} {l : Filter ℝ} {g : ℝ → M}
      (hg : g ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1)
      (h : TendstoUniformly (fun s t ↦ e (f (s, t))) (e ∘ g) l) (t : ℝ) :=
    he.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly h.tendstoLocallyUniformly
      (continuous_of_mem_periodicSolutions hg).continuousAt (x := t)
  have htraj (q : Puncture) := IsFloerTrajectory.forall_of_chain hω
    (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (periodic_positiveEndHamiltonian (hH q))
    (hJq q) (hJqp q) (hJqt q) (hw q) (hwper q) (hwfl q) (hwint q)
    (fun i ↦ hend (hγ q _) (hbot q i)) (fun i ↦ hend (hγ q _) (htop q i)) (hlast q)
  refine ⟨fun q ↦ (positiveEndOrbit ω H q).symm ⟨γ q 0, (htraj q).1 0⟩,
    fun q j ↦ ⟨γ q j, (htraj q).1 j⟩, fun _ _ ↦ rfl, fun q ↦ (Equiv.apply_symm_apply _ _).symm,
    fun q ↦ (htraj q).2, hv, hvfl, hvint, fun q t ↦ ?_⟩
  rw [← positiveEndOrbit_apply, Equiv.apply_symm_apply]
  exact hend (f := fun p ↦ v (positiveEndChart q p)) (hγ q 0) (hvu q) t

/-- **Floer pairs of pants converge to a broken configuration without spheres if less than `ε` of
the energy is lost.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K` and
`J` be smooth Floer data on the pair of pants, equal beyond the height `T₀` on every end `q` to
`H_q(t) dt` and, in the positive end chart, to `J_q(t)`, with `J` tamed by `ω` and nondegenerate
one-periodic orbits of the `H_q`. There is `ε > 0`, depending only on these data, with the following
property. Let `u_k` be Floer pairs of pants with contractible orbits `x_q`, of energy at most `A`.
Then there are a subsequence `φ`, a Floer pair of pants `v` with contractible orbits `y_q`, and at
every end `q` heights `s q i n → ∞` which drift apart and Floer trajectories `w q i` of `H'_q`
forming a chain from `y_q` to `x_q`, read in the positive end chart
(`TauCeti.SmoothTwoForm.positiveEndOrbit`), such that

* `u_(φ n)` converges to `v` pointwise on `S`, off a finite set;
* the energies of `v` and of all the `w q i` add up to at most `A`;
* if they add up to more than `A - ε`, then `u_(φ n)` converges to `v` locally uniformly on `S`, and
  the translates of the end `q` by `s q i n` converge to `w q i` locally uniformly on the whole
  plane.

If the energies add up to at most `A - ε`, then spheres may bubble off. -/
theorem exists_pos_forall_exists_strictMono_levels_isFloerPairOfPants (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0)) :
    ∃ ε > 0, ∀ ⦃x : ∀ q, contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (H q t)) 1⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, IsFloerPairOfPants ω K J (fun q t ↦ (x q).val (q.endSign * t)) (u k)) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1)
          (v : ℝ × ℝ → M) (m : Puncture → ℕ) (s : ∀ q, Fin (m q) → ℕ → ℝ)
          (γ : ∀ q, Fin (m q + 1) → contractiblePeriodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1)
          (w : ∀ q, Fin (m q) → ℝ × ℝ → M),
          IsFloerPairOfPants ω K J (fun q t ↦ (y q).val (q.endSign * t)) v ∧
          (∀ q i, IsFloerTrajectory ω (positiveEndHamiltonian H q) (Jq q) (γ q i.castSucc).val
            (γ q i.succ).val (w q i)) ∧
          (∀ q, γ q 0 = positiveEndOrbit ω H q (y q)) ∧
          (∀ q, γ q (Fin.last (m q)) = positiveEndOrbit ω H q (x q)) ∧
          (∀ q i, Tendsto (s q i) atTop atTop) ∧
          (∀ q i j, i < j → Tendsto (fun n ↦ s q j n - s q i n) atTop atTop) ∧
          (∃ Z : Finset (ℝ × ℝ), ∀ z ∈ thricePuncturedSphereReal \ ↑Z,
            Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
          (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
              (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) +
            ∑ q, ∑ i, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) z ≤ A ∧
          (A - ε < (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
              (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) +
            ∑ q, ∑ i, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) z →
            (∀ z ∈ thricePuncturedSphereReal,
              Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
            ∀ q i z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦
              u (φ p.1) (positiveEndChart q (p.2 + (s q i p.1, 0)))) (atTop ×ˢ 𝓝 z)
              (𝓝 (w q i z))) := by
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
    (fun z hz x ↦ hK z hz x w) α
  obtain ⟨hJc, hB⟩ := exists_uniform_bounds_of_isCompact hω hX hJ hJt he₁
  obtain ⟨δ, hδ, δ', ℓ, κ, hpos, key⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isAttachedBubbleTree_of_cylindrical
      (r := 3) le_rfl (fun α ↦ (hJ α).of_le (by norm_num))
      (fun α ↦ (hX 1 α).of_le (by norm_num))
      (fun α ↦ (hX Complex.I α).of_le (by norm_num)) hJt hJc hB
      (fun z hz ↦ exists_smoothAlmostComplexStructure_of_mem hJ hz) hKH hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hJe he₁ hemb.injective
      (fun p ↦ injective_mvfderiv_iff.2 (hde p)) hnd
      fun q _ hx ↦ isNondegenerateFixedPt_positiveEndHamiltonian_of_forall hω (hH q) (hHs q)
        (hnd q) hx
  have : Nonempty Puncture := ⟨.zero⟩
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min κ
  refine ⟨min δ (κ q₀), lt_min hδ (hpos q₀).2.2, fun x u A hu hA ↦ ?_⟩
  obtain ⟨φ, hφ, Z, v, μ, -, -, hv, hconv, hpt, hvfl, hvint, hδμ, -, -, -, m, s, γ, Zq, w, μq,
      htot, hlev⟩ :=
    key (fun k ↦ (hu k).contMDiffOn hω hK hJ) (fun k ↦ (hu k).isComplexLinearMap)
      (fun k ↦ (hu k).integrableOn) hA
      (fun q ↦ contractiblePeriodicSolutions_subset (positiveEndOrbit ω H q (x q)).property)
      fun k q ↦ (hemb.continuous.tendsto _).comp (by
        simpa only [positiveEndOrbit_apply] using (hu k).tendsto_apply q 0)
  choose hs htop _ _ _ hγm hγ hw hvu _ using hlev
  choose _ _ hw₃ hwper hwconv hwfl hwint hκμ _ _ _ hbot _ htop' _ using hw
  obtain ⟨y, γ', hγ', hy, hwF, hv'⟩ := exists_orbits_of_chains hω hH hHs hJ hJt hJe hemb.isEmbedding
    (hv.of_le (by norm_num)) hvfl hvint hvu (fun q i ↦ (hw₃ q i).of_le (by norm_num)) hwper hwfl
    hwint hγ hbot htop' fun q ↦ hγm q ▸ (positiveEndOrbit ω H q (x q)).property
  -- The masses of the bubbles are at least `ε`, so they vanish if less than `ε` is lost.
  obtain ⟨hle, hempty⟩ := add_sum_le_and_eq_empty_of_masses (lt_min hδ (hpos q₀).2.2)
    (fun z hz ↦ (min_le_left _ _).trans (hδμ z hz))
    (fun q i z hz ↦ ((min_le_right _ _).trans (hq₀ q)).trans (hκμ q i z hz)) htot
  refine ⟨φ, hφ, y, v, m, s, γ', w, hv', hwF, hy, fun q ↦ Subtype.ext ((hγ' q _).trans (hγm q)),
    htop, hs, ⟨Z, hpt⟩, hle, fun hlt ↦ ⟨fun z hz ↦ ?_, fun q i z ↦ ?_⟩⟩
  · rw [(hempty hlt).1, Finset.coe_empty, sdiff_empty] at hconv
    exact hemb.isEmbedding.tendsto_nhds_iff.2 <|
      (isOpen_thricePuncturedSphereReal.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
        (hemb.continuous.comp_continuousOn hv.continuousOn)).1 hconv z hz
  · have h := hwconv q i
    simp only [(hempty hlt).2 q i, Finset.notMem_empty, not_false_eq_true, ofPred_true,
      tendstoLocallyUniformlyOn_univ] at h
    exact hemb.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly h
      (hw₃ q i).continuous.continuousAt

end TauCeti.SmoothTwoForm
