/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ContractibleOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Contractible
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Broken limits of Floer pairs of pants in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K_p` and `J_p` be Floer data
on the pair of pants `S = ℂ ∖ {0, 1}` which depend smoothly on a parameter `p`. For `p` in a compact
set `C` let them be equal to `H_q(t) dt` and `J_q(t)` far out on every end `q`, where the
one-periodic orbits of the `H_q` are nondegenerate, and let the `J_p` be tamed by `ω`. A sequence of
Floer pairs of pants for the data at parameters in `C`, with fixed contractible orbits and bounded
energy, has a subsequence that converges to a broken configuration: a Floer pair of pants for the
data at a limit parameter, a chain of Floer trajectories along every end, and trees of holomorphic
spheres at finitely many points (`TauCeti.SmoothTwoForm.IsNondegenerate`, in the theorem
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric`).

This file extracts the part of that statement which index arguments use. All pieces of the limit
which are not spheres are again Floer pairs of pants and Floer trajectories between contractible
orbits, their energies add up to at most the energy bound, and if less than a fixed amount `ε` of
energy is lost, then no spheres occur at all and the convergence is locally uniform everywhere
(`TauCeti.SmoothTwoForm.exists_pos_forall_exists_strictMono_levels_isFloerPairOfPants_family`).
The amount `ε` does not depend on the parameter. Unlike
`TauCeti.SmoothTwoForm.exists_subseq_tendsto_isFloerPairOfPants` the statement does not assume that
`ω` is weakly exact. It is the counterpart for pairs of pants of
`TauCeti.SmoothTwoForm.exists_pos_forall_exists_strictMono_levels_isFloerTrajectory`.

## Main results

* `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_of_family`: the Hamiltonian
  vector fields of a smooth family of perturbations are smooth in the charts of `M`.
* `TauCeti.SmoothTwoForm.exists_pos_forall_exists_strictMono_levels_isFloerPairOfPants_family`:
  Floer pairs of pants for a compact family of data converge to a broken configuration without
  spheres if less than `ε` of the energy is lost.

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
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

section Datum

variable {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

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
  obtain ⟨hZ₀, hZ⟩ := Fintype.sum_sum_nonneg_and_eq_empty_of_le (ι := Unit) (Z := fun _ ↦ Z)
    hε.le fun _ ↦ hm
  -- The bubbles on the levels of all ends, indexed together.
  obtain ⟨hq₀, hq⟩ := Fintype.sum_sum_nonneg_and_eq_empty_of_le (ι := Σ q, Fin (k q))
    (Z := fun p ↦ Zq p.1 p.2) (μ := fun p ↦ μ p.1 p.2) hε.le fun p ↦ hμ p.1 p.2
  simp only [Fintype.sum_unique] at hZ₀ hZ
  rw [Fintype.sum_sigma] at hq₀ hq
  simp only [Finset.sum_add_distrib] at h
  exact ⟨by linarith, fun hlt ↦ ⟨hZ (by linarith) (), fun q i ↦ hq (by linarith) ⟨q, i⟩⟩⟩

/-- If the one-periodic orbits of `H_q` are nondegenerate, then so are those of the Hamiltonian
`H'_q` of the positive end chart. -/
private theorem isNondegenerateFixedPt_positiveEndHamiltonian_of_forall (hω : ω.IsNondegenerate)
    {q : Puncture} (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (y : ℝ → M) (hy : y ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) :
    IsNondegenerateFixedPt I (timeDependentFlowOf
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (y 0) :=
  isNondegenerateFixedPt_positiveEndHamiltonian_of_isNondegenerateFixedPt hω hH hHs hy <| by
    simpa only [mul_zero] using hnd _ (mem_periodicSolutions_comp_endSign_mul hy)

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
  obtain ⟨hJq, hJqt, hJqp⟩ := hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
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

end Datum

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {O C : Set P}

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
/-- The Hamiltonian vector fields of a smooth family of perturbations on `S × M`, evaluated at a
tangent vector `w` of the plane, are smooth in the charts of `M`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_of_family (hω : ω.IsNondegenerate)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
    (w : ℂ) (α : M) : ContDiffOn ℝ (⊤ : ℕ∞) (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x w))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
    (U := O ×ˢ thricePuncturedSphereReal) (fun r hr x ↦ by
      simpa only [uncurry_def] using (contMDiffAt_prod_prod_modelWithCornersSelf_iff.1
        (hK r.1 hr.1 r.2 hr.2 x w)).of_le (by simp)) α

omit [T2Space M] [I.Boundaryless] in
/-- A smooth family of Floer data on `S × M`, for a closed manifold `M`, is uniformly tame over the
compact sets of parameters and points of `S`, and the Hamiltonian vector fields of the perturbations
are bounded there, both read through a `C¹` map `e` to a normed space. -/
private theorem exists_uniform_bounds_of_isCompact (hω : ω.IsNondegenerate)
    (hX : ∀ w α, ContDiffOn ℝ (⊤ : ℕ∞) (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x w))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) (hCD : C ×ˢ D ⊆ O ×ˢ thricePuncturedSphereReal) :
    (∃ c > 0, ∀ p ∈ C, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v)) ∧
    ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B := by
  obtain ⟨c, hc, B, h₁, h₂⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le
    (hC.prod hD) isCompact_univ
    (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono hCD subset_rfl))
    (fun α _ ↦ (hX 1 α).continuousOn.mono (prod_mono hCD subset_rfl))
    (fun α _ ↦ (hX Complex.I α).continuousOn.mono (prod_mono hCD subset_rfl))
    (fun r hr x _ ↦ hJt r.1 (hCD hr).1 r.2 (hCD hr).2 x) he
  exact ⟨⟨c, hc, fun p hp z hz x ↦ h₁ (p, z) ⟨hp, hz⟩ x (mem_univ x)⟩,
    B, fun p hp z hz x ↦ h₂ (p, z) ⟨hp, hz⟩ x (mem_univ x)⟩

variable [FiniteDimensional ℝ P]

/-- **Families of Floer pairs of pants converge to a broken configuration without spheres if less
than `ε` of the energy is lost.** Let `ω` be a nondegenerate two-form on a closed manifold `M`. Let
`K_p` and `J_p` be Floer data on the pair of pants, smooth jointly in a parameter `p` in an open set
`O` of a finite-dimensional space and in the points of `S` and `M`, with `J_p` tamed by `ω`. Let
`C ⊆ O` be compact, and for `p ∈ C` let the data be equal beyond the height `T₀` on every end `q` to
`H_q(t) dt` and, in the positive end chart, to `J_q(t)`, where the one-periodic orbits of the `H_q`
are nondegenerate. There is `ε > 0`, depending only on these data, with the following property.
Let `u_k` be Floer pairs of pants for the data at parameters `p_k ∈ C`, with contractible orbits
`x_q`, of energy at most `A`. Then there are a subsequence `φ` along which the parameters converge
to some `p₀ ∈ C`, a Floer pair of pants `v` for the data at `p₀` with contractible orbits `y_q`, and
at every end `q` heights `s q i n → ∞` which drift apart and Floer trajectories `w q i` of `H'_q`
forming a chain from `y_q` to `x_q`, read in the positive end chart
(`TauCeti.SmoothTwoForm.positiveEndOrbit`), such that

* `u_(φ n)` converges to `v` pointwise on `S`, off a finite set;
* the energies of `v` and of all the `w q i` add up to at most `A`;
* if they add up to more than `A - ε`, then `u_(φ n)` converges to `v` locally uniformly on `S`, and
  the translates of the end `q` by `s q i n` converge to `w q i` locally uniformly on the whole
  plane.

If the energies add up to at most `A - ε`, then spheres may bubble off. A single datum is the case
of a constant family. -/
theorem exists_pos_forall_exists_strictMono_levels_isFloerPairOfPants_family
    (hω : ω.IsNondegenerate) (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0)) :
    ∃ ε > 0, ∀ ⦃x : ∀ q, contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (H q t)) 1⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, p k ∈ C) →
      (∀ k, IsFloerPairOfPants ω (K (p k)) (J (p k)) (fun q t ↦ (x q).val (q.endSign * t)) (u k)) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (y : ∀ q, contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1)
          (v : ℝ × ℝ → M) (m : Puncture → ℕ) (s : ∀ q, Fin (m q) → ℕ → ℝ)
          (γ : ∀ q, Fin (m q + 1) → contractiblePeriodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1)
          (w : ∀ q, Fin (m q) → ℝ × ℝ → M),
          IsFloerPairOfPants ω (K p₀) (J p₀) (fun q t ↦ (y q).val (q.endSign * t)) v ∧
          (∀ q i, IsFloerTrajectory ω (positiveEndHamiltonian H q) (Jq q) (γ q i.castSucc).val
            (γ q i.succ).val (w q i)) ∧
          (∀ q, γ q 0 = positiveEndOrbit ω H q (y q)) ∧
          (∀ q, γ q (Fin.last (m q)) = positiveEndOrbit ω H q (x q)) ∧
          (∀ q i, Tendsto (s q i) atTop atTop) ∧
          (∀ q i j, i < j → Tendsto (fun n ↦ s q j n - s q i n) atTop atTop) ∧
          (∃ Z : Finset (ℝ × ℝ), ∀ z ∈ thricePuncturedSphereReal \ ↑Z,
            Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
          (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v z) +
            ∑ q, ∑ i, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) z ≤ A ∧
          (A - ε < (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v z) +
            ∑ q, ∑ i, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) z →
            (∀ z ∈ thricePuncturedSphereReal,
              Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
            ∀ q i z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦
              u (φ p.1) (positiveEndChart q (p.2 + (s q i p.1, 0)))) (atTop ×ˢ 𝓝 z)
              (𝓝 (w q i z))) := by
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hX := contDiffOn_hamiltonianVectorFieldInChartAt_of_family hω hK
  have hbd {C' : Set P} {D : Set (ℝ × ℝ)} (hC' : IsCompact C') (hD : IsCompact D) :=
    exists_uniform_bounds_of_isCompact hω hX hJ hJt (he.of_le (by simp)) hC' hD
  have hJ' {p} (hp : p ∈ C) (α : M) := contDiffOn_almostComplexInChartAt_of_uncurry (hJ α)
    (S := thricePuncturedSphereReal ×ˢ (extChartAt I α).target) fun _ h ↦ ⟨⟨hCO hp, h.1⟩, h.2⟩
  obtain ⟨δ, hδ, δ', ℓ, κ, hpos, key⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric
      (hO.prod isOpen_thricePuncturedSphereReal) hC (prod_mono hCO subset_rfl)
      (fun α ↦ (hJ α).of_le (by norm_num)) (fun α ↦ (hX 1 α).of_le (by norm_num))
      (fun α ↦ (hX Complex.I α).of_le (by norm_num)) (fun p z h hz ↦ hJt p h.1 z hz)
      (fun _ _ hC' hD h _ ↦ (hbd hC' hD h).1) (fun _ _ hC' hD h _ ↦ (hbd hC' hD h).2)
      (fun p hp z hz ↦ exists_smoothAlmostComplexStructure_of_mem (hJ' hp) hz) hKH hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hJe (he.of_le (by simp)) hemb.injective
      (fun p ↦ injective_mvfderiv_iff.2 (hde p)) hnd
      fun q ↦ isNondegenerateFixedPt_positiveEndHamiltonian_of_forall hω (hH q) (hHs q) (hnd q)
  have : Nonempty Puncture := ⟨.zero⟩
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min κ
  refine ⟨min δ (κ q₀), lt_min hδ (hpos q₀).2.2, fun x p u A hpC hu hA ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, μ, -, -, -, hv, hconv, hpt, hvfl, hvint, hδμ, -, -, -, m, s, γ,
      Zq, w, μq, htot, hlev⟩ :=
    key hpC (fun k ↦ (hu k).contMDiffOn (K := K (p k)) hω
        (fun z hz x v ↦ (hK _ (hCO (hpC k)) z hz x v).contMDiffAt_prod_prod_slice_right)
        (hJ' (hpC k)))
      (fun k ↦ (hu k).isComplexLinearMap) (fun k ↦ (hu k).integrableOn) hA
      (fun q ↦ contractiblePeriodicSolutions_subset (positiveEndOrbit ω H q (x q)).property)
      fun k q ↦ (hemb.continuous.tendsto _).comp (by
        simpa only [positiveEndOrbit_apply] using (hu k).tendsto_apply q 0)
  choose hs htop _ _ _ hγm hγ hw hvu _ using hlev
  choose _ _ hw₃ hwper hwconv hwfl hwint hκμ _ _ _ hbot _ htop' _ using hw
  obtain ⟨y, γ', hγ', hy, hwF, hv'⟩ := exists_orbits_of_chains hω hH hHs (hJ' hp₀)
    (hJt p₀ (hCO hp₀)) (hJe p₀ hp₀) hemb.isEmbedding (hv.of_le (by norm_num)) hvfl hvint hvu
    (fun q i ↦ (hw₃ q i).of_le (by norm_num)) hwper hwfl hwint hγ hbot htop'
    fun q ↦ hγm q ▸ (positiveEndOrbit ω H q (x q)).property
  -- The masses of the bubbles are at least `ε`, so they vanish if less than `ε` is lost.
  obtain ⟨hle, hempty⟩ := add_sum_le_and_eq_empty_of_masses (lt_min hδ (hpos q₀).2.2)
    (fun z hz ↦ (min_le_left _ _).trans (hδμ z hz))
    (fun q i z hz ↦ ((min_le_right _ _).trans (hq₀ q)).trans (hκμ q i z hz)) htot
  refine ⟨φ, hφ, p₀, hp₀, hpφ, y, v, m, s, γ', w, hv', hwF, hy,
    fun q ↦ Subtype.ext ((hγ' q _).trans (hγm q)), htop, hs, ⟨Z, hpt⟩, hle,
    fun hlt ↦ ⟨fun z hz ↦ ?_, fun q i z ↦ ?_⟩⟩
  · rw [(hempty hlt).1, Finset.coe_empty, sdiff_empty] at hconv
    exact hemb.isEmbedding.tendsto_nhds_iff.2 <|
      (isOpen_thricePuncturedSphereReal.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
        (hemb.continuous.comp_continuousOn hv.continuousOn)).1 hconv z hz
  · have h := hwconv q i
    simp only [(hempty hlt).2 q i, Finset.notMem_empty, not_false_eq_true, ofPred_true,
      tendstoLocallyUniformlyOn_univ] at h
    exact hemb.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly h
      (hw₃ q i).continuous.continuousAt

end Family

end TauCeti.SmoothTwoForm
