/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.TotalEnergy
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Smooth
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# Broken Floer pairs of pants

Let `H_q` be Hamiltonians at the three ends `q` of the pair of pants `S = ℂ ∖ {0, 1}` in a closed
manifold `M` with a nondegenerate two-form `ω`, and let `x_q` be contractible one-periodic orbits of
the `H_q`. A sequence of Floer pairs of pants with asymptotic orbits `x_q` and bounded energy can
degenerate in two ways: energy concentrates at points, where pseudoholomorphic spheres bubble off,
and at the ends Floer trajectories of the end Hamiltonians `H'_q`
(`TauCeti.Floer.positiveEndHamiltonian`) break off. This file packages the limits.

A *broken Floer pair of pants* (`TauCeti.SmoothTwoForm.FloerBrokenPairOfPants`) consists of a Floer
pair of pants, its *core*, with contractible asymptotic orbits `y_q`, and at every end `q` of a
finite chain of Floer trajectories of `H'_q`, its *levels*, leading from `y_q` to `x_q`. A sequence
`u_n` *converges* to it (`TauCeti.SmoothTwoForm.FloerBrokenPairOfPants.IsLimit`) with bubbling
points `Z ⊆ S` of the core and `Z_{q,i} ⊆ ℝ × [0, 1)` of the levels if

* `u_n` converges to the core, locally uniformly on `S ∖ Z`;
* the end `q` of `u_n`, translated by heights `σ_{q,i}(n) → ∞` which drift apart, converges to the
  level `i`, locally uniformly off the translates by integers of `Z_{q,i}`;
* at each bubbling point a positive amount of energy, its *mass*, concentrates.

All orbits involved are contractible, so that they have caps, gradings and capped actions. The
spheres themselves are not part of the data; only their energy, the mass, is recorded.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `FloerBrokenPairOfPants ω K J H Jq x`: broken Floer pairs of pants with asymptotic orbits `x`.
* `FloerBrokenPairOfPants.IsLimit`: convergence of a sequence of maps to a broken Floer pair of
  pants, with its bubbling points and masses.

## Main results

* `exists_floerBrokenPairOfPants_isLimit`: if all one-periodic orbits are nondegenerate, a sequence
  of Floer pairs of pants of bounded energy with contractible asymptotic orbits has a subsequence
  converging to a broken Floer pair of pants.
* `FloerBrokenPairOfPants.IsLimit.eventually_lt_setIntegral_floerEnergyDensity`: the energies of the
  core and the levels and the masses add up to at most the limit of the energies.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on bubbling and breaking of Floer trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Chapter 4, on bubbling,
  and Chapter 12, on the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

/-- A **broken Floer pair of pants** with contractible asymptotic orbits `x_q`, for the perturbation
`K`, the almost complex structures `J`, the Hamiltonians `H_q` and the structures `J_q(t)` at the
ends: a Floer pair of pants, the *core*, with contractible asymptotic orbits `y_q`, and at each end
`q` a finite chain of Floer trajectories of the end Hamiltonian `H'_q`, the *levels*, leading from
`y_q` to `x_q`. The orbits of the chain are orbits of `H'_q`, which are those of `H_q` read in the
positive end chart. The chains may be empty, and levels which do not depend on `s` are allowed. -/
structure FloerBrokenPairOfPants (ω : SmoothTwoForm I M) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (H : Puncture → ℝ → M → ℝ)
    (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) where
  /-- The asymptotic orbits of the pair of pants. -/
  orbit : ∀ q, contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1
  /-- The pair of pants. -/
  core : ℝ × ℝ → M
  /-- The core is a Floer pair of pants. -/
  isFloerPairOfPants : IsFloerPairOfPants ω K J (fun q t ↦ (orbit q).val (q.endSign * t)) core
  /-- The number of trajectories along every end. -/
  length : Puncture → ℕ
  /-- The orbits between which the trajectories along an end run. -/
  node : ∀ q, Fin (length q + 1) → contractiblePeriodicSolutions
    (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1
  /-- The trajectories along an end. -/
  level : ∀ q, Fin (length q) → ℝ × ℝ → M
  /-- Every level is a Floer trajectory of the end Hamiltonian between consecutive orbits. -/
  isFloerTrajectory : ∀ q i, IsFloerTrajectory ω (positiveEndHamiltonian H q) (Jq q)
    (node q i.castSucc).val (node q i.succ).val (level q i)
  /-- The chain along an end starts at the orbit of the pair of pants. -/
  node_zero : ∀ q t, (node q 0).val t = (orbit q).val (q.endSign * t)
  /-- The chain along an end ends at the prescribed orbit. -/
  node_last : ∀ q t, (node q (Fin.last _)).val t = (x q).val (q.endSign * t)

/-- The plane off the translates by integers of a finite subset of `ℝ × [0, 1)` is open. -/
private theorem isOpen_setOf_fract_notMem {Z : Finset (ℝ × ℝ)}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) :
    IsOpen {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := by
  have hc : Continuous fun y : ℝ × ℝ ↦ (y.1, (y.2 : AddCircle (1 : ℝ))) :=
    continuous_fst.prodMk ((AddCircle.continuous_mk' 1).comp continuous_snd)
  have h := ((Z.finite_toSet.image fun y : ℝ × ℝ ↦
    (y.1, (y.2 : AddCircle (1 : ℝ)))).isClosed.isOpen_compl).preimage hc
  convert h using 1
  ext y
  simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_image, not_iff_not, SetLike.mem_coe]
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine ⟨fun hy ↦ ⟨_, hy, Prod.ext rfl (AddCircle.coe_fract y.2)⟩, fun ⟨z, hz, hzy⟩ ↦ ?_⟩
  have h₂ : z.2 = Int.fract y.2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by simpa using (hZ hz).2) ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one y.2⟩).1
    ((congrArg Prod.snd hzy).trans (AddCircle.coe_fract y.2).symm)
  have h₁ : z.1 = y.1 := (Prod.ext_iff.1 hzy).1
  rwa [← h₁, ← h₂]

omit [ChartedSpace G M] in
/-- Locally uniform convergence of maps of the plane, off the translates by integers of finitely
many points and after an embedding of the target, is convergence jointly in the index and the
point. -/
private theorem _root_.Topology.IsEmbedding.tendsto_prod_of_tendstoLocallyUniformlyOn_fract
    {F : Type*} [NormedAddCommGroup F] {e : M → F} (he : IsEmbedding e) {Z : Finset (ℝ × ℝ)}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) {f : ℕ → ℝ × ℝ → M} {w : ℝ × ℝ → M}
    (hw : Continuous w) (hlim : TendstoLocallyUniformlyOn (fun n ↦ e ∘ f n) (e ∘ w) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}) {z : ℝ × ℝ} (hz : (z.1, Int.fract z.2) ∉ Z) :
    Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (w z)) :=
  he.tendsto_nhds_iff.2 <|
    ((isOpen_setOf_fract_notMem hZ).tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      (he.continuous.comp hw).continuousOn).1 hlim z hz

omit [ChartedSpace G M] in
/-- Uniform convergence of the loops of a map of the plane, after an embedding of the target, is
convergence jointly in the height and the angle. -/
private theorem _root_.Topology.IsEmbedding.tendsto_prod_of_tendstoUniformly
    {F : Type*} [NormedAddCommGroup F] {e : M → F} (he : IsEmbedding e) {f : ℝ × ℝ → M} {g : ℝ → M}
    {l : Filter ℝ} (hg : Continuous g)
    (h : TendstoUniformly (fun s t ↦ e (f (s, t))) (e ∘ g) l) (t : ℝ) :
    Tendsto f (l ×ˢ 𝓝 t) (𝓝 (g t)) :=
  he.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly h.tendstoLocallyUniformly
    hg.continuousAt

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- A contractible one-periodic orbit of a smooth field has a cap. -/
private theorem exists_isCap_of_mem {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (x : contractiblePeriodicSolutions X 1) : ∃ w, IsCap I w x.val := by
  have hx := contractiblePeriodicSolutions_subset x.property
  obtain ⟨w, -, hw⟩ := exists_isCap_of_homotopic_const (n := ⊤)
    (contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX
      (TauCeti.mem_periodicSolutions.1 hx).1)
    (periodic_of_mem_periodicSolutions hx) (orbitLoop_apply x) le_top
    (orbitLoop_homotopic_refl x)
  exact ⟨w, hw⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I (⊤ : ℕ∞) M] in
/-- A continuous curve of period one with a cap is null-homotopic as a map of the circle. -/
private theorem exists_nullhomotopic_of_isCap {γ : ℝ → M} (hc : Continuous γ) (hp : Periodic γ 1)
    (h : ∃ w, IsCap I w γ) : ∃ g : C(AddCircle (1 : ℝ), M), g.Nullhomotopic ∧ ∀ t : ℝ, g t = γ t :=
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  h.elim fun _ hw ↦ (hp.exists_nullhomotopic_iff_loop_homotopic_refl hc 0).2
    (hw.homotopic_refl fun t ↦ by simp)

/-- A `C²` curve of period one which is null-homotopic as a map of the circle has a cap. -/
private theorem exists_isCap_of_nullhomotopic {γ : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I 2 γ)
    (hp : Periodic γ 1)
    (h : ∃ g : C(AddCircle (1 : ℝ), M), g.Nullhomotopic ∧ ∀ t : ℝ, g t = γ t) :
    ∃ w, IsCap I w γ :=
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  (exists_isCap_of_homotopic_const hc hp (fun t ↦ by simp) le_rfl
    ((hp.exists_nullhomotopic_iff_loop_homotopic_refl hc.continuous 0).1 h)).imp fun _ h ↦ h.2

namespace FloerBrokenPairOfPants

variable {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {H : Puncture → ℝ → M → ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1}

/-- **Convergence to a broken Floer pair of pants.** The maps `uₙ` converge to the core of `b` off a
finite set `Z` of bubbling points, at which the energies `m z` concentrate, and at the end `q` their
translates by the heights `σ q i n` converge to the level `i` of `b`, off the translates by integers
of a finite set `Zq q i` of bubbling points in `ℝ × [0, 1)`, at which the energies `μ q i z`
concentrate. -/
structure IsLimit (b : FloerBrokenPairOfPants ω K J H Jq x) (u : ℕ → ℝ × ℝ → M)
    (Z : Finset (ℝ × ℝ)) (m : ℝ × ℝ → ℝ) (σ : ∀ q, Fin (b.length q) → ℕ → ℝ)
    (Zq : ∀ q, Fin (b.length q) → Finset (ℝ × ℝ)) (μ : ∀ q, Fin (b.length q) → ℝ × ℝ → ℝ) :
    Prop where
  /-- The bubbling points of the core lie on the pair of pants. -/
  subset : (Z : Set (ℝ × ℝ)) ⊆ thricePuncturedSphereReal
  /-- Off the bubbling points the maps converge to the core, locally uniformly. -/
  tendsto : ∀ z ∈ thricePuncturedSphereReal \ ↑Z,
    Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (b.core z))
  /-- Bubbling points of the core carry positive masses. -/
  mass_pos : ∀ z ∈ Z, 0 < m z
  /-- The mass of a bubbling point of the core is the energy concentrating there. -/
  tendsto_setIntegral_ball : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
      ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n) y) atTop
    (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) b.core y))
  /-- The heights of the levels escape along the end. -/
  tendsto_shift : ∀ q i, Tendsto (σ q i) atTop atTop
  /-- The heights of the levels along an end drift apart. -/
  tendsto_shift_sub : ∀ q i j, i < j → Tendsto (fun n ↦ σ q j n - σ q i n) atTop atTop
  /-- The bubbling points of the levels are taken in one period. -/
  level_subset : ∀ q i, (Zq q i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1
  /-- Off the translates of the bubbling points the translated ends converge to the levels, locally
  uniformly. -/
  tendsto_level : ∀ q i, ∀ z : ℝ × ℝ, (z.1, Int.fract z.2) ∉ Zq q i → Tendsto
    (fun p : ℕ × (ℝ × ℝ) ↦ u p.1 (positiveEndChart q (p.2 + (σ q i p.1, 0)))) (atTop ×ˢ 𝓝 z)
      (𝓝 (b.level q i z))
  /-- Bubbling points of the levels carry positive masses. -/
  level_mass_pos : ∀ q i, ∀ z ∈ Zq q i, 0 < μ q i z
  /-- The mass of a bubbling point of a level is the energy concentrating there. -/
  tendsto_setIntegral_ball_level : ∀ q i, ∀ z ∈ Zq q i, ∀ᶠ ε in 𝓝[>] 0,
    Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun w ↦ u n (positiveEndChart q (w + (σ q i n, 0)))) y) atTop
      (𝓝 (μ q i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (b.level q i) y))

end FloerBrokenPairOfPants

section Limit

variable [CompactSpace M] {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {H : Puncture → ℝ → M → ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1}
  (hω : ω.IsNondegenerate)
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
  (hJ₀ : ∀ z ∈ thricePuncturedSphereReal,
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)

include hω hK hKH hH hHs hJ hJt hJe in
/-- **No energy is created in the limit.** If Floer pairs of pants `uₙ` converge to a broken Floer
pair of pants, every number below the sum of the energies of the core and of the levels and of the
masses of all bubbling points is eventually below the energy of `uₙ`. The orbits of the `uₙ` are
arbitrary. -/
theorem FloerBrokenPairOfPants.IsLimit.eventually_lt_setIntegral_floerEnergyDensity
    {b : FloerBrokenPairOfPants ω K J H Jq x} {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    {m : ℝ × ℝ → ℝ} {σ : ∀ q, Fin (b.length q) → ℕ → ℝ}
    {Zq : ∀ q, Fin (b.length q) → Finset (ℝ × ℝ)} {μ : ∀ q, Fin (b.length q) → ℝ × ℝ → ℝ}
    (h : b.IsLimit u Z m σ Zq μ) {y : ℕ → Puncture → ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants ω K J (y k) (u k)) {a : ℝ}
    (ha : a < (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) b.core z) + ∑ z ∈ Z, m z +
        ∑ q, ∑ i, ((∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (b.level q i) z) + ∑ z ∈ Zq q i, μ q i z)) :
    ∀ᶠ n in atTop, a < ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n) z := by
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hX (v : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := ℝ)
    (T := (univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target)
    ((hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
      (U := thricePuncturedSphereReal) (K := fun z x ↦ K (equivRealProdCLM.symm z) x v)
      (fun z hz x ↦ (hK z hz x v).of_le (by norm_num)) α)) fun _ hq ↦ ⟨hq.1.2, hq.2⟩
  have hc (z : ℝ × ℝ) : Tendsto (fun n : ℕ ↦ (n, z)) atTop (atTop ×ˢ 𝓝 z) :=
    tendsto_id.prodMk tendsto_const_nhds
  exact hω.eventually_lt_setIntegral_floerEnergyDensity_of_levels (K := fun _ : ℝ ↦ K)
    (J := fun _ : ℝ ↦ J) (W := univ ×ˢ thricePuncturedSphereReal) (C := {0}) (p := fun _ ↦ 0)
    (isOpen_univ.prod isOpen_thricePuncturedSphereReal) isCompact_singleton
    (prod_mono (subset_univ _) subset_rfl)
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const ((hJ α).of_le (by norm_num))
      fun _ hq ↦ ⟨hq.1.2, hq.2⟩) (hX 1) (hX Complex.I) (fun _ _ ↦ hJt) (fun _ _ ↦ hKH) hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (fun _ _ ↦ hJe) (he.of_le (by simp)) hemb.injective
    (fun _ ↦ rfl) tendsto_const_nhds (fun k ↦ (hu k).contMDiffOn hω hK hJ)
    (fun k ↦ (hu k).isComplexLinearMap) (fun k ↦ (hu k).integrableOn) h.subset
    (fun z hz ↦ (hemb.continuous.tendsto _).comp ((h.tendsto z hz).comp (hc z)))
    b.isFloerPairOfPants.integrableOn (fun z hz ↦ (h.tendsto_setIntegral_ball z hz).frequently)
    h.tendsto_shift h.tendsto_shift_sub h.level_subset
    (fun q i ↦ (b.isFloerTrajectory q i).apply_add_one)
    (fun q i z hz ↦ (hemb.continuous.tendsto _).comp ((h.tendsto_level q i z hz).comp (hc z)))
    (fun q i ↦ (b.isFloerTrajectory q i).integrableOn)
    (fun q i z hz ↦ (h.tendsto_setIntegral_ball_level q i z hz).frequently) ha

/-! ### Limits of loops with caps -/

omit [CompactSpace M] in
/-- Let the continuous curves `cₙ` of period one, which eventually have caps, converge to a `C²`
curve `γ` of period one, uniformly in the sense of the product filter. Then `γ` has a cap. -/
private theorem exists_isCap_of_tendsto_prod {F : Type*} [NormedAddCommGroup F] {e : M → F}
    (he : IsEmbedding e) {c : ℕ → ℝ → M} {γ : ℝ → M}
    (hc : ∀ᶠ n in atTop, Continuous (c n) ∧ ∃ w, IsCap I w (c n)) (hcp : ∀ n, Periodic (c n) 1)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) (hγp : Periodic γ 1)
    (hlim : ∀ t, Tendsto (fun p : ℕ × ℝ ↦ c p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (γ t))) :
    ∃ w, IsCap I w γ := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have := I.semilocallySimplyConnectedSpace M
  have hconv : TendstoUniformly (fun n t ↦ e (c n t)) (e ∘ γ) atTop :=
    tendstoUniformly_of_forall_tendsto_prod (u := fun p : ℕ × ℝ ↦ e (c p.1 p.2)) one_pos
      (fun n t ↦ congrArg e (hcp n t)) fun t ↦ (he.continuous.tendsto _).comp (hlim t)
  exact exists_isCap_of_nullhomotopic hγ hγp <|
    hγp.exists_nullhomotopic_addCircle_of_tendstoUniformly (K := univ) hγ.continuous one_pos
      (he.isInducing.comp IsInducing.subtypeVal) (hc.mono fun _ h ↦ h.1) (.of_forall hcp)
      (.of_forall fun _ _ ↦ mem_univ _) (fun _ ↦ mem_univ _) hconv
      (hc.mono fun n h ↦ exists_nullhomotopic_of_isCap h.1 (hcp n) h.2).frequently

omit [CompactSpace M] [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [T2Space M] in
/-- A periodic solution which is the limit of continuous curves of period one with caps, uniformly
in the sense of the product filter, is contractible. -/
private theorem mem_contractiblePeriodicSolutions_of_frequently_isCap {F : Type*}
    [NormedAddCommGroup F] {e : M → F} (he : IsEmbedding e) {X : ℝ → (x : M) → TangentSpace I x}
    {w : ℝ × ℝ → M} (hw : Continuous w) (hwp : ∀ s t, w (s, t + 1) = w (s, t)) {l : Filter ℝ}
    (hcap : ∃ᶠ s in l, ∃ v, IsCap I v fun t ↦ w (s, t)) {γ : ℝ → M} (hγ : γ ∈ periodicSolutions X 1)
    (hlim : ∀ t, Tendsto w (l ×ˢ 𝓝 t) (𝓝 (γ t))) :
    γ ∈ contractiblePeriodicSolutions X 1 :=
  mem_contractiblePeriodicSolutions_of_tendstoUniformly (K := univ) one_pos
    (he.isInducing.comp IsInducing.subtypeVal) (.of_forall fun _ ↦ by fun_prop) (.of_forall hwp)
    (.of_forall fun _ _ ↦ mem_univ _) hγ (fun _ ↦ mem_univ _)
    (tendstoUniformly_of_forall_tendsto_prod (u := e ∘ w) one_pos
      (fun s t ↦ congrArg e (hwp s t)) fun t ↦ (he.continuous.tendsto _).comp (hlim t))
    (hcap.mono fun s ↦ exists_nullhomotopic_of_isCap (by fun_prop) (hwp s))

include hω hK hJ in
omit [CompactSpace M] in
/-- The loops of a Floer pair of pants with contractible asymptotic orbits have caps. -/
private theorem exists_isCap_comp_positiveEndChart {u : ℝ × ℝ → M}
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hu : IsFloerPairOfPants ω K J (fun q t ↦ (x q).val (q.endSign * t)) u) (q : Puncture)
    {s : ℝ} (hs : 0 ≤ s) : ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)) :=
  hu.exists_isCap_apply hω hK hJ (fun r hr ↦ by
    have hr₁ : r.endSign = 1 := by cases r <;> simp_all
    simpa only [hr₁, one_mul] using exists_isCap_of_mem
      (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs r)) (x r)) q hs

include hω hK hJ in
omit [CompactSpace M] in
/-- The levels at which the translated ends of Floer pairs of pants with contractible asymptotic
orbits converge have loops with caps, off the heights of finitely many bubbling points. -/
private theorem exists_isCap_level {F : Type*} [NormedAddCommGroup F] {e : M → F}
    (he : IsEmbedding e)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q))) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants ω K J (fun q t ↦ (x q).val (q.endSign * t)) (u k)) {q : Puncture}
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) {w : ℝ × ℝ → M} (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 w)
    (hwp : ∀ s t, w (s, t + 1) = w (s, t)) {s : ℝ}
    (hlim : ∀ t, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u p.1 (positiveEndChart q (p.2 + (σ p.1, 0))))
      (atTop ×ˢ 𝓝 (s, t)) (𝓝 (w (s, t)))) : ∃ v, IsCap I v fun t ↦ w (s, t) := by
  have hlim' (t : ℝ) : Tendsto (fun p : ℕ × ℝ ↦ u p.1 (positiveEndChart q (s + σ p.1, p.2)))
      (atTop ×ˢ 𝓝 t) (𝓝 (w (s, t))) := by
    simpa [Function.comp_def] using (hlim t).comp (f := fun p : ℕ × ℝ ↦ (p.1, (s, p.2)))
      (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd))
  refine exists_isCap_of_tendsto_prod (c := fun n t ↦ u n (positiveEndChart q (s + σ n, t)))
    (γ := fun t ↦ w (s, t)) he ?_ (fun n t ↦ congrArg (u n) (positiveEndChart_add_one q _ _))
    ((hw.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contMDiff) (hwp s) hlim'
  filter_upwards [hσ.eventually_gt_atTop (-s)] with n hn
  have hs : 0 < s + σ n := by linarith
  refine ⟨(hu n).contMDiffOn_one.continuousOn.comp_continuous
    ((contDiff_positiveEndChart q 0).continuous.comp (by fun_prop)) fun t ↦
      positiveEndChart_mem_thricePuncturedSphereReal hs, ?_⟩
  exact exists_isCap_comp_positiveEndChart hω hK hJ hHs (hu n) q hs.le

variable (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))

include hω hK hKH hH hHs hJ hJt hJ₀ hJe hnd in
/-- The limit of a sequence of Floer pairs of pants of bounded energy, with its bubbling points and
levels, whose maps and orbits are not yet recognised as contractible. -/
private theorem exists_strictMono_core_and_levels {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants ω K J (fun q t ↦ (x q).val (q.endSign * t)) (u k)) {A : ℝ}
    (hA : ∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ)
      (k : Puncture → ℕ) (σ : ∀ q, Fin (k q) → ℕ → ℝ) (γ : ∀ q, Fin (k q + 1) → ℝ → M)
      (Zq : ∀ q, Fin (k q) → Finset (ℝ × ℝ)) (w : ∀ q, Fin (k q) → ℝ × ℝ → M)
      (μ : ∀ q, Fin (k q) → ℝ × ℝ → ℝ),
      ↑Z ⊆ thricePuncturedSphereReal ∧ IsFloerPairOfPants ω K J (fun q ↦ γ q 0) v ∧
      (∀ z ∈ thricePuncturedSphereReal \ ↑Z,
        Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z))) ∧
      (∀ z ∈ Z, 0 < m z) ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
        (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
      ∀ q, (∀ i j, i < j → Tendsto (fun n ↦ σ q j n - σ q i n) atTop atTop) ∧
        (∀ i, Tendsto (σ q i) atTop atTop) ∧
        γ q (Fin.last (k q)) = (fun t ↦ (x q).val (q.endSign * t)) ∧
        (∀ j, γ q j ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
        ∀ i, (Zq q i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w q i) ∧
          (∀ s t, w q i (s, t + 1) = w q i (s, t)) ∧
          (∀ z : ℝ × ℝ, (z.1, Int.fract z.2) ∉ Zq q i → Tendsto
            (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) (positiveEndChart q (p.2 + (σ q i p.1, 0))))
            (atTop ×ˢ 𝓝 z) (𝓝 (w q i z))) ∧
          (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w q i y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
              (w q i) y).toLinearMap) ∧
          IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2) (w q i)) (univ ×ˢ Ico 0 1) ∧
          (∀ z ∈ Zq q i, 0 < μ q i z) ∧
          (∀ z ∈ Zq q i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                (fun w ↦ u (φ n) (positiveEndChart q (w + (σ q i n, 0)))) y) atTop
            (𝓝 (μ q i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y))) ∧
          (∀ t, Tendsto (w q i) (atBot ×ˢ 𝓝 t) (𝓝 (γ q i.castSucc t))) ∧
          ∀ t, Tendsto (w q i) (atTop ×ˢ 𝓝 t) (𝓝 (γ q i.succ t)) := by
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤)
    (U := thricePuncturedSphereReal) (K := fun z x ↦ K (equivRealProdCLM.symm z) x w)
    (fun z hz x ↦ hK z hz x w) α
  have hproj {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) :=
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le hD
      isCompact_univ (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono hDS subset_rfl))
      (fun α _ ↦ (hX 1 α).continuousOn.mono (prod_mono hDS subset_rfl))
      (fun α _ ↦ (hX Complex.I α).continuousOn.mono (prod_mono hDS subset_rfl))
      (fun z hz x _ ↦ hJt z (hDS hz) x) he₁
  have hu₀ (k q) := (hu k).mem_periodicSolutions hω hK hKH hH hHs hJ hJt hJe q
  obtain ⟨δ, hδ, δ', ℓ, κ, hκ, hlim⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isAttachedBubbleTree_of_cylindrical
      (r := ⊤) le_top hJ (hX 1) (hX Complex.I) hJt
      (fun D hD hDS ↦ by
        obtain ⟨c, hc, -, h, -⟩ := hproj hD hDS
        exact ⟨c, hc, fun z hz x ↦ h _ hz x (mem_univ x)⟩)
      (fun D hD hDS ↦ by
        obtain ⟨-, -, B, -, h⟩ := hproj hD hDS
        exact ⟨B, fun z hz x ↦ h _ hz x (mem_univ x)⟩) hJ₀ hKH hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hJe he₁ hemb.injective
      (fun p ↦ injective_mvfderiv_iff.2 (hde p)) hnd
      fun q ↦ hω.isNondegenerateFixedPt_positiveEndHamiltonian_of_compactSpace (hH q) (hHs q)
        (hnd q)
  obtain ⟨φ, hφ, Z, v, m, hZ, -, hv, hconv, -, hvfl, hvint, hm₀, hm, -, -, k, σ, γ, Zq, w, μ, -,
    hq⟩ := hlim (fun k ↦ (hu k).contMDiffOn hω hK hJ) (fun k ↦ (hu k).isComplexLinearMap)
      (fun k ↦ (hu k).integrableOn) hA (hu₀ 0)
      fun k q ↦ (hemb.continuous.tendsto _).comp ((hu k).tendsto_apply q 0)
  -- Convergence, jointly in the index and the point.
  have hpt (z) (hz : z ∈ thricePuncturedSphereReal \ ↑Z) :
      Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z)) :=
    hemb.isEmbedding.tendsto_nhds_iff.2 <|
      ((isOpen_thricePuncturedSphereReal.sdiff
        Z.finite_toSet.isClosed).tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
        (hemb.continuous.comp_continuousOn (hv.continuousOn.mono sdiff_subset))).1 hconv z hz
  have hγc q j := continuous_of_mem_periodicSolutions (hq q |>.2.2.2.2.2.2.1 j)
  refine ⟨φ, hφ, Z, v, m, k, σ, γ, Zq, w, μ, hZ, ⟨hv.of_le (by simp), hvfl, hvint, fun q t ↦
    hemb.isEmbedding.tendsto_prod_of_tendstoUniformly (f := v ∘ positiveEndChart q) (hγc q 0)
      (hq q).2.2.2.2.2.2.2.2.1 t⟩, hpt,
    fun z hz ↦ hδ.trans_le (hm₀ z hz), hm, fun q ↦ ?_⟩
  obtain ⟨hσd, hσ, _, _, _, hγl, hγ, hlev, -⟩ := hq q
  refine ⟨hσd, hσ, hγl, hγ, fun i ↦ ?_⟩
  obtain ⟨hZq, _, hw, hwp, hwc, hwfl, hwint, hμ₀, hμ, _, _, hbot, _, htop, _⟩ := hlev i
  exact ⟨hZq, hw, hwp,
    fun z ↦ hemb.isEmbedding.tendsto_prod_of_tendstoLocallyUniformlyOn_fract hZq hw.continuous hwc,
    hwfl, hwint, fun z hz ↦ (hκ q).2.2.trans_le (hμ₀ z hz), hμ,
    hemb.isEmbedding.tendsto_prod_of_tendstoUniformly (hγc q _) hbot,
    hemb.isEmbedding.tendsto_prod_of_tendstoUniformly (hγc q _) htop⟩

include hω hK hKH hH hHs hJ hJt hJ₀ hJe hnd in
/-- **Sequences of Floer pairs of pants have broken limits.** Let the one-periodic orbits of the
Hamiltonians `H_q` at the ends be nondegenerate. Then every sequence of Floer
pairs of pants with fixed contractible asymptotic orbits `x_q` and bounded energy has a subsequence
converging to a broken Floer pair of pants with asymptotic orbits `x_q`. -/
theorem exists_floerBrokenPairOfPants_isLimit {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, IsFloerPairOfPants ω K J (fun q t ↦ (x q).val (q.endSign * t)) (u k)) {A : ℝ}
    (hA : ∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (b : FloerBrokenPairOfPants ω K J H Jq x) (Z : Finset (ℝ × ℝ))
      (m : ℝ × ℝ → ℝ) (σ : ∀ q, Fin (b.length q) → ℕ → ℝ)
      (Zq : ∀ q, Fin (b.length q) → Finset (ℝ × ℝ)) (μ : ∀ q, Fin (b.length q) → ℝ × ℝ → ℝ),
      b.IsLimit (u ∘ φ) Z m σ Zq μ := by
  obtain ⟨φ, hφ, Z, v, m, k, σ, γ, Zq, w, μ, hZ, hv, hpt, hm₀, hm, hq⟩ :=
    exists_strictMono_core_and_levels hω hK hKH hH hHs hJ hJt hJ₀ hJe hnd hu hA
  obtain ⟨N, e, -, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  choose hσd hσ hγl hγ hZq hw hwp hptw hwfl hwint hμ₀ hμ hbot htop using hq
  -- The loops of the levels have caps, off the heights of the bubbling points.
  have hcap (q i) (s : ℝ) (hs : s ∉ (Zq q i).image Prod.fst) :
      ∃ v, IsCap I v fun t ↦ w q i (s, t) :=
    exists_isCap_level hω hK hJ hemb.isEmbedding hHs (fun k ↦ hu (φ k)) (hσ q i) (hw q i) (hwp q i)
      fun t ↦ hptw q i (s, t) fun h ↦ hs (Finset.mem_image_of_mem _ h)
  have hfin (q i) : ∀ᶠ s in cofinite, s ∉ (Zq q i).image Prod.fst :=
    ((Zq q i).image Prod.fst).finite_toSet.compl_mem_cofinite
  -- So the orbits of the chains are contractible.
  have hγc (q) (j : Fin (k q + 1)) : γ q j ∈ contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 := by
    induction j using Fin.lastCases with
    | last =>
      rw [hγl, mem_contractiblePeriodicSolutions_positiveEndHamiltonian_iff]
      simpa only [endSign_mul_endSign_mul] using (x q).property
    | cast i =>
      exact mem_contractiblePeriodicSolutions_of_frequently_isCap hemb.isEmbedding
        (hw q i).continuous (hwp q i)
        (((hfin q i).filter_mono atBot_le_cofinite).mono fun s ↦ hcap q i s).frequently
        (hγ q _) (hbot q i)
  refine ⟨φ, hφ, {
    orbit := fun q ↦ ⟨fun t ↦ γ q 0 (q.endSign * t),
      mem_contractiblePeriodicSolutions_positiveEndHamiltonian_iff.1 (hγc q 0)⟩
    core := v
    isFloerPairOfPants := by simpa only [endSign_mul_endSign_mul] using hv
    length := k
    node := fun q j ↦ ⟨γ q j, hγc q j⟩
    level := w
    isFloerTrajectory := fun q i ↦ ⟨(hw q i).of_le (by norm_num), hwp q i, hwfl q i, hwint q i, by
      obtain ⟨s, hs⟩ := (hfin q i).exists
      exact ⟨s, hcap q i s hs⟩, hbot q i, htop q i⟩
    node_zero := fun q t ↦ by simp only [endSign_mul_endSign_mul]
    node_last := fun q t ↦ congrFun (hγl q) t }, Z, m, σ, Zq, μ, ?_⟩
  exact ⟨hZ, hpt, hm₀, hm, hσ, hσd, hZq, hptw, hμ₀, hμ⟩

end Limit

end TauCeti.SmoothTwoForm
