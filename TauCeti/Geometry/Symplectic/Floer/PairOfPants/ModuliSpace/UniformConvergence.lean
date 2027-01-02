/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Energy
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.MovingEnds.TotalEnergy
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.ContinuousMap.CompactConvergence.Sequential
import TauCeti.Topology.MetricSpace.Lebesgue
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Convergence of Floer pairs of pants without loss of energy is uniform

Let `(M, ω)` be a closed manifold with a nondegenerate two-form, and let `K` and `J` be smooth Floer
data on the pair of pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out on every end
`q`, with `J` tamed by `ω` and nondegenerate one-periodic orbits of the `H_q`. This file shows that
if Floer pairs of pants `u k` converge locally uniformly on `S` to a Floer pair of pants `v`, and
their energies converge to the energy of `v`, then `u k` tends to `v` uniformly on all of `S`,
also along the ends
(`TauCeti.SmoothTwoForm.eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity`).

For a closed two-form whose integral over spheres factors through their Hurewicz classes, the
energy of a Floer pair of pants with contractible orbits is determined by its orbits and its class.
So Floer pairs of pants with the orbits and the class of `u` which are near `u` in `C(S, M)` are
near `u` uniformly on `S`
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.eventually_nhds_forall_mem`).

## The proof

* **No energy escapes.** The energy is lower semicontinuous on compact subsets of `S`, so if the
  energies of the `u k` tend to that of `v`, then the energy of `u k` far out on the ends is small
  uniformly in `k`.
* **Uniform convergence on the ends.** As the orbits of the `H_q` are isolated, `u k` is then near
  an orbit far out on every end, and tends to `v` uniformly there. On the compact rest of `S`
  locally uniform convergence is uniform.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, on the convergence of solutions without loss of energy.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti.Floer TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {v : ℝ × ℝ → M} {y : Puncture → ℝ → M}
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
  (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
  (hu : ∀ k, IsFloerPairOfPants ω K J (x k) (u k)) (hv : IsFloerPairOfPants ω K J y v)
  (hlim : ∀ z ∈ thricePuncturedSphereReal,
    Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z)))
  (hE : Tendsto (fun k ↦ ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z) atTop
    (𝓝 (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z)))

include hω hK hJ hJt hu hv hlim in
/-- The energy of `v`, up to `δ`, is carried for almost all `k` by `u k` over a fixed compact
truncation of `S`: the pair of pants is the sphere with input ends centered at `0` and `1`, of
scales `1` and `-1`, so this is a case of the lower semicontinuity of the energy on the truncations
of spheres with moving input ends. -/
private theorem exists_eventually_lt_setIntegral_interior_truncation {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ᶠ k in atTop, (∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) - δ <
      ∫ z in interior (equivRealProdCLM.symm ⁻¹' truncation R), ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z := by
  have hS := isOpen_thricePuncturedSphereReal
  have hD : movingEndsDomain ![0, 1] = thricePuncturedSphereReal := movingEndsDomain_zero_one
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hX (w : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := ℝ)
    (T := (univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
      (U := thricePuncturedSphereReal) (K := fun z x ↦ K (equivRealProdCLM.symm z) x w)
      (fun z hz x ↦ (hK z hz x w).of_le (by norm_num)) α) fun _ hq ↦ ⟨hq.1.2, hq.2⟩
  have h := hω.eventually_eventually_lt_setIntegral_floerEnergyDensity_truncation (P := ℝ)
    (C := {0}) (c := fun _ ↦ ![0, 1]) (a := fun _ ↦ ![1, -1])
    (W := univ ×ˢ thricePuncturedSphereReal) (J := fun _ ↦ J) continuousOn_const
    continuousOn_const (fun _ _ i ↦ by fin_cases i <;> simp) (isOpen_univ.prod hS)
    (fun _ _ z hz ↦ ⟨mem_univ _, hD ▸ hz⟩)
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const ((hJ α).of_le (by norm_num))
      fun _ hq ↦ ⟨hq.1.2, hq.2⟩) (hX 1) (hX Complex.I) (fun _ _ z hz ↦ hJt z (hD ▸ hz))
    (he.of_le (by simp)) hemb.injective (p := fun _ ↦ 0) (fun _ ↦ rfl) rfl tendsto_const_nhds
    (by rw [hD]; exact fun k ↦ (hu k).contMDiffOn hω hK hJ)
    (by rw [hD]; exact fun k ↦ (hu k).isComplexLinearMap)
    (by rw [hD]; exact fun k ↦ (hu k).integrableOn) (Z := ∅) (by simp) (v := v) (m := 0)
    (fun z hz ↦ (hemb.continuous.tendsto _).comp
      ((hlim z (hD ▸ hz.1)).comp (tendsto_id.prodMk tendsto_const_nhds)))
    (by rw [hD]; exact hv.integrableOn) (by simp)
    (by rw [hD, Finset.sum_empty, add_zero]; exact sub_lt_self _ hδ)
  simpa using h.exists

include hω hK hJ hJt hu hv hlim hE

/-- **No energy escapes along the ends if none is lost in the limit.** -/
private theorem exists_eventually_setLIntegral_end_lt (q : Puncture) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, ∀ᶠ k in atTop, ∫⁻ z in thricePuncturedSphereReal ∩ {z | R < (positiveEndCoord q z).1},
      ENNReal.ofReal (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z) < ENNReal.ofReal δ := by
  have hS := isOpen_thricePuncturedSphereReal
  set ρ : (ℝ × ℝ → M) → ℝ × ℝ → ℝ := ω.floerEnergyDensity
    (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
  have hρ (k) (z) (hz : z ∈ thricePuncturedSphereReal) : 0 ≤ ρ (u k) z :=
    floerEnergyDensity_nonneg hω (hJt z hz _) ((hu k).isComplexLinearMap z hz)
  set D : ℝ → Set (ℝ × ℝ) := fun R ↦ equivRealProdCLM.symm ⁻¹' truncation R
  have hDS (R) : D R ⊆ thricePuncturedSphereReal :=
    preimage_truncation_subset_thricePuncturedSphereReal R
  obtain ⟨n, hlow⟩ := exists_eventually_lt_setIntegral_interior_truncation hω hK hJ hJt hu hv hlim
    (half_pos hδ)
  refine ⟨n, ?_⟩
  filter_upwards [hlow, hE.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ)))]
    with k hk₁ hk₂
  set B := thricePuncturedSphereReal ∩ {z | n < (positiveEndCoord q z).1}
  have hBm : MeasurableSet B := hS.measurableSet.inter
    (measurableSet_lt measurable_const (measurable_positiveEndCoord q).fst)
  have hdisj : Disjoint (interior (D n)) B := Set.disjoint_left.2 fun z hz hzB ↦
    hzB.2.not_ge ((mem_preimage_truncation_iff.1 (interior_subset hz)).2 q)
  exact (hu k).integrableOn.setLIntegral_ofReal_lt_of_setIntegral_lt_add
    (ae_restrict_of_forall_mem hS.measurableSet (hρ k)) (interior_subset.trans (hDS n))
    inter_subset_left hBm hdisj (by linarith)

variable (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
  IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))

include hKH hH hHs hJe hnd

open IsNondegenerate in
/-- **Uniform convergence along the ends.** On every end `u k` tends to `v` uniformly beyond the
height `1`, measured by an embedding `e` of `M` in a Euclidean space. -/
private theorem tendstoUniformlyOn_comp_positiveEndChart_of_tendsto_energy {N : ℕ}
    {e : M → EuclideanSpace ℝ (Fin N)} (he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e)
    (hinj : Injective e) (hde' : ∀ x, Injective (mvfderiv I e x))
    (hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      thricePuncturedSphereReal) (q : Puncture) :
    TendstoUniformlyOn (fun k z ↦ e (u k (positiveEndChart q z)))
      (fun z ↦ e (v (positiveEndChart q z))) atTop (Ici 1 ×ˢ Icc 0 1) := by
  have hS := isOpen_thricePuncturedSphereReal
  obtain ⟨hJq, hJqt, hJqp⟩ := hω.contDiffOn_and_tames_and_periodic_of_positiveEndChart hJ hJt hJe
  obtain ⟨hJ', -, ⟨c, hc, hJc⟩, hiso⟩ :=
    hω.contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt
      (H := H q) ((hHs q).of_le (by norm_num)) (fun α ↦ (hJq q α).of_le (by norm_num)) (hJqt q)
      (hJqp q) he₁ hinj (hnd q)
  have hJeq (s t : ℝ) (x : M) (hs : T₀ ≤ s) :
      J (endChart q (q.endSign * s, t)) x = Jq q (q.endSign * t) x := by
    rw [endChart_eq_positiveEndChart, hJe q s _ x hs]
  have hJ'' := fun α ↦ contDiffOn_almostComplexInChartAt_endSign_mul q (hJ' α)
  have hSq (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) := positiveEndChart_mem_thricePuncturedSphereReal
    (q := q) hζ
  have h3 {w : ℝ × ℝ → M} {x : Puncture → ℝ → M} (hw : IsFloerPairOfPants ω K J x w) :
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 w thricePuncturedSphereReal :=
    (hw.contMDiffOn hω hK hJ).of_le (by simp)
  obtain ⟨y', -, hy', -⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical_of_isOpen
      hω q (hKH q) (hH q) ((hHs q).of_le (by simp)) hJeq hJ'' he₁ hinj hde' hc
      (fun t ↦ hJc (q.endSign * t)) (hnd q) hS (h3 hv) hv.isComplexLinearMap
      hv.integrableOn.setLIntegral_lt_top.ne hSq
  exact hω.tendstoUniformlyOn_Ici_comp_positiveEndChart_of_floer q (hKH q) (hH q)
    ((hHs q).of_le (by simp)) hJeq hJ'' he₁ hinj hde' hc
    (fun t ↦ hJc (q.endSign * t)) hiso hS (fun k ↦ h3 (hu k))
    (fun k ↦ (hu k).isComplexLinearMap) hSq
    (fun δ hδ ↦ exists_eventually_setLIntegral_end_lt hω hK hJ hJt hu hv hlim hE q hδ) hloc hSq
    hy' one_pos

/-- **Uniform convergence without loss of energy.** Let `(M, ω)` be a closed manifold with a
nondegenerate two-form, and let `K` and `J` be smooth Floer data on the pair of pants, equal beyond
the height `T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`, with `J` tamed by `ω` and
nondegenerate one-periodic orbits of the `H_q`. Let the Floer pairs of pants `u k` converge locally
uniformly on `S` to a Floer pair of pants `v`, and their energies to the energy of `v`. Then `u k`
tends to `v` uniformly on `S`, also along the ends: for every neighbourhood `D` of the diagonal of
`M`, almost all `u k` satisfy `(v z, u k z) ∈ D` for all `z ∈ S`. -/
theorem eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity {D : Set (M × M)}
    (hD : IsOpen D) (hdiag : ∀ x, (x, x) ∈ D) :
    ∀ᶠ k in atTop, ∀ z ∈ thricePuncturedSphereReal, (v z, u k z) ∈ D := by
  have hS := isOpen_thricePuncturedSphereReal
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  have hde' (x : M) : Injective (mvfderiv I e x) := injective_mvfderiv_iff.2 (hde x)
  have hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      thricePuncturedSphereReal :=
    (hS.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      (hemb.continuous.comp_continuousOn hv.contMDiffOn_one.continuousOn)).2 fun z hz ↦
        (hemb.continuous.tendsto _).comp (hlim z hz)
  have hend (q : Puncture) := tendstoUniformlyOn_comp_positiveEndChart_of_tendsto_energy hω hK hKH
    hH hHs hJ hJt hJe hu hv hlim hE hnd he₁ hemb.injective hde' hloc q
  -- On the compact truncation at the height `1` it is uniform too.
  have hcore := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_preimage_truncation 1)).1
      (hloc.mono (preimage_truncation_subset_thricePuncturedSphereReal 1))
  -- Points whose images under `e` are close are near the diagonal.
  obtain ⟨ε, hε, hclose⟩ := exists_pos_forall_dist_lt_prodMk_mem hemb.continuous hemb.injective hD
    hdiag
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcore ε hε,
    eventually_all.2 fun q ↦ Metric.tendstoUniformlyOn_iff.1 (hend q) ε hε] with k hk₁ hk₂ z hz
  rcases subset_preimage_truncation_union_iUnion_image_positiveEndChart 1 hz with hzR | hzR
  · exact hclose _ _ (hk₁ z hzR)
  · obtain ⟨q, ζ, hζ, rfl⟩ := mem_iUnion.1 hzR
    exact hclose _ _ (hk₂ q ζ ⟨(mem_Ioi.1 hζ.1).le, Ico_subset_Icc_self hζ.2⟩)


end TauCeti.SmoothTwoForm

namespace TauCeti.SmoothTwoForm

open AlgebraicTopology HomotopyGroup

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- Floer pairs of pants with the same orbits and the same class which converge pointwise have
convergent energies. -/
private theorem tendsto_setIntegral_floerEnergyDensity_of_productClass_eq
    (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (κ : ∀ q, OrbitCapClass a c (x q)) {v : ℕ → ℝ × ℝ → M}
    (hv : ∀ k, IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) (v k))
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hvu : ∀ k, (hv k).productClass κ = hu.productClass κ)
    (hlim : ∀ z ∈ thricePuncturedSphereReal, Tendsto (fun k ↦ v k z) atTop (𝓝 (u z))) :
    Tendsto (fun k ↦ ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (v k) z) atTop
      (𝓝 (∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z)) := by
  have hE {w : ℝ × ℝ → M}
      (hw : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) w) :=
    hw.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action hσ ha hK hKH hH hHs hJ hJt
      hJe κ
  simp only [fun k ↦ hE (hv k), hE hu, hvu]
  -- The data are the values at `0` of a constant family over the real line.
  exact tendsto_const_nhds.sub <|
    hσ.tendsto_setIntegral_hamiltonianCurvature_of_eq_smul_endAngularForm (I' := 𝓘(ℝ))
      (K := fun _ : ℝ ↦ K) (H := fun _ ↦ H) (A := {0}) (p := fun _ ↦ 0) (p₀ := 0)
      (fun p z hz x w ↦ ((hK z hz x w).of_le (by simp)).comp ((p, z), x)
        (contMDiff_fst.snd.prodMk contMDiff_snd).contMDiffAt) (fun _ _ ↦ hKH) (fun _ _ ↦ hH)
      (fun _ _ q ↦ (hHs q).of_le (by simp)) (fun _ ↦ rfl) rfl tendsto_const_nhds
      (fun k ↦ (hv k).contMDiffOn_one.continuousOn)
      (ae_restrict_of_forall_mem isOpen_thricePuncturedSphereReal.measurableSet hlim)

/-- **Floer pairs of pants with the same class near `u` are uniformly near `u`.** Let `σ` be a
closed nondegenerate two-form on a closed manifold `M`, whose integral over spheres is `a` of their
Hurewicz classes. Let `K` and `J` be smooth Floer data on the pair of pants, equal beyond the height
`T₀` on every end `q` to `H_q(t) dt` and `J_q(t)`, with `J` tamed by `σ` and nondegenerate
one-periodic orbits of the `H_q`. Let `u` be a Floer pair of pants with contractible orbits `x_q`,
and `f` its restriction to `S`. For every neighbourhood `D` of the diagonal of `M`, all Floer pairs
of pants `v` with the orbits `x_q` and the class of `u` whose restriction is near `f` in `C(S, M)`,
that is, locally uniformly on `S`, satisfy `(u z, v z) ∈ D` for all `z ∈ S`. -/
theorem IsFloerPairOfPants.eventually_nhds_forall_mem
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hσ : σ.IsNondegenerate) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hσ.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (κ : ∀ q, OrbitCapClass a c (x q)) {D : Set (M × M)} (hDo : IsOpen D)
    (hdiag : ∀ y, (y, y) ∈ D) {f : C(thricePuncturedSphereReal, M)} (hf : ∀ z, f z = u z) :
    ∀ᶠ g in 𝓝 f, ∀ (v : ℝ × ℝ → M)
      (hv : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) v),
      hv.productClass κ = hu.productClass κ → (∀ z : thricePuncturedSphereReal, g z = v z) →
        ∀ z ∈ thricePuncturedSphereReal, (u z, v z) ∈ D := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have h := isOpen_thricePuncturedSphereReal.eventually_nhds_of_forall_seq
    (P := fun v ↦ ∃ hv : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) v,
      hv.productClass κ = hu.productClass κ)
    (Q := fun v ↦ ∀ z ∈ thricePuncturedSphereReal, (u z, v z) ∈ D) (fun v hv hlim ↦
      eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity hσ hK hKH hH hHs hJ hJt hJe
        (fun k ↦ (hv k).1) hu hlim (tendsto_setIntegral_floerEnergyDensity_of_productClass_eq hσ ha
          hK hKH hH hHs hJ hJt hJe κ (fun k ↦ (hv k).1) hu (fun k ↦ (hv k).2) fun z hz ↦
            (hlim z hz).comp (tendsto_id.prodMk tendsto_const_nhds)) hnd hDo hdiag) hf
  exact h.mono fun g hg v hv hvu ↦ hg v ⟨hv, hvu⟩

end TauCeti.SmoothTwoForm
