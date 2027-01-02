/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Isolation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Count.Finite
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.SmoothEmbedding.GraphNeighborhood
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Existence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Height
import all TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Carrier
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Carrier
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.Solution
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.Baire.Lindelof
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.SecondCountable
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Generic regularity of Floer pairs of pants in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold and `(K, J)` smooth Floer data on the pair of pants
`S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and `J_q(t)` far out on every end `q`, with `J` compatible
with `σ` and nondegenerate contractible one-periodic orbits of the `H_q`. This file shows that after
an arbitrarily small smooth perturbation of `K`, supported over a compact subset of `S`, every Floer
pair of pants of index at most `0` with contractible orbits has index `0` and is nondegenerate: its
linearized operator is an isomorphism. In particular there are no Floer pairs of pants of negative
index.

The perturbations are the forms `h(z, e x) ds`, where `e : M → V` is a smooth embedding in a normed
space and `h` is in the separable Banach space `TauCeti.SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C` of
smooth functions supported in a compact set `C ⊆ S × V`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `mem_residual_setOf_forall_hasBijectiveFloerLinearization`: if the interior of `C` contains the
  points `(z, e y)`, `y ∈ M`, for some `z ∈ S`, then the perturbations `h` for which all Floer pairs
  of pants of index at most `0` are nondegenerate of index `0` form a residual set.
* `exists_perturbation_forall_hasBijectiveFloerLinearization`: for every nonempty open `O ⊆ S` there
  are such data which differ from `K` only over a compact subset of `O`.
* `exists_perturbation_forall_finite_rigidFloerPairOfPantsSpace`: in a positively spherically
  monotone manifold, for such data there are finitely many Floer pairs of pants of index `0` with
  given orbits and class, if the Floer trajectories along the ends have nonnegative index and those
  of index `0` have equal ends.

## The proof

* **One solution.** Let `u` be a Floer pair of pants of index at most `0` for the data perturbed by
  `h₀`. By the Sard–Smale theorem in a chart along `u`
  (`exists_isNowhereDense_supportedInCarrier_forall_surjective_jetOperator` in the namespace
  `TauCeti.SmoothTwoForm.IsFloerChart`), for `h` near `h₀` outside a nowhere dense set, the
  linearized operators at all solutions uniformly close to `u` are onto. The index of such a
  solution is the Fredholm index of its linearized operator, so it is nonnegative.
* **Countably many solutions suffice.** Two Floer pairs of pants with the same orbits are close near
  the punctures, so their difference in a Euclidean space containing `M` vanishes at infinity. The
  space of continuous functions vanishing at infinity is separable, so the pairs of a perturbation
  and a solution are covered by countably many of the neighbourhoods of the first step. There are
  finitely many contractible orbits, as they are nondegenerate. So the perturbations with an
  irregular solution form a meagre set.

No compactness of the spaces of solutions is used for the first two results.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (transversality) and Section 8.3 (Hamiltonian
  perturbations).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of pairs of pants.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function MeasureTheory Metric Module Set
  TopologicalSpace AlgebraicTopology HomotopyGroup TauCeti.ConformalSobolev TauCeti.Floer
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Distributions ENNReal Manifold Topology ZeroAtInfty

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

section ZeroAtInfty

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M} {K K' : ℂ → M → ℂ →L[ℝ] ℝ}
  {J J' : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {x : Puncture → ℝ → M} {u v : ℝ × ℝ → M}

/-- Two Floer pairs of pants with the same asymptotic orbits, possibly for different data, are
close near the punctures: in a normed space their difference vanishes at infinity. -/
private theorem IsFloerPairOfPants.exists_zeroAtInfty_eq_sub {V : Type*} [NormedAddCommGroup V]
    (hu : IsFloerPairOfPants σ K J x u) (hv : IsFloerPairOfPants σ K' J' x v) {e : M → V}
    (he : Continuous e) :
    ∃ f : C₀(thricePuncturedSphereReal, V), ∀ z, f z = e (v z) - e (u z) := by
  refine ⟨⟨⟨fun z ↦ e (v z) - e (u z), ?_⟩, ?_⟩, fun _ ↦ rfl⟩
  · exact (he.comp (continuousOn_iff_continuous_domRestrict.1 hv.contMDiffOn_one.continuousOn)).sub
      (he.comp (continuousOn_iff_continuous_domRestrict.1 hu.contMDiffOn_one.continuousOn))
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hq (q : Puncture) : ∃ T, ∀ s > T, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (e (v (positiveEndChart q (s, t))) - e (u (positiveEndChart q (s, t)))) 0 < ε := by
    have h : ∀ᶠ y in atTop ×ˢ 𝓝ˢ (Icc (0 : ℝ) 1),
        dist (e (v (positiveEndChart q y)) - e (u (positiveEndChart q y))) 0 < ε :=
      isCompact_Icc.mem_prod_nhdsSet_of_forall fun t _ ↦ by
        have h := ((he.tendsto _).comp (hv.tendsto q t)).sub ((he.tendsto _).comp (hu.tendsto q t))
        rw [sub_self] at h
        exact h (ball_mem_nhds 0 hε)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h
    obtain ⟨T, hT⟩ := eventually_atTop.1 hP
    exact ⟨T, fun s hs t ht ↦ hPQ (hT s hs.le) (subset_of_mem_nhdsSet hQ ht)⟩
  choose T hT using hq
  obtain ⟨R, hR⟩ := (finite_range T).bddAbove
  refine mem_of_superset (IsCompact.compl_mem_cocompact
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      ((preimage_truncation_subset_thricePuncturedSphereReal R).trans_eq Subtype.range_coe.symm)
      |>.2 (isCompact_preimage_truncation R))) fun z hz ↦ ?_
  obtain h | h := subset_preimage_truncation_union_iUnion_image_positiveEndChart R z.property
  · exact absurd h hz
  · obtain ⟨q, ⟨s, t⟩, ⟨hs, ht⟩, hst⟩ := mem_iUnion.1 h
    have h := hT q s ((hR (mem_range_self q)).trans_lt hs) t (Ico_subset_Icc_self ht)
    rwa [hst] at h

end ZeroAtInfty

/-- **The covering argument.** Let `P h v` be a relation between the points `h` of a
second-countable space `Λ` and the maps `v : S → M` to a compact space embedded by `i` in a
second-countable normed space, such that the differences `i ∘ v - i ∘ u` of related maps vanish at
infinity. If for related `h₀` and `u` the points `h` near `h₀` which are related to a map uniformly
close to `u` form a nowhere dense set, then the points related to some map form a meagre set. -/
private theorem isMeagre_setOf_exists_of_forall_exists_isNowhereDense {Λ M W : Type*}
    [TopologicalSpace Λ] [SecondCountableTopology Λ] [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup W] [SecondCountableTopology W] {i : M → W} (hi : Continuous i)
    (hinj : Injective i) {P : Λ → (ℝ × ℝ → M) → Prop}
    (hP₀ : ∀ ⦃h u h' v⦄, P h u → P h' v →
      ∃ f : C₀(thricePuncturedSphereReal, W), ∀ z, f z = i (v z) - i (u z))
    (hP : ∀ ⦃h₀ u⦄, P h₀ u → ∃ D : Set (M × M), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧
      ∃ N : Set Λ, IsNowhereDense N ∧ ∀ᶠ h in 𝓝 h₀, h ∉ N → ∀ v, P h v →
        ¬∀ z ∈ thricePuncturedSphereReal, (u z, v z) ∈ D) :
    IsMeagre {h | ∃ v, P h v} := by
  obtain h₀ | ⟨h₁, w, hw⟩ := {h | ∃ v, P h v}.eq_empty_or_nonempty
  · exact h₀ ▸ .empty
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  let A : Set (Λ × C₀(thricePuncturedSphereReal, W)) :=
    {q | ∃ v, P q.1 v ∧ ∀ z, q.2 z = i (v z) - i (w z)}
  have hA : IsMeagre (Prod.fst '' (A ∩ A)) := by
    refine (HereditarilyLindelofSpace.isLindelof A).isMeagre_image_inter_of_forall_exists_mem_nhds
      fun ⟨h₀, f₀⟩ ⟨u, hu, hf₀⟩ ↦ ?_
    obtain ⟨D, hDo, hDd, N, hN, hreg⟩ := hP hu
    obtain ⟨m, hm, hmD⟩ := exists_pos_forall_dist_lt_prodMk_mem hi hinj hDo hDd
    refine ⟨_, prod_mem_nhds hreg (ball_mem_nhds f₀ hm), hN.isMeagre.mono ?_⟩
    rintro _ ⟨⟨h, f⟩, ⟨⟨hh, hf⟩, v, hv, hfv⟩, rfl⟩
    by_contra hhN
    refine hh hhN v hv fun z hz ↦ hmD _ _ ?_
    have h := (BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := f₀.toBCF)
      (⟨z, hz⟩ : thricePuncturedSphereReal)).trans_lt hf
    rw [ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.toBCF_apply, hfv, hf₀,
      dist_sub_right, dist_comm] at h
    exact h
  refine hA.mono ?_
  rintro h ⟨v, hv⟩
  obtain ⟨f, hf⟩ := hP₀ hw hv
  exact ⟨(h, f), ⟨⟨v, hv, hf⟩, v, hv, hf⟩, rfl⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : M → V}
  {C : Compacts ((ℝ × ℝ) × V)}

section Data

variable
    (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) (⊤ : ℕ∞) e)
    (hCS : (C : Set ((ℝ × ℝ) × V)) ⊆ thricePuncturedSphereReal ×ˢ univ)
    (hσ : σ.IsSymplectic)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hF : finrank ℝ F = finrank ℝ E)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Compatible (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)

include he hCS hF hK hKH hH hJ hJc hJe

/-- **The solutions near a given one are regular after a generic small perturbation.** Let `u` be a
Floer pair of pants of index at most `0` for the data `K_{h₀} = K + h₀(z, e x) ds`, whose graph
meets the interior of `C`. For `h` near `h₀` outside a nowhere dense set, all Floer pairs of pants
for `K_h` with the same orbits, uniformly close to `u` and of index at most `0`, are nondegenerate
of index `0`. -/
private theorem IsFloerPairOfPants.exists_isNowhereDense_forall_hasBijectiveFloerLinearization
    {h₀ : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C}
    (hu : IsFloerPairOfPants σ (fun w x ↦ K w x + perturbationOfComponents
      (fun z x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h₀ (z, e x)) 0 w x) J
      (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hC : ∃ z ∈ thricePuncturedSphereReal, (z, e (u z)) ∈ interior (C : Set ((ℝ × ℝ) × V)))
    (hx : ∀ q, IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) ((x q).val 0))
    (κ : ∀ q, OrbitCapClass a c (x q)) (hind : hu.index hσ hc hHs κ ≤ 0) :
    ∃ D : Set (M × M), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧
    ∃ N : Set (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C), IsNowhereDense N ∧
      ∀ᶠ h in 𝓝 h₀, h ∉ N →
        let K' := fun w x ↦ K w x + perturbationOfComponents
          (fun z x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x)) 0 w x
        ∀ (v : ℝ × ℝ → M)
          (hv : IsFloerPairOfPants σ K' J (fun q t ↦ (x q).val (q.endSign * t)) v),
          (∀ z ∈ thricePuncturedSphereReal, (u z, v z) ∈ D) → ∀ κ' : ∀ q, OrbitCapClass a c (x q),
          hv.index hσ hc hHs κ' ≤ 0 → hv.index hσ hc hHs κ' = 0 ∧
            HasBijectiveFloerLinearization F σ thricePuncturedSphereReal cylindricalWeight K' J
              v := by
  set f : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C →L[ℝ] 𝓓_{C}((ℝ × ℝ) × V, ℝ) :=
    supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C
  have hKs (h : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) := fun z hz x v ↦
    contMDiffAt_add_perturbationOfComponents_comp he.contMDiff (f h) (hK z hz x v)
  obtain ⟨T₁, hT, hKH₁⟩ := exists_forall_add_perturbationOfComponents_comp_eq hKH hCS e
  have hJe₁ : ∀ q s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x :=
    fun q s t x hs ↦ hJe q s t x (hT.trans hs)
  obtain ⟨Φ, r, hΦ, hfred⟩ := hu.exists_isFloerChart (F := F) hσ hc hF (hKs h₀)
    (hKH₁ (f h₀)) hH hHs hJ hJc hJe₁ hx κ
  obtain ⟨cov, _, htor⟩ := exists_contMDiffCovariantDerivative_isTorsionFree I M
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hpt : (3 : ℝ≥0∞) ≠ ∞ := by norm_num
  obtain ⟨hD, hDind⟩ := hfred cov htor hp.le hpt
  obtain ⟨D, hDo, hDd, N, hN, hreg⟩ :=
    hΦ.exists_isNowhereDense_supportedInCarrier_forall_surjective_jetOperator
      hasBoundedGeometry_cylindricalWeight isHeight_cylindricalHeight
      isConnected_thricePuncturedSphereReal.isPreconnected hσ.isNondegenerate (hKs h₀) hJ
      hu.isComplexLinearMap he hCS hC htor hp hpt ⟨hD, hDind.trans_le hind⟩
  refine ⟨D, hDo, hDd, Homeomorph.subRight h₀ ⁻¹' N, ?_, ?_⟩
  · rw [IsNowhereDense, ← Homeomorph.preimage_closure, ← Homeomorph.preimage_interior, hN,
      preimage_empty]
  have ht : Tendsto (fun h ↦ h - h₀) (𝓝 h₀) (𝓝 0) := by
    simpa using (continuous_sub_right h₀).tendsto h₀
  filter_upwards [ht.eventually hreg] with h hh hhN K' v hv hvD κ' hκ'
  -- Translate from perturbations `h - h₀` of `K + h₀` to perturbations `h` of `K`.
  have hK' : (fun w x ↦ K w x + perturbationOfComponents (fun z x ↦ f h₀ (z, e x)) 0 w x +
      perturbationOfComponents (fun z x ↦ f (h - h₀) (z, e x)) 0 w x) = K' := by
    ext w x
    simp [K', f]
    ring
  have hh' := hh hhN
  rw [hK'] at hh'
  obtain ⟨Ψ, r', hΨ, hfred'⟩ := hv.exists_isFloerChart (F := F) hσ hc hF (hKs h)
    (hKH₁ (f h)) hH hHs hJ hJc hJe₁ hx κ'
  obtain ⟨hD', hDind'⟩ := hfred' cov htor hp.le hpt
  have hs := hh' v ((hv.contMDiffOn hσ.isNondegenerate (hKs h) hJ).of_le (by simp))
    hv.isComplexLinearMap hvD Ψ r' hΨ cov htor hD'.isClosed_range
  have h0 : hv.index hσ hc hHs κ' = 0 := by
    refine hκ'.antisymm ?_
    exact ((Int.natCast_nonneg _).trans_eq
      (ContinuousLinearMap.index_of_surjective _ hs).symm).trans hDind'.le
  exact ⟨h0, hasBijectiveFloerLinearization_iff.2 ⟨Ψ, r', hΨ, cov, htor, 3, inferInstance,
    by norm_num, hpt, ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _
      hD'.finite_ker hs (hDind'.trans h0)⟩⟩

/-- **Generic regularity of Floer pairs of pants.** Let `(M, σ)` be a closed symplectic manifold and
`F` a complex inner product space of the real dimension of `M`. Let `K` and `J` be smooth Floer data
on the pair of pants `S`, equal beyond the height `T₀` on every end `q` to `H_q(t) dt` for smooth
one-periodic Hamiltonians `H_q` and, in the positive end chart, to `J_q(t)`, with `J` compatible
with `σ`. Suppose that the contractible one-periodic orbits of every `H_q` are nondegenerate. Let
`e : M → V` be a smooth embedding in a normed space and `C ⊆ S × V` a compact set whose interior
contains, for some `z ∈ S`, the points `(z, e y)` for all `y ∈ M`.

For `h` in a residual subset of the separable Banach space of smooth functions supported in `C`,
every Floer pair of pants with contractible orbits for the data `(K + h(z, e x) ds, J)`, of index
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`) at most `0`, has index `0` and is nondegenerate
(`TauCeti.SmoothTwoForm.HasBijectiveFloerLinearization`). By
`TauCeti.frequently_nhds_of_mem_residual_supportedInCarrier` there are such functions arbitrarily
close to any given one in the `C^∞` topology. -/
theorem mem_residual_setOf_forall_hasBijectiveFloerLinearization
    (hC : ∃ z ∈ thricePuncturedSphereReal, ∀ y, (z, e y) ∈ interior (C : Set ((ℝ × ℝ) × V)))
    (hnd : ∀ q, ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0)) :
    {h : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C |
      let K' := fun w x ↦ K w x + perturbationOfComponents
        (fun z x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x)) 0 w x
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (v : ℝ × ℝ → M)
        (hv : IsFloerPairOfPants σ K' J (fun q t ↦ (x q).val (q.endSign * t)) v)
        (κ : ∀ q, OrbitCapClass a c (x q)), hv.index hσ hc hHs κ ≤ 0 →
          hv.index hσ hc hHs κ = 0 ∧
            HasBijectiveFloerLinearization F σ thricePuncturedSphereReal cylindricalWeight K' J
              v} ∈ residual (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) := by
  have (q : Puncture) :
      Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) :=
    hσ.isNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField
      ((hHs q).of_le (by simp)) (hnd q)
  obtain ⟨n, i, -, hi, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have : SecondCountableTopology (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :=
    UniformSpace.secondCountable_of_separable _
  refine mem_of_superset (isMeagre_iUnion fun x :
    ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1 ↦
      isMeagre_setOf_exists_of_forall_exists_isNowhereDense hi.continuous hi.injective
        (P := fun h v ↦
          let K' := fun w x ↦ K w x + perturbationOfComponents
            (fun z x ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, e x)) 0 w x
          ∃ (hv : IsFloerPairOfPants σ K' J (fun q t ↦ (x q).val (q.endSign * t)) v)
            (κ : ∀ q, OrbitCapClass a c (x q)), hv.index hσ hc hHs κ ≤ 0 ∧
              ¬(hv.index hσ hc hHs κ = 0 ∧ HasBijectiveFloerLinearization F σ
                thricePuncturedSphereReal cylindricalWeight K' J v))
        (fun h u h' v hu hv ↦ hu.1.exists_zeroAtInfty_eq_sub hv.1 hi.continuous)
        fun h₀ u ⟨hu, κ, hκ, _⟩ ↦ ?_) fun h hh x v hv κ hκ ↦ ?_
  · obtain ⟨z, hz, hzC⟩ := hC
    obtain ⟨D, hDo, hDd, N, hN, hreg⟩ :=
      hu.exists_isNowhereDense_forall_hasBijectiveFloerLinearization he hCS hσ hc hF hK hKH hH hHs
        hJ hJc hJe ⟨z, hz, hzC _⟩ (fun q ↦ hnd q _ (x q).property) κ hκ
    exact ⟨D, hDo, hDd, N, hN, hreg.mono fun h hh hhN v ⟨hv, κ', hκ', hvn⟩ hvD ↦
      hvn (hh hhN v hv hvD κ' hκ')⟩
  · by_contra hn
    exact hh (mem_iUnion.2 ⟨x, v, hv, κ, hκ, hn⟩)

omit he hCS in
/-- **Existence of regular data for Floer pairs of pants.** Let `(M, σ)` be a closed symplectic
manifold and `F` a complex inner product space of the real dimension of `M`. Let `K` and `J` be
smooth Floer data on the pair of pants `S`, equal on every end `q` to `H_q(t) dt` and `J_q(t)`
beyond the height `T₀`, with `J` compatible with `σ` and nondegenerate contractible one-periodic
orbits of the `H_q`. For every nonempty open set `O ⊆ S` there are smooth data `K'`, equal to `K`
outside a compact subset of `O` and to `H_q(t) dt` beyond some height `T₁ ≥ T₀` on the ends, such
that every Floer pair of pants for `(K', J)` with contractible orbits and index at most `0` has
index `0` and is nondegenerate (`TauCeti.SmoothTwoForm.HasBijectiveFloerLinearization`). -/
theorem exists_perturbation_forall_hasBijectiveFloerLinearization
    (hnd : ∀ q, ∀ y ∈ contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal) :
    ∃ K' : ℂ → M → ℂ →L[ℝ] ℝ,
      (∃ A ⊆ O, IsCompact A ∧ ∀ z ∉ A, K' (equivRealProdCLM.symm z) = K (equivRealProdCLM.symm z)) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
        ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
          (uncurry fun z x ↦ K' (equivRealProdCLM.symm z) x v) (z, x)) ∧
      (∃ T₁ ≥ T₀, ∀ q w y, T₁ ≤ q.endSign * (q.endCoord w).re →
        K' w y = H q (q.endCoord w).im y • q.endAngularForm w) ∧
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (v : ℝ × ℝ → M)
        (hv : IsFloerPairOfPants σ K' J (fun q t ↦ (x q).val (q.endSign * t)) v)
        (κ : ∀ q, OrbitCapClass a c (x q)), hv.index hσ hc hHs κ ≤ 0 →
          hv.index hσ hc hHs κ = 0 ∧
            HasBijectiveFloerLinearization F σ thricePuncturedSphereReal cylindricalWeight K' J
              v := by
  obtain ⟨n, e, C, he, hCO, z, hz, hC⟩ :=
    exists_isSmoothEmbedding_compacts_forall_mem_interior I M hO hOne
  have hCS := hCO.trans (prod_mono_left hOS)
  obtain ⟨h, hh⟩ := (dense_of_mem_residual <|
    mem_residual_setOf_forall_hasBijectiveFloerLinearization he hCS hσ hc hF hK hKH hH hHs hJ hJc
      hJe ⟨z, hOS hz, hC⟩ hnd).nonempty
  obtain ⟨T₁, hT, hT₁⟩ := exists_forall_add_perturbationOfComponents_comp_eq hKH hCS e
  refine ⟨_, ⟨Prod.fst '' C, image_subset_iff.2 fun _ h ↦ (hCO h).1,
    C.isCompact.image continuous_fst, fun z hz ↦ ?_⟩, fun z hz x v ↦
    contMDiffAt_add_perturbationOfComponents_comp he.contMDiff _ (hK z hz x v), ⟨T₁, hT, hT₁ _⟩, hh⟩
  ext x v
  have h0 : supportedInCarrierMap _ ℝ ⊤ C h (z, e x) = 0 :=
    (supportedInCarrierMap _ ℝ ⊤ C h).zero_on_compl fun h ↦ hz ⟨(z, e x), h, rfl⟩
  simp [h0]

end Data

/-- **Finiteness of the rigid Floer pairs of pants for generic data in a monotone manifold.** Let
`(M, σ)` be a closed symplectic manifold which is positively spherically monotone, `σ = τ c₁` on
spherical classes with `τ > 0`. Let `K` and `J` be smooth Floer data on the pair of pants `S`, equal
on every end `q` to `H_q(t) dt` and `J_q(t)` beyond the height `T₀`, with `J` compatible with `σ`
and nondegenerate one-periodic orbits of the `H_q`. Suppose that the Floer trajectories along the
ends have nonnegative index, and that those of index `0` have equal ends. For every nonempty open
set `O ⊆ S` there are smooth data `K'`, equal to `K` outside a compact subset of `O` and to
`H_q(t) dt` beyond some height `T₁ ≥ T₀` on the ends, such that for all contractible orbits `x_q`
and every class `A` there are finitely many Floer pairs of pants of index `0` for `(K', J)` with
these orbits and this class. -/
theorem exists_perturbation_forall_finite_rigidFloerPairOfPantsSpace
    {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0} {τ : ℝ} (hσ : σ.IsSymplectic)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w y = H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Compatible (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hτ : 0 < τ) (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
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
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal) :
    ∃ K' : ℂ → M → ℂ →L[ℝ] ℝ,
      (∃ A ⊆ O, IsCompact A ∧ ∀ z ∉ A, K' (equivRealProdCLM.symm z) = K (equivRealProdCLM.symm z)) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
        ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
          (uncurry fun z x ↦ K' (equivRealProdCLM.symm z) x v) (z, x)) ∧
      (∃ T₁ ≥ T₀, ∀ q w y, T₁ ≤ q.endSign * (q.endCoord w).re →
        K' w y = H q (q.endCoord w).im y • q.endAngularForm w) ∧
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (A : SphericalPeriodGroup a c),
        (rigidFloerPairOfPantsSpace hσ hc hHs K' J κ A).Finite := by
  obtain hM | ⟨⟨m⟩⟩ := isEmpty_or_nonempty M
  · exact ⟨K, ⟨∅, empty_subset _, isCompact_empty, fun _ _ ↦ rfl⟩, hK, ⟨T₀, le_rfl, hKH⟩,
      fun x ↦ isEmptyElim ((x zero).val 0)⟩
  obtain ⟨K', hKA, hK', ⟨T₁, hT, hK'H⟩, hreg⟩ :=
    exists_perturbation_forall_hasBijectiveFloerLinearization
      (F := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hσ hc
      ((finrank_real_of_complex _).trans (hσ.isNondegenerate.two_mul_finrank_euclideanSpace m).symm)
      hK hKH hH hHs hJ hJc hJe
      (fun q y hy ↦ hnd q y (contractiblePeriodicSolutions_subset hy)) hO hOne hOS
  refine ⟨K', hKA, hK', ⟨T₁, hT, hK'H⟩, fun x κ A ↦ ?_⟩
  exact finite_rigidFloerPairOfPantsSpace_of_forall_hasBijectiveFloerLinearization hσ ha hc hK' hK'H
    hH hHs hJ (fun z hz x ↦ (hJc z hz x).tames) (fun q s t x hs ↦ hJe q s t x (hT.trans hs)) hnd κ A
    (fun u hu hu₀ _ ↦ (hreg x u hu κ hu₀.le).2) hτ hmon
    (fun y v hv κ ↦ (le_total _ _).elim (fun h ↦ (hreg y v hv κ h).1.ge) id) hind hind_eq

end TauCeti.SmoothTwoForm
