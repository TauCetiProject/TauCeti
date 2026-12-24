/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Cokernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.Regularity

/-!
# The equivariant index on smooth sections

Let `P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential operator of order
`m ≥ 0` between Hermitian bundles over a compact manifold `M`, for a group `G` acting on `M`
preserving a smooth positive density `μ`, and on `E` and `F` by fibrewise linear isometries. Its
equivariant index `TauCeti.sectionChartSobolevEquivariantIndex` is defined through the realization
of `P` in `L²`, with domain the Sobolev space `H^m(M; E)`. This takes the density `μ`, the Hermitian
metrics, the order `m`, and the charts, trivializations and cutoffs defining the Sobolev norms.

This file shows that the equivariant index is the class `[ker P] - [coker P]` of the kernel and
the cokernel of `P` **on smooth sections**, and so depends on none of these choices.

* **Elliptic regularity.** If the realization of `P` sends `f ∈ H^m(M; E)` to the class of a smooth
  section, then `f` is the class of a smooth section
  (`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_toLp`).
  Smooth sections are dense in `L²(F, μ)`, so the kernel and the cokernel of the realization are
  those of `P : Γ(E) → Γ(F)`, compatibly with the actions of `G`.
* **The smooth kernel and cokernel.** The spaces `ker P ⊆ Γ(E)` and `Γ(F) ⧸ P Γ(E)` are
  finite-dimensional continuous representations of `G`
  (`TauCeti.IsSectionClassicalElliptic.exists_linearEquiv_ker_coker`). If they are equivariantly
  identified with continuous representations `σ` and `σ'`, then `ind_G P = [σ] - [σ']`
  (`TauCeti.sectionChartSobolevEquivariantIndex_eq_sub_of_linearEquiv`).
* **Independence of the choices.** The equivariant index is the same for any two choices of
  invariant smooth positive density, charts, trivializations, cutoffs and order
  (`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_hasSmoothPositiveDensity`). More generally
  two operators over possibly different manifolds, conjugate through equivariant linear isomorphisms
  of the spaces of smooth sections, have the same equivariant index
  (`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_linearEquiv`). With two copies of the same
  bundles carrying different invariant Hermitian metrics, this is the independence of the metrics;
  with bundles over diffeomorphic manifolds, it is the invariance under equivariant diffeomorphisms.
* **Formal adjoints.** If the metrics are smooth and `Q : Γ(F) → Γ(E)` is a formal adjoint of `P`,
  then `Γ(F) = P Γ(E) ⊕ ker Q` as representations, so that `ind_G P = [ker P] - [ker Q]` with both
  kernels in smooth sections
  (`TauCeti.sectionChartSobolevEquivariantIndex_eq_sub_ker_of_forall_integral_inner_eq`), and
  `ind_G Q = -ind_G P` when `Q` is elliptic of order `m` as well
  (`TauCeti.sectionChartSobolevEquivariantIndex_eq_neg_of_forall_integral_inner_eq`).

As elsewhere, the action of `g` on a smooth section `u` is not given as a map: a smooth section `v`
is `u` moved by `g` when `v y = Φ g y (u (g⁻¹ • y))` for all `y`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the index of an elliptic operator on smooth sections, with the cokernel
  as the kernel of the adjoint, and its values in `R(G)`).
-/

public section

noncomputable section

open Bundle ContRepresentation MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

universe uM uE uF

variable {n : ℕ} {M : Type uM} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type uE} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type uF} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ} (hm : 0 ≤ m)

/-! ### Elliptic regularity for smooth right-hand sides -/

/-- **Elliptic regularity in `L²` for smooth right-hand sides.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m ≥ 0`. If the
realization of `P` in `L²`, with domain `H^m(M; E)`, sends `f` to the class of a smooth section of
`F`, then `f` is the class of a smooth section of `E`. -/
theorem IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    {f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).domain}
    {h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hf : sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm f = ContMDiffSection.toLp 2 μ h) :
    ∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ u = f :=
  (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ hρψ
    _).2 fun s hs ↦ range_sectionChartSobolevToLpSection_subset he ψ t ρ hρ b hμ hψ hρψ hs
      (le_add_of_nonneg_right hm)
      ((hPe.sectionChartSobolevRealization_apply_mem_range_iff hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
        b' hφ hχφ hm hP hs f).1 ⟨toSectionChartSobolevSpace he' φ t' χ hχ b' s h, by
          rw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace, hf]⟩)

/-! ### The kernel and the cokernel on smooth sections -/

variable {G : Type*} [Group G] [MulAction G M] (Φ : IsometricBundleAction ℂ V E G)
  (Ψ : IsometricBundleAction ℂ W F G) (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
include hμ in
/-- If a smooth section `u` moved by `g` is smooth, then the class of a smooth section `v` is the
class of `u` moved by `g` exactly when `v` is `u` moved by `g`. -/
private theorem toLp_eq_lpSectionRepresentation_toLp_iff {g : G}
    {u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, w y = Φ g y (u (g⁻¹ • y))) :
    ContMDiffSection.toLp 2 μ v =
        Φ.lpSectionRepresentation hμG 2 g (ContMDiffSection.toLp 2 μ u) ↔
      ∀ y, v y = Φ g y (u (g⁻¹ • y)) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  refine ⟨fun h ↦ ?_, fun h ↦ (Φ.lpSectionRepresentation_apply_toLp hμG h).symm⟩
  obtain ⟨w, hw⟩ := hu
  rw [Φ.lpSectionRepresentation_apply_toLp hμG hw] at h
  rwa [ContMDiffSection.toLp_injective 2 μ h]

variable [TopologicalSpace G]

/-- The equivariant index of `P` is that of an equivariant Fredholm operator `T` into `L²(F, μ)`
which is a regular realization of `P`: smooth sections of `E` embed into the source of `T`
compatibly with the actions of `G`, `T` restricts to `P` on them, and they contain every solution
of `T x = h` with `h` smooth. -/
private theorem exists_equivariantIndex_eq_and_regular
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) :
    ∃ (τ : ContRepresentation ℂ G (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
        hχ b' hφ hχφ P hm).graphSpace)
      (hτ : ∀ x, Continuous fun g ↦ τ g x) (T : τ →ⁱL Ψ.lpSectionRepresentation hμG 2)
      (hT : T.toContinuousLinearMap.IsFredholm)
      (i : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
          hm).graphSpace),
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
        hP hPe hΦ hPG hcE hcF =
        T.equivariantIndex hT hτ hcF ∧
      (∀ u, T (i u) = ContMDiffSection.toLp 2 μ (P u)) ∧ Function.Injective i ∧
      (∀ x (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
        T x = ContMDiffSection.toLp 2 μ h → ∃ u, i u = x) ∧
      ∀ g u v, i v = τ g (i u) ↔ ∀ y, v y = Φ g y (u (g⁻¹ • y)) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hR := hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hP hΦ hPG
  have hT : (LinearPMap.graphSndIntertwiningMap hR).toContinuousLinearMap.IsFredholm := by
    rw [LinearPMap.toContinuousLinearMap_graphSndIntertwiningMap]
    exact hPe.isFredholm_graphSnd_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
      hχ b' hφ hχφ hm hP
  set R := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
  let i : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] R.graphSpace :=
    R.toGraphSpace.toLinearMap ∘ₗ (ContMDiffSection.toLp 2 μ).codRestrict R.domain
      (toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
        hχφ P hm)
  have hi (u) : R.graphFst (i u) = ContMDiffSection.toLp 2 μ u := R.graphFst_toGraphSpace _
  have hsnd (z) : LinearPMap.graphSndIntertwiningMap hR z = R.graphSnd z :=
    (LinearPMap.graphSndIntertwiningMap_apply hR z).trans (R.graphSnd_apply z).symm
  refine ⟨_, LinearPMap.continuous_graphSpaceRepresentation_apply hR hcE hcF,
    LinearPMap.graphSndIntertwiningMap hR, hT, i,
    sectionChartSobolevEquivariantIndex_def hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
      hμG hP hPe hΦ hPG hcE hcF hR hT,
    fun u ↦ ((hsnd _).trans (R.graphSnd_toGraphSpace _)).trans
      (sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm hP
        u),
    fun u v huv ↦ ContMDiffSection.toLp_injective 2 μ (by rw [← hi, huv, hi]),
    fun x h hx ↦ ?_, fun g u v ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hPe.exists_toLp_eq_of_sectionChartSobolevRealization_eq_toLp hμ he ψ t ρ hρ b
      hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hP
      ((R.graphSnd_apply_eq_apply_toGraphSpace_symm x).symm.trans ((hsnd x).symm.trans hx))
    exact ⟨u, R.toGraphSpace.eq_symm_apply.1 (Subtype.ext hu)⟩
  · rw [← toLp_eq_lpSectionRepresentation_toLp_iff hμ Φ hμG (hΦ g u), ← hi, ← hi,
      ← LinearPMap.graphFst_graphSpaceRepresentation_apply hR, R.graphFst_injective.eq_iff]

include hμ hm in
/-- **The kernel and the cokernel on smooth sections are continuous representations.** Let a
topological group `G` act on a compact manifold, preserving `μ`, and on the bundles `E` and `F` by
fibrewise linear isometries, with strongly continuous representations on `L²(E, μ)` and `L²(F, μ)`,
the action on `E` mapping smooth sections to smooth sections. For an equivariant elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m ≥ 0`, the kernel `ker P ⊆ Γ(E)` and the
cokernel `Γ(F) ⧸ P Γ(E)` on smooth sections are equivariantly isomorphic to finite-dimensional
continuous representations of `G`. -/
theorem IsSectionClassicalElliptic.exists_linearEquiv_ker_coker
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) :
    (∃ (K : Type max uM uE uF) (_ : NormedAddCommGroup K) (_ : NormedSpace ℂ K)
      (_ : FiniteDimensional ℂ K) (σ : ContRepresentation ℂ G K) (_ : Continuous σ)
      (eK : LinearMap.ker P ≃ₗ[ℂ] K), ∀ (g : G) (u v : LinearMap.ker P),
        (∀ y, v.val y = Φ g y (u.val (g⁻¹ • y))) → eK v = σ g (eK u)) ∧
    ∃ (C : Type max uM uF) (_ : NormedAddCommGroup C) (_ : NormedSpace ℂ C)
      (_ : FiniteDimensional ℂ C) (σ' : ContRepresentation ℂ G C) (_ : Continuous σ')
      (eC : (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) ≃ₗ[ℂ] C),
      ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
        (∀ y, v y = Ψ g y (u (g⁻¹ • y))) →
          eC (Submodule.Quotient.mk v) = σ' g (eC (Submodule.Quotient.mk u)) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  obtain ⟨_, c, ψ, ρ, hψ, hρ, hρψ⟩ := exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff
    (EM := CoordinateSpace n) (M := M) (F := V) (V := E)
  obtain ⟨_, c', φ, χ, hφ, hχ, hχφ⟩ := exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff
    (EM := CoordinateSpace n) (M := M) (F := W) (V := F)
  obtain ⟨τ, hτ, T, hT, i, -, hcomm, hi, hreg, hact⟩ :=
    exists_equivariantIndex_eq_and_regular hμ (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ
      (fun i ↦ trivializationAt V E (c i)) ρ hρ (Module.finBasis ℂ V) hψ hρψ
      (fun j ↦ IsManifold.chart_mem_maximalAtlas (c' j)) φ (fun j ↦ trivializationAt W F (c' j)) χ
      hχ (Module.finBasis ℂ W) hφ hχφ hm Φ Ψ hμG hP hPe hΦ hPG hcE hcF
  obtain ⟨⟨K, _, _, _, σ, hσ, eK, heK⟩, C, _, _, _, σ', hσ', eC, heC⟩ :=
    T.exists_linearEquiv_ker_coker_of_regularity hT hτ hcF hcomm hi
      (ContMDiffSection.toLp_injective 2 μ)
      (ContMDiffSection.denseRange_toLp 2 μ ENNReal.ofNat_ne_top) hreg
  exact ⟨⟨K, _, _, ‹_›, σ, hσ, eK, fun g u v h ↦ heK g u v ((hact g u v).2 h)⟩,
    C, _, _, ‹_›, σ', hσ', eC, fun g u v h ↦ heC g u v
      (Ψ.lpSectionRepresentation_apply_toLp hμG h).symm⟩

/-- **The equivariant index is `[ker P] - [coker P]` on smooth sections.** Let a topological group
`G` act on a compact manifold, preserving `μ`, and on the bundles `E` and `F` by fibrewise linear
isometries which preserve smooth sections, with strongly continuous representations on `L²(E, μ)`
and `L²(F, μ)`. Let `P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential
operator of order `m ≥ 0`. If the kernel `ker P ⊆ Γ(E)` and the cokernel `Γ(F) ⧸ P Γ(E)` of `P` on
smooth sections are equivariantly identified with finite-dimensional continuous representations `σ`
and `σ'`, the equivariant index of `P` is `[σ] - [σ']`. -/
theorem sectionChartSobolevEquivariantIndex_eq_sub_of_linearEquiv
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hΨ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯, ∀ y, v y = Ψ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
    {K C : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
    (σ : ContRepresentation ℂ G K) (σ' : ContRepresentation ℂ G C) (hσ : Continuous σ)
    (hσ' : Continuous σ') (eK : LinearMap.ker P ≃ₗ[ℂ] K)
    (heK : ∀ (g : G) (u v : LinearMap.ker P),
      (∀ y, v.val y = Φ g y (u.val (g⁻¹ • y))) → eK v = σ g (eK u))
    (eC : (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) ≃ₗ[ℂ] C)
    (heC : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ y, v y = Ψ g y (u (g⁻¹ • y))) →
        eC (Submodule.Quotient.mk v) = σ' g (eC (Submodule.Quotient.mk u))) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
        hP hPe hΦ hPG hcE hcF =
      SplitK0.of (ContFDRep.ofContRepresentation σ hσ) -
        SplitK0.of (ContFDRep.ofContRepresentation σ' hσ') := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  obtain ⟨τ, hτ, T, hT, i, hind, hcomm, hi, hreg, hact⟩ :=
    exists_equivariantIndex_eq_and_regular hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
      hμG hP hPe hΦ hPG hcE hcF
  rw [hind]
  exact T.equivariantIndex_eq_sub_of_regularity hT hτ hcF hcomm hi
    (ContMDiffSection.toLp_injective 2 μ)
    (ContMDiffSection.denseRange_toLp 2 μ ENNReal.ofNat_ne_top) hreg
    (fun g u ↦ (hΨ g u).imp fun _ hv ↦ (Ψ.lpSectionRepresentation_apply_toLp hμG hv).symm)
    σ σ' hσ hσ' eK (fun g u v h ↦ heK g u v ((hact g u v).1 h)) eC
    fun g u v h ↦ heC g u v
      ((toLp_eq_lpSectionRepresentation_toLp_iff hμ Ψ hμG (hΨ g u)).1 h)

/-! ### Independence of the choices -/

section Independence

variable {n₂ : ℕ} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] [CompactSpace M₂]
  [SecondCountableTopology M₂] [MeasurableSpace M₂] [BorelSpace M₂] {μ₂ : Measure M₂}
  [IsFiniteMeasure μ₂] (hμ₂ : HasSmoothPositiveDensity (CoordinateSpace n₂) μ₂)
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : M₂ → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  [ContinuousFiberNorm V₂ E₂]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : M₂ → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, NormedAddCommGroup (F₂ x)]
  [∀ x, InnerProductSpace ℂ (F₂ x)] [FiberBundle W₂ F₂] [VectorBundle ℝ W₂ F₂]
  [VectorBundle ℂ W₂ F₂] [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)]
  [ContinuousFiberNorm W₂ F₂]
  {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
  {e₂ : ι₂ → OpenPartialHomeomorph M₂ (CoordinateSpace n₂)}
  (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂)
  (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ))
  (t₂ : ι₂ → Trivialization V₂ (π V₂ E₂)) [∀ i, MemTrivializationAtlas (t₂ i)]
  (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), M₂; ℝ⟯) (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet)
  (b₂ : Module.Basis κ₂ ℂ V₂)
  (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
  (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)
  {ι₂' κ₂' : Type*} [Fintype ι₂'] [Fintype κ₂']
  {e₂' : ι₂' → OpenPartialHomeomorph M₂ (CoordinateSpace n₂)}
  (he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂)
  (φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ))
  (t₂' : ι₂' → Trivialization W₂ (π W₂ F₂)) [∀ j, MemTrivializationAtlas (t₂' j)]
  (χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), M₂; ℝ⟯) (hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet)
  (b₂' : Module.Basis κ₂' ℂ W₂)
  (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
  (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1)
  {P₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
  {m₂ : ℝ} (hm₂ : 0 ≤ m₂)
  [MulAction G M₂] (Φ₂ : IsometricBundleAction ℂ V₂ E₂ G)
  (Ψ₂ : IsometricBundleAction ℂ W₂ F₂ G) (hμG₂ : ∀ g : G, MeasurePreserving (g • ·) μ₂ μ₂)

/-- **The equivariant index depends only on the operator on smooth sections.** Let `P : Γ(E) → Γ(F)`
and `P₂ : Γ(E₂) → Γ(F₂)` be equivariant elliptic classical pseudodifferential operators of orders
`m, m₂ ≥ 0` over compact manifolds `M` and `M₂` on which `G` acts, with invariant smooth positive
densities and Hermitian metrics. If `S : Γ(E) ≃ Γ(E₂)` and `R : Γ(F) ≃ Γ(F₂)` are equivariant linear
isomorphisms with `P₂ S = R P`, then `P` and `P₂` have the same equivariant index. No continuity of
`S` or `R` is needed.

If `E₂` and `F₂` are copies of `E` and `F` with other invariant Hermitian metrics, this says that
the equivariant index does not depend on the metrics. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_linearEquiv
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hΨ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯, ∀ y, v y = Ψ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
    (hP₂ : P₂ ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hPe₂ : IsSectionClassicalElliptic m₂ P₂)
    (hΦ₂ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯, ∀ y, v y = Φ₂ g y (u (g⁻¹ • y)))
    (hPG₂ : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      (∀ y, v y = Φ₂ g y (u (g⁻¹ • y))) → ∀ y, P₂ v y = Ψ₂ g y (P₂ u (g⁻¹ • y)))
    (hcE₂ : ∀ f, Continuous fun g ↦ Φ₂.lpSectionRepresentation hμG₂ 2 g f)
    (hcF₂ : ∀ f, Continuous fun g ↦ Ψ₂.lpSectionRepresentation hμG₂ 2 g f)
    (S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
    (R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ≃ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯)
    (hPS : ∀ u, P₂ (S u) = R (P u))
    (hS : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, S v y = Φ₂ g y (S u (g⁻¹ • y)))
    (hR : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ y, v y = Ψ g y (u (g⁻¹ • y))) → ∀ y, R v y = Ψ₂ g y (R u (g⁻¹ • y))) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
        hP hPe hΦ hPG hcE hcF =
      sectionChartSobolevEquivariantIndex hμ₂ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂'
        hφ₂ hχφ₂ hm₂ Φ₂ Ψ₂ hμG₂ hP₂ hPe₂ hΦ₂ hPG₂ hcE₂ hcF₂ := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := hμ₂.isPositiveDensityMeasure.isOpenPosMeasure
  obtain ⟨τ, hτ, T, hT, i, hind, hcomm, hi, hreg, hact⟩ :=
    exists_equivariantIndex_eq_and_regular hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
      hμG hP hPe hΦ hPG hcE hcF
  obtain ⟨τ₂, hτ₂, T₂, hT₂, i₂, hind₂, hcomm₂, hi₂, hreg₂, hact₂⟩ :=
    exists_equivariantIndex_eq_and_regular hμ₂ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂'
      hφ₂ hχφ₂ hm₂ Φ₂ Ψ₂ hμG₂ hP₂ hPe₂ hΦ₂ hPG₂ hcE₂ hcF₂
  rw [hind, hind₂]
  -- Through `S` and `R`, the realization of `P₂` is also a regular realization of `P`.
  refine T.equivariantIndex_eq_of_regularity hT hτ hcF T₂ hT₂ hτ₂ hcF₂ (P := P) (i := i)
    (j := ContMDiffSection.toLp 2 μ) (i' := i₂ ∘ₗ S.toLinearMap)
    (j' := ContMDiffSection.toLp 2 μ₂ ∘ₗ R.toLinearMap) hcomm hi
    (ContMDiffSection.toLp_injective 2 μ)
    (ContMDiffSection.denseRange_toLp 2 μ ENNReal.ofNat_ne_top) hreg
    (fun u ↦ (hcomm₂ (S u)).trans (congrArg _ (hPS u))) (hi₂.comp S.injective)
    ((ContMDiffSection.toLp_injective 2 μ₂).comp R.injective)
    (by simpa only [DenseRange, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      R.surjective.range_comp] using ContMDiffSection.denseRange_toLp 2 μ₂ ENNReal.ofNat_ne_top)
    (fun x h hx ↦ ?_)
    (fun g u ↦ (hΨ g u).imp fun _ hv ↦ (Ψ.lpSectionRepresentation_apply_toLp hμG hv).symm)
    (fun g u v h ↦ (hact₂ g _ _).2 (hS g u v ((hact g u v).1 h)))
    fun g u v h ↦ (Ψ₂.lpSectionRepresentation_apply_toLp hμG₂ (hR g u v
      ((toLp_eq_lpSectionRepresentation_toLp_iff hμ Ψ hμG (hΨ g u)).1 h))).symm
  obtain ⟨u, rfl⟩ := hreg₂ x _ hx
  exact ⟨S.symm u, congrArg i₂ (S.apply_symm_apply u)⟩

end Independence

/-- **The equivariant index does not depend on the density, the charts or the order.** Let
`P : Γ(E) → Γ(F)` be an equivariant operator between Hermitian bundles over a compact manifold. The
equivariant index of `P` is the same computed with any two invariant finite measures `μ` and `ν`
having smooth positive densities, any two choices of charts, trivializations and cutoffs for `E`
and for `F`, and any two orders `m, m₂ ≥ 0` at which `P` is an elliptic classical pseudodifferential
operator. For a change of the Hermitian metrics, see
`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_linearEquiv`. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_hasSmoothPositiveDensity
    {ν : Measure M} [IsFiniteMeasure ν] (hν : HasSmoothPositiveDensity (CoordinateSpace n) ν)
    {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
    {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ))
    (t₂ : ι₂ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t₂ i)]
    (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet)
    (b₂ : Module.Basis κ₂ ℂ V)
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)
    {ι₂' κ₂' : Type*} [Fintype ι₂'] [Fintype κ₂']
    {e₂' : ι₂' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ))
    (t₂' : ι₂' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t₂' j)]
    (χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet)
    (b₂' : Module.Basis κ₂' ℂ W)
    (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1)
    {m₂ : ℝ} (hm₂ : 0 ≤ m₂) (hνG : ∀ g : G, MeasurePreserving (g • ·) ν ν)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hΨ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯, ∀ y, v y = Ψ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
    (hP₂ : P ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hPe₂ : IsSectionClassicalElliptic m₂ P)
    (hcE₂ : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hνG 2 g f)
    (hcF₂ : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hνG 2 g f) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
        hP hPe hΦ hPG hcE hcF =
      sectionChartSobolevEquivariantIndex hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂
        hχφ₂ hm₂ Φ Ψ hνG hP₂ hPe₂ hΦ hPG hcE₂ hcF₂ :=
  sectionChartSobolevEquivariantIndex_eq_of_linearEquiv hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
    hχφ hm Φ Ψ hμG hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ Φ Ψ hνG
    hP hPe hΦ hΨ hPG hcE hcF hP₂ hPe₂ hΦ hPG hcE₂ hcF₂ (.refl ℂ _) (.refl ℂ _) (fun _ ↦ rfl)
    (fun _ _ _ h ↦ h) fun _ _ _ h ↦ h

/-! ### Formal adjoints -/

section FormalAdjoint

variable {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
  (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ)

include hE hF hPQ

/-- **The equivariant index is `[ker P] - [ker Q]` for a formal adjoint `Q` of `P`.** In the
situation of `TauCeti.sectionChartSobolevEquivariantIndex_eq_sub_of_linearEquiv`, let the Hermitian
metrics be smooth and let `Q : Γ(F) → Γ(E)` be a formal adjoint of `P`,
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ`. If the spaces `ker P` and `ker Q` of smooth solutions are
equivariantly identified with finite-dimensional continuous representations `σ` and `σ'`, the
equivariant index of `P` is `[σ] - [σ']`: the quotient map identifies `ker Q` with the cokernel
of `P`. -/
theorem sectionChartSobolevEquivariantIndex_eq_sub_ker_of_forall_integral_inner_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hΨ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯, ∀ y, v y = Ψ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
    {K C : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
    (σ : ContRepresentation ℂ G K) (σ' : ContRepresentation ℂ G C) (hσ : Continuous σ)
    (hσ' : Continuous σ') (eK : LinearMap.ker P ≃ₗ[ℂ] K)
    (heK : ∀ (g : G) (u v : LinearMap.ker P),
      (∀ y, v.val y = Φ g y (u.val (g⁻¹ • y))) → eK v = σ g (eK u))
    (eC : LinearMap.ker Q ≃ₗ[ℂ] C)
    (heC : ∀ (g : G) (u v : LinearMap.ker Q),
      (∀ y, v.val y = Ψ g y (u.val (g⁻¹ • y))) → eC v = σ' g (eC u)) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
        hP hPe hΦ hPG hcE hcF =
      SplitK0.of (ContFDRep.ofContRepresentation σ hσ) -
        SplitK0.of (ContFDRep.ofContRepresentation σ' hσ') := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hc := hPe.isCompl_range_ker hμ hE hF hP hPQ
  refine sectionChartSobolevEquivariantIndex_eq_sub_of_linearEquiv hμ he ψ t ρ hρ b hψ hρψ he' φ t'
    χ hχ b' hφ hχφ hm Φ Ψ hμG hP hPe hΦ hΨ hPG hcE hcF σ σ' hσ hσ' eK heK
    ((Submodule.quotientEquivOfIsCompl _ _ hc).trans eC) fun g u v huv ↦ ?_
  -- Split `u = P w + q` with `Q q = 0`. The class of `u` is that of `q`, and the class of `u` moved
  -- by `g` is that of `q` moved by `g`, which is again in the kernel of the equivariant `Q`.
  obtain ⟨_, ⟨w, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1
    (hc.sup_eq_top ▸ Submodule.mem_top : u ∈ LinearMap.range P ⊔ LinearMap.ker Q)
  obtain ⟨w', hw'⟩ := hΦ g w
  obtain ⟨q', hq'⟩ := hΨ g q
  have hQq' : q' ∈ LinearMap.ker Q := by
    refine LinearMap.mem_ker.2 (ContMDiffSection.ext fun y ↦ ?_)
    rw [Φ.formalAdjoint_apply_eq Ψ hμG hPQ hΦ hPG hq' y, LinearMap.mem_ker.1 hq]
    simp
  have hv : v = P w' + q' := ContMDiffSection.ext fun y ↦ by
    simp [huv y, hPG g w w' hw' y, hq' y]
  have hmk (a : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (c : LinearMap.ker Q) :
      Submodule.quotientEquivOfIsCompl _ _ hc (Submodule.Quotient.mk (P a + c)) = c := by
    rw [(Submodule.Quotient.eq (LinearMap.range P) (y := c.val)).2 (by simp),
      Submodule.quotientEquivOfIsCompl_apply_mk_right]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hv, hmk w' ⟨q', hQq'⟩, hmk w ⟨q, hq⟩]
  exact heC g ⟨q, hq⟩ ⟨q', hQq'⟩ hq'

/-- **The equivariant index of a formal adjoint is the negative.** Let `P : Γ(E) → Γ(F)` and
`Q : Γ(F) → Γ(E)` be equivariant elliptic classical pseudodifferential operators of order `m ≥ 0`
between bundles with smooth invariant Hermitian metrics over a compact manifold. If `Q` is a formal
adjoint of `P`, then `ind_G Q = -ind_G P`. The equivariance `hQG` of `Q` follows from that of `P`,
by `TauCeti.IsometricBundleAction.formalAdjoint_apply_eq`. -/
theorem sectionChartSobolevEquivariantIndex_eq_neg_of_forall_integral_inner_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hΨ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯, ∀ y, v y = Ψ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQe : IsSectionClassicalElliptic m Q)
    (hQG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ y, v y = Ψ g y (u (g⁻¹ • y))) → ∀ y, Q v y = Φ g y (Q u (g⁻¹ • y))) :
    sectionChartSobolevEquivariantIndex hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ hm Ψ Φ hμG
        hQ hQe hΨ hQG hcF hcE =
      -sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ hPG hcE hcF := by
  obtain ⟨⟨K, _, _, _, σ, hσ, eK, heK⟩, -⟩ := hPe.exists_linearEquiv_ker_coker hμ hm Φ Ψ hμG hP hΦ
    hPG hcE hcF
  obtain ⟨⟨K', _, _, _, σ', hσ', eK', heK'⟩, -⟩ := hQe.exists_linearEquiv_ker_coker hμ hm Ψ Φ hμG hQ
    hΨ hQG hcF hcE
  rw [sectionChartSobolevEquivariantIndex_eq_sub_ker_of_forall_integral_inner_eq hμ he ψ t ρ hρ b hψ
      hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG hE hF hPQ hP hPe hΦ hΨ hPG hcE hcF σ σ' hσ hσ' eK heK
      eK' heK',
    sectionChartSobolevEquivariantIndex_eq_sub_ker_of_forall_integral_inner_eq hμ he' φ t' χ hχ b'
      hφ hχφ he ψ t ρ hρ b hψ hρψ hm Ψ Φ hμG hF hE
      (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hPQ) hQ hQe hΨ hΦ hQG hcF
      hcE σ' σ hσ' hσ eK' heK' eK heK,
    neg_sub]

end FormalAdjoint

end TauCeti
