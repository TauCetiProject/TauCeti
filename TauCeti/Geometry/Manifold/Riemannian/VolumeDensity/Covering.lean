/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.MeasureTheory.Function.Lp.QuotientCovering
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
public import TauCeti.Topology.Covering.Quotient
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Covering
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Riemannian volume under finite quotient coverings

Let a finite group `G` act on a Riemannian manifold `M`, and let `q : M → N` be a quotient
covering map for this action (`IsQuotientCoveringMap q G`): the fibres of `q` are the `G`-orbits
and every point has a neighbourhood disjoint from its nontrivial translates. This is the situation
of the orbit projection `M → M / G` of a free action of a finite group, for instance by
isometries of a closed manifold. If `q` is a local isometry onto a Riemannian metric on `N`, then
it pushes the Riemannian volume of `M` forward to `|G|` times the Riemannian volume of `N`:

`q_* vol_M = |G| • vol_N`.

So `vol_M (q⁻¹ B) = |G| vol_N B` for measurable `B`, and pulling back along `q` multiplies
integrals by the covering degree `|G|`: `∫ f ∘ q = |G| ∫ f`, and `Lᵖ` norms by `|G| ^ (1/p)`. In
particular `|G| ^ (-1/2) q^*` is an isometry from `L²(N)` to `L²(M)`. The translations by `G`
preserve the volume of `M`, and the range of this isometry is exactly the subspace of
`G`-invariant elements of `L²(M)`, so it is a unitary map onto that subspace. These are the
normalizations used to transplant eigenfunctions of the Laplacian between the quotients of one
manifold by almost-conjugate subgroups.

The proof is local on `N`. Near any point, `q⁻¹ D` of a small set `D` is the disjoint union of
the `|G|` translates of one sheet, and on each sheet `q` is an injective local isometry, hence
preserves volume (`TauCeti.riemannianVolume_image_of_inner_mfderiv`). Only the tangent
maps of `q` are required to preserve the inner products; no separate hypothesis that `G` acts by
isometries, or that `q` is differentiable, is needed.

The deck group `G` preserves the volume of `M`, by the same comparison on sheets. An invariant
element of `Lᵖ(M)` descends to a strongly measurable function on `N`
(`IsQuotientCoveringMap.exists_stronglyMeasurable_ae_eq_comp_iff`), which lies in `Lᵖ(N)` because
pullback along `q` multiplies `Lᵖ` norms by `|G| ^ (1/p)`.

## Main results

* `IsQuotientCoveringMap.map_riemannianVolume`: `q_* vol_M = |G| • vol_N`.
* `IsQuotientCoveringMap.riemannianVolume_preimage`: `vol_M (q⁻¹ B) = |G| vol_N B`.
* `IsQuotientCoveringMap.lintegral_comp_riemannianVolume`,
  `IsQuotientCoveringMap.integral_comp_riemannianVolume`: `∫ f ∘ q = |G| ∫ f`.
* `IsQuotientCoveringMap.eLpNorm_comp_riemannianVolume`: `‖f ∘ q‖_p = |G| ^ (1/p) ‖f‖_p`.
* `IsQuotientCoveringMap.measurePreserving_smul_riemannianVolume`,
  `IsQuotientCoveringMap.smulInvariantMeasure_riemannianVolume`: the translations by `G` preserve
  the Riemannian volume of `M`.
* `IsQuotientCoveringMap.normalizedPullbackLp`: the normalized pullback `|G| ^ (-1/p) q^*` as a
  linear isometry `Lᵖ(N) →ₗᵢ[𝕜] Lᵖ(M)`, with `IsQuotientCoveringMap.coeFn_normalizedPullbackLp`;
  it sends a constant `c` to `|G| ^ (-1/p) • c`
  (`IsQuotientCoveringMap.normalizedPullbackLp_const`).
* `IsQuotientCoveringMap.mem_range_normalizedPullbackLp_iff`: its range is the subspace of
  `G`-invariant elements of `Lᵖ(M)`, and
  `IsQuotientCoveringMap.compMeasurePreserving_normalizedPullbackLp` restates the invariance of its
  values as an identity in `Lᵖ(M)`; `IsQuotientCoveringMap.range_normalizedPullbackLp_eq_invariants`
  identifies the range with the fixed vectors of the pullback representation `TauCeti.lpKoopman`
  of `G`.
* `IsQuotientCoveringMap.compLp_normalizedPullbackLp`: it commutes with pointwise real-linear maps,
  such as the real and imaginary parts of complex functions.

## References

* P. Bérard, *Transplantation et isospectralité I*, Séminaire de Théorie spectrale et
  géométrie **9** (1990–1991), §II, Lemma 16, p. 159.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (Riemannian coverings and the Riemannian density).
-/

public section

open Bundle Function MeasureTheory Set TauCeti
open scoped ENNReal InnerProductSpace Manifold Pointwise

noncomputable section

private theorem lintegral_map_of_open_cover {α β : Type*} [TopologicalSpace α] [LindelofSpace α]
    [TopologicalSpace β] [MeasurableSpace α] [BorelSpace α] [MeasurableSpace β] [BorelSpace β]
    {q : α → β} (hc : Continuous q) (ho : IsOpenMap q)
    (hl : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn q U)
    (μ : Measure α) (f : β → ℝ≥0∞) :
    ∫⁻ y, f y ∂μ.map q = ∫⁻ x, f (q x) ∂μ := by
  choose U hU hmem hinj using hl
  obtain ⟨T, hT, hcover⟩ := LindelofSpace.elim_nhds_subcover U
    fun x ↦ (hU x).mem_nhds (hmem x)
  have hnonempty : ∃ A : Set α, IsOpen A ∧ InjOn q A := ⟨∅, isOpen_empty, injOn_empty q⟩
  obtain ⟨V, hV, hv⟩ := (exists_seq_cover_iff_countable hnonempty).2
    ⟨U '' T, hT.image U, forall_mem_image.2 fun x _ ↦ ⟨hU x, hinj x⟩, by
      rw [sUnion_image, hcover]⟩
  let W := disjointed V
  have hw (n : ℕ) : MeasurableSet (W n) :=
    MeasurableSet.disjointed (fun i ↦ (hV i).1.measurableSet) n
  have hsum : Measure.sum (fun n ↦ μ.restrict (W n)) = μ := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed V) hw, iUnion_disjointed, hv,
      Measure.restrict_univ]
  have hlocal (n : ℕ) : MeasurableEmbedding ((W n).domRestrict q) := by
    have he : Topology.IsOpenEmbedding ((V n).domRestrict q) :=
      .of_continuous_injective_isOpenMap (hc.comp continuous_subtypeVal)
        (fun a b e ↦ Subtype.ext ((hV n).2 a.property b.property e))
        (ho.comp (hV n).1.isOpenMap_subtypeVal)
    exact he.measurableEmbedding.comp ((hw n).measurableEmbedding_inclusion (disjointed_subset V n))
  conv_lhs => rw [← hsum, Measure.map_sum hc.measurable.aemeasurable, lintegral_sum_measure]
  conv_rhs => rw [← hsum, lintegral_sum_measure]
  congr 1
  funext n
  exact lintegral_map_of_measurableEmbedding_domRestrict (ae_restrict_mem (hw n)) (hlocal n) f

namespace IsQuotientCoveringMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {H' : Type*} [TopologicalSpace H']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
  {G : Type*} [Group G] [MulAction G M] [Finite G] {q : M → N}

section EqualDimension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {I' : ModelWithCorners ℝ F H'} [IsManifold I' 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace I' y)]

/-- If `q` is injective on a measurable set `V` and `D ⊆ q '' V` is measurable, then `q⁻¹ D` is
the disjoint union of the `|G|` translates of `V ∩ q⁻¹ D`, each of which `q` maps isometrically
onto `D`. -/
private theorem riemannianVolume_preimage_of_subset_image (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {V : Set M} (hVm : MeasurableSet V) (hV : InjOn q V) {D : Set N} (hD : MeasurableSet D)
    (hDV : D ⊆ q '' V) :
    riemannianVolume I M (q ⁻¹' D) = Nat.card G * riemannianVolume I' N D := by
  have := hq.isCancelSMul
  set A := V ∩ q ⁻¹' D
  have hA : MeasurableSet A := hVm.inter (hq.continuous.measurable hD)
  have hsmul (g : G) : MeasurableSet (g • A) := by
    rw [← preimage_smul_inv]
    exact hA.preimage (hq.continuous_const_smul g⁻¹).measurable
  have hunion : q ⁻¹' D = ⋃ g : G, g • A := by
    ext y
    simp only [mem_preimage, mem_iUnion, mem_smul_set]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · obtain ⟨a, ha, hay⟩ := hDV hy
      obtain ⟨g, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 hay.symm
      exact ⟨g, a, ⟨ha, by rwa [mem_preimage, hay]⟩, rfl⟩
    · rintro ⟨g, a, ⟨-, ha⟩, rfl⟩
      rwa [hq.map_smul]
  have hdisj : Pairwise (Disjoint on fun g : G ↦ g • A) := by
    intro g h hgh
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    replace hab : h • b = g • a := hab
    obtain rfl : b = a := hV hb.1 ha.1 (by rw [← hq.map_smul h, hab, hq.map_smul])
    exact hgh (IsCancelSMul.right_cancel _ _ _ hab).symm
  have hpiece (g : G) : riemannianVolume I M (g • A) = riemannianVolume I' N D := by
    have himage : q '' (g • A) = D := by
      rw [← image_smul, image_image]
      simp only [hq.map_smul]
      rw [image_inter_preimage, inter_eq_right.2 hDV]
    conv_rhs => rw [← himage]
    exact (riemannianVolume_image_of_inner_mfderiv (hsmul g)
      (hq.injOn_smul (hV.mono inter_subset_left) g) (fun x _ ↦ hinner x) hdim).symm
  rw [hunion, measure_iUnion hdisj hsmul, tsum_congr hpiece, ENNReal.tsum_const,
    ENat.card_eq_coe_natCard, ENat.toENNReal_coe]

/-- **Riemannian volume under a finite quotient covering.** If `q : M → N` is a quotient covering
map for an action of a finite group `G` preserving tangent inner products between manifolds of equal
dimension, then it pushes the Riemannian volume
of `M` forward to `|G|` times the Riemannian volume of `N`. -/
theorem map_riemannianVolume (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    (riemannianVolume I M).map q = (Nat.card G : ℝ≥0∞) • riemannianVolume I' N := by
  -- `q` is injective on a neighbourhood `U x` of each point disjoint from its translates, and the
  -- open sets `q '' interior (U x)` cover `N`; compare the two measures on each of them.
  choose U hU hUdisj using hq.disjoint
  have hinj (x : M) : InjOn q (U x) := hq.injOn_of_disjoint (hUdisj x)
  obtain ⟨T, hTc, hcover⟩ := LindelofSpace.elim_nhds_subcover (fun x ↦ interior (U x))
    fun x ↦ interior_mem_nhds.2 (hU x)
  have hopen := hq.isOpenQuotientMap.isOpenMap
  refine Measure.ext_of_biUnion_eq_univ (s := fun x ↦ q '' interior (U x)) hTc
    (by rw [← image_iUnion₂, hcover, image_univ, hq.surjective.range_eq]) fun x _ ↦ ?_
  ext D hD
  have hDU : MeasurableSet (D ∩ q '' interior (U x)) :=
    hD.inter (hopen _ isOpen_interior).measurableSet
  rw [Measure.restrict_apply hD, Measure.restrict_apply hD,
    Measure.map_apply hq.continuous.measurable hDU, smul_apply, smul_eq_mul]
  exact riemannianVolume_preimage_of_subset_image hq hinner hdim isOpen_interior.measurableSet
    ((hinj x).mono interior_subset) hDU inter_subset_right

/-- The preimage of a measurable set under a finite quotient covering map preserving tangent
inner products between manifolds of equal dimension has `|G|` times its Riemannian volume. -/
theorem riemannianVolume_preimage (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {B : Set N} (hB : MeasurableSet B) :
    riemannianVolume I M (q ⁻¹' B) = Nat.card G * riemannianVolume I' N B := by
  rw [← Measure.map_apply hq.continuous.measurable hB, hq.map_riemannianVolume hinner hdim,
    smul_apply, smul_eq_mul]

end EqualDimension

variable {I' : ModelWithCorners ℝ E H'} [IsManifold I' 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace I' y)]

/-- Pulling any nonnegative function back along a finite quotient covering map which is a local
isometry multiplies its integral by `|G|`. The function need not be measurable. -/
theorem lintegral_comp_riemannianVolume (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (f : N → ℝ≥0∞) :
    ∫⁻ x, f (q x) ∂riemannianVolume I M = Nat.card G * ∫⁻ y, f y ∂riemannianVolume I' N := by
  have hlocal (x : M) : ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn q U := by
    obtain ⟨U, hU, hdisj⟩ := hq.disjoint x
    exact ⟨interior U, isOpen_interior, mem_of_mem_nhds (interior_mem_nhds.2 hU),
      (hq.injOn_of_disjoint hdisj).mono interior_subset⟩
  rw [← lintegral_map_of_open_cover hq.continuous hq.isOpenQuotientMap.isOpenMap hlocal,
    hq.map_riemannianVolume hinner rfl, lintegral_smul_measure, smul_eq_mul]

/-- Pulling a function back along a finite quotient covering map which is a local isometry
multiplies its Bochner integral by `|G|`. -/
theorem integral_comp_riemannianVolume (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : N → F}
    (hf : AEStronglyMeasurable f (riemannianVolume I' N)) :
    ∫ x, f (q x) ∂riemannianVolume I M = Nat.card G • ∫ y, f y ∂riemannianVolume I' N := by
  have h := hq.map_riemannianVolume hinner rfl
  rw [← integral_map hq.continuous.aemeasurable (by rw [h]; exact hf.smul_measure _), h,
    integral_smul_measure, ENNReal.toReal_natCast, Nat.cast_smul_eq_nsmul]

/-- Pulling a function back along a finite quotient covering map which is a local isometry
multiplies its `Lᵖ` seminorm by `|G| ^ (1/p)`. For `p = 2` this says that `|G| ^ (-1/2) q^*` is
an isometry from `L²(N)` to `L²(M)`. -/
theorem eLpNorm_comp_riemannianVolume (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {F : Type*} [NormedAddCommGroup F] {f : N → F}
    (hf : AEStronglyMeasurable f (riemannianVolume I' N)) (p : ℝ≥0∞) :
    eLpNorm (f ∘ q) p (riemannianVolume I M) =
      (Nat.card G : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm f p (riemannianVolume I' N) := by
  have h := hq.map_riemannianVolume hinner rfl
  rw [← eLpNorm_map_measure (by rw [h]; exact hf.smul_measure _) hq.continuous.aemeasurable, h,
    eLpNorm_smul_measure_of_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne'), smul_eq_mul]

omit [Finite G] in
/-- **Deck transformations preserve volume.** The translations by `G` of a quotient covering map
which is a local isometry preserve the Riemannian volume. -/
theorem measurePreserving_smul_riemannianVolume (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ) (g : G) :
    MeasurePreserving (g • ·) (riemannianVolume I M) (riemannianVolume I M) := by
  have hmeas : Measurable (g • · : M → M) := (hq.continuous_const_smul g).measurable
  refine ⟨hmeas, ?_⟩
  -- `q` is injective on a neighbourhood `U x` of each point disjoint from its translates.
  choose U hU hUdisj using hq.disjoint
  have hinj (x : M) : InjOn q (U x) := hq.injOn_of_disjoint (hUdisj x)
  -- On a measurable set where `q` is injective, its volume is that of its image under `q`.
  have hvol {S : Set M} (hS : MeasurableSet S) (hSinj : InjOn q S) :
      riemannianVolume I M S = riemannianVolume I' N (q '' S) :=
    (riemannianVolume_image_of_inner_mfderiv hS hSinj (fun x _ ↦ hinner x) rfl).symm
  obtain ⟨T, hTc, hcover⟩ := LindelofSpace.elim_nhds_subcover (fun x ↦ interior (U x))
    fun x ↦ interior_mem_nhds.2 (hU x)
  refine Measure.ext_of_biUnion_eq_univ (s := fun x ↦ interior (U x)) hTc hcover fun x _ ↦ ?_
  ext D hD
  have hA : MeasurableSet (D ∩ interior (U x)) := hD.inter isOpen_interior.measurableSet
  have hA' : MeasurableSet (g⁻¹ • (D ∩ interior (U x))) := by
    rw [← preimage_smul]
    exact hmeas hA
  have hsub : D ∩ interior (U x) ⊆ U x := inter_subset_right.trans interior_subset
  rw [Measure.restrict_apply hD, Measure.restrict_apply hD, Measure.map_apply hmeas hA,
    preimage_smul, hvol hA' ((hq.injOn_smul (hinj x) g⁻¹).mono (smul_set_mono hsub)),
    hvol hA ((hinj x).mono hsub), ← image_smul, image_image]
  simp only [hq.map_smul]

omit [Finite G] in
/-- The Riemannian volume of the total space of a quotient covering map which is a local isometry
is invariant under the deck group. -/
theorem smulInvariantMeasure_riemannianVolume (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    SMulInvariantMeasure G M (riemannianVolume I M) :=
  ⟨fun g _ hA ↦ (hq.measurePreserving_smul_riemannianVolume hinner g).measure_preimage
    hA.nullMeasurableSet⟩

/-! ### The normalized pullback on `Lᵖ` -/

section Lp

variable (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The **normalized pullback** `|G| ^ (-1/p) q^*` along a finite quotient covering map which is a
local isometry, as a linear isometry from `Lᵖ(N)` to `Lᵖ(M)`
(`IsQuotientCoveringMap.coeFn_normalizedPullbackLp`). It is the normalized precomposition
`MeasureTheory.Lp.normalizedCompOfMapEqSmul` for `q_* vol_M = |G| • vol_N`. For `p = 2` it is the
normalized pullback used to transplant eigenfunctions of the Laplacian between quotients. -/
def normalizedPullbackLp (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    Lp F p (riemannianVolume I' N) →ₗᵢ[𝕜] Lp F p (riemannianVolume I M) :=
  Lp.normalizedCompOfMapEqSmul 𝕜 hq.continuous.aemeasurable (Nat.cast_ne_zero.2 Nat.card_pos.ne')
    (ENNReal.natCast_ne_top _) (hq.map_riemannianVolume hinner rfl)

variable {𝕜 p}

/-- The normalized pullback of `g ∈ Lᵖ(N)` is almost everywhere `|G| ^ (-1/p) • g ∘ q`. -/
theorem coeFn_normalizedPullbackLp (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (g : Lp F p (riemannianVolume I' N)) :
    normalizedPullbackLp 𝕜 p hq hinner g =ᵐ[riemannianVolume I M]
      fun x ↦ algebraMap ℝ 𝕜 ((Nat.card G : ℝ) ^ (-(1 / p).toReal)) • g (q x) := by
  simpa only [normalizedPullbackLp, ENNReal.toReal_natCast] using Lp.coeFn_normalizedCompOfMapEqSmul
    hq.continuous.aemeasurable (Nat.cast_ne_zero.2 Nat.card_pos.ne') (ENNReal.natCast_ne_top _)
    (hq.map_riemannianVolume hinner rfl) g

/-- **The normalized pullback of a constant.** The normalized pullback `|G| ^ (-1/p) q^*` sends the
constant function `c` on `N` to the constant `|G| ^ (-1/p) • c` on `M`. -/
theorem normalizedPullbackLp_const (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ)
    [IsFiniteMeasure (riemannianVolume I M)] [IsFiniteMeasure (riemannianVolume I' N)] (c : F) :
    normalizedPullbackLp 𝕜 p hq hinner (Lp.const p _ c) =
      algebraMap ℝ 𝕜 ((Nat.card G : ℝ) ^ (-(1 / p).toReal)) •
        Lp.const p (riemannianVolume I M) c := by
  -- The representative of `c` on `N` is `c` almost everywhere along `q`.
  have hc : ∀ᵐ x ∂riemannianVolume I M, Lp.const p (riemannianVolume I' N) c (q x) = c := by
    refine ae_of_ae_map (p := fun y ↦ Lp.const p (riemannianVolume I' N) c y = c)
      hq.continuous.aemeasurable ?_
    rw [hq.map_riemannianVolume hinner rfl]
    exact Measure.ae_smul_measure (Lp.coeFn_const ..) _
  refine Lp.ext ((hq.coeFn_normalizedPullbackLp hinner _).trans ?_)
  filter_upwards [hc, Lp.coeFn_smul (algebraMap ℝ 𝕜 ((Nat.card G : ℝ) ^ (-(1 / p).toReal)))
      (Lp.const p (riemannianVolume I M) c),
    Lp.coeFn_const (p := p) (μ := riemannianVolume I M) c] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃, Function.const_apply]

/-- **The normalized pullback is onto the invariants.** An element of `Lᵖ(M)` lies in the range of
the normalized pullback `|G| ^ (-1/p) q^*` from `Lᵖ(N)` exactly when it is invariant under the
translations by `G`. Since the normalized pullback is a linear isometry, for `p = 2` it is a unitary
map from `L²(N)` onto the `G`-invariant subspace of `L²(M)`. -/
theorem mem_range_normalizedPullbackLp_iff (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (f : Lp F p (riemannianVolume I M)) :
    f ∈ Set.range (normalizedPullbackLp 𝕜 p hq hinner) ↔
      ∀ g : G, (fun x ↦ f (g • x)) =ᵐ[riemannianVolume I M] f := by
  rw [normalizedPullbackLp]
  exact hq.mem_range_normalizedCompOfMapEqSmul_iff
    (fun g ↦ (hq.measurePreserving_smul_riemannianVolume hinner g).quasiMeasurePreserving) _ _ _ f

/-- **The normalized pullback is onto the fixed vectors.** The range of the normalized pullback
`|G| ^ (-1/p) q^*` from `Lᵖ(N)` is the subspace of `Lᵖ(M)` fixed by the pullback representation
`(g · f)(x) = f (g⁻¹ • x)` of the deck group `G` (`TauCeti.lpKoopman`). -/
theorem range_normalizedPullbackLp_eq_invariants (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    LinearMap.range (normalizedPullbackLp (F := F) 𝕜 p hq hinner).toLinearMap =
      (lpKoopman 𝕜 F p (riemannianVolume I M)
        (hq.measurePreserving_smul_riemannianVolume hinner)).invariants := by
  ext f
  rw [LinearMap.mem_range, mem_invariants_lpKoopman_iff,
    ← hq.mem_range_normalizedPullbackLp_iff (𝕜 := 𝕜) hinner, Set.mem_range]
  simp only [LinearIsometry.coe_toLinearMap]

/-- **Deck invariance in `Lᵖ`.** The normalized pullback of `f ∈ Lᵖ(N)` is invariant under
composition with the translation by every `g : G`. -/
@[simp]
theorem compMeasurePreserving_normalizedPullbackLp (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (f : Lp F p (riemannianVolume I' N)) (g : G) :
    Lp.compMeasurePreserving (g • ·) (hq.measurePreserving_smul_riemannianVolume hinner g)
        (normalizedPullbackLp 𝕜 p hq hinner f) =
      normalizedPullbackLp 𝕜 p hq hinner f :=
  Lp.ext ((Lp.coeFn_compMeasurePreserving _ _).trans
    ((hq.mem_range_normalizedPullbackLp_iff hinner _).1 ⟨f, rfl⟩ g))

/-- **The normalized pullback commutes with pointwise real-linear maps.** For a continuous
real-linear map `L : F → F'`, applying `L` pointwise to the normalized pullback of `g ∈ Lᵖ(N)` gives
the normalized pullback of `L ∘ g`. For instance the normalized pullback commutes with taking real
and imaginary parts of complex functions, and with regarding real functions as complex ones. -/
theorem compLp_normalizedPullbackLp {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜' F'] [NormedSpace ℝ F]
    [IsScalarTower ℝ 𝕜 F] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜' F'] (L : F →L[ℝ] F')
    (hq : IsQuotientCoveringMap q G)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' q x v, mfderiv I I' q x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (g : Lp F p (riemannianVolume I' N)) :
    L.compLp (normalizedPullbackLp 𝕜 p hq hinner g) =
      normalizedPullbackLp 𝕜' p hq hinner (L.compLp g) := by
  -- `(L ∘ g) ∘ q = L ∘ (g ∘ q)` almost everywhere, since `q_* vol_M = |G| • vol_N`.
  have hL : (fun y ↦ L.compLp g y) =ᵐ[(riemannianVolume I M).map q] fun y ↦ L (g y) := by
    rw [hq.map_riemannianVolume hinner rfl]
    exact Measure.ae_smul_measure (L.coeFn_compLp g) _
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLp (normalizedPullbackLp 𝕜 p hq hinner g),
    hq.coeFn_normalizedPullbackLp (𝕜 := 𝕜) hinner g,
    hq.coeFn_normalizedPullbackLp (𝕜 := 𝕜') hinner (L.compLp g),
    ae_eq_comp hq.continuous.aemeasurable hL] with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₄
  rw [h₁, h₂, h₃, h₄, algebraMap_smul, algebraMap_smul, L.map_smul]

end Lp

end IsQuotientCoveringMap

section PullbackVolume

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [LindelofSpace N]
  {G : Type*} [Group G] [Finite G] [MulAction G M] {q : M → N}

/-- The pullback metric on a finite quotient covering has total volume equal to the degree times
the total volume of the base metric. The volumes are taken on the metric copies. -/
theorem IsQuotientCoveringMap.riemannianVolume_univ_withMetric_pullback
    (hq : IsQuotientCoveringMap q G) (hf : IsLocalDiffeomorph I J ((∞ : ℕ∞ω) + 1) q)
    (g : ContMDiffRiemannianMetric J ∞ E (fun y : N ↦ TangentSpace J y)) :
    let g' := g.pullback q hf.contMDiff (fun x ↦ (hf.isInvertible_mfderiv (by simp) x).injective)
    riemannianVolume I (WithMetric g') univ =
      Nat.card G * riemannianVolume J (WithMetric g) univ := by
  let g' := g.pullback q hf.contMDiff (fun x ↦ (hf.isInvertible_mfderiv (by simp) x).injective)
  let q' : WithMetric g' → WithMetric g := fun x ↦ WithMetric.toWithMetric g (q x.ofWithMetric)
  let _ := (WithMetric.homeomorph g').toEquiv.mulAction G
  have hq' : IsQuotientCoveringMap q' G := hq.withMetric
  simpa only [preimage_univ] using hq'.riemannianVolume_preimage
    (WithMetric.inner_mfderiv_toWithMetric_comp_ofWithMetric_pullback g hf.contMDiff _)
    rfl (B := univ) MeasurableSet.univ

end PullbackVolume

namespace IsQuotientCoveringMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [PseudoEMetricSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold I M] [IsRiemannianManifold J N]
  {G : Type*} [Group G] [MulAction G M] [Finite G] {q : M → N}

/-- The volume of an upstairs ball is at most the covering degree times the volume
of the corresponding downstairs ball. -/
theorem riemannianVolume_eball_le_card_mul
    (hq : IsQuotientCoveringMap q G) (hf : IsLocalRiemannianIsometry I J q)
    (x : M) (r : ℝ≥0∞) :
    letI := LindelofSpace.of_continuous_surjective hq.continuous hq.surjective
    riemannianVolume I M (Metric.eball x r) ≤
      (Nat.card G : ℝ≥0∞) * riemannianVolume J N (Metric.eball (q x) r) := by
  let := LindelofSpace.of_continuous_surjective hq.continuous hq.surjective
  rw [← hq.riemannianVolume_preimage hf.inner_mfderiv (hf.finrank_eq x) measurableSet_eball]
  exact measure_mono (hf.mapsTo_eball x r).subset_preimage

end IsQuotientCoveringMap
