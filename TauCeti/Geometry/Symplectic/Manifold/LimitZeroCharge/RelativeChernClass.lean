/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge.FirstChernClass
import TauCeti.Analysis.Complex.UnitDisc.Retraction

/-!
# The relative first Chern class of a zero-charge limit

Let `L → Y` be a complex line bundle over a compact Hausdorff space and let `s k` be sections of `L`
forming a section zero-charge limit with support `Z` (`TauCeti.IsSectionZeroChargeLimit`). Let `Z`
lie in the union `K = ⋃ i, f i (S i)` of the cores of finitely many tubes `Φ i` on oriented plane
bundles `N i`, with compact, path-connected, pairwise disjoint cores. In Taubes's reconstruction of
pseudoholomorphic curves, `L` is the line `E` of a `Spinᶜ` structure on a closed symplectic
four-manifold, the `s k` are the components `α` of solutions of the Seiberg-Witten equations at
large parameter, and the cores are the components of the limit curve.

The sections `s k` may vanish near `K` rather than on it, so they need not have a relative Euler
class in `H²(Y, Y ∖ K; ℤ)`. The limit does: there is exactly one class `a ∈ H²(Y, Y ∖ K; ℤ)` with
image `c₁(L)` in `H²(Y; ℤ)` whose charge (`TauCeti.relativeCharge`) on every disc `σ` with compact
`σ⁻¹(K)` is the limit zero charge of `σ`
(`TauCeti.IsSectionZeroChargeLimit.existsUnique_singularCohomologyπ_eq_and_limitSectionZeroCharge_eq`).
In particular `c₁(L)` and all the limit charges come from one integral class supported on the cores.

This class is the sum of the Thom classes of the tubes weighted by the limit zero charges `mᵢ` of
positively oriented normal discs. Hence

* `c₁(L) = ∑ i, mᵢ • i_!(U_(N i))` in `H²(Y; ℤ)`, torsion included, for the tubular extensions
  `i_!(U_(N i))` of the Thom classes
  (`TauCeti.IsSectionZeroChargeLimit.`
  `lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_tubeExtension_of_disjoint`);
* the limit zero charge of a disc `σ` with compact `σ⁻¹(K)` is `∑ i, mᵢ ⟨U_(N i), σ⟩`, where
  `⟨U_(N i), σ⟩` is the charge of the Thom class of `N i` on `σ`, the intersection number of `σ`
  with the `i`-th core
  (`TauCeti.IsSectionZeroChargeLimit.limitSectionZeroCharge_eq_sum_mul_relativeCharge`).

Only the cores have to be disjoint: the images of the tubes may overlap, as those of tubular
neighbourhoods constructed separately around the components of a curve may do.

## Method

For finitely many discs `σ j`, choose radii `ρ₀ j < ρ j < 1` such that `(σ j)⁻¹(K)` lies in the disc
of radius `ρ₀ j`. The cores have disjoint closed disc bundles missing the images under `σ j` of the
annuli `ρ₀ j ≤ ‖z‖ ≤ ρ j`
(`TauCeti.exists_isFiberGauge_isClosed_image_gaugeDiscBundle_pairwise_disjoint`). Eventually the
section `s k` vanishes nowhere off these disc bundles, so it has a relative Euler class supported on
them, which comes from a class supported on the cores
(`TauCeti.exists_singularCohomologyComplRestrict_iUnion_image_gaugeDiscBundle_eq`), and its zero
charges on the discs `σ j` cut off at radius `ρ j` are the limit zero charges. The disc bundles
depend on the discs, but the class does not: it is determined by its charges on one normal disc of
each tube (`TauCeti.eq_sum_relativeCharge_tubeNormalDisc_smul`), and these can be added to the
family `σ j`.

## Main results

* `TauCeti.IsSectionZeroChargeLimit.`
  `existsUnique_singularCohomologyπ_eq_and_limitSectionZeroCharge_eq`: the limit zero charges are
  the charges of exactly one lift of `c₁(L)` to `H²(Y, Y ∖ K; ℤ)`.
* `TauCeti.IsSectionZeroChargeLimit.`
  `lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_tubeExtension_of_disjoint`:
  `c₁(L) = ∑ i, mᵢ • i_!(U_(N i))`.
* `TauCeti.IsSectionZeroChargeLimit.limitSectionZeroCharge_eq_sum_mul_relativeCharge`: the limit
  zero charges are the intersection numbers with the cores, weighted by the `mᵢ`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 5 and 6.
-/

public section

open AlgebraicTopology Bundle CategoryTheory Filter Function Module Set Topology
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc

namespace TauCeti

namespace IsSectionZeroChargeLimit

variable {ι : Type*} {l : Filter ι} {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {L : Y → Type} [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)] [∀ y, TopologicalSpace (L y)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
  [∀ y, IsTopologicalAddGroup (L y)] [∀ y, ContinuousSMul ℂ (L y)]
  [∀ y, Module ℝ (L y)] [∀ y, IsScalarTower ℝ ℂ (L y)]
  {s : ι → ∀ y, L y} {hs : ∀ k, Continuous fun y ↦ TotalSpace.mk' ℂ y (s k y)} {Z : Set Y}
  {κ : Type*} {S : κ → Type} [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
  {N : ∀ i, S i → Type} [∀ i x, AddCommGroup (N i x)]
  [∀ i x, Module ℝ (N i x)] [∀ i x, TopologicalSpace (N i x)]
  [∀ i, TopologicalSpace (TotalSpace ℂ (N i))] [∀ i, FiberBundle ℂ (N i)]
  [∀ i, VectorBundle ℝ ℂ (N i)] [∀ i x, IsTopologicalAddGroup (N i x)]
  [∀ i x, ContinuousSMul ℝ (N i x)] {f : ∀ i, C(S i, Y)} {Φ : ∀ i, C(TotalSpace ℂ (N i), Y)}

omit [CompactSpace Y] in
/-- **Disc bundles adapted to finitely many discs.** Let the discs `σ j` meet the cores of tubes
with pairwise disjoint compact cores in compact sets. There are radii `r₀ j < r j < 1` and closed,
pairwise disjoint disc bundles about the cores such that `σ j` meets the cores only at points of
norm less than `r₀ j`, and meets the disc bundles in the closed disc of radius `r j` only at such
points. -/
private theorem exists_isFiberGauge_forall_norm_lt [Finite κ] [∀ i, T2Space (S i)]
    (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hd : Pairwise (Disjoint on fun i ↦ range (f i)))
    {J : Type*} [Finite J] (σ : J → C(𝔻, Y)) (hσ : ∀ j, IsCompact (σ j ⁻¹' ⋃ i, range (f i))) :
    ∃ (r₀ r : J → ℝ) (ρ : ∀ i, TotalSpace ℂ (N i) → ℝ), (∀ j, 0 ≤ r₀ j) ∧ (∀ j, r₀ j < r j) ∧
      (∀ j, r j < 1) ∧ (∀ j z, σ j z ∈ ⋃ i, range (f i) → ‖(z : ℂ)‖ < r₀ j) ∧
      (∀ i, IsFiberGauge (ρ i)) ∧ (∀ i, IsClosed (Φ i '' gaugeDiscBundle (ρ i))) ∧
      Pairwise (Disjoint on fun i ↦ Φ i '' gaugeDiscBundle (ρ i)) ∧
      ∀ j z, σ j z ∈ ⋃ i, Φ i '' gaugeDiscBundle (ρ i) → ‖(z : ℂ)‖ ≤ r j → ‖(z : ℂ)‖ < r₀ j := by
  choose r₀ r hr₀ hr₀r hr₁ hσr₀ using fun j ↦
    Complex.UnitDisc.exists_forall_norm_lt_of_isCompact (hσ j)
  -- The discs send the closed annuli `r₀ j ≤ ‖z‖ ≤ r j` off the cores, so into the complement of
  -- an open neighbourhood `W` of the cores.
  have hA (j : J) : IsCompact {z : 𝔻 | r₀ j ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ r j} :=
    (Complex.UnitDisc.isCompact_setOf_norm_le (hr₁ j)).inter_left
      (isClosed_le continuous_const Complex.UnitDisc.continuous_coe.norm)
  have hW : IsOpen (⋂ j, (σ j '' {z : 𝔻 | r₀ j ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ r j})ᶜ) :=
    isOpen_iInter_of_finite fun j ↦ ((hA j).image (σ j).continuous).isClosed.isOpen_compl
  obtain ⟨ρ, hρ, hD, hDd, hDW⟩ :=
    exists_isFiberGauge_isClosed_image_gaugeDiscBundle_pairwise_disjoint hΦf hd hW <|
      subset_iInter fun j y hy ⟨z, hz, hzy⟩ ↦
        ((hσr₀ j z (by rwa [mem_preimage, hzy])).trans_le hz.1).false
  exact ⟨r₀, r, ρ, hr₀, hr₀r, hr₁, hσr₀, hρ, hD, hDd, fun j z hz hzr ↦
    lt_of_not_ge fun hr₀z ↦ mem_iInter.1 (hDW hz) j ⟨z, ⟨hr₀z, hzr⟩, rfl⟩⟩

/-- Along a section zero-charge limit supported on the cores of tubes with pairwise disjoint compact
cores, the limit zero charges of finitely many discs are the charges of one lift of `c₁(L)` to a
class supported on the cores. -/
private theorem exists_forall_limitSectionZeroCharge_eq_relativeCharge [Finite κ] [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hd : Pairwise (Disjoint on fun i ↦ range (f i))) (hZ : Z ⊆ ⋃ i, range (f i))
    {J : Type*} [Finite J] (σ : J → C(𝔻, Y)) (hσ : ∀ j, IsCompact (σ j ⁻¹' ⋃ i, range (f i))) :
    ∃ a : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomologyπ _ ℤ _ 2 a =
        lineFirstChernClass ℂ L (finrank_self ℂ) ∧
      ∀ j, limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z (σ j) =
        relativeCharge a (σ j) (hσ j) := by
  -- The cores are Hausdorff, as they embed into `Y`.
  have (i : κ) : T2Space (S i) := .of_injective_continuous
    (fun b b' hbb' ↦ zeroSection_injective ℂ (N i)
      ((hΦ i).injective ((hΦf i b).trans (hbb'.trans (hΦf i b').symm))))
    (f i).continuous
  obtain ⟨r₀, r, ρ, hr₀, hr₀r, hr₁, hσr₀, hρ, hD, hDd, hDr₀⟩ :=
    exists_isFiberGauge_forall_norm_lt hΦf hd σ hσ
  have hr (j : J) : 0 ≤ r j := (hr₀ j).trans (hr₀r j).le
  have hKD (i : κ) : range (f i) ⊆ Φ i '' gaugeDiscBundle (ρ i) :=
    range_subset_image_gaugeDiscBundle (hΦf i) (hρ i)
  have hZU : Z ⊆ interior (⋃ i, Φ i '' gaugeDiscBundle (ρ i)) :=
    hZ.trans (iUnion_range_subset_interior_iUnion_image_gaugeDiscBundle hΦ hΦf hρ)
  -- Some section `s k` vanishes nowhere off the disc bundles and has the limit zero charges on the
  -- discs `σ j` cut off at radius `r j`. Its relative Euler class comes from a class `a` on the
  -- cores.
  obtain ⟨k, hk, hk'⟩ := ((h.eventually_forall_ne_zero isOpen_interior.isClosed_compl.isCompact
    hZU).and (eventually_all.2 fun j ↦ h.eventually_sectionZeroCharge_eq_limitSectionZeroCharge
      (hr j) (hr₁ j) (hr₀r j) fun z hz ↦ hσr₀ j z (hZ hz))).exists
  obtain ⟨c, hc, hcharge⟩ := exists_singularCohomologyπ_eq_and_sectionZeroCharge_eq (hs k)
    fun y hy ↦ hk y fun hy' ↦ hy (interior_subset hy')
  obtain ⟨a, rfl⟩ := exists_singularCohomologyComplRestrict_iUnion_image_gaugeDiscBundle_eq
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) hΦ hΦf hρ hD hDd c
  rw [TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply] at hc
  refine ⟨a, hc, fun j ↦ ?_⟩
  -- The cut-off disc meets the disc bundles only at points of norm less than `r₀ j`.
  have hDr₀' (z : 𝔻) (hz : σ j (discRetraction (r j) (hr j) (hr₁ j) z) ∈
      ⋃ i, Φ i '' gaugeDiscBundle (ρ i)) : ‖(z : ℂ)‖ < r₀ j :=
    (discRetraction_apply_eq_and_norm_lt (hDr₀ j _ hz (norm_coe_discRetraction_apply_le z))
      (hr₀r j).le).2
  have hcD : IsCompact (((σ j).comp (discRetraction (r j) (hr j) (hr₁ j))) ⁻¹'
      ⋃ i, Φ i '' gaugeDiscBundle (ρ i)) :=
    (Complex.UnitDisc.isCompact_setOf_norm_le ((hr₀r j).trans (hr₁ j))).of_isClosed_subset
      ((isClosed_iUnion_of_finite hD).preimage (ContinuousMap.continuous _))
      fun z hz ↦ (hDr₀' z hz).le
  have hcK : IsCompact (((σ j).comp (discRetraction (r j) (hr j) (hr₁ j))) ⁻¹'
      ⋃ i, range (f i)) :=
    hcD.of_isClosed_subset ((isClosed_iUnion_of_finite fun i ↦
      (isCompact_range (f i).continuous).isClosed).preimage (ContinuousMap.continuous _))
      (preimage_mono (iUnion_mono hKD))
  rw [← hk' j, hcharge _ hcD]
  exact (relativeCharge_singularCohomologyMap_ofSubsetMap a (iUnion_mono hKD) hcK hcD).trans
    (relativeCharge_comp_discRetraction a (hσ j) (hr j) (hr₁ j)
      (fun z hz ↦ (hσr₀ j z hz).trans (hr₀r j)) hcK)

variable [∀ i, PathConnectedSpace (S i)] [l.NeBot]
  (oN : ∀ i, VectorBundleOrientation ℂ (N i) (Fin 2))

include oN in
/-- **The relative first Chern class of a zero-charge limit.** Let `Φ i` be finitely many tubes with
compact, path-connected, pairwise disjoint cores `f i (S i)` on oriented plane bundles `N i` in a
compact Hausdorff space, and let the sections `s k` of a complex line bundle `L` form a section
zero-charge limit whose support lies in the union `K` of the cores. There is exactly one class of
`H²(Y, Y ∖ K; ℤ)` with image `c₁(L)` in `H²(Y; ℤ)` whose charge on every disc `σ` with compact
`σ⁻¹(K)` is the limit zero charge of `σ`. -/
theorem existsUnique_singularCohomologyπ_eq_and_limitSectionZeroCharge_eq [Finite κ]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hd : Pairwise (Disjoint on fun i ↦ range (f i))) (hZ : Z ⊆ ⋃ i, range (f i)) :
    ∃! a : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomologyπ _ ℤ _ 2 a =
        lineFirstChernClass ℂ L (finrank_self ℂ) ∧
      ∀ (σ : C(𝔻, Y)) (hσ : IsCompact (σ ⁻¹' ⋃ i, range (f i))),
        limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ =
          relativeCharge a σ hσ := by
  have hf (i : κ) : IsClosed (range (f i)) := (isCompact_range (f i).continuous).isClosed
  -- A class on the cores is determined by its charges on one normal disc `ν i` of each tube.
  let x (i : κ) : S i := Classical.arbitrary (S i)
  choose φ hφ hφd using fun i ↦
    exists_map_orientation_eq_and_disjoint_range_tubeNormalDisc (oN i) (hΦf i) hf hd (x i)
  have hν (i : κ) := isCompact_preimage_tubeNormalDisc_iUnion_range_of_disjoint
    (hΦ i).injective (hΦf i) (hφd i)
  obtain ⟨a, ha, haν⟩ := h.exists_forall_limitSectionZeroCharge_eq_relativeCharge hΦ hΦf hd hZ
    (fun i ↦ (Φ i).tubeNormalDisc (x i) (φ i)) hν
  refine ⟨a, ⟨ha, fun σ hσ ↦ ?_⟩, fun a' ha' ↦ ?_⟩
  · -- A class with the right charges on `σ` and on the `ν i` is equal to `a`.
    obtain ⟨b, -, hb⟩ := h.exists_forall_limitSectionZeroCharge_eq_relativeCharge hΦ hΦf hd hZ
      (fun j : Option κ ↦ j.elim σ fun i ↦ (Φ i).tubeNormalDisc (x i) (φ i))
      (Option.forall.2 ⟨hσ, hν⟩)
    rw [← singularCohomology_iUnion_range_ext_relativeCharge_tubeNormalDisc oN hΦ hΦf hf hd x φ hφ
      hφd fun i ↦ (hb (some i)).symm.trans (haν i)]
    exact hb none
  · exact singularCohomology_iUnion_range_ext_relativeCharge_tubeNormalDisc oN hΦ hΦf hf hd x φ hφ
      hφd fun i ↦ (ha'.2 _ (hν i)).symm.trans (haν i)

variable [Fintype κ]

/-- **The first Chern class of a line along a zero-charge limit supported on disjoint cores.** Let
`Φ i` be finitely many tubes with compact, path-connected, pairwise disjoint cores `f i (S i)` on
oriented plane bundles `N i` in a compact Hausdorff space; the images of the tubes may overlap. Let
the sections `s k` form a section zero-charge limit whose support lies in the union of the cores.
Then

`c₁(L) = ∑ i, mᵢ • i_!(U_(N i))`,

where `mᵢ` is the limit zero charge of a positively oriented normal disc of `Φ i` missing the other
cores, and `i_!(U_(N i))` is the tubular extension of the Thom class of `N i`. -/
theorem lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_tubeExtension_of_disjoint
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hd : Pairwise (Disjoint on fun i ↦ range (f i))) (hZ : Z ⊆ ⋃ i, range (f i))
    (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i))
    (hφd : ∀ i, ∀ j ≠ i, Disjoint (range ((Φ i).tubeNormalDisc (x i) (φ i))) (range (f j))) :
    lineFirstChernClass ℂ L (finrank_self ℂ) =
      ∑ i, limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z
          ((Φ i).tubeNormalDisc (x i) (φ i)) •
        tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ (N i)
          (hΦ i) (hΦf i) (isCompact_range (f i).continuous).isClosed 2
          ((oN i).thomClass Complex.finrank_real_complex) := by
  obtain ⟨a, ⟨ha, hcharge⟩, -⟩ :=
    h.existsUnique_singularCohomologyπ_eq_and_limitSectionZeroCharge_eq oN hΦ hΦf hd hZ
  rw [← ha, singularCohomologyπ_eq_sum_relativeCharge_tubeNormalDisc_smul_of_disjoint oN hΦ hΦf
    (fun i ↦ (isCompact_range (f i).continuous).isClosed) hd a x φ hφ hφd]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) (hcharge _ _).symm

/-- **Limit zero charges are weighted intersection numbers with the cores.** In the setting of
`TauCeti.IsSectionZeroChargeLimit.`
`lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_tubeExtension_of_disjoint`, the limit zero
charge of a disc `σ` meeting the union of the cores in a compact set is the sum over `i` of `mᵢ`
times the charge on `σ` of the Thom class of `N i`, read in `H²(Y, Y ∖ f i (S i); ℤ)` through the
tube. -/
theorem limitSectionZeroCharge_eq_sum_mul_relativeCharge
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hd : Pairwise (Disjoint on fun i ↦ range (f i))) (hZ : Z ⊆ ⋃ i, range (f i))
    (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i))
    (hφd : ∀ i, ∀ j ≠ i, Disjoint (range ((Φ i).tubeNormalDisc (x i) (φ i))) (range (f j)))
    {σ : C(𝔻, Y)} (hσ : ∀ i, IsCompact (σ ⁻¹' range (f i))) :
    limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ =
      ∑ i, limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z
          ((Φ i).tubeNormalDisc (x i) (φ i)) *
        relativeCharge ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ (N i) (hΦ i) (hΦf i)
          (isCompact_range (f i).continuous).isClosed 2).inv
            ((oN i).thomClass Complex.finrank_real_complex)) σ (hσ i) := by
  obtain ⟨a, ⟨-, hcharge⟩, -⟩ :=
    h.existsUnique_singularCohomologyπ_eq_and_limitSectionZeroCharge_eq oN hΦ hΦf hd hZ
  have hσ' : IsCompact (σ ⁻¹' ⋃ i, range (f i)) := by
    rw [preimage_iUnion]
    exact isCompact_iUnion hσ
  rw [hcharge σ hσ', eq_sum_relativeCharge_tubeNormalDisc_smul oN hΦ hΦf
    (fun i ↦ (isCompact_range (f i).continuous).isClosed) hd a x φ hφ hφd, relativeCharge_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [relativeCharge_zsmul, ← hcharge]
  exact congrArg (_ * ·) (relativeCharge_singularCohomologyMap_ofSubsetMap _
    (subset_iUnion (fun i ↦ range (f i)) i) (hσ i) hσ')

end IsSectionZeroChargeLimit

end TauCeti
