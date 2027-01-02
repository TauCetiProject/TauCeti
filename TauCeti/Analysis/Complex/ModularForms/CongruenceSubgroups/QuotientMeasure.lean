/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index

/-!
# The hyperbolic measure on the quotient `Γ \ ℍ`

For a subgroup `Γ ≤ SL(2, ℤ)`, this file puts the hyperbolic area measure on the orbit quotient
`Γ \ ℍ = MulAction.orbitRel.Quotient Γ ℍ` of the upper half-plane by the Möbius action of `Γ`.
It is the push-forward along the quotient map of the invariant measure `dx dy / y²` of `ℍ`,
restricted to a measurable fundamental domain.

A fundamental domain is taken for the *effective* image `Γ.map sl2zToPSL2R` of `Γ` in
`PSL(2, ℝ)`, not for `Γ` itself: when `-I ∈ Γ` the element `-I` acts trivially on `ℍ`, so no set
is a fundamental domain for `Γ`. Both groups have the same orbits
(`Subgroup.orbitRel_map_sl2zToPSL2R_iff`), so the measure lives on the quotient by `Γ` itself,
where `Γ`-invariant functions on `ℍ` descend. The measure does not depend on the choice of
fundamental domain (`Subgroup.quotientVolume_eq_map_restrict`), and its total mass is the
covolume of the effective image (`Subgroup.quotientVolume_univ`). For `Γ` of finite index, in
particular for every congruence subgroup (`CongruenceSubgroup.IsCongruenceSubgroup.finiteIndex`),
the total mass is `[SL(2, ℤ) : ±Γ] · π / 3`, counting the index of `Γ` with `-I` adjoined. At
level one this is `π / 3`, and at level two `6 · π / 3 = 2π`.

This measure is the base measure for the `L²` space of `Γ \ ℍ`, on which the hyperbolic
Laplacian of a congruence quotient acts; integrals against it are integrals over a fundamental
domain (`Subgroup.lintegral_quotientVolume`, `Subgroup.integral_quotientVolume`).

## Main declarations

* `Subgroup.quotientVolume`: the hyperbolic measure on `Γ \ ℍ`.
* `Subgroup.quotientMk_smul`: the quotient map `ℍ → Γ \ ℍ` absorbs the action of the effective
  image of `Γ`.
* `Subgroup.quotientVolume_eq_map_restrict`: it is the push-forward of `volume` restricted to any
  fundamental domain of the effective image of `Γ`.
* `Subgroup.quotientVolume_univ`: its total mass is the covolume of the effective image.
* `Subgroup.quotientVolume_image_quotientMk_le`: the image in `Γ \ ℍ` of a set of `ℍ` has at most
  its hyperbolic area; in particular compact sets of `ℍ` have images of finite measure.
* `Subgroup.instIsOpenPosMeasureQuotientVolume`: nonempty open sets of `Γ \ ℍ` have positive
  measure, so continuous functions on `Γ \ ℍ` that agree almost everywhere agree.
* `Subgroup.instSecondCountableTopologyOrbitRelQuotientSL2Z`: `Γ \ ℍ` is second countable.
* `Subgroup.instIsLocallyFiniteMeasureQuotientVolume`: the measure is locally finite.
* `Subgroup.ae_quotientMk_iff`: a property holds almost everywhere on `Γ \ ℍ` exactly when its
  lift holds almost everywhere on `ℍ`.
* `Subgroup.aestronglyMeasurable_of_comp_quotientMk`,
  `Subgroup.locallyIntegrable_of_comp_quotientMk`: a function on `Γ \ ℍ` is almost everywhere
  strongly measurable, or locally integrable, if its lift to `ℍ` is.
* `Subgroup.quotientVolume_univ_eq_withCenter_index_mul`: for `Γ` of finite index, the total mass is
  `[SL(2, ℤ) : ±Γ] · π / 3`, which is `[SL(2, ℤ) : Γ] · π / 3` when `-I ∈ Γ`
  (`Subgroup.quotientVolume_univ_eq_index_mul_of_neg_one_mem`).
* `Subgroup.instIsFiniteMeasureQuotientVolume`, `Subgroup.instNeZeroQuotientVolume`: the
  measure is finite for `Γ` of finite index and nonzero for every `Γ`.
* `Subgroup.exists_Lp_ae_eq_of_ae_norm_le`: for `Γ` of finite index, an almost everywhere
  strongly measurable, essentially bounded, `Γ`-invariant function on `ℍ` is the lift of a class in
  `Lᵖ(Γ \ ℍ, μ_Γ)` for every `p`.
* `Subgroup.quotientVolume_top_univ`, `CongruenceSubgroup.quotientVolume_Gamma_two_univ`: the
  areas `π / 3` of `SL(2, ℤ) \ ℍ` and `2π` of `Γ(2) \ ℍ`.
* `CongruenceSubgroup.quotientVolume_Gamma0_univ`,
  `CongruenceSubgroup.quotientVolume_Gamma0_univ_eq_mul_prod`: the area of `Γ₀(N) \ ℍ` is
  `[SL(2, ℤ) : Γ₀(N)] · π / 3 = (π / 3) · N · ∏_{p ∣ N} (1 + 1 / p)`.

## References

* Svetlana Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §§3.1 and 4.1.
* Wenzhi Luo, Zeév Rudnick and Peter Sarnak, *On Selberg's eigenvalue conjecture*, Geom. Funct.
  Anal. 5 (1995), 387–401, §1.
-/

public section

open MeasureTheory MulAction Set UpperHalfPlane
open scoped MatrixGroups ENNReal Pointwise

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ))

/-- **The hyperbolic measure on `Γ \ ℍ`.** The push-forward along the quotient map
`ℍ → Γ \ ℍ` of the invariant measure `dx dy / y²` restricted to a measurable fundamental domain of
the effective image `Γ.map sl2zToPSL2R`. By `Subgroup.quotientVolume_eq_map_restrict` any such
fundamental domain gives the same measure. -/
noncomputable def quotientVolume : Measure (orbitRel.Quotient Γ ℍ) :=
  (volume.restrict (exists_isFundamentalDomain (Γ.map sl2zToPSL2R)).choose).map
    (Quotient.mk (orbitRel Γ ℍ))

/-- The quotient map `ℍ → Γ \ ℍ` is invariant under the effective image of `Γ`: the point `g • z`
lies in the `Γ`-orbit of `z` for every `g ∈ Γ.map sl2zToPSL2R`. -/
@[simp]
theorem quotientMk_smul (g : Γ.map sl2zToPSL2R) (z : ℍ) :
    Quotient.mk (orbitRel Γ ℍ) (g • z) = Quotient.mk (orbitRel Γ ℍ) z := by
  obtain ⟨_, γ, hγ, rfl⟩ := g
  exact Quotient.sound ⟨⟨γ, hγ⟩, (sl2zToPSL2R_smul γ z).symm⟩

/-- The preimage in `ℍ` of a set of `Γ \ ℍ` is invariant under the effective image of `Γ`. -/
private theorem preimage_smul_preimage_quotientMk (U : Set (orbitRel.Quotient Γ ℍ))
    (g : Γ.map sl2zToPSL2R) :
    (fun z : ℍ ↦ g • z) ⁻¹' (Quotient.mk (orbitRel Γ ℍ) ⁻¹' U) =
      Quotient.mk (orbitRel Γ ℍ) ⁻¹' U := by
  ext z
  simp only [mem_preimage, Γ.quotientMk_smul]

/-- **Independence of the fundamental domain.** The hyperbolic measure on `Γ \ ℍ` is the
push-forward of `volume` restricted to any measurable fundamental domain of the effective image of
`Γ` in `PSL(2, ℝ)`.

The proof adapts Mathlib's `MeasureTheory.IsFundamentalDomain.quotientMeasure_eq` to the quotient
by `Γ` rather than by its effective image. -/
theorem quotientVolume_eq_map_restrict {s : Set ℍ}
    (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s) :
    Γ.quotientVolume = (volume.restrict s).map (Quotient.mk (orbitRel Γ ℍ)) := by
  ext U hU
  rw [quotientVolume, measure_map_restrict_apply _ _ hU, measure_map_restrict_apply _ _ hU]
  exact (exists_isFundamentalDomain (Γ.map sl2zToPSL2R)).choose_spec.2.2.measure_set_eq hs
    (measurableSet_quotient.mp hU) (Γ.preimage_smul_preimage_quotientMk U)

/-- The hyperbolic measure of a measurable set of `Γ \ ℍ` is the area of the part of a fundamental
domain lying over it. -/
theorem quotientVolume_apply {s : Set ℍ} (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s)
    {U : Set (orbitRel.Quotient Γ ℍ)} (hU : MeasurableSet U) :
    Γ.quotientVolume U = volume (Quotient.mk (orbitRel Γ ℍ) ⁻¹' U ∩ s) := by
  rw [Γ.quotientVolume_eq_map_restrict hs, measure_map_restrict_apply _ _ hU]

/-- The saturation of a set `K ⊆ ℍ` under `Γ`, the preimage of its image in `Γ \ ℍ`, is the union
of its translates by the effective image of `Γ`. -/
theorem preimage_image_quotientMk (K : Set ℍ) :
    Quotient.mk (orbitRel Γ ℍ) ⁻¹' (Quotient.mk (orbitRel Γ ℍ) '' K) =
      ⋃ g : Γ.map sl2zToPSL2R, g • K := by
  ext z
  simp only [mem_preimage, mem_image, mem_iUnion, mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨k, hk, hkz⟩
    obtain ⟨γ, rfl⟩ := Quotient.exact hkz
    refine ⟨⟨sl2zToPSL2R γ, mem_map_of_mem _ γ.property⟩⁻¹, ?_⟩
    rwa [inv_inv, Subgroup.smul_def, sl2zToPSL2R_smul]
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹ • z, hg, Γ.quotientMk_smul g⁻¹ z⟩

/-- The image in `Γ \ ℍ` of a measurable set of `ℍ` is measurable. -/
theorem measurableSet_image_quotientMk {K : Set ℍ} (hK : MeasurableSet K) :
    MeasurableSet (Quotient.mk (orbitRel Γ ℍ) '' K) := by
  rw [measurableSet_quotient, Quotient.mk''_eq_mk, preimage_image_quotientMk]
  exact MeasurableSet.iUnion fun g ↦ hK.const_smul g

/-- **The image of a set of `ℍ` in `Γ \ ℍ` has at most its hyperbolic area**: the quotient map does
not increase measure. -/
theorem quotientVolume_image_quotientMk_le (K : Set ℍ) :
    Γ.quotientVolume (Quotient.mk (orbitRel Γ ℍ) '' K) ≤ volume K := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  set M := toMeasurable volume K
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  calc Γ.quotientVolume (Quotient.mk (orbitRel Γ ℍ) '' K)
      ≤ Γ.quotientVolume (Quotient.mk (orbitRel Γ ℍ) '' M) :=
        measure_mono (image_mono (subset_toMeasurable _ _))
    _ = volume ((⋃ g : Γ.map sl2zToPSL2R, g • M) ∩ s) := by
        rw [Γ.quotientVolume_apply hs (Γ.measurableSet_image_quotientMk hM),
          preimage_image_quotientMk]
    _ ≤ ∑' g : Γ.map sl2zToPSL2R, volume (g • M ∩ s) := by
        rw [iUnion_inter]
        exact measure_iUnion_le _
    _ = volume K := by rw [← hs.measure_eq_tsum, measure_toMeasurable]

/-- **The hyperbolic measure on `Γ \ ℍ` charges every nonempty open set.** The preimage in `ℍ` of
a nonempty open set is a nonempty open set invariant under `Γ`, which a fundamental domain meets
in positive area. -/
instance instIsOpenPosMeasureQuotientVolume : Measure.IsOpenPosMeasure Γ.quotientVolume := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  set V := Quotient.mk (orbitRel Γ ℍ) ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_quotient_mk'
  have hVne : V.Nonempty := Quotient.mk_surjective.nonempty_preimage.mpr hne
  have hinv (g : Γ.map sl2zToPSL2R) : g • V = V := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem]
    exact Iff.of_eq (congrArg (· ∈ U) (Γ.quotientMk_smul g⁻¹ z))
  rw [Γ.quotientVolume_apply hs (measurableSet_quotient.mpr hV.measurableSet)]
  intro h0
  refine hV.measure_ne_zero volume hVne ?_
  rw [hs.measure_eq_tsum V]
  simp only [hinv]
  exact tsum_eq_zero_iff.mpr fun _ ↦ h0

/-- The quotient `Γ \ ℍ` is second countable, as an open quotient of `ℍ`. -/
instance instSecondCountableTopologyOrbitRelQuotientSL2Z :
    SecondCountableTopology (orbitRel.Quotient Γ ℍ) :=
  Topology.IsOpenQuotientMap.secondCountableTopology isOpenQuotientMap_quotientMk

/-- The hyperbolic measure on `Γ \ ℍ` is locally finite. -/
instance instIsLocallyFiniteMeasureQuotientVolume : IsLocallyFiniteMeasure Γ.quotientVolume := by
  refine ⟨fun x ↦ ?_⟩
  induction x using Quotient.inductionOn with | _ z =>
  obtain ⟨U, hU, hUfin⟩ := (volume : Measure ℍ).finiteAt_nhds z
  exact ⟨_, isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hU,
    (Γ.quotientVolume_image_quotientMk_le U).trans_lt hUfin⟩

/-- The quotient map `ℍ → Γ \ ℍ` pulls null sets back to null sets. -/
theorem quasiMeasurePreserving_quotientMk :
    QuasiMeasurePreserving (Quotient.mk (orbitRel Γ ℍ)) volume Γ.quotientVolume := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  refine ⟨measurable_quotient_mk''.aemeasurable, .mk fun U hU h0 ↦ ?_⟩
  rw [Measure.map_apply measurable_quotient_mk'' hU]
  rw [Γ.quotientVolume_apply hs hU] at h0
  refine hs.measure_zero_of_invariant _ (fun g ↦ ?_) h0
  rw [← preimage_smul_inv]
  exact Γ.preimage_smul_preimage_quotientMk U g⁻¹

/-- A property holds at almost every point of `Γ \ ℍ` exactly when it holds at the orbit of almost
every point of `ℍ`. -/
theorem ae_quotientMk_iff {p : orbitRel.Quotient Γ ℍ → Prop} :
    (∀ᵐ z : ℍ, p (Quotient.mk (orbitRel Γ ℍ) z)) ↔ ∀ᵐ x ∂Γ.quotientVolume, p x := by
  refine ⟨fun h ↦ ?_, fun h ↦ Γ.quasiMeasurePreserving_quotientMk.ae h⟩
  rw [ae_iff] at h ⊢
  refine measure_mono_null (fun x hx ↦ ?_) (nonpos_iff_eq_zero.mp
    ((Γ.quotientVolume_image_quotientMk_le _).trans_eq h))
  induction x using Quotient.inductionOn with | _ z => exact ⟨z, hx, rfl⟩

/-- A function on `Γ \ ℍ` is almost everywhere strongly measurable for `Γ.quotientVolume` if its
lift to `ℍ` is so for the invariant measure. -/
theorem aestronglyMeasurable_of_comp_quotientMk {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : orbitRel.Quotient Γ ℍ → E}
    (hf : AEStronglyMeasurable fun z ↦ f (Quotient.mk (orbitRel Γ ℍ) z)) :
    AEStronglyMeasurable f Γ.quotientVolume := by
  classical
  -- The null set on which the lift differs from a strongly measurable `g` has a null image `A` in
  -- `Γ \ ℍ`. Off the preimage of `A` the lift is strongly measurable, hence so is `f` off `A`.
  obtain ⟨g, hg, hfg⟩ := hf
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 hfg)
  have hAm := Γ.measurableSet_image_quotientMk hZm
  set A := Quotient.mk (orbitRel Γ ℍ) '' Z
  have hA0 : Γ.quotientVolume A = 0 :=
    nonpos_iff_eq_zero.1 ((Γ.quotientVolume_image_quotientMk_le Z).trans_eq hZ0)
  -- Replace `f` by a constant on the null set `A`.
  let e : E := g UpperHalfPlane.I
  have hlift : A.piecewise (fun _ ↦ e) f ∘ Quotient.mk (orbitRel Γ ℍ) =
      (Quotient.mk (orbitRel Γ ℍ) ⁻¹' A).piecewise (fun _ ↦ e) g := by
    funext z
    by_cases hz : Quotient.mk (orbitRel Γ ℍ) z ∈ A
    · simp [hz]
    · have : f (Quotient.mk (orbitRel Γ ℍ) z) = g z := by
        by_contra h
        exact hz (mem_image_of_mem _ (hZ h))
      simp [hz, this]
  have hmeas : StronglyMeasurable (A.piecewise (fun _ ↦ e) f) := by
    have h : StronglyMeasurable
        ((Quotient.mk (orbitRel Γ ℍ) ⁻¹' A).piecewise (fun _ ↦ e) g) :=
      stronglyMeasurable_const.piecewise (measurable_quotient_mk'' hAm) hg
    rw [← hlift] at h
    exact stronglyMeasurable_from_quotient.2 h
  refine ⟨_, hmeas, ?_⟩
  filter_upwards [compl_mem_ae_iff.2 hA0] with x hx
  exact (piecewise_eq_of_notMem _ _ _ hx).symm

/-- A function on `Γ \ ℍ` is locally integrable for `Γ.quotientVolume` if its lift to `ℍ` is so for
the invariant measure. -/
theorem locallyIntegrable_of_comp_quotientMk {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [ContinuousENorm E]
    {f : orbitRel.Quotient Γ ℍ → E}
    (hf : LocallyIntegrable fun z ↦ f (Quotient.mk (orbitRel Γ ℍ) z)) :
    LocallyIntegrable f Γ.quotientVolume := by
  intro x
  induction x using Quotient.inductionOn with | _ z =>
  obtain ⟨U, hU, hfU⟩ := hf z
  refine ⟨_, isOpenQuotientMap_quotientMk.isOpenMap.image_mem_nhds hU,
    (Γ.aestronglyMeasurable_of_comp_quotientMk hf.aestronglyMeasurable).restrict, ?_⟩
  -- The image in `Γ \ ℍ` of a subset of `ℍ` has at most its hyperbolic area.
  have hle : Γ.quotientVolume.restrict (Quotient.mk (orbitRel Γ ℍ) '' U) ≤
      (volume.restrict U).map (Quotient.mk (orbitRel Γ ℍ)) := Measure.le_iff.2 fun A hA ↦ by
    rw [Measure.restrict_apply hA, Measure.map_apply measurable_quotient_mk'' hA,
      Measure.restrict_apply (measurable_quotient_mk'' hA), ← image_preimage_inter]
    exact Γ.quotientVolume_image_quotientMk_le _
  rw [hasFiniteIntegral_def]
  exact (lintegral_mono' hle le_rfl).trans_lt ((lintegral_map_le _
    measurable_quotient_mk''.aemeasurable).trans_lt hfU.2)

/-- **The area of `Γ \ ℍ`** is the covolume of the effective image of `Γ` in `PSL(2, ℝ)`. -/
theorem quotientVolume_univ :
    Γ.quotientVolume univ = covolume (Γ.map sl2zToPSL2R) ℍ := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  rw [Γ.quotientVolume_apply hs MeasurableSet.univ, preimage_univ, univ_inter,
    hs.covolume_eq_volume]

/-- **The area of `Γ \ ℍ` for `Γ` of finite index** is `[SL(2, ℤ) : ±Γ] · π / 3`: the index of
`Γ` with `-I` adjoined times the area `π / 3` of the level-one quotient. -/
theorem quotientVolume_univ_eq_withCenter_index_mul [Γ.FiniteIndex] :
    Γ.quotientVolume univ = Γ.withCenter.index * ENNReal.ofReal (Real.pi / 3) := by
  have : (Γ.map sl2zToPSL2R).IsFiniteRelIndex psl2zToPSL2R.range :=
    ⟨by rw [relIndex_map_sl2zToPSL2R]; exact FiniteIndex.index_ne_zero⟩
  rw [quotientVolume_univ, covolume_eq_index_mul_covolume Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R,
    ← relIndex, relIndex_map_sl2zToPSL2R, TauCeti.ModularGroup.covolume_psl2zToPSL2RRange]

/-- For `Γ` of finite index, in particular for a congruence subgroup, the quotient `Γ \ ℍ` has
finite hyperbolic area. -/
instance instIsFiniteMeasureQuotientVolume [Γ.FiniteIndex] : IsFiniteMeasure Γ.quotientVolume :=
  ⟨by
    rw [Γ.quotientVolume_univ_eq_withCenter_index_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top⟩

/-- **Bounded invariant functions descend to `Lᵖ(Γ \ ℍ, μ_Γ)`.** For `Γ` of finite index, an
almost everywhere strongly measurable, `Γ`-invariant function `g` on `ℍ` that is bounded almost
everywhere is the lift of a class `u` in `Lᵖ(Γ \ ℍ, μ_Γ)`, for every `p`: `u` takes the value `g z`
at the orbit of almost every `z ∈ ℍ`. -/
theorem exists_Lp_ae_eq_of_ae_norm_le [Γ.FiniteIndex] {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {g : ℍ → E} (hg : AEStronglyMeasurable g)
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, g (γ • z) = g z) {C : ℝ} (hC : ∀ᵐ z : ℍ, ‖g z‖ ≤ C) :
    ∃ u : Lp E p Γ.quotientVolume, ∀ᵐ z : ℍ, u (Quotient.mk (orbitRel Γ ℍ) z) = g z := by
  let f : orbitRel.Quotient Γ ℍ → E := Quotient.lift g <| by
    rintro _ z ⟨γ, rfl⟩
    exact hinv γ γ.property z
  have hf : MemLp f p Γ.quotientVolume :=
    .of_bound (Γ.aestronglyMeasurable_of_comp_quotientMk hg) C (Γ.ae_quotientMk_iff.1 hC)
  exact ⟨hf.toLp f, Γ.quasiMeasurePreserving_quotientMk.ae hf.coeFn_toLp⟩

/-- The hyperbolic measure on `Γ \ ℍ` is nonzero: the quotient has positive area. -/
instance instNeZeroQuotientVolume : NeZero Γ.quotientVolume :=
  ⟨Measure.measure_univ_pos.mp <| by
    rw [quotientVolume_univ]
    exact MeasureTheory.covolume_pos <|
      Measure.measure_univ_pos.mp <| isOpen_univ.measure_pos _ univ_nonempty⟩

/-- **Integration over `Γ \ ℍ`** of an almost everywhere measurable nonnegative function is
integration of its lift over any fundamental domain of the effective image of `Γ`. -/
theorem lintegral_quotientVolume {s : Set ℍ} (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s)
    {f : orbitRel.Quotient Γ ℍ → ℝ≥0∞} (hf : AEMeasurable f Γ.quotientVolume) :
    ∫⁻ x, f x ∂Γ.quotientVolume = ∫⁻ z in s, f (Quotient.mk (orbitRel Γ ℍ) z) := by
  rw [Γ.quotientVolume_eq_map_restrict hs] at hf ⊢
  exact lintegral_map' hf measurable_quotient_mk''.aemeasurable

/-- **Integration over `Γ \ ℍ`** of an almost everywhere strongly measurable function is
integration of its lift over any fundamental domain of the effective image of `Γ`. -/
theorem integral_quotientVolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℍ} (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s)
    {f : orbitRel.Quotient Γ ℍ → E} (hf : AEStronglyMeasurable f Γ.quotientVolume) :
    ∫ x, f x ∂Γ.quotientVolume = ∫ z in s, f (Quotient.mk (orbitRel Γ ℍ) z) := by
  rw [Γ.quotientVolume_eq_map_restrict hs] at hf ⊢
  exact integral_map measurable_quotient_mk''.aemeasurable hf

/-- **The area of `Γ \ ℍ` for `Γ` of finite index containing `-I`** is `[SL(2, ℤ) : Γ] · π / 3`.
This applies to `SL(2, ℤ)`, `Γ₀(N)` and `Γ(2)`. -/
theorem quotientVolume_univ_eq_index_mul_of_neg_one_mem [Γ.FiniteIndex] (h : -1 ∈ Γ) :
    Γ.quotientVolume univ = Γ.index * ENNReal.ofReal (Real.pi / 3) := by
  rw [quotientVolume_univ_eq_withCenter_index_mul,
    withCenter_eq_self_iff.mpr (Matrix.SpecialLinearGroup.center_le_iff_neg_one_mem.mpr h)]

/-- **The area of the level-one quotient** `SL(2, ℤ) \ ℍ` is `π / 3`. -/
theorem quotientVolume_top_univ :
    (⊤ : Subgroup SL(2, ℤ)).quotientVolume univ = ENNReal.ofReal (Real.pi / 3) := by
  rw [quotientVolume_univ_eq_index_mul_of_neg_one_mem _ (mem_top _), index_top, Nat.cast_one,
    one_mul]

end Subgroup

namespace CongruenceSubgroup

/-- **The area of `Γ(2) \ ℍ`** is `2π`: the group `Γ(2)` contains `-I` and has index
`|SL(2, ℤ/2ℤ)| = 6`. -/
theorem quotientVolume_Gamma_two_univ :
    (Gamma 2).quotientVolume Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [Subgroup.quotientVolume_univ_eq_index_mul_of_neg_one_mem _
    (neg_one_mem_Gamma_iff.mpr dvd_rfl), index_Gamma_two, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by norm_num)]
  ring_nf

/-- **The area of `Γ₀(N) \ ℍ`** is `[SL(2, ℤ) : Γ₀(N)] · π / 3`: the group `Γ₀(N)` contains
`-I`. -/
theorem quotientVolume_Gamma0_univ {N : ℕ} [NeZero N] :
    (Gamma0 N).quotientVolume univ = (Gamma0 N).index * ENNReal.ofReal (Real.pi / 3) :=
  Subgroup.quotientVolume_univ_eq_index_mul_of_neg_one_mem _ (by simp [Gamma0_mem])

/-- **Dedekind's form of the area of `Γ₀(N) \ ℍ`**: `(π / 3) · N · ∏_{p ∣ N} (1 + 1 / p)`. -/
theorem quotientVolume_Gamma0_univ_eq_mul_prod {N : ℕ} [NeZero N] :
    (Gamma0 N).quotientVolume univ =
      ENNReal.ofReal (Real.pi / 3 * N * ∏ p ∈ N.primeFactors, (1 + (p : ℝ)⁻¹)) := by
  rw [quotientVolume_Gamma0_univ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Gamma0_index_eq_mul_prod_one_add_inv]
  ring_nf

end CongruenceSubgroup
