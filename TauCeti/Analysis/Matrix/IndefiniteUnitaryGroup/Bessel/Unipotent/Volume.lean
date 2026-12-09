/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.FreeEntries
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Haar
public import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# The measure `μ_U` on the unipotent Bessel group `U`

Let `U = TauCeti.besselU ϱ (middleGram N)` be the group of complex isometries of the split form of
`diag(1_κ, -N)` that are block upper unitriangular for the levels, for `N` real and nonzero. Its
free entries (`Matrix.besselUFreeEntries`) are injective and onto on `U`
(`TauCeti.injective_besselUFreeEntries`, `TauCeti.surjective_besselUFreeEntries`), and continuous on
the Polish space `U`, so they are a measurable equivalence
`TauCeti.besselUFreeEntriesMeasurableEquiv` from `U` onto `TauCeti.BesselUFreeCoords ϱ κ`. The
measure `μ_U = TauCeti.besselUVolume ϱ κ N` is the pull-back of Lebesgue measure along the free
entries, and the free entries carry it to Lebesgue measure.

Right translation by `g ∈ U` acts on the free entries by the affine map `c ↦ L_g c + c(g)`
(`TauCeti.besselUFreeEntries_mul`), which preserves Lebesgue measure, so `μ_U` is right
invariant; this holds for every `N ≠ 0`, as it only uses that the free entries are injective. As
every Haar measure `ν` on `U` is right invariant
(`TauCeti.isMulRightInvariant_of_isHaarMeasure_besselU`), `μ_U = d • ν` for some `d ∈ [0, ∞]`
(`MeasureTheory.Measure.exists_eq_smul_of_isMulRightInvariant`), with `d ≠ 0` as `μ_U` is not zero
and `d ≠ ∞` as `μ_U` is finite on the compact neighbourhoods of `1`, whose images under the free
entries are compact. So `μ_U` is a Haar measure on `U`, and the results of
`TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Haar` apply to it.

## Main definitions

* `TauCeti.besselUFreeEntriesMeasurableEquiv`: the free entries as a measurable equivalence from
  `U` onto `TauCeti.BesselUFreeCoords ϱ κ`.
* `TauCeti.besselUVolume ϱ κ N`: the measure `μ_U` on `U`.

## Main results

* `TauCeti.measurePreserving_besselUFreeEntriesMeasurableEquiv`: the free entries carry `μ_U` to
  Lebesgue measure.
* `TauCeti.isMulRightInvariant_besselUVolume`: `μ_U` is right invariant, for every `N ≠ 0`.
* `TauCeti.exists_besselUVolume_eq_smul`: `μ_U = d • ν` with `0 < d < ∞`, for every Haar measure
  `ν` on `U`.
* `TauCeti.isHaarMeasure_besselUVolume`: `μ_U` is a Haar measure on `U`.

## References

* The measure follows the community repository
  https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean) at revision `bc0e48a9c6`: file
  `src/Lib/DiscreteSeries/Bessel/Basic.lean`, declaration `New.Shape.besselHaar`, and file
  `src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean`, declarations
  `New.RealPlace.measurePreserving_freeEntries_besselHaar`,
  `New.RealPlace.exists_measurePreserving_freeEntries` and
  `New.RealPlace.IsUnimodularHaar.of_freeEntries`. There the measure is the image of the product of
  Lebesgue measure on the frame block and `μ⁰` under a parametrisation of `U`, for `N = 1`, and is
  shown to be carried to Lebesgue measure by the free entries; here it is the pull-back of Lebesgue
  measure along the free entries, which are shown to be onto by lifting the frame block, for every
  real `N ≠ 0`.
* H. Xue, *Bessel models for real unitary groups: the tempered case*, Duke Math. J. 172 (2023).
-/

public section

open Matrix MeasureTheory Measure

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}

/-- The free entries of the elements of the unipotent Bessel group `U` depend continuously on
them. -/
theorem continuous_besselUFreeEntries_besselU :
    Continuous fun u : besselU ϱ (middleGram (κ := κ) N) ↦
      besselUFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :=
  continuous_besselUFreeEntries.comp
    (Units.continuous_val.comp (continuous_subtypeVal.comp continuous_subtypeVal))

variable [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) N))]

variable (ϱ κ N) in
/-- The measure `μ_U` on the unipotent Bessel group `U`: the pull-back of Lebesgue measure on
`TauCeti.BesselUFreeCoords ϱ κ` along the free entries. -/
noncomputable def besselUVolume : Measure (besselU ϱ (middleGram (κ := κ) N)) :=
  volume.comap fun u ↦
    besselUFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

omit [BorelSpace (besselU ϱ (middleGram (κ := κ) N))] in
/-- The defining equation of `TauCeti.besselUVolume`. -/
theorem besselUVolume_def :
    besselUVolume ϱ κ N = volume.comap fun u : besselU ϱ (middleGram (κ := κ) N) ↦
      besselUFreeEntries
        ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :=
  (rfl)

/-- **`μ_U` is σ-finite**, being the pull-back of Lebesgue measure along the continuous free
entries. -/
instance sigmaFinite_besselUVolume : SigmaFinite (besselUVolume ϱ κ N) :=
  SigmaFinite.comap _ continuous_besselUFreeEntries_besselU.measurable.nullMeasurable

variable [NeZero N]

/-- The unipotent Bessel group `U` of the split form of `diag(1_κ, -N)`, for `N ≠ 0`, is a Polish
space, being closed in the matrices. -/
instance polishSpace_besselU : PolishSpace (besselU ϱ (middleGram (κ := κ) N)) :=
  ((unitaryGroupOf.isClosedEmbedding_val
    (isUnit_splitGram ϱ (isUnit_middleGram (κ := κ) (NeZero.ne N).isUnit))).comp
      (isClosed_besselU (middleGram (κ := κ) N)).isClosedEmbedding_subtypeVal).polishSpace

/-- **The free entries are a measurable equivalence from the unipotent Bessel group `U` onto
`TauCeti.BesselUFreeCoords ϱ κ`**, for the split form of `diag(1_κ, -N)` with `N` real and
nonzero. -/
noncomputable def besselUFreeEntriesMeasurableEquiv (hNs : star N = N) :
    besselU ϱ (middleGram (κ := κ) N) ≃ᵐ BesselUFreeCoords ϱ κ where
  toEquiv := .ofBijective _
    ⟨injective_besselUFreeEntries (NeZero.ne N), surjective_besselUFreeEntries (NeZero.ne N) hNs⟩
  measurable_toFun := continuous_besselUFreeEntries_besselU.measurable
  measurable_invFun s hs := by
    -- the inverse image of `s` is the image of `s` under the free entries, a measurable embedding
    rw [← Equiv.image_eq_preimage_symm]
    exact (continuous_besselUFreeEntries_besselU.measurableEmbedding
      (injective_besselUFreeEntries (NeZero.ne N))).measurableSet_image' hs

/-- The measurable equivalence `TauCeti.besselUFreeEntriesMeasurableEquiv` sends `u` to its free
entries. -/
@[simp] theorem besselUFreeEntriesMeasurableEquiv_apply (hNs : star N = N)
    (u : besselU ϱ (middleGram (κ := κ) N)) :
    besselUFreeEntriesMeasurableEquiv hNs u =
      besselUFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :=
  (rfl)

/-- **The free entries carry `μ_U` to Lebesgue measure**, as the measurable equivalence
`TauCeti.besselUFreeEntriesMeasurableEquiv`, for the split form of `diag(1_κ, -N)` with `N` real
and nonzero. -/
theorem measurePreserving_besselUFreeEntriesMeasurableEquiv (hNs : star N = N) :
    MeasurePreserving (besselUFreeEntriesMeasurableEquiv (ϱ := ϱ) (κ := κ) hNs)
      (besselUVolume ϱ κ N) volume := by
  refine ⟨(besselUFreeEntriesMeasurableEquiv hNs).measurable, ?_⟩
  rw [besselUVolume_def, ← funext (besselUFreeEntriesMeasurableEquiv_apply hNs),
    (besselUFreeEntriesMeasurableEquiv hNs).measurableEmbedding.map_comap,
    (besselUFreeEntriesMeasurableEquiv hNs).surjective.range_eq, Measure.restrict_univ]

/-- **`μ_U` is right invariant**, for the split form of `diag(1_κ, -N)` with `N ≠ 0`: right
translation by `g` acts on the free entries by `c ↦ L_g c + c(g)`, which preserves Lebesgue
measure. -/
instance isMulRightInvariant_besselUVolume : (besselUVolume ϱ κ N).IsMulRightInvariant :=
  ⟨fun g ↦ by
    set c : besselU ϱ (middleGram (κ := κ) N) → BesselUFreeCoords ϱ κ := fun u ↦
      besselUFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
    have hG := (mem_besselU ϱ _).1 g.property
    have hc : MeasurableEmbedding c := continuous_besselUFreeEntries_besselU.measurableEmbedding
      (injective_besselUFreeEntries (NeZero.ne N))
    -- right translation by `g` is the affine map `A` in the free entries
    set A := fun q ↦ besselUFreeCoordsMulRight ((g : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) q + c g
    have hA : MeasurePreserving A := (measurePreserving_add_right volume (c g)).comp
      (measurePreserving_besselUFreeCoordsMulRight hG)
    have hcA (u : besselU ϱ (middleGram (κ := κ) N)) : c (u * g) = A (c u) := by
      simp only [c, A, Subgroup.coe_mul, Units.val_mul]
      exact besselUFreeEntries_mul ((mem_besselU ϱ _).1 u.property) hG
    ext s hs
    have himage : c '' ((· * g) ⁻¹' s) = A ⁻¹' (c '' s) := by
      ext q
      refine ⟨?_, fun ⟨v, hv, hvq⟩ ↦ ⟨v * g⁻¹, by simpa using hv, ?_⟩⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u * g, hu, hcA u⟩
      · refine (add_left_injective (c g)).comp (injective_besselUFreeCoordsMulRight hG) ?_
        -- both sides are `A` applied to the free entries of `v g⁻¹` and to `q`
        have h := hcA (v * g⁻¹)
        rw [inv_mul_cancel_right, hvq] at h
        exact h.symm
    rw [map_apply (measurable_mul_const g) hs, besselUVolume_def, hc.comap_apply,
      hc.comap_apply, himage, hA.measure_preimage (hc.measurableSet_image' hs).nullMeasurableSet]⟩

/-- **`μ_U` is a positive finite multiple of every Haar measure `ν` on `U`**, for the split form of
`diag(1_κ, -N)` with `N` real and nonzero. -/
theorem exists_besselUVolume_eq_smul (hNs : star N = N)
    (ν : Measure (besselU ϱ (middleGram (κ := κ) N))) [ν.IsHaarMeasure] :
    ∃ d : ENNReal, d ≠ 0 ∧ d ≠ ⊤ ∧ besselUVolume ϱ κ N = d • ν := by
  obtain ⟨d, hd⟩ := exists_eq_smul_of_isMulRightInvariant ν (ν := besselUVolume ϱ κ N)
  have he := measurePreserving_besselUFreeEntriesMeasurableEquiv (ϱ := ϱ) (κ := κ) hNs
  refine ⟨d, fun h0 ↦ ?_, fun htop ↦ ?_, hd⟩
  · -- `μ_U` has the total mass of Lebesgue measure
    have huniv := he.measure_preimage_equiv Set.univ
    rw [Set.preimage_univ, hd, h0, zero_smul] at huniv
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty huniv.symm
  · -- a compact neighbourhood `K` of `1` has finite `μ_U`-measure, its image being compact
    obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : besselU ϱ (middleGram (κ := κ) N))
    have hKc := hK.image continuous_besselUFreeEntries_besselU
    have hfin : besselUVolume ϱ κ N K < ⊤ := by
      calc besselUVolume ϱ κ N K
          ≤ besselUVolume ϱ κ N (besselUFreeEntriesMeasurableEquiv hNs ⁻¹'
            (besselUFreeEntriesMeasurableEquiv hNs '' K)) :=
            measure_mono (Set.subset_preimage_image _ _)
        _ = volume (besselUFreeEntriesMeasurableEquiv hNs '' K) :=
            he.measure_preimage_equiv _
        _ < ⊤ := hKc.measure_lt_top
    rw [hd, htop, smul_apply, smul_eq_mul,
      ENNReal.top_mul (measure_pos_of_mem_nhds ν hK1).ne'] at hfin
    exact hfin.false

/-- **`μ_U` is a Haar measure on the unipotent Bessel group `U`**, for the split form of
`diag(1_κ, -N)` with `N` real and nonzero. -/
theorem isHaarMeasure_besselUVolume (hNs : star N = N) : (besselUVolume ϱ κ N).IsHaarMeasure := by
  obtain ⟨d, hd0, hdtop, hd⟩ := exists_besselUVolume_eq_smul hNs (haar :
    Measure (besselU ϱ (middleGram (κ := κ) N)))
  rw [hd]
  exact IsHaarMeasure.smul _ hd0 hdtop

end TauCeti
