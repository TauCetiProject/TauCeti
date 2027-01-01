/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Olivine.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.Homeomorph
import TauCeti.AlgebraicGeometry.AdicSpace.Cont.DenseRange
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Bases

/-!
# The olivine spectrum is unchanged by completion

For a Huber ring `A` with a compatible uniform structure and any subring `A⁺ ⊆ A`, pullback along
the completion map `ι : A → Â` is a homeomorphism of olivine spectra

```text
Spo(Â, Â⁺) ≃ₜ Spo(A, A⁺),
```

where `Â⁺ = TauCeti.Huber.completionPlus A⁺` is the closure of the image of `A⁺` (Gleason,
Proposition 2.10). This is the olivine counterpart of Wedhorn's Proposition 7.48 for adic
spectra, `TauCeti.ValuationSpectrum.spaCompletionHomeomorph`, and it lets statements about the
olivine spectrum of a Huber pair be proved for complete pairs.

Most of the argument works for a continuous ring homomorphism `φ : A →+* B` with dense image, for
any topology on the ring `A`. If addition on `B` is separately continuous, a continuous point is
determined by its pullback
(`TauCeti.ValuationSpectrum.IsContinuous.eq_of_comap_eq_of_denseRange`), so pullback of olivine
spectra is injective. If `B` is a Huber ring, it is also inducing. The classical localizations
come from the adic spectrum, where pullback is inducing
(`TauCeti.ValuationSpectrum.isInducing_spaComap_of_denseRange`). For an analytic localization
`N(b₁ ≪ b₂)` of `Spo(B, B⁺)` and a point `x` in it, choose a pair of
definition `(B₀, I)` and an `n` with `|Iⁿ|ʰ_x < |b₂|ʰ_x`, and write `bⱼ = φ aⱼ + ∑ z cⱼ(z)` with
`z` running over generators of `I` and `cⱼ(z) ∈ Iⁿ`. Wherever `|cⱼ(z)|ʰ ≤ |b₂|ʰ ≠ 0`, the
topologically nilpotent `z` make `|bⱼ - φ aⱼ|ᵃ < |b₂|ᵃ`, and there `N(b₁ ≪ b₂)` agrees with the
pullback of `N(a₁ ≪ a₂)`. Finally, if addition on `B` is separately continuous, pullback of olivine
spectra is surjective as soon as pullback of adic spectra is: both components of a point lift, and
the lifted generization keeps rank at most one and the support of the lifted point
(`TauCeti.ValuationSpectrum.isRankLeOne_of_isRankLeOne_comap`,
`TauCeti.ValuationSpectrum.IsContinuous.specializes_of_comap_specializes_of_denseRange`,
`TauCeti.ValuationSpectrum.supp_eq_of_specializes_of_denseRange`). For the completion map this
surjectivity is that of `spaCompletionHomeomorph`.

## Main results

* `TauCeti.OlivineSpectrum.comap_injective_of_denseRange`: pullback along a map with dense image
  is injective if addition on the target is separately continuous.
* `TauCeti.OlivineSpectrum.isInducing_comap_of_denseRange`: it is inducing if the target is a
  Huber ring.
* `TauCeti.OlivineSpectrum.comap_surjective_of_surjective_spaComap`: it is surjective when
  pullback of adic spectra is and addition on the target is separately continuous.
* `TauCeti.OlivineSpectrum.completionHomeomorph`: the olivine spectrum is unchanged by
  completion.
* `TauCeti.OlivineSpectrum.toSpa_completionHomeomorph`: it lies over the completion
  homeomorphism of adic spectra.

## References

* I. Gleason, *Specialization maps for Scholze's category of diamonds*, arXiv:2012.05483,
  §2.2, Proposition 2.10.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Proposition 7.48.
-/

public section

namespace TauCeti.OlivineSpectrum

open ValuationSpectrum Topology Huber UniformSpace

section DenseRange

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]
  {Aplus : Subring A} {Bplus : Subring B} {φ : A →+* B}

/-- **Pullback along a map with dense image is injective** on olivine spectra, for any topology on
the source and separately continuous addition on the target. -/
theorem comap_injective_of_denseRange [SeparatelyContinuousAdd B]
    (hφc : Continuous φ) (hφ : DenseRange φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    Function.Injective (comap φ hφc hplus : OlivineSpectrum Bplus → OlivineSpectrum Aplus) := by
  intro x y hxy
  have hcont {v : Spv B} (hv : v ∈ spa Bplus) : v.IsContinuous := ((mem_spa_iff Bplus v).mp hv).1
  ext1
  · exact (hcont x.point_mem_spa).eq_of_comap_eq_of_denseRange (hcont y.point_mem_spa) hφ
      (by simpa using congrArg point hxy)
  · exact (hcont x.generization_mem_spa).eq_of_comap_eq_of_denseRange
      (hcont y.generization_mem_spa) hφ (by simpa using congrArg generization hxy)

variable [IsTopologicalRing B] [IsHuberRing B]

/-- A classical localization of `Spo(B, B⁺)` is a neighbourhood of each of its points for the
topology induced by pullback along a map with dense image. -/
private theorem classicalLocalization_mem_comap_nhds (hφc : Continuous φ) (hφ : DenseRange φ)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) {b₁ b₂ : B} {x : OlivineSpectrum Bplus}
    (hx : x ∈ classicalLocalization Bplus b₁ b₂) :
    classicalLocalization Bplus b₁ b₂ ∈
      Filter.comap (comap φ hφc hplus) (𝓝 (comap φ hφc hplus x)) := by
  obtain ⟨W, hW, hWeq⟩ := (isInducing_spaComap_of_denseRange hφc hφ Aplus Bplus hplus).isOpen_iff.mp
    ((isOpen_basicOpen b₁ b₂).preimage continuous_subtypeVal)
  refine Filter.mem_comap.mpr ⟨toSpa ⁻¹' W, (hW.preimage continuous_toSpa).mem_nhds ?_, ?_⟩
  · rwa [Set.mem_preimage, toSpa_comap, ← Set.mem_preimage, hWeq, ← Set.mem_preimage,
      toSpa_preimage_basicOpen]
  · intro y hy
    rwa [Set.mem_preimage, Set.mem_preimage, toSpa_comap, ← Set.mem_preimage, hWeq,
      ← Set.mem_preimage, toSpa_preimage_basicOpen] at hy

omit [IsTopologicalRing B] [IsHuberRing B] in
/-- If each `tᵢ` is topologically nilpotent and `|cᵢ|ʰ ≤ |s|ʰ ≠ 0`, then
`|∑ tᵢ cᵢ|ᵃ < |s|ᵃ`. -/
private theorem generization_valuation_sum_lt {ι : Type*} (x : OlivineSpectrum Bplus)
    {G : Finset ι} {t c : ι → B} {s : B} (ht : ∀ i ∈ G, IsTopologicallyNilpotent (t i))
    (hc : ∀ i ∈ G, x ∈ classicalLocalization Bplus (c i) s) (hs : x.point.valuation s ≠ 0) :
    x.generization.valuation (∑ i ∈ G, t i * c i) < x.generization.valuation s := by
  have hs' : x.generization.valuation s ≠ 0 := by
    rwa [Ne, valuation_eq_zero_iff_of_supp_eq x.supp_generization]
  refine Valuation.map_sum_lt _ hs' fun i hi ↦ ?_
  rw [map_mul]
  calc x.generization.valuation (t i) * x.generization.valuation (c i)
      ≤ x.generization.valuation (t i) * x.generization.valuation s :=
        mul_le_mul_of_nonneg_left (valuation_le_of_specializes_of_supp_eq
          x.generization_specializes x.supp_generization
          (mem_classicalLocalization_iff.mp (hc i hi)).1) zero_le
    _ < 1 * x.generization.valuation s := mul_lt_mul_of_pos_right
        (x.generization_valuation_lt_one_of_isTopologicallyNilpotent (ht i hi))
        (pos_iff_ne_zero.mpr hs')
    _ = x.generization.valuation s := one_mul _

omit [IsTopologicalRing B] [IsHuberRing B] in
/-- Changing `b₁` and `b₂` by elements whose `|·|ᵃ` is below `|b₂|ᵃ` does not change membership in
the analytic localization `N(b₁ ≪ b₂)`. -/
private theorem mem_analyticLocalization_iff_of_sub_lt (y : OlivineSpectrum Bplus)
    {b₁ b₂ a₁ a₂ : B} (h₁ : y.generization.valuation (b₁ - a₁) < y.generization.valuation b₂)
    (h₂ : y.generization.valuation (b₂ - a₂) < y.generization.valuation b₂) :
    y ∈ analyticLocalization Bplus b₁ b₂ ↔ y ∈ analyticLocalization Bplus a₁ a₂ := by
  set v := y.generization.valuation
  rw [mem_analyticLocalization_iff, mem_analyticLocalization_iff,
    v.map_eq_of_sub_lt (x := b₂) (y := a₂) (by rwa [Valuation.map_sub_swap])]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← sub_sub_cancel b₁ a₁]
    exact (v.map_sub _ _).trans_lt (max_lt h h₁)
  · rw [← sub_add_cancel b₁ a₁]
    exact v.map_add_lt h₁ h

/-- An analytic localization of `Spo(B, B⁺)` is a neighbourhood of each of its points for the
topology induced by pullback along a map with dense image. -/
private theorem analyticLocalization_mem_comap_nhds (hφc : Continuous φ) (hφ : DenseRange φ)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) {b₁ b₂ : B} {x : OlivineSpectrum Bplus}
    (hx : x ∈ analyticLocalization Bplus b₁ b₂) :
    analyticLocalization Bplus b₁ b₂ ∈
      Filter.comap (comap φ hφc hplus) (𝓝 (comap φ hφc hplus x)) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  obtain ⟨G, hG⟩ := P.fg_idealOfDefinition
  have htn (z : P.ringOfDefinition) (hz : z ∈ G) : IsTopologicallyNilpotent (z : B) :=
    P.isTopologicallyNilpotent_of_mem_idealOfDefinition (hG ▸ Ideal.subset_span hz)
  rw [mem_analyticLocalization_iff] at hx
  have hb₂ : x.point.valuation b₂ ≠ 0 := by
    rw [Ne, ← valuation_eq_zero_iff_of_supp_eq x.supp_generization]
    exact (zero_le.trans_lt hx).ne'
  -- some `Iⁿ` on which `|·|ʰ` stays below `|b₂|ʰ` at `x`
  have hcont := (isContinuous_def _).mp ((mem_spa_iff Bplus _).mp x.point_mem_spa).1
  obtain ⟨n, -, hn⟩ := P.hasBasis_nhds_zero.mem_iff.mp
    ((Valuation.isContinuous_def.mp hcont b₂).mem_nhds
      (by rw [Set.mem_ofPred_eq, map_zero]; exact pos_iff_ne_zero.mpr hb₂))
  -- write `bⱼ = φ aⱼ + ∑ z cⱼ(z)` with `z` running over generators of `I` and `cⱼ(z) ∈ Iⁿ`
  obtain ⟨a₁, c₁, hc₁, hsum₁⟩ := P.exists_sum_mul_eq_sub_of_denseRange hφ hG n b₁
  obtain ⟨a₂, c₂, hc₂, hsum₂⟩ := P.exists_sum_mul_eq_sub_of_denseRange hφ hG n b₂
  -- where `|cⱼ(z)|ʰ ≤ |b₂|ʰ ≠ 0`, the localizations `N(b₁ ≪ b₂)` and `N(φ a₁ ≪ φ a₂)` agree
  let U := classicalLocalization Bplus b₂ b₂ ∩ ⋂ z ∈ G,
    (classicalLocalization Bplus (c₁ z) b₂ ∩ classicalLocalization Bplus (c₂ z) b₂)
  have key {y : OlivineSpectrum Bplus} (hy : y ∈ U) :
      y ∈ analyticLocalization Bplus b₁ b₂ ↔ y ∈ analyticLocalization Bplus (φ a₁) (φ a₂) := by
    simp only [U, Set.mem_inter_iff, Set.mem_iInter] at hy
    have hs := (mem_classicalLocalization_iff.mp hy.1).2
    refine mem_analyticLocalization_iff_of_sub_lt y ?_ ?_
    · rw [← hsum₁]
      exact generization_valuation_sum_lt y htn (fun z hz ↦ (hy.2 z hz).1) hs
    · rw [← hsum₂]
      exact generization_valuation_sum_lt y htn (fun z hz ↦ (hy.2 z hz).2) hs
  have hxU : x ∈ U := by
    have hxc {c : B} (hc : c ∈ P.idealImage n) : x ∈ classicalLocalization Bplus c b₂ :=
      mem_classicalLocalization_iff.mpr ⟨(hn hc).le, hb₂⟩
    simp only [U, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨mem_classicalLocalization_iff.mpr ⟨le_rfl, hb₂⟩, fun z _ ↦ ⟨hxc (hc₁ z), hxc (hc₂ z)⟩⟩
  have hUmem : U ∈ Filter.comap (comap φ hφc hplus) (𝓝 (comap φ hφc hplus x)) := by
    simp only [U, Set.mem_inter_iff, Set.mem_iInter] at hxU
    refine Filter.inter_mem (classicalLocalization_mem_comap_nhds hφc hφ hplus hxU.1)
      ((Filter.biInter_finset_mem G).mpr fun z hz ↦ Filter.inter_mem ?_ ?_)
    exacts [classicalLocalization_mem_comap_nhds hφc hφ hplus (hxU.2 z hz).1,
      classicalLocalization_mem_comap_nhds hφc hφ hplus (hxU.2 z hz).2]
  -- so the pullback of `N(a₁ ≪ a₂)`, cut down to the classical conditions, does the job
  have hN : analyticLocalization Aplus a₁ a₂ ∈ 𝓝 (comap φ hφc hplus x) := by
    refine (isOpen_analyticLocalization a₁ a₂).mem_nhds ?_
    rw [← Set.mem_preimage, comap_preimage_analyticLocalization, ← key hxU]
    exact mem_analyticLocalization_iff.mpr hx
  filter_upwards [Filter.preimage_mem_comap hN, hUmem] with y hyN hyU
  rw [Set.mem_preimage, ← Set.mem_preimage, comap_preimage_analyticLocalization] at hyN
  exact (key hyU).mpr hyN

/-- **Pullback along a map with dense image into a Huber ring is inducing** on olivine
spectra. -/
theorem isInducing_comap_of_denseRange (hφc : Continuous φ) (hφ : DenseRange φ)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) : IsInducing (comap φ hφc hplus) := by
  -- for the topology induced by the pullback, a neighbourhood of each of its points is open
  have hopen (s : Set (OlivineSpectrum Bplus))
      (hs : ∀ x ∈ s, s ∈ Filter.comap (comap φ hφc hplus) (𝓝 (comap φ hφc hplus x))) :
      IsOpen[TopologicalSpace.induced (comap φ hφc hplus) inferInstance] s := by
    refine (@isOpen_iff_mem_nhds _ (TopologicalSpace.induced (comap φ hφc hplus) inferInstance)
      s).mpr fun x hx ↦ ?_
    rw [nhds_induced]
    exact hs x hx
  refine (continuous_comap φ hφc hplus).isInducing_of_eq_generateFrom rfl ?_
  rintro _ (⟨b₁, b₂, rfl⟩ | ⟨b₁, b₂, rfl⟩) <;> refine isOpen_induced_iff.mp (hopen _ fun x hx ↦ ?_)
  exacts [classicalLocalization_mem_comap_nhds hφc hφ hplus hx,
    analyticLocalization_mem_comap_nhds hφc hφ hplus hx]

omit [IsTopologicalRing B] [IsHuberRing B] in
/-- **Pullback along a map with dense image is surjective on olivine spectra** as soon as it is
surjective on adic spectra, if addition on the target is separately continuous: the lift of the
rank-at-most-one component keeps its rank and the support of the lift of the point. -/
theorem comap_surjective_of_surjective_spaComap [SeparatelyContinuousAdd B]
    (hφc : Continuous φ) (hφ : DenseRange φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (hsurj : Function.Surjective (spaComap φ hφc Aplus Bplus hplus)) :
    Function.Surjective (comap φ hφc hplus : OlivineSpectrum Bplus → OlivineSpectrum Aplus) := by
  intro x
  obtain ⟨h, hh⟩ := hsurj x.toSpa
  obtain ⟨a, ha⟩ := hsurj ⟨x.generization, x.generization_mem_spa⟩
  have hh' : ValuationSpectrum.comap φ h.val = x.point := by
    rw [← spaComap_val φ hφc Aplus Bplus hplus, hh, coe_toSpa]
  have ha' : ValuationSpectrum.comap φ a.val = x.generization := by
    rw [← spaComap_val φ hφc Aplus Bplus hplus, ha]
  have hcont (v : spa Bplus) : v.val.IsContinuous := ((mem_spa_iff Bplus _).mp v.prop).1
  have hspec : a.val ⤳ h.val :=
    (hcont a).specializes_of_comap_specializes_of_denseRange (hcont h) hφ
      (by rw [ha', hh']; exact x.generization_specializes)
  refine ⟨⟨h.val, a.val, h.prop, a.prop,
    isRankLeOne_of_isRankLeOne_comap hφ (hcont a) (by rw [ha']; exact x.isRankLeOne_generization),
    hspec, supp_eq_of_specializes_of_denseRange hφ (hcont a) (hcont h) hspec
      (by rw [ha', hh', x.supp_generization])⟩, ?_⟩
  ext1
  · simpa using hh'
  · simpa using ha'

end DenseRange

section Completion

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsHuberRing A]

variable (Aplus : Subring A) in
/-- **Gleason, Proposition 2.10.** Pullback along the completion map is a homeomorphism
`Spo(Â, Â⁺) ≃ₜ Spo(A, A⁺)`, where `Â⁺` is the closure of the image of `A⁺`. -/
noncomputable def completionHomeomorph :
    OlivineSpectrum (completionPlus Aplus) ≃ₜ OlivineSpectrum Aplus :=
  (Equiv.ofBijective
    (comap Completion.coeRingHom Completion.continuous_coeRingHom
      fun _ ha ↦ map_mem_completionPlus ha)
    ⟨comap_injective_of_denseRange _ Completion.denseRange_coe _,
      comap_surjective_of_surjective_spaComap _ Completion.denseRange_coe _
        (by simpa using (spaCompletionHomeomorph Aplus).surjective)⟩).toHomeomorphOfIsInducing
    (isInducing_comap_of_denseRange _ Completion.denseRange_coe _)

/-- The completion homeomorphism is pullback along the completion map. -/
@[simp]
theorem completionHomeomorph_apply {Aplus : Subring A}
    (x : OlivineSpectrum (completionPlus Aplus)) :
    completionHomeomorph Aplus x =
      comap Completion.coeRingHom Completion.continuous_coeRingHom
        (fun _ ha ↦ map_mem_completionPlus ha) x :=
  (rfl)

/-- The completion homeomorphism of olivine spectra lies over that of adic spectra. -/
theorem toSpa_completionHomeomorph {Aplus : Subring A}
    (x : OlivineSpectrum (completionPlus Aplus)) :
    (completionHomeomorph Aplus x).toSpa = spaCompletionHomeomorph Aplus x.toSpa := by
  rw [completionHomeomorph_apply, toSpa_comap, spaCompletionHomeomorph_apply]

end Completion

end TauCeti.OlivineSpectrum
