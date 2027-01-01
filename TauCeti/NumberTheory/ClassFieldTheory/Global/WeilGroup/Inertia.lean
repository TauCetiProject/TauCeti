/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Relative.Inertia
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Above
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes

/-!
# Inertia of the relative local Weil groups in the Weil groups of a number field

Let `K` be a number field with global Weil group `W_K`, the inverse limit of the relative Weil
groups `W_{L/K}`. For places `w` of `L` above `v` of `K`, let `I_{w/v}` be the inertia subgroup
`relativeLocalWeilInertia` of the relative local Weil group `W_{L_w/K_v}`, which is defined by the
transfer `W_{L_w/K_v} → K_vˣ`. This file studies the images of the groups `I_{w/v}` in `W_{L/K}`
under local Weil maps `W_{L_w/K_v} → W_{L/K}`, and the inverse images of these in `W_K`.

* If `w` is unramified over `v`, then the image of `I_{w/v}` in `W_{L/K}` is the image of the local
  unit group at `w`. So for almost all `v` it lies in the image of the local units above `v` in
  `C_L`, for all places `w` above `v`.
* Every neighbourhood of `1` in `W_K` contains, for some `L`, the inverse images of the local units
  above `v` for almost all `v`.
* Let `I v` be a family of subgroups of `W_K` such that for every `L` and almost all `v` the image
  of `I v` in `W_{L/K}` is contained in the image of `I_{w/v}` for some `w`. Then the subgroups
  `I v` shrink to `1` in `W_K`.

The file does not construct homomorphisms `W_{K_v} → W_K`, and it does not prove the condition on
the subgroups `I v` in the last statement for any family. This condition is what the images of the
inertia groups of the groups `W_{K_v}` under such homomorphisms are expected to satisfy, because
these homomorphisms lie over the local Weil maps `W_{L_w/K_v} → W_{L/K}` up to conjugation by `C_L`.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `map_relativeLocalWeilInertia_eq`: the image of the inertia subgroup of `W_{L_w/K_v}` in `W_{L/K}`
  at an unramified place, for all choices of the local Weil map.
* `eventually_map_relativeLocalWeilInertia_le`: this image lies in the image of the local units
  above `v`, for all places `w` above almost all `v`.
* `exists_eventually_comap_unitIdeleClassesAbove_subset`: neighbourhoods of `1` in `W_K` contain the
  inverse images of the local units above almost all `v`.
* `tendsto_smallSets_of_eventually_map_le_relativeLocalWeilInertia`: subgroups `I v` of `W_K` shrink
  to `1` if for every `L` and almost all `v` their images in `W_{L/K}` lie in the images of the
  inertia subgroups of the groups `W_{L_w/K_v}`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open Filter GroupExtension IsDedekindDomain NumberField TauCeti.GlobalNumberFields Topology
open scoped AdicCompletionExtension

namespace TauCeti.ClassFieldTheory

/-! ### The relative Weil group -/

section Relative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

section LocalMap

variable {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
  [w.asIdeal.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal]

/-- **The image of the inertia subgroup of `W_{L_w/K_v}` at an unramified place.** Let the place `w`
of `L` be unramified over the place `v` of `K`. Every homomorphism `φ : W_{L_w/K_v} → W_{L/K}` that
restricts to the map `L_wˣ → C_L` sends the inertia subgroup onto the classes of the ideles
concentrated at `w` whose component there is a local unit. So this image does not depend on the
choice of `φ`. -/
theorem map_relativeLocalWeilInertia_eq
    {φ : RelativeLocalWeilGroup (v.adicCompletion K) (w.adicCompletion L) →*
      RelativeGlobalWeilGroup K L}
    (hφ : ∀ b, φ ((relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).inl b) =
      (relativeGlobalWeilExtension K L).inl (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w b)) :
    (relativeLocalWeilInertia (v.adicCompletion K) (w.adicCompletion L)).map φ =
      ((unitFiltration (w.adicCompletion L) 0).map (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w)).map
        (relativeGlobalWeilExtension K L).inl := by
  rw [relativeLocalWeilInertia_eq_map_of_isUnramified, Subgroup.map_map, Subgroup.map_map]
  exact congrArg (Subgroup.map · _) (MonoidHom.ext hφ)

/-- At a place `w` of `L` that is unramified over the place `v` of `K`, every homomorphism
`φ : W_{L_w/K_v} → W_{L/K}` that restricts to the map `L_wˣ → C_L` sends the inertia subgroup into
the classes of the local units above `v`. -/
theorem map_relativeLocalWeilInertia_le
    {φ : RelativeLocalWeilGroup (v.adicCompletion K) (w.adicCompletion L) →*
      RelativeGlobalWeilGroup K L}
    (hφ : ∀ b, φ ((relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).inl b) =
      (relativeGlobalWeilExtension K L).inl (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w b)) :
    (relativeLocalWeilInertia (v.adicCompletion K) (w.adicCompletion L)).map φ ≤
      (unitIdeleClassesAbove L v).map (relativeGlobalWeilExtension K L).inl := by
  rw [map_relativeLocalWeilInertia_eq hφ]
  rw [← w.range_unitsMap_adicCompletionIntegers_eq_unitFiltration_zero]
  refine Subgroup.map_mono (Subgroup.map_le_iff_le_comap.2 ?_)
  rintro _ ⟨u, rfl⟩
  exact ofAdicCompletion_mem_unitIdeleClassesAbove v w u

end LocalMap

variable (K L) in
/-- **The inertia subgroups of the groups `W_{L_w/K_v}` map into the local units at almost all
places.** For all but finitely many finite places `v` of `K` and all places `w` of `L` above `v`,
every homomorphism `φ : W_{L_w/K_v} → W_{L/K}` that restricts to the map `L_wˣ → C_L`, for example
`relativeLocalWeilMap K L v w`, sends the inertia subgroup into the classes of the local units above
`v`. -/
theorem eventually_map_relativeLocalWeilInertia_le :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (w : HeightOneSpectrum (𝓞 L))
      [w.asIdeal.LiesOver v.asIdeal] (φ : RelativeLocalWeilGroup (v.adicCompletion K)
        (w.adicCompletion L) →* RelativeGlobalWeilGroup K L),
      (∀ b, φ ((relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).inl b) =
        (relativeGlobalWeilExtension K L).inl (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w b)) →
      (relativeLocalWeilInertia (v.adicCompletion K) (w.adicCompletion L)).map φ ≤
        (unitIdeleClassesAbove L v).map (relativeGlobalWeilExtension K L).inl := by
  filter_upwards [(Chebotarev.ramifiedPrimes K L).eventually_cofinite_notMem] with v hv w _ φ hφ
  have := (Chebotarev.notMem_ramifiedPrimes_iff_isUnramifiedIn v).1 hv w.asIdeal w.isPrime ‹_›
  exact map_relativeLocalWeilInertia_le hφ

end Relative

/-! ### The global Weil group -/

section Global

variable {K : Type} [Field K] [NumberField K]

/-- **Neighbourhoods of `1` in the global Weil group contain the local units at almost all places.**
Every neighbourhood of `1` in `W_K` contains, for some finite Galois extension `L/K` and all but
finitely many finite places `v` of `K`, the inverse image under `W_K → W_{L/K}` of the classes of
the local units above `v`. -/
theorem exists_eventually_comap_unitIdeleClassesAbove_subset {N : Set (GlobalWeilGroup K)}
    (hN : N ∈ 𝓝 1) :
    ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
        ((((unitIdeleClassesAbove L v).map (relativeGlobalWeilExtension K L).inl).comap
          (L.toIntermediateField.val.globalWeilToRelative :
            GlobalWeilGroup K →* RelativeGlobalWeilGroup K L) :
              Subgroup (GlobalWeilGroup K)) : Set (GlobalWeilGroup K)) ⊆ N := by
  obtain ⟨L, hL⟩ := exists_ker_globalWeilToRelative_subset K (interior_mem_nhds.2 hN)
  refine ⟨L, ?_⟩
  let p := L.toIntermediateField.val.globalWeilToRelative
  -- `p` is a closed map and `N` is a neighbourhood of its kernel.
  have hp : N ∈ comap p (𝓝 1) := by
    rw [(AlgHom.isProperMap_globalWeilToRelative _).isClosedMap.comap_nhds_eq (map_continuous p),
      mem_nhdsSet_iff_forall]
    exact fun w hw ↦ mem_interior_iff_mem_nhds.1 (hL hw)
  obtain ⟨M, hM, hMN⟩ := mem_comap.1 hp
  have hinl : Tendsto (relativeGlobalWeilExtension K L).inl (𝓝 1) (𝓝 1) :=
    (isOpenEmbedding_inl_relativeGlobalWeilExtension K L).continuous.tendsto' 1 1 (map_one _)
  have h := tendsto_smallSets_iff.1 ((tendsto_image_smallSets.2 hinl).comp
    (tendsto_unitIdeleClassesAbove K L)) M hM
  filter_upwards [h] with v hv
  exact (Set.preimage_mono ((Subgroup.coe_map _ _).trans_subset hv)).trans hMN

/-- **Subgroups of the global Weil group that shrink to `1`.** Let `I v`, for the finite places `v`
of `K`, be subgroups of `W_K`. Suppose that for every finite Galois extension `L/K` in `Kˢ` the
image of `I v` in `W_{L/K}` consists of classes of local units above `v`, for all but finitely many
`v`. Then every neighbourhood of `1` in `W_K` contains `I v` for all but finitely many `v`. -/
theorem tendsto_smallSets_of_eventually_map_le_unitIdeleClassesAbove
    {I : HeightOneSpectrum (𝓞 K) → Subgroup (GlobalWeilGroup K)}
    (hI : ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K), ∀ᶠ v in cofinite,
      (I v).map (L.toIntermediateField.val.globalWeilToRelative :
          GlobalWeilGroup K →* RelativeGlobalWeilGroup K L) ≤
        (unitIdeleClassesAbove L v).map (relativeGlobalWeilExtension K L).inl) :
    Tendsto (fun v ↦ (I v : Set (GlobalWeilGroup K))) cofinite (𝓝 1).smallSets := by
  refine tendsto_smallSets_iff.2 fun N hN ↦ ?_
  obtain ⟨L, hL⟩ := exists_eventually_comap_unitIdeleClassesAbove_subset hN
  filter_upwards [hL, hI L] with v hv hIv
  exact (SetLike.coe_subset_coe.2 (Subgroup.map_le_iff_le_comap.1 hIv)).trans hv

/-- **Subgroups of the global Weil group with images in the relative local inertia subgroups shrink
to `1`.** Let `I v`, for the finite places `v` of `K`, be subgroups of `W_K`. Suppose that for every
finite Galois extension `L/K` in `Kˢ` and all but finitely many `v`, the image of `I v` in `W_{L/K}`
lies in the image of the inertia subgroup of `W_{L_w/K_v}` under the local Weil map for some place
`w` of `L` above `v`. Then every neighbourhood of `1` in `W_K` contains `I v` for all but finitely
many `v`. -/
theorem tendsto_smallSets_of_eventually_map_le_relativeLocalWeilInertia
    {I : HeightOneSpectrum (𝓞 K) → Subgroup (GlobalWeilGroup K)}
    (hI : ∀ L : FiniteGaloisIntermediateField K (SeparableClosure K), ∀ᶠ v in cofinite,
      ∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver v.asIdeal),
        (I v).map (L.toIntermediateField.val.globalWeilToRelative :
            GlobalWeilGroup K →* RelativeGlobalWeilGroup K L) ≤
          (relativeLocalWeilInertia (v.adicCompletion K) (w.adicCompletion L)).map
            (relativeLocalWeilMap K L v w)) :
    Tendsto (fun v ↦ (I v : Set (GlobalWeilGroup K))) cofinite (𝓝 1).smallSets := by
  refine tendsto_smallSets_of_eventually_map_le_unitIdeleClassesAbove fun L ↦ ?_
  filter_upwards [hI L, eventually_map_relativeLocalWeilInertia_le K L] with v ⟨w, _, hv⟩ hw
  exact hv.trans (hw w _ (relativeLocalWeilMap_inl K L v w))

end Global

end TauCeti.ClassFieldTheory
