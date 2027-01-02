/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Inertia
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Absolute
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups

/-!
# The local Weil maps on inertia

Let `K` be a number field. For a finite place `v` let `I_v` be the inertia group of the Weil group
`W_{K_v}`. This file determines the images of the groups `I_v` in the Weil groups of `K`, and shows
that they are small for almost all `v`.

* Let `L/K` be a finite Galois extension and `w` a place of `L` above `v`. Every local Weil map
  `W_{K_v} → W_{L/K}` sends `I_v` onto the image of the inertia subgroup of `W_{L_w/K_v}`. If `w` is
  unramified over `v`, this is the group of the classes in `C_L` of the ideles concentrated at `w`
  whose component there is a local unit.
* Every neighbourhood of `1` in the global Weil group `W_K` contains the image of `I_v` under
  `j.localWeilMap : W_{K_v} → W_K` for all but finitely many `v` and every embedding `j` of `Kˢ` in
  `(K_v)ˢ`.

So a homomorphism `f : W_K → H` that is continuous at `1` is *unramified at almost all places*,
which means that `f ∘ j.localWeilMap` is trivial on `I_v`, if `H` has no small subgroups. Examples
are the finite-dimensional complex representations of `W_K` and the homomorphisms with open kernel,
such as the action of `W_K` on the dual group of a reductive group over `K`. The set of exceptional
places does not depend on the embeddings `j`.

## Main results

* `TauCeti.ClassFieldTheory.IsLocalWeilMap.exists_map_range_inertiaToWeil_eq` and
  `TauCeti.ClassFieldTheory.IsLocalWeilMap.map_range_inertiaToWeil_eq`: the image of `I_v` in
  `W_{L/K}`, in general and at an unramified place.
* `TauCeti.ClassFieldTheory.eventually_image_localWeilMap_range_inertiaToWeil_subset`:
  neighbourhoods of `1` in `W_K` contain the images of almost all `I_v`.
* `MonoidHom.eventually_range_inertiaToWeil_le_ker_comp_localWeilMap`,
  `MonoidHom.eventually_ker_weilDegree_le_ker_comp_localWeilMap` and
  `TauCeti.HasNoSmallSubgroups.eventually_range_inertiaToWeil_le_ker_comp_localWeilMap`:
  homomorphisms from `W_K` are unramified at almost all places.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

open Filter IsDedekindDomain NumberField TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
  Topology
open scoped AdicCompletionExtension

namespace TauCeti.ClassFieldTheory

/-! ### The relative Weil groups -/

section Relative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

namespace IsLocalWeilMap

variable {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
  [w.asIdeal.LiesOver v.asIdeal]
  {κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)}
  {φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L}

/-- **The image of inertia under a local Weil map.** A local Weil map `W_{K_v} → W_{L/K}` sends the
inertia group of `W_{K_v}` onto the image of the inertia subgroup of `W_{L_w/K_v}` under some
homomorphism `W_{L_w/K_v} → W_{L/K}` that restricts to the map `L_wˣ → C_L`. -/
theorem exists_map_range_inertiaToWeil_eq (h : IsLocalWeilMap κ φ) :
    ∃ ψ : RelativeLocalWeilGroup (v.adicCompletion K) (w.adicCompletion L) →*
        RelativeGlobalWeilGroup K L,
      (∀ b, ψ ((relativeLocalWeilExtension (v.adicCompletion K) (w.adicCompletion L)).inl b) =
        (relativeGlobalWeilExtension K L).inl (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w b)) ∧
      (inertiaToWeil (v.adicCompletion K)).range.map φ =
        (relativeLocalWeilInertia (v.adicCompletion K) (w.adicCompletion L)).map ψ := by
  obtain ⟨ψ, hψ, hinl⟩ := isLocalWeilMap_iff_exists.1 h
  obtain ⟨e⟩ := nonempty_equiv_weilQuotientExtension_relativeLocalWeilExtension κ
  refine ⟨ψ.comp (e.symm : _ →* _), fun b ↦ ?_, ?_⟩
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, e.symm.map_inl, hinl]
  · rw [← map_range_inertiaToWeil_eq_relativeLocalWeilInertia e, Subgroup.map_map]
    refine congrArg (Subgroup.map · _) (MonoidHom.ext fun g ↦ ?_)
    simp [← hψ]

/-- **The image of inertia at an unramified place.** If the place `w` of `L` is unramified over `v`,
then every local Weil map `W_{K_v} → W_{L/K}` sends the inertia group of `W_{K_v}` onto the classes
of the ideles concentrated at `w` whose component there is a local unit. -/
theorem map_range_inertiaToWeil_eq [Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal]
    (h : IsLocalWeilMap κ φ) :
    (inertiaToWeil (v.adicCompletion K)).range.map φ =
      ((unitFiltration (w.adicCompletion L) 0).map (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w)).map
        (relativeGlobalWeilExtension K L).inl := by
  obtain ⟨ψ, hψ, hφ⟩ := h.exists_map_range_inertiaToWeil_eq
  rw [hφ, map_relativeLocalWeilInertia_eq hψ]

end IsLocalWeilMap

variable (K L) in
/-- **Local Weil maps send inertia to the local units at almost all places.** For all but finitely
many finite places `v` of `K`, every local Weil map `W_{K_v} → W_{L/K}` sends the inertia group of
`W_{K_v}` into the classes of the local units above `v`. -/
theorem eventually_map_range_inertiaToWeil_le :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (w : HeightOneSpectrum (𝓞 L))
      [w.asIdeal.LiesOver v.asIdeal]
      (κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K))
      (φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L), IsLocalWeilMap κ φ →
        (inertiaToWeil (v.adicCompletion K)).range.map φ ≤
          (unitIdeleClassesAbove L v).map (relativeGlobalWeilExtension K L).inl := by
  filter_upwards [eventually_map_relativeLocalWeilInertia_le K L] with v hv w _ κ φ h
  obtain ⟨ψ, hψ, hφ⟩ := h.exists_map_range_inertiaToWeil_eq
  exact hφ.trans_le (hv w ψ hψ)

end Relative

/-! ### The global Weil group -/

section Global

variable {K : Type} [Field K] [NumberField K]

/-- **Neighbourhoods of `1` in the global Weil group contain the inertia groups at almost all
places.** Let `N` be a neighbourhood of `1` in `W_K`. Then for all but finitely many finite places
`v` of `K` and every embedding `j` of `Kˢ` in `(K_v)ˢ`, the set `N` contains the image of the
inertia group of `W_{K_v}` under the local Weil map of `j`. -/
theorem eventually_image_localWeilMap_range_inertiaToWeil_subset {N : Set (GlobalWeilGroup K)}
    (hN : N ∈ 𝓝 1) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        j.localWeilMap '' (inertiaToWeil (v.adicCompletion K)).range ⊆ N := by
  obtain ⟨L, hL⟩ := exists_eventually_comap_unitIdeleClassesAbove_subset hN
  filter_upwards [hL, eventually_map_range_inertiaToWeil_le K L] with v hv hI j
  obtain ⟨w, _, κ, hκ⟩ := exists_algHom_adicCompletion_eq L v (j.comp L.toIntermediateField.val)
  have h := hI w κ _ (AlgHom.isLocalWeilMap_globalWeilToRelative_comp_localWeilMap j
    L.toIntermediateField.val fun x ↦ (hκ x).symm)
  rintro _ ⟨g, hg, rfl⟩
  exact hv (h ⟨g, hg, rfl⟩)

/-- **The images of the inertia groups shrink to `1` in the global Weil group**, for every choice of
embeddings `j v` of `Kˢ` in `(K_v)ˢ`. -/
theorem tendsto_map_range_inertiaToWeil_localWeilMap
    (j : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :
    Tendsto (fun v ↦ (((inertiaToWeil (v.adicCompletion K)).range.map
      ((j v).localWeilMap : _ →* GlobalWeilGroup K) : Subgroup (GlobalWeilGroup K)) :
        Set (GlobalWeilGroup K))) cofinite (𝓝 1).smallSets :=
  tendsto_smallSets_iff.2 fun _ hN ↦
    (eventually_image_localWeilMap_range_inertiaToWeil_subset hN).mono fun v hv ↦ hv (j v)

/-- **Homomorphisms from the global Weil group with open kernel are unramified at almost all
places.** Let a neighbourhood of `1` in `W_K` lie in the kernel of `f : W_K → H`. Then for all but
finitely many finite places `v` of `K` and every embedding `j` of `Kˢ` in `(K_v)ˢ`, the restriction
of `f` along the local Weil map of `j` is trivial on the inertia group of `W_{K_v}`. -/
theorem _root_.MonoidHom.eventually_range_inertiaToWeil_le_ker_comp_localWeilMap {H : Type*}
    [MulOneClass H] (f : GlobalWeilGroup K →* H) (hf : (f.ker : Set (GlobalWeilGroup K)) ∈ 𝓝 1) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        (inertiaToWeil (v.adicCompletion K)).range ≤
          (f.comp (j.localWeilMap : _ →* GlobalWeilGroup K)).ker :=
  (eventually_image_localWeilMap_range_inertiaToWeil_subset hf).mono
    fun _ hv j g hg ↦ hv j ⟨g, hg, rfl⟩

/-- **Homomorphisms from the global Weil group with open kernel are unramified at almost all
places**, with the inertia group given as the kernel of the degree of the local Weil group. -/
theorem _root_.MonoidHom.eventually_ker_weilDegree_le_ker_comp_localWeilMap {H : Type*}
    [MulOneClass H] (f : GlobalWeilGroup K →* H) (hf : (f.ker : Set (GlobalWeilGroup K)) ∈ 𝓝 1) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        (weilDegree (v.adicCompletion K)).ker ≤
          (f.comp (j.localWeilMap : _ →* GlobalWeilGroup K)).ker := by
  simpa only [range_inertiaToWeil, ker_weilDegree] using
    f.eventually_range_inertiaToWeil_le_ker_comp_localWeilMap hf

/-- **Continuous homomorphisms from the global Weil group to a group without small subgroups are
unramified at almost all places.** Let `f : W_K → H` be continuous at `1`, where `H` has no small
subgroups, for example `H = GL_n(ℂ)`. Then for all but finitely many finite places `v` of `K` and
every embedding `j` of `Kˢ` in `(K_v)ˢ`, the restriction of `f` along the local Weil map of `j` is
trivial on the inertia group of `W_{K_v}`. -/
theorem _root_.TauCeti.HasNoSmallSubgroups.eventually_range_inertiaToWeil_le_ker_comp_localWeilMap
    {H : Type*} [Group H] [TopologicalSpace H] (hH : HasNoSmallSubgroups H)
    {f : GlobalWeilGroup K →* H} (hf : ContinuousAt f 1) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        (inertiaToWeil (v.adicCompletion K)).range ≤
          (f.comp (j.localWeilMap : _ →* GlobalWeilGroup K)).ker := by
  obtain ⟨N, hN, h⟩ := f.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups hf hH
  exact (eventually_image_localWeilMap_range_inertiaToWeil_subset hN).mono fun _ hv j ↦
    Subgroup.map_le_iff_le_comap.1 (h _ (hv j))

end Global

end TauCeti.ClassFieldTheory
