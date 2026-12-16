/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Inertia
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.QuotientMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.NormalClosure

/-!
# `H¹(G_{K,S}, M)` as the classes of `H¹(K, M)` unramified outside `S`

Let `K` be a number field with absolute Galois group `G_K = Gal(Kˢ / K)`, `S` a set of finite
places of `K` and `G_{K,S}` the Galois group of the maximal extension `K_S` of `K` unramified
outside `S`. Let `M` be a `G_{K,S}`-module, regarded as a `G_K`-module through the restriction
`r : G_K → G_{K,S}` (`TauCeti.RestrictedRamification.restrictionS`).

A class of `H¹(G_K, M)` is *unramified at a finite place `v`* when it restricts to zero on the
inertia group of every place of `Kˢ` above `v`. These inertia groups are the images of the inertia
subgroup of `G_{K_v}` under the embeddings `G_{K_v} → G_K` attached to the embeddings
`τ : Kˢ →ₐ[K] K_vˢ`. The classes unramified at every finite place outside `S` form the subgroup
`TauCeti.RestrictedRamification.unramifiedOutsideH1 K S M`.

This file proves Rubin's Lemma I.5.3: if `M` is `T₁` (for instance discrete), inflation along `r`
identifies `H¹(G_{K,S}, M)` with the classes of `H¹(G_K, M)` unramified outside `S`
(`TauCeti.RestrictedRamification.galoisGroupSH1AddEquivUnramifiedOutsideH1`).

Consequently a Selmer group of `G_{K,S}` whose local conditions are given at the places of `S`
(or at any other local groups factoring through `G_K`) is the group of classes of `H¹(K, M)`
satisfying the same local conditions and unramified at every finite place outside `S`
(`TauCeti.RestrictedRamification.map_selmerGroup_compGroupHom_restrictionS`). This is how the
Selmer groups of Iwasawa theory, defined in `H¹(K, M)` by local conditions at every place, are
computed in the cohomology of `G_{K,S}`.

## Main definitions

* `TauCeti.RestrictedRamification.unramifiedOutsideH1`: the classes of `H¹(G_K, M)` unramified at
  every finite place outside `S`.
* `TauCeti.RestrictedRamification.galoisGroupSH1AddEquivUnramifiedOutsideH1`: inflation
  `H¹(G_{K,S}, M) ≃+ unramifiedOutsideH1 K S M`.

## Main results

* `groupCohomology.IsCocycle₁.inertiaOutsideSubgroup_le_zeroLocus`: a continuous cocycle
  vanishing on the inertia groups outside `S`, which act trivially, vanishes on the closed
  normal subgroup they generate.
* `TauCeti.RestrictedRamification.explicitMap1_restrictionS_injective`: inflation from `G_{K,S}`
  is injective in degree one.
* `TauCeti.RestrictedRamification.range_explicitMap1_restrictionS`: its image is the group of
  classes unramified outside `S` (Rubin, Lemma I.5.3).
* `TauCeti.RestrictedRamification.map_selmerGroup_compGroupHom_restrictionS`: the Selmer group of
  `G_{K,S}` is the Selmer group of `G_K` cut down to the classes unramified outside `S`.

## Implementation notes

Inflation is injective since `r` is surjective. A class inflated from `G_{K,S}` vanishes on every
inertia group outside `S`, since `r` kills them. Conversely, a cocycle representing a class
unramified outside `S` vanishes on these inertia groups, since they act trivially on `M`. So it
vanishes on the closed normal subgroup they generate, which is the kernel of `r`
(`TauCeti.RestrictedRamification.ker_restrictionS_eq_inertiaOutsideSubgroup`), and it descends to
`G_{K,S}` (`TauCeti.ContCohomology.range_explicitMap1_eq_ker_explicitRes1`).

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press, 2000,
  Chapter I, §5, Lemma 5.3.
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §4.
-/

public noncomputable section

open IsDedekindDomain TauCeti.ContCohomology
open scoped NumberField

namespace TauCeti.RestrictedRamification

variable (K : Type*) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]

/-- **The classes of `H¹(G_K, M)` unramified outside `S`**: those restricting to zero on the
inertia group of every place of `Kˢ` above every finite place `v ∉ S`. The inertia group of the
place determined by an embedding `τ : Kˢ →ₐ[K] K_vˢ` is the image of the inertia subgroup of
`G_{K_v}` under `absoluteGaloisGroupMap τ`. -/
def unramifiedOutsideH1 : AddSubgroup (H1 (AbsoluteGaloisGroup K) M) :=
  ⨅ (v : HeightOneSpectrum (𝓞 K)) (_ : v ∉ S)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
      (explicitRes1 (AbsoluteGaloisGroup K) M
        ((separableClosureInertiaSubgroup (v.adicCompletion K)).map
          (absoluteGaloisGroupMap τ :
            AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K))).ker

/-- `unramifiedOutsideH1 K S M` is the intersection, over the finite places `v ∉ S` and the
embeddings `τ`, of the kernels of restriction to the inertia groups. -/
theorem unramifiedOutsideH1_def :
    unramifiedOutsideH1 K S M =
      ⨅ (v : HeightOneSpectrum (𝓞 K)) (_ : v ∉ S)
        (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
          (explicitRes1 (AbsoluteGaloisGroup K) M
            ((separableClosureInertiaSubgroup (v.adicCompletion K)).map
              (absoluteGaloisGroupMap τ :
                AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K))).ker :=
  (rfl)

variable {K S M} in
/-- A class is unramified outside `S` exactly when it restricts to zero on the inertia group of
every place above every finite place outside `S`. -/
@[simp]
theorem mem_unramifiedOutsideH1_iff {c : H1 (AbsoluteGaloisGroup K) M} :
    c ∈ unramifiedOutsideH1 K S M ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
          explicitRes1 (AbsoluteGaloisGroup K) M
            ((separableClosureInertiaSubgroup (v.adicCompletion K)).map
              (absoluteGaloisGroupMap τ :
                AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K)) c = 0 := by
  simp only [unramifiedOutsideH1_def, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

variable {S} in
/-- **Allowing more ramification enlarges the group**: a class unramified outside `S` is
unramified outside every larger set of places. -/
theorem unramifiedOutsideH1_mono {T : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    unramifiedOutsideH1 K S M ≤ unramifiedOutsideH1 K T M := fun _ hc ↦
  mem_unramifiedOutsideH1_iff.2 fun v hv ↦ mem_unramifiedOutsideH1_iff.1 hc v fun hS ↦ hv (h hS)

/-- **A cocycle killing inertia outside `S` kills the closed subgroup it generates.** Let `f` be a
continuous `1`-cocycle of `G_K` with values in a `T₁` module on which every inertia group at a
finite place outside `S` acts trivially. If `f` vanishes on these inertia groups, it vanishes on
the closed normal subgroup `inertiaOutsideSubgroup K S` they generate, which is the kernel of
`G_K → G_{K,S}`. -/
theorem _root_.groupCohomology.IsCocycle₁.inertiaOutsideSubgroup_le_zeroLocus {N : Type*}
    [AddCommGroup N] [TopologicalSpace N] [T1Space N] [MulAction (AbsoluteGaloisGroup K) N]
    {f : AbsoluteGaloisGroup K → N} (hf : groupCohomology.IsCocycle₁ f) (hc : Continuous f)
    (htriv : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ∀ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
        ∀ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K),
          ∀ n : N, absoluteGaloisGroupMap τ g • n = n)
    (hzero : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ∀ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
        ∀ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K),
          f (absoluteGaloisGroupMap τ g) = 0) :
    inertiaOutsideSubgroup K S ≤ groupCohomology.zeroLocus hf := by
  -- the inertia groups outside `S`, as one subset of `G_K`
  let s : Set (AbsoluteGaloisGroup K) := {σ | ∃ v : HeightOneSpectrum (𝓞 K), v ∉ S ∧
    ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      ∃ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K), absoluteGaloisGroupMap τ g = σ}
  refine le_trans ?_ (hf.topologicalClosure_normalClosure_le_zeroLocus hc (s := s)
    (fun _ ⟨v, hv, τ, g, hg, hσ⟩ ↦ hσ ▸ htriv v hv τ g hg)
    fun _ ⟨v, hv, τ, g, hg, hσ⟩ ↦ hσ ▸ hzero v hv τ g hg)
  exact (inertiaOutsideSubgroup_le_iff_of_isClosed K (Subgroup.isClosed_topologicalClosure _)).2
    fun v hv τ g hg ↦ Subgroup.le_topologicalClosure _
      (Subgroup.subset_normalClosure ⟨v, hv, τ, g, hg, rfl⟩)

section Inflation

variable [DistribMulAction (galoisGroupS K (SeparableClosure K) S) M]
  [ContinuousSMul (galoisGroupS K (SeparableClosure K) S) M]
  (hsmul : ∀ (g : AbsoluteGaloisGroup K) (m : M),
    restrictionS K (SeparableClosure K) S g • m = g • m)

include hsmul in
/-- **Inflation from `G_{K,S}` is injective in degree one**, for a `G_{K,S}`-module `M` regarded as
a `G_K`-module through the restriction `G_K → G_{K,S}`. -/
theorem explicitMap1_restrictionS_injective :
    Function.Injective (explicitMap1 (galoisGroupS K (SeparableClosure K) S) M
      (AbsoluteGaloisGroup K) M (restrictionS K (SeparableClosure K) S) (AddMonoidHom.id M)
      continuous_id hsmul) :=
  explicitMap1_injective_of_surjective hsmul (restrictionS_surjective K _ S)

include hsmul in
/-- **Rubin's Lemma I.5.3.** For a `T₁` (for instance discrete) `G_{K,S}`-module `M`, regarded as
a `G_K`-module through the restriction `G_K → G_{K,S}`, the classes of `H¹(G_K, M)` inflated from
`H¹(G_{K,S}, M)` are exactly the classes unramified at every finite place outside `S`. -/
theorem range_explicitMap1_restrictionS [T1Space M] :
    (explicitMap1 (galoisGroupS K (SeparableClosure K) S) M (AbsoluteGaloisGroup K) M
      (restrictionS K (SeparableClosure K) S) (AddMonoidHom.id M) continuous_id hsmul).range =
      unramifiedOutsideH1 K S M := by
  -- the kernel of `G_K → G_{K,S}` acts trivially on `M`, in particular so does every inertia
  -- group outside `S`
  have hker {σ : AbsoluteGaloisGroup K} (hσ : restrictionS K (SeparableClosure K) S σ = 1)
      (m : M) : σ • m = m := by
    rw [← hsmul, hσ, one_smul]
  have hI {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
      (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
      (σ : (separableClosureInertiaSubgroup (v.adicCompletion K)).map
        (absoluteGaloisGroupMap τ :
          AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K)) (m : M) :
      (σ : AbsoluteGaloisGroup K) • m = m := by
    obtain ⟨g, hg, hσ⟩ := σ.property
    exact hσ ▸ hker ((localToGaloisGroupS_apply K S v τ g).symm.trans
      (localToGaloisGroupS_eq_one_of_mem_inertia K hv τ hg)) m
  rw [range_explicitMap1_eq_ker_explicitRes1 hsmul (isQuotientMap_restrictionS K _ S),
    ker_restrictionS_eq_inertiaOutsideSubgroup]
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    obtain ⟨hc, hcoc⟩ := mem_Z1_iff.1 z.property
    rw [AddMonoidHom.mem_ker, Subgroup.explicitRes1_mk_eq_zero_iff_of_smul_eq_self _
      (fun k ↦ hker ((ker_restrictionS_eq_inertiaOutsideSubgroup K S).ge k.property)),
      mem_unramifiedOutsideH1_iff]
    refine ⟨fun h v hv τ ↦ ?_, fun h k ↦ ?_⟩
    · -- an inertia group outside `S` lies in the kernel
      rw [Subgroup.explicitRes1_mk_eq_zero_iff_of_smul_eq_self _ (hI hv τ)]
      rintro ⟨_, g, hg, rfl⟩
      exact h ⟨_, absoluteGaloisGroupMap_mem_inertiaOutsideSubgroup K hv τ hg⟩
    · refine (groupCohomology.mem_zeroLocus hcoc).1 (hcoc.inertiaOutsideSubgroup_le_zeroLocus K S hc
        (fun v hv τ g hg ↦ hI hv τ ⟨_, g, hg, rfl⟩) (fun v hv τ g hg ↦ ?_) k.property)
      exact (Subgroup.explicitRes1_mk_eq_zero_iff_of_smul_eq_self _ (hI hv τ) z).1 (h v hv τ)
        ⟨_, g, hg, rfl⟩

/-- **Inflation identifies `H¹(G_{K,S}, M)` with the classes unramified outside `S`** (Rubin,
Lemma I.5.3), for a `T₁` (for instance discrete) `G_{K,S}`-module `M` regarded as a `G_K`-module
through the restriction `G_K → G_{K,S}`. -/
def galoisGroupSH1AddEquivUnramifiedOutsideH1 [T1Space M] :
    H1 (galoisGroupS K (SeparableClosure K) S) M ≃+ unramifiedOutsideH1 K S M :=
  (AddMonoidHom.ofInjective (explicitMap1_restrictionS_injective K S M hsmul)).trans
    (AddEquiv.addSubgroupCongr (range_explicitMap1_restrictionS K S M hsmul))

/-- The isomorphism `galoisGroupSH1AddEquivUnramifiedOutsideH1` is inflation along the restriction
`G_K → G_{K,S}`. -/
@[simp]
theorem coe_galoisGroupSH1AddEquivUnramifiedOutsideH1_apply [T1Space M]
    (c : H1 (galoisGroupS K (SeparableClosure K) S) M) :
    (galoisGroupSH1AddEquivUnramifiedOutsideH1 K S M hsmul c : H1 (AbsoluteGaloisGroup K) M) =
      explicitMap1 (galoisGroupS K (SeparableClosure K) S) M (AbsoluteGaloisGroup K) M
        (restrictionS K (SeparableClosure K) S) (AddMonoidHom.id M) continuous_id hsmul c :=
  (rfl)

variable {ι : Type*} {H : ι → Type*} [∀ i, Monoid (H i)] [∀ i, TopologicalSpace (H i)]
  {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, TopologicalSpace (N i)]
  [∀ i, IsTopologicalAddGroup (N i)] [∀ i, DistribMulAction (H i) (N i)]
  [∀ i, ContinuousSMul (H i) (N i)]

/-- **Selmer groups of `G_{K,S}` inside `H¹(K, M)`** (Rubin, Lemma I.5.3). Let `𝓕` be a Selmer
structure on the `G_K`-module `M`, for instance with local conditions at the decomposition groups
of the places of `S`, and let `𝓕.compGroupHom` be the same local conditions read on
`H¹(G_{K,S}, M)`. For `T₁` (for instance discrete) `M`, inflation maps the Selmer group of `G_{K,S}`
onto the classes of `H¹(K, M)` in the Selmer group of `𝓕` that are unramified at every finite
place outside `S`. -/
theorem map_selmerGroup_compGroupHom_restrictionS [T1Space M]
    (𝓕 : SelmerStructure (AbsoluteGaloisGroup K) M H N) :
    ((𝓕.compGroupHom (restrictionS K (SeparableClosure K) S) hsmul).selmerGroup).map
      (explicitMap1 (galoisGroupS K (SeparableClosure K) S) M (AbsoluteGaloisGroup K) M
        (restrictionS K (SeparableClosure K) S) (AddMonoidHom.id M) continuous_id hsmul) =
      𝓕.selmerGroup ⊓ unramifiedOutsideH1 K S M := by
  rw [SelmerStructure.selmerGroup_compGroupHom, AddSubgroup.map_comap_eq,
    range_explicitMap1_restrictionS, inf_comm]

end Inflation

end TauCeti.RestrictedRamification
