/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cohomology
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Completion
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Unramified.Inflation

/-!
# Unramified and locally trivial classes via the local completions

Let `K` be a number field, `M` a topological `G_K`-module and `T` a set of finite places of `K`. The
submodules `TauCeti.GaloisRep.unramifiedOutsideH1 K k M T` and
`TauCeti.GaloisRep.locallyTrivialH1 K k M T` of `H¹(G_K, M)` are defined by restriction to the
inertia and decomposition groups of the primes of `K^alg`. By
`IsDedekindDomain.HeightOneSpectrum.exists_range_decompositionMap_eq` and
`IsDedekindDomain.HeightOneSpectrum.exists_isMaximal_range_decompositionMap_eq`, those above a
finite place `v` are the images of the inertia group of `K_v` and of `G_{K_v}` along the embeddings
`Kˢ →ₐ[K] K_vˢ`. This file restates membership in terms of these images, and compares with
`TauCeti.RestrictedRamification.unramifiedOutsideH1`, the version for `Gal(Kˢ/K)`, which computes
`H¹(G_{K,T}, M)` when `M` is a `T₁` module on which inertia outside `T` acts trivially.

## Main results

* `TauCeti.GaloisRep.mem_unramifiedOutsideH1_iff_forall_decompositionMap` and
  `TauCeti.GaloisRep.mem_locallyTrivialH1_iff_forall_decompositionMap`: the local conditions through
  the completions.
* `TauCeti.GaloisRep.explicitMap1_mem_unramifiedOutsideH1_iff`: the comparison with
  `TauCeti.RestrictedRamification.unramifiedOutsideH1`.
-/

public section

open IsDedekindDomain NumberField TauCeti.ContCohomology

namespace TauCeti.GaloisRep

variable {K : Type*} [Field K] [NumberField K] {k : Type*} [Semiring k] {M : Type*}
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (Field.absoluteGaloisGroup K) M]
  [ContinuousSMul (Field.absoluteGaloisGroup K) M] [Module k M]
  [SMulCommClass (Field.absoluteGaloisGroup K) k M] [ContinuousConstSMul k M]
  {T : Set (HeightOneSpectrum (𝓞 K))} {x : H1 (Field.absoluteGaloisGroup K) M}

/-- **Unramified classes through the completions.** A class of `H¹(G_K, M)` is unramified outside
`T` exactly when it vanishes on the image of the inertia group of `K_v` along every embedding
`τ : Kˢ →ₐ[K] K_vˢ`, for every finite place `v ∉ T`. -/
theorem mem_unramifiedOutsideH1_iff_forall_decompositionMap :
    x ∈ unramifiedOutsideH1 K k M T ↔ ∀ v ∉ T,
      ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        explicitRes1 (Field.absoluteGaloisGroup K) M
          ((separableClosureInertiaSubgroup (v.adicCompletion K)).map
            (v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
              Field.absoluteGaloisGroup K)) x = 0 := by
  rw [mem_unramifiedOutsideH1_iff]
  refine forall₂_congr fun v _ ↦ ⟨fun h τ ↦ ?_, fun h Q _ hQ ↦ ?_⟩
  · obtain ⟨Q, hQ, hQv, -, hI, -⟩ := v.exists_isMaximal_range_decompositionMap_eq τ
    exact hI ▸ h Q hQ hQv
  · have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
    obtain ⟨τ, -, hI, -⟩ := v.exists_range_decompositionMap_eq Q
    exact hI ▸ h τ

/-- **Locally trivial classes through the completions.** A class of `H¹(G_K, M)` is locally trivial
at `T` exactly when it vanishes on the image of `G_{K_v}` along every embedding
`τ : Kˢ →ₐ[K] K_vˢ`, for every `v ∈ T`. -/
theorem mem_locallyTrivialH1_iff_forall_decompositionMap :
    x ∈ locallyTrivialH1 K k M T ↔ ∀ v ∈ T,
      ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        explicitRes1 (Field.absoluteGaloisGroup K) M
          (v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
              Field.absoluteGaloisGroup K).range x = 0 := by
  rw [mem_locallyTrivialH1_iff]
  refine forall₂_congr fun v _ ↦ ⟨fun h τ ↦ ?_, fun h Q _ hQ ↦ ?_⟩
  · obtain ⟨Q, hQ, hQv, hD, -⟩ := v.exists_isMaximal_range_decompositionMap_eq τ
    exact hD ▸ h Q hQ hQv
  · have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
    obtain ⟨τ, hD, -⟩ := v.exists_range_decompositionMap_eq Q
    exact hD ▸ h τ

/-- **The two groups of classes unramified outside `T` agree.** Along the restriction isomorphism
`Gal(K^alg/K) ≃ Gal(Kˢ/K)`, the group `unramifiedOutsideH1 K k M T`, defined by the inertia groups
of primes of `K^alg`, corresponds to `TauCeti.RestrictedRamification.unramifiedOutsideH1 K T M`,
defined by the inertia groups of the completions. When `M` is `T₁` and inertia outside `T` acts
trivially on it, the latter is `H¹(G_{K,T}, M)`
(`TauCeti.RestrictedRamification.galoisGroupSH1AddEquivUnramifiedOutsideH1`). -/
theorem explicitMap1_mem_unramifiedOutsideH1_iff [DistribMulAction (AbsoluteGaloisGroup K) M]
    [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (h : ∀ (g : Field.absoluteGaloisGroup K) (m : M),
      absoluteGaloisGroupRestrictEquiv K g • m = g • m)
    {c : H1 (AbsoluteGaloisGroup K) M} :
    explicitMap1 (AbsoluteGaloisGroup K) M (Field.absoluteGaloisGroup K) M
        (absoluteGaloisGroupRestrictEquiv K).toContinuousMonoidHom (AddMonoidHom.id M)
        continuous_id h c ∈ unramifiedOutsideH1 K k M T ↔
      c ∈ RestrictedRamification.unramifiedOutsideH1 K T M := by
  rw [mem_unramifiedOutsideH1_iff_forall_decompositionMap,
    RestrictedRamification.mem_unramifiedOutsideH1_iff]
  refine forall₃_congr fun v _ τ ↦ ?_
  -- The decomposition map followed by restriction to `Kˢ` is `absoluteGaloisGroupMap τ`.
  have hτ : ((absoluteGaloisGroupRestrictEquiv K).toContinuousMonoidHom :
      Field.absoluteGaloisGroup K →* AbsoluteGaloisGroup K).comp
        (v.decompositionMap τ : AbsoluteGaloisGroup (v.adicCompletion K) →*
          Field.absoluteGaloisGroup K) = absoluteGaloisGroupMap τ :=
    MonoidHom.ext (v.absoluteGaloisGroupRestrictEquiv_decompositionMap τ)
  rw [← hτ, ← Subgroup.map_map]
  exact ContinuousMonoidHom.explicitRes1_explicitMap1_eq_zero_iff _ Function.bijective_id _ _ _

end TauCeti.GaloisRep
