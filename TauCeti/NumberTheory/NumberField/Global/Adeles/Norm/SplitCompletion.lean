/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Galois
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport

/-!
# Completions at places moved by every nontrivial Galois automorphism

Let L / K be a Galois extension of number fields and let u be a finite place of L that is
moved by every nontrivial element of Gal(L / K), meaning that u has trivial decomposition
group (so u lies over a prime of K that splits completely in L).

Taking the finite adele norm of the single-place finite adele ofAdicCompletion L u y (equal to
y at u and 1 at all other places) and extending back to L yields the product of its Galois
conjugates (initeAdeleExtension_finiteAdeleNorm). At the place u, the identity automorphism
contributes y and every nontrivial automorphism moves u to a distinct place where the adele
equals 1, so the u-component is y
(TauCeti.GlobalNumberFields.finiteAdeleExtension_finiteAdeleNorm_ofAdicCompletion_apply).

Hence K_{u.under (𝓞 K)} →+* L_u is bijective, the local degree is 1 (feeding into
IsDedekindDomain.HeightOneSpectrum.adicCompletionExtensionEquiv), and the restriction
𝒪_{u.under (𝓞 K)} →+* 𝒪_u is also bijective.

## Main results

* TauCeti.GlobalNumberFields.finiteAdeleExtension_finiteAdeleNorm_ofAdicCompletion_apply:
  for a place u moved by every g ≠ 1 in Gal(L / K), the u-component of the extended finite
  adele norm of ofAdicCompletion L u y is y.
* TauCeti.GlobalNumberFields.adicCompletionExtension_surjective_of_forall_ne_one,
  TauCeti.GlobalNumberFields.adicCompletionExtension_bijective_of_forall_ne_one: the completion
  map K_{u.under (𝓞 K)} →+* L_u is surjective and bijective.
* TauCeti.GlobalNumberFields.finrank_adicCompletion_eq_one_of_forall_ne_one: the local
  extension L_u / K_{u.under (𝓞 K)} has Module.finrank equal to 1.
* TauCeti.GlobalNumberFields.adicCompletionIntegersExtension_surjective_of_forall_ne_one,
  TauCeti.GlobalNumberFields.adicCompletionIntegersExtension_bijective_of_forall_ne_one: the
  restriction to local rings of integers 𝒪_{u.under (𝓞 K)} →+* 𝒪_u is surjective and bijective.

## Provenance

Adapted and generalized from New.locMap_surjective_of_comap_ne in
src/Lib/GaloisRep/BaseChange/StepMatchingPairs.lean of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), using FiniteAdeleRing.ofAdicCompletion and
initeAdeleExtension_finiteAdeleNorm and extending to bijectivity, local degree 1, and
bijectivity on local rings of integers.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {u : HeightOneSpectrum (𝓞 L)}

/-- **Norm of a single-place adele at a split place.** If every nontrivial g ∈ Gal(L / K) moves
the finite place u of L, then extending the finite adele norm of
FiniteAdeleRing.ofAdicCompletion L u y back to L recovers y at the place u. -/
theorem finiteAdeleExtension_finiteAdeleNorm_ofAdicCompletion_apply
    (hu : ∀ g : L ≃ₐ[K] L, g ≠ 1 →
      equivOfRingEquiv (RingOfIntegers.mapRingEquiv g.toRingEquiv) u ≠ u)
    (y : u.adicCompletion L) :
    finiteAdeleExtension (𝓞 K) K (𝓞 L) L
      (finiteAdeleNorm K L (FiniteAdeleRing.ofAdicCompletion L u y)) u = y := by
  rw [finiteAdeleExtension_finiteAdeleNorm K L, ← FiniteAdeleRing.proj_apply u, map_prod]
  rw [Finset.prod_eq_single (1 : L ≃ₐ[K] L)]
  · rw [FiniteAdeleRing.proj_apply]
    have h1 : (1 : L ≃ₐ[K] L).toRingEquiv = RingEquiv.refl L := rfl
    rw [h1, finiteAdeleEquiv_refl, RingEquiv.refl_apply,
      FiniteAdeleRing.ofAdicCompletion_apply_self]
  · intro g _ hg
    rw [FiniteAdeleRing.proj_apply]
    let e := equivOfRingEquiv (RingOfIntegers.mapRingEquiv g.toRingEquiv)
    let v := e.symm u
    have hv : e v = u := e.apply_symm_apply u
    have hv_ne : v ≠ u := fun hvu ↦ hu g hg (hvu ▸ hv)
    have hval : ∀ x : L, u.valuation L (g.toRingEquiv x) = v.valuation L x := by
      rw [← hv]
      exact g.toRingEquiv.valuation_equivOfRingEquiv v
    rw [finiteAdeleEquiv_apply_eq_adicCompletionCongr g.toRingEquiv hval,
      FiniteAdeleRing.ofAdicCompletion_apply_of_ne L hv_ne, map_one]
  · intro h1
    exact absurd (Finset.mem_univ (1 : L ≃ₐ[K] L)) h1

/-- If every nontrivial g ∈ Gal(L / K) moves the finite place u of L, then the completion
map K_{u.under (𝓞 K)} →+* L_u is surjective. -/
theorem adicCompletionExtension_surjective_of_forall_ne_one
    (hu : ∀ g : L ≃ₐ[K] L, g ≠ 1 →
      equivOfRingEquiv (RingOfIntegers.mapRingEquiv g.toRingEquiv) u ≠ u) :
    Function.Surjective (adicCompletionExtension K L (u.under (𝓞 K)) u) := fun y ↦
  ⟨finiteAdeleNorm K L (FiniteAdeleRing.ofAdicCompletion L u y) (u.under (𝓞 K)),
    (finiteAdeleExtension_apply _ u).symm.trans
      (finiteAdeleExtension_finiteAdeleNorm_ofAdicCompletion_apply hu y)⟩

/-- If every nontrivial g ∈ Gal(L / K) moves the finite place u of L, then the completion
map K_{u.under (𝓞 K)} →+* L_u is bijective. -/
theorem adicCompletionExtension_bijective_of_forall_ne_one
    (hu : ∀ g : L ≃ₐ[K] L, g ≠ 1 →
      equivOfRingEquiv (RingOfIntegers.mapRingEquiv g.toRingEquiv) u ≠ u) :
    Function.Bijective (adicCompletionExtension K L (u.under (𝓞 K)) u) :=
  ⟨(adicCompletionExtension K L (u.under (𝓞 K)) u).injective,
    adicCompletionExtension_surjective_of_forall_ne_one hu⟩

/-- If every nontrivial g ∈ Gal(L / K) moves the finite place u of L, then the local
completion extension L_u / K_{u.under (𝓞 K)} has degree 1. -/
theorem finrank_adicCompletion_eq_one_of_forall_ne_one
    (hu : ∀ g : L ≃ₐ[K] L, g ≠ 1 →
      equivOfRingEquiv (RingOfIntegers.mapRingEquiv g.toRingEquiv) u ≠ u) :
    let := adicCompletionExtensionAlgebra K L (u.under (𝓞 K)) u
    Module.finrank ((u.under (𝓞 K)).adicCompletion K) (u.adicCompletion L) = 1 := by
  let := adicCompletionExtensionAlgebra K L (u.under (𝓞 K)) u
  have hbij : Function.Bijective
      (algebraMap ((u.under (𝓞 K)).adicCompletion K) (u.adicCompletion L)) := by
    rw [algebraMap_adicCompletionExtensionAlgebra]
    exact adicCompletionExtension_bijective_of_forall_ne_one hu
  exact (AlgEquiv.ofBijective (Algebra.ofId _ _) hbij).toLinearEquiv.finrank_eq.symm.trans
    (Module.finrank_self _)

/-- If every nontrivial g ∈ Gal(L / K) moves the finite place u of L, then the induced map
on local rings of integers 𝒪_{u.under (𝓞 K)} →+* 𝒪_u is surjective. -/
theorem adicCompletionIntegersExtension_surjective_of_forall_ne_one
    (hu : ∀ g : L ≃ₐ[K] L, g ≠ 1 →
      equivOfRingEquiv (RingOfIntegers.mapRingEquiv g.toRingEquiv) u ≠ u) :
    Function.Surjective (adicCompletionIntegersExtension K L (u.under (𝓞 K)) u) := by
  intro y
  obtain ⟨x, hx⟩ := adicCompletionExtension_surjective_of_forall_ne_one hu y.val
  have hx_mem : x ∈ (u.under (𝓞 K)).adicCompletionIntegers K := by
    rw [mem_adicCompletionIntegers]
    have hpow : (Valued.v x) ^ Ideal.ramificationIdx u.asIdeal (𝓞 K) ≤ 1 := by
      rw [← valued_adicCompletionExtension K L (u.under (𝓞 K)) u x, hx]
      exact (mem_adicCompletionIntegers (𝓞 L) L u).mp y.property
    exact (pow_le_one_iff
      (Ideal.ramificationIdx_pos_of_isDedekindDomain' u.asIdeal (u.under (𝓞 K)).ne_bot).ne').mp
      hpow
  exact ⟨⟨x, hx_mem⟩, Subtype.ext ((coe_adicCompletionIntegersExtension K L (u.under (𝓞 K)) u
    ⟨x, hx_mem⟩).trans hx)⟩

/-- If every nontrivial g ∈ Gal(L / K) moves the finite place u of L, then the induced map
on local rings of integers 𝒪_{u.under (𝓞 K)} →+* 𝒪_u is bijective. -/
theorem adicCompletionIntegersExtension_bijective_of_forall_ne_one
    (hu : ∀ g : L ≃ₐ[K] L, g ≠ 1 →
      equivOfRingEquiv (RingOfIntegers.mapRingEquiv g.toRingEquiv) u ≠ u) :
    Function.Bijective (adicCompletionIntegersExtension K L (u.under (𝓞 K)) u) :=
  ⟨fun x₁ x₂ h ↦ Subtype.ext <| (adicCompletionExtension K L (u.under (𝓞 K)) u).injective <| by
    simpa only [← coe_adicCompletionIntegersExtension] using congrArg Subtype.val h,
    adicCompletionIntegersExtension_surjective_of_forall_ne_one hu⟩

end TauCeti.GlobalNumberFields
