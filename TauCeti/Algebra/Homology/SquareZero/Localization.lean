/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Homology.SquareZero

/-!
# Homology commutes with localization

Let `S` be a submonoid of a commutative ring `R`, and let `f : M → N` be a localization of
`R`-modules at `S` (`IsLocalizedModule S f`) which is a chain map between square-zero
endomorphisms `d` of `M` and `e` of `N`, that is `f ∘ d = e ∘ f`. Then the map induced by `f` on
homology, `LinearMap.homologyMap`, is again a localization at `S`
(`LinearMap.isLocalizedModule_homologyMap`): the homology of `S⁻¹ M` is `S⁻¹ H(M)`.

This is the exactness of localization, stated for the concrete homology `ker e ⧸ im e` of
`LinearMap.homology`:

* the elements of `S` act bijectively on `N`, and `e` commutes with their action, so they act
  bijectively on the homology of `e` (`LinearMap.bijective_smul_homology`);
* a cycle `n` of `e` has `s • n = f m` for some `s ∈ S`; then `f (d m) = 0`, so `t • d m = 0`
  for some `t ∈ S`, and `t s • n` is the image of the cycle `t • m`;
* a cycle `m` of `d` whose image `f m = e n'` is a boundary has `s • n' = f m'`, so
  `f (s • m) = f (d m')` and `t s • m = d (t • m')` for some `t ∈ S`.

For instance, the homology of the Heegaard Floer complex `CF^∞`, whose coefficients are Laurent
polynomials in `U`, is the localization of the homology of `CF⁻` at the powers of `U`.

## Main results

* `LinearMap.bijective_smul_homology`: an element of the ring acting bijectively on a differential
  module acts bijectively on its homology.
* `LinearMap.isLocalizedModule_homologyMap`: the map induced on homology by a localization which
  is a chain map is a localization.
-/

public section

namespace LinearMap

section Ring

variable {R N : Type*} [Ring R] [AddCommGroup N] [Module R N] {e : N →ₗ[R] N}

/-- If multiplication by `r` is bijective on `N`, it is bijective on the homology of every
square-zero endomorphism `e` of `N`: `e` commutes with it, so it preserves cycles and boundaries
and so does its inverse. -/
theorem bijective_smul_homology {r : R} (hr : Function.Bijective fun n : N ↦ r • n)
    (he : e ∘ₗ e = 0) : Function.Bijective fun c : e.homology he ↦ r • c := by
  refine ⟨fun c₁ c₂ hc ↦ ?_, fun c ↦ ?_⟩
  · -- If `r • n` is a boundary `e w`, then so is `n`.
    obtain ⟨n₁, rfl⟩ := Submodule.Quotient.mk_surjective _ c₁
    obtain ⟨n₂, rfl⟩ := Submodule.Quotient.mk_surjective _ c₂
    simp only [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_boundariesInKer] at hc ⊢
    obtain ⟨w, hw⟩ := hc
    obtain ⟨w', rfl⟩ := hr.2 w
    refine ⟨w', hr.1 ?_⟩
    simp only [map_smul] at hw
    simpa [smul_sub] using hw
  · -- A cycle `n` is `r • n'` for a cycle `n'`.
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨n', hn'⟩ := hr.2 n
    have hn'e : n' ∈ ker e := mem_ker.mpr <| hr.1 <| by
      simp [← map_smul, hn']
    refine ⟨Submodule.Quotient.mk ⟨n', hn'e⟩, ?_⟩
    simp only [← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext hn')

end Ring

section CommRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (S : Submonoid R) {d : M →ₗ[R] M} {e : N →ₗ[R] N}

/-- **Homology commutes with localization.** If `f : M → N` is a localization at `S` which
intertwines square-zero endomorphisms `d` of `M` and `e` of `N`, then the map it induces from the
homology of `d` to the homology of `e` is a localization at `S`. -/
theorem isLocalizedModule_homologyMap (f : M →ₗ[R] N) [IsLocalizedModule S f]
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) :
    IsLocalizedModule S (homologyMap f hd he hf) := by
  have hfd (m : M) : f (d m) = e (f m) := congr($hf m)
  -- The elements of `S` act bijectively on `N`.
  have hbij (s : S) : Function.Bijective fun n : N ↦ (s : R) • n :=
    (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f s)
  refine ⟨fun s ↦ (Module.End.isUnit_iff _).mpr (bijective_smul_homology (hbij s) he), fun c ↦ ?_,
    fun {c₁ c₂} hc ↦ ?_⟩
  · -- Every class of `N` is a class of `M` divided by an element of `S`.
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S f (n : N)
    simp only [Submonoid.smul_def] at hms
    have hfdm : f (d m) = f 0 := by
      rw [hfd, ← hms, map_smul, mem_ker.mp n.property, smul_zero, map_zero]
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) hfdm
    have htm : (t : R) • m ∈ ker d := mem_ker.mpr <| by simpa [Submonoid.smul_def] using ht
    refine ⟨(Submodule.Quotient.mk ⟨(t : R) • m, htm⟩, t * s), ?_⟩
    rw [homologyMap_mk, ← Submodule.Quotient.mk_smul]
    refine congrArg _ (Subtype.ext ?_)
    simp [mul_smul, hms, Submonoid.smul_def]
  · -- Two classes of `M` with the same image become equal after multiplication by some `s ∈ S`.
    obtain ⟨⟨m₁, hm₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c₁
    obtain ⟨⟨m₂, hm₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c₂
    rw [homologyMap_mk, homologyMap_mk, Submodule.Quotient.eq, mem_boundariesInKer] at hc
    obtain ⟨n', hn'⟩ := hc
    simp only [Submodule.coe_sub] at hn'
    obtain ⟨⟨m', s⟩, hms⟩ := IsLocalizedModule.surj S f n'
    simp only [Submonoid.smul_def] at hms
    have hfm : f ((s : R) • (m₁ - m₂)) = f (d m') := by
      rw [map_smul, map_sub, ← hn', ← map_smul, hms, hfd]
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := S) hfm
    refine ⟨t * s, ?_⟩
    simp only [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_boundariesInKer]
    refine ⟨(t : R) • m', ?_⟩
    simp only [Submonoid.smul_def] at ht
    simp [mul_smul, ← ht, smul_sub, Submonoid.smul_def]

end CommRing

end LinearMap
