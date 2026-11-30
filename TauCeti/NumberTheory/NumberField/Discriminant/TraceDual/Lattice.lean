/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.SkewHermitian
public import TauCeti.NumberTheory.NumberField.Discriminant.TraceDual.Pairing
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# The trace dual of a Hermitian lattice

The dual for the rational trace of a Hermitian pairing is the product of the codifferent
and the dual for the original pairing. In particular, for a unimodular Hermitian lattice the
trace dual is the codifferent times the original lattice. This identifies the lattice whose
first minimum controls the last minimum of the original lattice by Euclidean transference.

The codifferent criterion for individual pairings is
`LinearMap.forall_trace_apply_mem_range_iff`. The formula is also used in the short-basis argument
of [lsernau/grh-lean, `FirstMinimumShortBases.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean
-/

public section

open scoped NumberField nonZeroDivisors
open FractionalIdeal

namespace LinearMap

variable {K V : Type*} [Field K] [NumberField K]
  [AddCommMonoid V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- For a pairing semilinear in the first argument over a rational field automorphism,
trace-integrality against a submodule is membership in the codifferent times its integral dual.
No nondegeneracy or lattice hypothesis is required. -/
theorem forall_trace_apply_mem_iff_mem_inv_different_smul_dualSubmodule
    {σ : K ≃ₐ[ℚ] K} (B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K)
    {hσ : ∀ r : 𝓞 K, σ (algebraMap (𝓞 K) K r) ∈ (1 : Submodule (𝓞 K) K)}
    (L : Submodule (𝓞 K) V) (x : V) :
    (∀ y ∈ L, Algebra.trace ℚ K (B x y) ∈ (algebraMap ℤ ℚ).range) ↔
      x ∈ ((↑(differentIdeal ℤ (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹).coeToSubmodule •
        B.dualSubmodule hσ L := by
  let D : FractionalIdeal (𝓞 K)⁰ K := differentIdeal ℤ (𝓞 K)
  have hD : D ≠ 0 := by simp [D, coeIdeal_differentIdeal ℤ ℚ K]
  have hmap (τ : K ≃ₐ[ℚ] K) (a : K) (ha : a ∈ D) : τ a ∈ D := by
    obtain ⟨r, hr, rfl⟩ := (mem_coeIdeal _).mp ha
    exact (mem_coeIdeal _).mpr ⟨galRestrict ℤ ℚ K (𝓞 K) τ r,
      TauCeti.galRestrict_apply_mem_differentIdeal_iff.mpr hr,
      algebraMap_galRestrict_apply ℤ τ r⟩
  constructor
  · intro hx
    have hclear : (D : Submodule (𝓞 K) K) • Submodule.span (𝓞 K) {x} ≤
        B.dualSubmodule hσ L := by
      rw [Submodule.smul_le]
      intro a ha v hv
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [smul_comm a r x]
      exact Submodule.smul_mem _ _ (B.smul_mem_dualSubmodule_of_forall_trace_mem hx
        (hmap σ a (mem_coeToSubmodule.mp ha)))
    have hprod : ((D⁻¹ : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) *
        (D : Submodule (𝓞 K) K) = 1 := by
      rw [← coeToSubmodule_mul, inv_mul_cancel₀ hD, coeToSubmodule_one]
    have hspan := Submodule.smul_assoc (D⁻¹).coeToSubmodule D.coeToSubmodule
      (Submodule.span (𝓞 K) {x})
    -- Multiplication of scalar submodules is their action on the field itself.
    have hcancel : (D⁻¹).coeToSubmodule • (D.coeToSubmodule • Submodule.span (𝓞 K) {x}) =
        Submodule.span (𝓞 K) {x} := by
      have hprod' : (D⁻¹).coeToSubmodule • D.coeToSubmodule = 1 := hprod
      rw [← hspan, hprod', Submodule.one_smul]
    have hxspan : x ∈ Submodule.span (𝓞 K) {x} := Submodule.subset_span (Set.mem_singleton x)
    exact Submodule.smul_mono le_rfl hclear (hcancel.symm ▸ hxspan)
  · intro hx
    refine Submodule.smul_induction_on hx (fun a ha v hv ↦ ?_) ?_
    · have hσa : σ a ∈ D⁻¹ := by
        rw [mem_inv_iff hD]
        intro b hb
        obtain ⟨s, hs⟩ := (mem_one_iff _).mp
          ((mem_inv_iff hD).mp (mem_coeToSubmodule.mp ha) _ (hmap σ.symm b hb))
        have h := hσ s
        rw [hs, map_mul, σ.apply_symm_apply, ← coeToSubmodule_one, mem_coeToSubmodule] at h
        exact h
      apply ((B (a • v)).forall_trace_apply_mem_range_iff L).mpr
      intro y hy
      rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      have hv' := mem_dualSubmodule.mp hv y hy
      rw [← coeToSubmodule_one, mem_coeToSubmodule] at hv'
      exact (mul_one (D⁻¹ : FractionalIdeal (𝓞 K)⁰ K)) ▸ FractionalIdeal.mul_mem_mul hσa hv'
    · intro u v hu hv y hy
      rw [map_add, LinearMap.add_apply, map_add]
      exact add_mem (hu y hy) (hv y hy)

end LinearMap

namespace TauCeti.SignedHermitianSpace

variable {K V : Type*} [Field K] [NumberField K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Module ℚ V] [IsScalarTower ℚ K V] {σ : K ≃ₐ[ℚ] K} {ε : ℤˣ}

/-- The integral dual for the rational trace form of a signed Hermitian pairing is its
Hermitian dual multiplied by the inverse different. The equality is of `ℤ`-submodules of
`V`. -/
theorem dualSubmodule_trace_eq_inv_different_smul
    (H : SignedHermitianSpace K V σ.toRingHom ε) (L : Submodule (𝓞 K) V)
    {hσ : ∀ r : 𝓞 K, σ (algebraMap (𝓞 K) K r) ∈ (1 : Submodule (𝓞 K) K)} :
    (H.traceForm (Algebra.trace ℚ K) σ.commutes).dualSubmodule (L.restrictScalars ℤ) =
      (((↑(differentIdeal ℤ (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹).coeToSubmodule •
        H.form.dualSubmodule hσ L).restrictScalars ℤ := by
  ext x
  simp only [LinearMap.BilinForm.mem_dualSubmodule, H.traceForm_apply (Algebra.trace ℚ K)
    σ.commutes, Submodule.mem_one, Submodule.restrictScalars_mem]
  simpa only [RingHom.mem_range] using
    H.form.forall_trace_apply_mem_iff_mem_inv_different_smul_dualSubmodule (hσ := hσ) L x

end TauCeti.SignedHermitianSpace
