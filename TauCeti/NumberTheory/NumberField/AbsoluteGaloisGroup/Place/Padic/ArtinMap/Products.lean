/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# Artin symbols of inertia commutators and Frobenius–inertia products

Adapted from `New.Patching.isParahoricCompatible_of_isIwahoriEigen` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable (K : Type) {Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  [Normal K Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] (e : Ω →+* PadicAlgCl p)

local notation "A₀" => ValuationSubring.comap (PadicAlgCl.integerValuationSubring p) e
local notation "G" => Ω ≃ₐ[K] Ω
local notation "D" => ValuationSubring.decompositionSubgroup K A₀
local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- The commutator of a decomposition element and an inertia element is inertial and has
the Artin symbol of the unit `1`. -/
theorem inertia_commutator_geometricArtinMapAt (s τ : D)
    (hτ : τ.val ∈ ValuationSubring.inertiaGroup G A₀) :
    (s * τ * (τ * s)⁻¹ : D).val ∈ ValuationSubring.inertiaGroup G A₀ ∧
      geometricArtinMapAt K e 1 =
        ((s * τ * (τ * s)⁻¹ : D) : TopologicalAbelianization D) := by
  constructor
  · have hs : s.val ∈ ValuationSubring.decompositionGroup G A₀ :=
      (ValuationSubring.mem_decompositionGroup_iff_forall G A₀).2
        ((ValuationSubring.mem_decompositionSubgroup_iff A₀ s.val).1 s.property)
    have h := ValuationSubring.inertiaGroup.conj_mem_of_mem_decompositionGroup G A₀ hτ hs
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc] using
      (ValuationSubring.inertiaGroup G A₀).mul_mem h (inv_mem hτ)
  · rw [map_one]
    let j : D →* TopologicalAbelianization D := QuotientGroup.mk' _
    change 1 = j (s * τ * (τ * s)⁻¹)
    simp only [map_mul, map_inv]
    rw [mul_comm (j s) (j τ), mul_inv_cancel]

/-- A geometric Frobenius times an inertia power has the same Frobenius degree. Its Artin
preimage is the corresponding product of the two given preimages. -/
theorem isFrob_inv_mul_pow_and_geometricArtinMapAt_eq (s τ : D)
    {π u : Kᵥˣ} {q : ℕ} (hs : ValuationSubring.IsFrob G A₀ q s.val⁻¹)
    (hτ : τ.val ∈ ValuationSubring.inertiaGroup G A₀)
    (hπ : geometricArtinMapAt K e π = (s : TopologicalAbelianization D))
    (hu : geometricArtinMapAt K e u = (τ : TopologicalAbelianization D)) (b : ℕ) :
    ValuationSubring.IsFrob G A₀ q (s * τ ^ b).val⁻¹ ∧
      geometricArtinMapAt K e (π * u ^ b) =
        ((s * τ ^ b : D) : TopologicalAbelianization D) := by
  have hi : τ.val⁻¹ ^ b ∈ ValuationSubring.inertiaGroup G A₀ := pow_mem (inv_mem hτ) b
  refine ⟨?_, ?_⟩
  · simpa only [Subgroup.coe_mul, Subgroup.coe_pow, mul_inv_rev, inv_pow, one_mul] using
      ValuationSubring.IsFrob.mul G A₀ ((ValuationSubring.mem_inertiaGroup_iff _ _).1 hi) hs
  · let j : D →* TopologicalAbelianization D := QuotientGroup.mk' _
    calc
      geometricArtinMapAt K e (π * u ^ b) = j s * (j τ) ^ b := by
        rw [map_mul, map_pow, hπ, hu]
        rfl
      _ = j (s * τ ^ b) := by rw [map_mul, map_pow]

end TauCeti.PadicAlgCl
