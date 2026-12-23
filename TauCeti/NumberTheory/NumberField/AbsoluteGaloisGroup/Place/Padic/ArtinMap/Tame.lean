/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap.Tame
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap

/-!
# Transporting the tame Artin calculation to a place of a number field

Adapted from `New.IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq` in
`src/Lib/ClassField/Local/ArtinMap.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsLocalRing NumberField ValuativeRel TauCeti.ClassFieldTheory
open scoped ValuativeRel

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable (K : Type) {Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  [Normal K Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

local notation "D" => ValuationSubring.decompositionSubgroup K
  (ValuationSubring.comap (PadicAlgCl.integerValuationSubring p) e)

/-- On a `(q - 1)`-st root of a global element inducing a local uniformizer, the geometric
Artin symbol of a unit acts through a root of unity congruent to that unit. -/
theorem exists_rootsOfUnity_of_geometricArtinMapAt_eq
    {u : Kᵥˣ} (hu : u ∈ unitFiltration Kᵥ 0) (s : D)
    (hs : geometricArtinMapAt K e u = (s : TopologicalAbelianization _))
    {π : Kᵥˣ} (hπ : IsUniformizer Kᵥ π) {x : K} (hx : algebraMap K Kᵥ x = π) {z : Ω}
    (hz : z ^ (Nat.card 𝓀[Kᵥ] - 1) = algebraMap K Ω x) :
    ∃ ζ : rootsOfUnity (Nat.card 𝓀[Kᵥ] - 1) Kᵥ,
      ((e.comp (algebraMap K Ω)).adicCompletionAlgHom p)
        ((ζ : Kᵥˣ) : Kᵥ) = e (s.val z / z) ∧
        (ζ : Kᵥˣ) * u⁻¹ ∈ unitFiltration Kᵥ 1 := by
  let j := absoluteGaloisGroupEquivDecompositionSubgroup K e
  let τG : Field.absoluteGaloisGroup Kᵥ := j.symm s
  let τ : AlgebraicClosure Kᵥ ≃ₐ[Kᵥ] AlgebraicClosure Kᵥ := τG
  have hj : j τG = s := j.apply_symm_apply s
  have hτ : (τG : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ u := by
    apply j.topologicalAbelianizationCongr.injective
    rw [ContinuousMulEquiv.topologicalAbelianizationCongr_mk, hj,
      ← geometricArtinMapAt_apply, hs]
  let α := toAlgebraicClosureAdicCompletion K e z
  have hα : α ^ (Nat.card 𝓀[Kᵥ] - 1) = algebraMap Kᵥ (AlgebraicClosure Kᵥ) (π : Kᵥ) := by
    rw [← map_pow, hz, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K Kᵥ (AlgebraicClosure Kᵥ), hx]
  obtain ⟨ζ, hζ, hζu⟩ :=
    exists_rootsOfUnity_mul_inv_mem_unitFiltration_one_of_geometricArtinMap_eq Kᵥ hu hτ hπ hα
  refine ⟨ζ, ?_, hζu⟩
  rw [← algebraicClosureEquiv_algebraMap, hζ, map_div₀, map_div₀]
  change algebraicClosureEquiv K e (τ α) / algebraicClosureEquiv K e α =
    e (s.val z) / e z
  rw [show α = _ from toAlgebraicClosureAdicCompletion_apply K e z,
    AlgEquiv.apply_symm_apply]
  congr 1
  rw [← apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e τG z, hj]

end TauCeti.PadicAlgCl
