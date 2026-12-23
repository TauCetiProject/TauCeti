/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap.Tame
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap

/-!
# The valuation and tame character of a local Artin symbol

Adapted from `New.IsIwahoriEigen.eq_of_localArtin_eq` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open ValuativeRel IsLocalRing IsDedekindDomain NumberField PadicAlgCl
open scoped ValuativeRel

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The geometric Artin symbol determines the normalized valuation. -/
theorem normalizedValuation_eq_of_geometricArtinMap_eq {x y : Kˣ}
    (h : geometricArtinMap K x = geometricArtinMap K y) :
    normalizedValuation K x = normalizedValuation K y := by
  apply zHat.ofInt_injective
  apply inv_injective
  simpa only [unramifiedCoordinate_geometricArtinMap] using congrArg (unramifiedCoordinate K) h

/-- Characters trivial on principal units agree on units with equal geometric Artin symbols. -/
theorem apply_eq_of_geometricArtinMap_eq {M : Type*} [Group M]
    (χ : Kˣ →* M) (htame : ∀ u ∈ unitFiltration K 1, χ u = 1)
    {x y : Kˣ} (h : geometricArtinMap K x = geometricArtinMap K y) : χ x = χ y := by
  have hu : x / y ∈ unitFiltration K 0 := by
    rw [← ker_normalizedValuation, MonoidHom.mem_ker, map_div, div_eq_one]
    exact normalizedValuation_eq_of_geometricArtinMap_eq h
  have hart : geometricArtinMap K (x / y) = 1 := by rw [map_div, h, div_self']
  have hχ := htame (x / y) (mem_unitFiltration_one_of_geometricArtinMap_eq_one K hu hart)
  rwa [map_div, div_eq_one] at hχ

end TauCeti.ClassFieldTheory

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- If the local Artin symbol of `x` is inverse to a Frobenius of degree `n`, then `x` has
normalized valuation `n`. -/
theorem normalizedValuation_eq_of_geometricArtinMapAt_eq
    {x : (Kᵥ)ˣ} {g : ((integerValuationSubring p).comap e).decompositionSubgroup K} {n : ℕ}
    (hg : ∀ y : (integerValuationSubring p).comap e,
      residue _ (g⁻¹ • y) = residue _ y ^ Nat.card 𝓀[Kᵥ] ^ n)
    (hx : geometricArtinMapAt K e x = (g : TopologicalAbelianization _)) :
    normalizedValuation Kᵥ x = Multiplicative.ofAdd (n : ℤ) := by
  obtain ⟨y, hy, hy'⟩ := exists_normalizedValuation_eq_and_geometricArtinMapAt_eq K e hg
  rw [← hy]
  apply ClassFieldTheory.normalizedValuation_eq_of_geometricArtinMap_eq
  apply (absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr.injective
  simpa only [← geometricArtinMapAt_apply] using hx.trans hy'.symm

/-- The geometric Artin symbol at a global place determines the normalized valuation and all
local characters trivial on principal units. -/
theorem normalizedValuation_prod_apply_eq_of_geometricArtinMapAt_eq {M : Type*} [Group M]
    (χ : (Kᵥ)ˣ →* M) (hχ : ∀ u ∈ unitFiltration Kᵥ 1, χ u = 1)
    {x y : (Kᵥ)ˣ} (h : geometricArtinMapAt K e x = geometricArtinMapAt K e y) :
    ((normalizedValuation Kᵥ).prod χ) x = ((normalizedValuation Kᵥ).prod χ) y := by
  have hart : ClassFieldTheory.geometricArtinMap Kᵥ x =
      ClassFieldTheory.geometricArtinMap Kᵥ y := by
    let j := absoluteGaloisGroupEquivDecompositionSubgroup K e
    apply j.topologicalAbelianizationCongr.injective
    simpa only [j, ← geometricArtinMapAt_apply] using h
  exact Prod.ext
    (ClassFieldTheory.normalizedValuation_eq_of_geometricArtinMap_eq hart)
    (ClassFieldTheory.apply_eq_of_geometricArtinMap_eq χ hχ hart)

end TauCeti.PadicAlgCl
