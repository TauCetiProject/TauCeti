/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Exponent
import Mathlib.Data.Nat.GCD.Prime
import TauCeti.RingTheory.IntegralClosure.Transfer

/-!
# Transporting a tame exponent along an unramified step

Let `K ⊆ L ⊆ Ω` be number fields inside an algebraically closed field, with a place given by
`e : Ω →+* ℚ_pᵃˡᵍ`. If a uniformizer of `K` at the induced place stays a uniformizer of `L`, a tame
exponent of `s ∈ Gal(Ω/L)` at the place of `K` is also a tame exponent at the place of `L`, after
extending the reduction map from `𝓞 K` to `𝓞 L`. This moves tame exponents up an unramified step
of a tower of number fields.

## Main results

* `TauCeti.PadicAlgCl.IsTameExponentAt.exists_algebra_isScalarTower_isTameExponentAt`: an
  `𝓞 L`-algebra structure for which the tame exponent at the place of `K` is one at that of `L`.

Adapted from `New.GaloisRep.IsTameExponent.of_unramified` in
`src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [Fact p.Prime] {K L Ω F : Type*} [Field K] [Field L] [Field Ω] [Field F]
  [NumberField K] [NumberField L] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [Normal K Ω] [Normal L Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)
  [Algebra (𝓞 K) F]

/-- **Tame exponents along an extension preserving a uniformizer.** Let `s ∈ Gal(Ω/L)` have tame
exponent `a` at the place of `K` induced by `e`, viewed in `Gal(Ω/K)`. If a uniformizer `π` of
`K` at that place is still a uniformizer of `L` at the place induced by `e`, then `F` carries an
`𝓞 L`-algebra structure extending its `𝓞 K`-algebra structure for which `s` has tame exponent `a`
at the place of `L`. -/
theorem IsTameExponentAt.exists_algebra_isScalarTower_isTameExponentAt {m a : ℕ}
    {hm : m.Coprime p} {T : MulChar F ℂ} {s : Ω ≃ₐ[L] Ω}
    (h : IsTameExponentAt K e hm T a (s.restrictScalars K))
    {π : K} (hπ : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K π = WithZero.exp (-1))
    (hπ' : ((e.comp (algebraMap L Ω)).padicPrime p).valuation L (algebraMap K L π) =
      WithZero.exp (-1)) :
    ∃ _ : Algebra (𝓞 L) F, IsScalarTower (𝓞 K) (𝓞 L) F ∧ IsTameExponentAt L e hm T a s := by
  have := IsScalarTower.to₁₃₄ (𝓞 K) K L Ω
  have := IsScalarTower.to₁₂₄ (𝓞 K) (𝓞 L) L Ω
  have hm0 : 0 < m :=
    Nat.pos_of_ne_zero (Nat.Coprime.ne_zero_of_prime hm.symm (Fact.out : p.Prime))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω π) hm0
  obtain ⟨hs, φ, t, hφ, ht, hT⟩ := (isTameExponentAt_iff hπ hz).1 h
  -- Transport the reduction `φ` along the identification `j` of the integral closures of `𝓞 K`
  -- and `𝓞 L` in `Ω`; restricting `ψ = φ ∘ j⁻¹` to `𝓞 L` gives the `𝓞 L`-algebra structure on `F`.
  let : IsIntegralClosure (integralClosure (𝓞 L) Ω) (𝓞 K) Ω :=
    TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 L)
  let j := IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) Ω) Ω (integralClosure (𝓞 L) Ω)
  let ψ : integralClosure (𝓞 L) Ω →ₐ[𝓞 K] F := φ.comp j.symm.toAlgHom
  let c : 𝓞 L →ₐ[𝓞 K] F := ψ.domRestrict (𝓞 L)
  let _ : Algebra (𝓞 L) F := c.toRingHom.toAlgebra
  let A := (PadicAlgCl.integerValuationSubring p).comap e
  have hs' : s ∈ (A.inertiaSubgroup L).map (A.decompositionSubgroup L).subtype := by
    obtain ⟨hD, hI⟩ := (ValuationSubring.mem_map_inertiaSubgroup_iff A).1 hs
    exact (ValuationSubring.mem_map_inertiaSubgroup_iff A).2
      ⟨(ValuationSubring.restrictScalars_mem_decompositionSubgroup_iff A s).1 hD, hI⟩
  refine ⟨c.toRingHom.toAlgebra, IsScalarTower.of_algHom c, ?_⟩
  apply (isTameExponentAt_iff hπ' (by rwa [← IsScalarTower.algebraMap_apply K L Ω])).2
  refine ⟨hs', ψ.extendScalars (𝓞 L), j t, ?_, ?_, ?_⟩
  · intro y hy
    apply hφ (j.symm y)
    have hval : ((j.symm y : integralClosure (𝓞 K) Ω) : Ω) = y :=
      IsIntegralClosure.algebraMap_equiv (𝓞 K) (integralClosure (𝓞 L) Ω) Ω
        (integralClosure (𝓞 K) Ω) y
    rwa [hval]
  · exact (IsIntegralClosure.algebraMap_equiv (𝓞 K) (integralClosure (𝓞 K) Ω) Ω
      (integralClosure (𝓞 L) Ω) t).trans ht
  · -- `ψ.extendScalars (𝓞 L)` has, by definition, the underlying function of `ψ = φ ∘ j⁻¹`
    have hψt : ψ.extendScalars (𝓞 L) (j t) = φ t := congrArg φ (j.symm_apply_apply t)
    rw [hψt]
    exact hT

end TauCeti.PadicAlgCl
