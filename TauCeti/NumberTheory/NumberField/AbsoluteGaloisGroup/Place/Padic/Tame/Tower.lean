/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Exponent
import TauCeti.RingTheory.IntegralClosure.Transfer

/-!
# Transporting a tame exponent along an unramified step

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
theorem IsTameExponentAt.of_uniformizer_preserved {m a : ℕ} {hm : m.Coprime p} {T : MulChar F ℂ}
    {s : Ω ≃ₐ[L] Ω} (h : IsTameExponentAt K e hm T a (s.restrictScalars K))
    {π : K} (hπ : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K π = WithZero.exp (-1))
    (hπ' : ((e.comp (algebraMap L Ω)).padicPrime p).valuation L (algebraMap K L π) =
      WithZero.exp (-1)) :
    ∃ _ : Algebra (𝓞 L) F, IsScalarTower (𝓞 K) (𝓞 L) F ∧ IsTameExponentAt L e hm T a s := by
  have := IsScalarTower.to₁₃₄ (𝓞 K) K L Ω
  have := IsScalarTower.to₁₂₄ (𝓞 K) (𝓞 L) L Ω
  have hm0 : 0 < m := Nat.pos_of_ne_zero <| by
    rintro rfl
    exact (Fact.out : p.Prime).ne_one (Nat.coprime_zero_left p |>.1 hm)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω π) hm0
  obtain ⟨hs, φ, t, hφ, ht, hT⟩ := (isTameExponentAt_iff hπ hz).1 h
  -- Transport the reduction `φ` along the identification of the integral closures of `𝓞 K` and
  -- `𝓞 L` in `Ω`; this gives the `𝓞 L`-algebra structure `c` on `F`.
  let : IsIntegralClosure (integralClosure (𝓞 L) Ω) (𝓞 K) Ω :=
    TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 L)
  let j := IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) Ω) Ω (integralClosure (𝓞 L) Ω)
  let ψ := φ.toRingHom.comp j.symm.toRingHom
  have hψ (y : integralClosure (𝓞 L) Ω) : ψ y = φ (j.symm y) := by
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom,
      RingHom.coe_coe, RingEquiv.toRingHom_eq_coe]
  let c := ψ.comp (algebraMap (𝓞 L) (integralClosure (𝓞 L) Ω))
  let _ : Algebra (𝓞 L) F := c.toAlgebra
  -- `φ' = φ ∘ j⁻¹`; it is `𝓞 L`-linear because `c` is defined as `φ' ∘ algebraMap`.
  let φ' : integralClosure (𝓞 L) Ω →ₐ[𝓞 L] F :=
    { toRingHom := ψ
      commutes' r := by rw [RingHom.algebraMap_toAlgebra]; rfl }
  have hcomm (x : 𝓞 K) : c (algebraMap (𝓞 K) (𝓞 L) x) = algebraMap (𝓞 K) F x := by
    rw [← φ.commutes x, RingHom.comp_apply, hψ, ← IsScalarTower.algebraMap_apply,
      j.symm.commutes]
  let A := (PadicAlgCl.integerValuationSubring p).comap e
  have hs' : s ∈ (A.inertiaSubgroup L).map (A.decompositionSubgroup L).subtype := by
    obtain ⟨hD, hI⟩ := (ValuationSubring.mem_map_inertiaSubgroup_iff A).1 hs
    exact (ValuationSubring.mem_map_inertiaSubgroup_iff A).2
      ⟨(ValuationSubring.restrictScalars_mem_decompositionSubgroup_iff A s).1 hD, hI⟩
  refine ⟨c.toAlgebra, IsScalarTower.of_algebraMap_eq fun x ↦ (hcomm x).symm, ?_⟩
  apply (isTameExponentAt_iff hπ' (by rwa [← IsScalarTower.algebraMap_apply K L Ω])).2
  refine ⟨hs', φ', j t, ?_, ?_, ?_⟩
  · intro y hy
    apply hφ (j.symm y)
    have hval : ((j.symm y : integralClosure (𝓞 K) Ω) : Ω) = y :=
      IsIntegralClosure.algebraMap_equiv (𝓞 K) (integralClosure (𝓞 L) Ω) Ω
        (integralClosure (𝓞 K) Ω) y
    rwa [hval]
  · exact (IsIntegralClosure.algebraMap_equiv (𝓞 K) (integralClosure (𝓞 K) Ω) Ω
      (integralClosure (𝓞 L) Ω) t).trans ht
  · rw [AlgHom.coe_mk, hψ, AlgEquiv.symm_apply_apply]
    exact hT

end TauCeti.PadicAlgCl
