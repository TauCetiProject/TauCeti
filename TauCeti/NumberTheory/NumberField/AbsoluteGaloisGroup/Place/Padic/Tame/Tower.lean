/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Exponent
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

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

private def integerClosureCongr {R S Ω : Type*} [CommRing R] [CommRing S] [CommRing Ω]
    [Algebra R S] [Algebra R Ω] [Algebra S Ω] [IsScalarTower R S Ω] [Algebra.IsIntegral R S] :
    integralClosure R Ω ≃+* integralClosure S Ω where
  toFun z := ⟨z, z.property.tower_top⟩
  invFun z := ⟨z, isIntegral_trans (z : Ω) z.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

variable {p : ℕ} [Fact p.Prime] {K L Ω F : Type*} [Field K] [Field L] [Field Ω] [Field F]
  [NumberField K] [NumberField L] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [Normal K Ω] [Normal L Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)
  [Algebra (𝓞 K) F] [Algebra.IsIntegral (𝓞 K) (𝓞 L)]

/-- The same Kummer root and reduction witness the tame exponent in the upstairs field when a
uniformizer of the lower field remains a uniformizer upstairs. -/
theorem IsTameExponentAt.of_uniformizer_preserved {m a : ℕ} {hm : m.Coprime p} {T : MulChar F ℂ}
    {s : Ω ≃ₐ[L] Ω} (h : IsTameExponentAt K e hm T a (s.restrictScalars K))
    {π : K} (hπ : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K π = WithZero.exp (-1))
    (hπ' : ((e.comp (algebraMap L Ω)).padicPrime p).valuation L (algebraMap K L π) =
      WithZero.exp (-1)) {z : Ω} (hz : z ^ m = algebraMap K Ω π) :
    ∃ _ : Algebra (𝓞 L) F, IsScalarTower (𝓞 K) (𝓞 L) F ∧ IsTameExponentAt L e hm T a s := by
  have : IsScalarTower (𝓞 K) (𝓞 L) Ω := .of_algebraMap_eq fun b ↦ by
    simp only [IsScalarTower.algebraMap_apply (𝓞 K) K Ω, IsScalarTower.algebraMap_apply K L Ω,
      IsScalarTower.algebraMap_apply (𝓞 L) L Ω, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      ← IsScalarTower.algebraMap_apply (𝓞 K) K L]
  obtain ⟨hs, φ, t, hφ, ht, hT⟩ := (isTameExponentAt_iff hπ hz).1 h
  let j : integralClosure (𝓞 K) Ω ≃+* integralClosure (𝓞 L) Ω := integerClosureCongr
  let ψ := φ.toRingHom.comp j.symm.toRingHom
  let c := ψ.comp (algebraMap (𝓞 L) (integralClosure (𝓞 L) Ω))
  let _ : Algebra (𝓞 L) F := c.toAlgebra
  let φ' : integralClosure (𝓞 L) Ω →ₐ[𝓞 L] F :=
    { toRingHom := ψ, commutes' := fun _ ↦ rfl }
  have hcomm (x : 𝓞 K) : c (algebraMap (𝓞 K) (𝓞 L) x) = algebraMap (𝓞 K) F x := by
    rw [← φ.commutes x]
    change φ (j.symm (algebraMap (𝓞 L) (integralClosure (𝓞 L) Ω)
      (algebraMap (𝓞 K) (𝓞 L) x))) = φ (algebraMap (𝓞 K) (integralClosure (𝓞 K) Ω) x)
    apply congrArg φ
    apply Subtype.ext
    exact (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) Ω x).symm
  let A := (PadicAlgCl.integerValuationSubring p).comap e
  have hs' : s ∈ (A.inertiaSubgroup L).map (A.decompositionSubgroup L).subtype := by
    obtain ⟨hD, hI⟩ := (ValuationSubring.mem_map_inertiaSubgroup_iff A).1 hs
    exact (ValuationSubring.mem_map_inertiaSubgroup_iff A).2
      ⟨(ValuationSubring.restrictScalars_mem_decompositionSubgroup_iff A s).1 hD, hI⟩
  refine ⟨c.toAlgebra, IsScalarTower.of_algebraMap_eq fun x ↦ (hcomm x).symm, ?_⟩
  apply (isTameExponentAt_iff hπ' (by rwa [← IsScalarTower.algebraMap_apply K L Ω])).2
  refine ⟨hs', φ', j t, ?_, ht, ?_⟩
  · intro y hy
    exact hφ (j.symm y) hy
  · change T (φ (j.symm (j t))) = _
    rw [RingEquiv.symm_apply_apply]
    exact hT

end TauCeti.PadicAlgCl
