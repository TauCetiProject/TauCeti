/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Module.LocalizedModule.LocallyFinite
import TauCeti.Algebra.Module.LocalizedModule.Map

/-!
# Examples of localized modules with locally finite operator action

This file tests the local-finiteness and localization-decomposition API on concrete finite and
infinite examples as well as a polynomial non-example:

* `(ZMod 3)[X]` over itself is not locally finite as a set.
* `⨁ _ : ℕ, ZMod 3` is an infinite locally finite `ZMod 3`-module.
* Over `ZMod 3 × ZMod 3` with diagonal `ZMod 3`-action, the diagonal module splits into nontrivial
  localizations at the two coordinate maximal ideals lying over `⊥ : MaximalSpectrum (ZMod 3)`,
  and the swap automorphism transfers one coordinate localization to the other.
* For `ZMod 4`, `2` lies in every maximal ideal and acts nilpotently on the corresponding
  localization.
-/

open scoped DirectSum Polynomial
open TauCeti

-- Non-example: `(ZMod 3)[X]` is not locally finite over itself.
example : ¬ IsLocallyFinite (ZMod 3)[X] (ZMod 3)[X] := by
  intro h
  have hfin : Finite (Submodule.span (ZMod 3)[X] {(1 : (ZMod 3)[X])}) :=
    h.finite_span_singleton 1
  have hinj : Function.Injective (fun n : ℕ ↦
      (⟨(Polynomial.X : (ZMod 3)[X]) ^ n,
        Submodule.mem_span_singleton.mpr ⟨Polynomial.X ^ n, mul_one _⟩⟩ :
          Submodule.span (ZMod 3)[X] {(1 : (ZMod 3)[X])})) := by
    intro m n hmn
    have hpow := congrArg (fun p ↦ p.val.natDegree) hmn
    simpa only [Polynomial.natDegree_X_pow] using hpow
  have := Finite.of_injective _ hinj
  exact not_finite ℕ

-- Infinite locally finite example: `⨁ _ : ℕ, ZMod 3` over `ZMod 3`.
example : IsLocallyFinite (ZMod 3) (⨁ _ : ℕ, ZMod 3) ∧ Infinite (⨁ _ : ℕ, ZMod 3) := by
  refine ⟨inferInstance, Infinite.of_injective (fun n ↦ DirectSum.of _ n (1 : ZMod 3)) ?_⟩
  intro m n hmn
  by_contra hne
  have hm := congrArg (fun f ↦ f m) hmn
  dsimp only at hm
  rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne (β := fun _ : ℕ ↦ ZMod 3) n m 1 hne] at hm
  exact one_ne_zero hm

-- Splitting over two maximal ideals of `ZMod 3 × ZMod 3` lying over `⊥ : MaximalSpectrum (ZMod 3)`.
example [Fact (Nat.Prime 3)] :
    ∃ (𝔪 : MaximalSpectrum (ZMod 3)) (𝔐₁ 𝔐₂ : MaximalSpectrum (ZMod 3 × ZMod 3)),
      𝔐₁ ≠ 𝔐₂ ∧
      𝔐₁.asIdeal.comap (algebraMap (ZMod 3) (ZMod 3 × ZMod 3)) = 𝔪.asIdeal ∧
      𝔐₂.asIdeal.comap (algebraMap (ZMod 3) (ZMod 3 × ZMod 3)) = 𝔪.asIdeal ∧
      Nontrivial (LocalizedModule 𝔪.asIdeal.primeCompl (ZMod 3 × ZMod 3)) ∧
      Nontrivial (LocalizedModule 𝔐₁.asIdeal.primeCompl (ZMod 3 × ZMod 3)) ∧
      ∃ hsupp₁ : 𝔐₁.toPrimeSpectrum ∈ Module.support (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3),
        ∃ hcomap₁ : 𝔐₁.asIdeal.comap (algebraMap (ZMod 3) (ZMod 3 × ZMod 3)) = 𝔪.asIdeal,
          localizedEquivDirectSumOverMaximal (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) 𝔪
            (LocalizedModule.mk (1, 1) 1) ⟨𝔐₁, hsupp₁, hcomap₁⟩ ≠ 0 := by
  let 𝔪 : MaximalSpectrum (ZMod 3) := ⟨⊥, @Ideal.bot_isMaximal (ZMod 3) _⟩
  let 𝔐₁ : MaximalSpectrum (ZMod 3 × ZMod 3) := ⟨RingHom.ker (RingHom.fst (ZMod 3) (ZMod 3)),
    RingHom.ker_isMaximal_of_surjective _ Prod.fst_surjective⟩
  let 𝔐₂ : MaximalSpectrum (ZMod 3 × ZMod 3) := ⟨RingHom.ker (RingHom.snd (ZMod 3) (ZMod 3)),
    RingHom.ker_isMaximal_of_surjective _ Prod.snd_surjective⟩
  have : 𝔪.asIdeal.IsPrime := 𝔪.isMaximal.isPrime
  have : 𝔐₁.asIdeal.IsPrime := 𝔐₁.isMaximal.isPrime
  have hne : 𝔐₁ ≠ 𝔐₂ := by
    intro h
    have hmem : ((0 : ZMod 3), (1 : ZMod 3)) ∈ 𝔐₂.asIdeal := h ▸ (RingHom.mem_ker.mpr rfl)
    exact one_ne_zero ((RingHom.mem_ker.mp hmem) : (1 : ZMod 3) = 0)
  have hcomap₁ : 𝔐₁.asIdeal.comap (algebraMap (ZMod 3) (ZMod 3 × ZMod 3)) = 𝔪.asIdeal := by
    ext x
    simp [Ideal.mem_comap, RingHom.mem_ker, 𝔪, 𝔐₁]
  have hcomap₂ : 𝔐₂.asIdeal.comap (algebraMap (ZMod 3) (ZMod 3 × ZMod 3)) = 𝔪.asIdeal := by
    ext x
    simp [Ideal.mem_comap, RingHom.mem_ker, 𝔪, 𝔐₂]
  have hnt₁ : Nontrivial (LocalizedModule 𝔐₁.asIdeal.primeCompl (ZMod 3 × ZMod 3)) :=
    ⟨⟨LocalizedModule.mk (1, 0) 1, 0, fun heq ↦ by
      rw [← LocalizedModule.zero_mk (1 : 𝔐₁.asIdeal.primeCompl), LocalizedModule.mk_eq] at heq
      obtain ⟨⟨c, hc⟩, hc0⟩ := heq
      have hc1 : c.1 ≠ 0 := by simpa [RingHom.mem_ker, 𝔐₁] using hc
      have hfst := congrArg Prod.fst hc0
      simp only [Submonoid.smul_def, smul_eq_mul, Prod.fst_mul, Submonoid.coe_one, Prod.fst_one,
        mul_one, Prod.fst_zero, mul_zero] at hfst
      exact hc1 hfst⟩⟩
  have hntA : Nontrivial (LocalizedModule 𝔪.asIdeal.primeCompl (ZMod 3 × ZMod 3)) :=
    (nontrivial_localizedModule_iff 𝔪).mpr ⟨𝔐₁, hcomap₁, hnt₁⟩
  have hsupp₁ : 𝔐₁.toPrimeSpectrum ∈ Module.support (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) :=
    Module.mem_support_iff.mpr hnt₁
  refine ⟨𝔪, 𝔐₁, 𝔐₂, hne, hcomap₁, hcomap₂, hntA, hnt₁, hsupp₁, hcomap₁, fun h0 ↦ ?_⟩
  rw [localizedEquivDirectSumOverMaximal_mk, ← LocalizedModule.zero_mk (1 : 𝔐₁.asIdeal.primeCompl),
    LocalizedModule.mk_eq] at h0
  obtain ⟨⟨c, hc⟩, hc0⟩ := h0
  have hc1 : c.1 ≠ 0 := by simpa [RingHom.mem_ker, 𝔐₁] using hc
  have hfst := congrArg Prod.fst hc0
  simp only [Submonoid.smul_def, smul_eq_mul, Prod.fst_mul, Submonoid.coe_one, Prod.fst_one,
    mul_one, Prod.fst_zero, mul_zero] at hfst
  exact hc1 hfst

-- Nilpotent action of `(2)` on the localization of `ZMod 4` at any maximal ideal.
example (m : MaximalSpectrum (ZMod 4)) :
    ∃ k : ℕ, ∀ y : LocalizedModule m.asIdeal.primeCompl (ZMod 4), (2 : ZMod 4) ^ k • y = 0 := by
  have h2 : (2 : ZMod 4) ∈ m.asIdeal :=
    m.isMaximal.isPrime.mem_of_pow_mem 2 (by
      have h2sq : (2 : ZMod 4) ^ 2 = 0 := rfl
      rw [h2sq]
      exact m.asIdeal.zero_mem)
  exact exists_pow_smul_eq_zero_localizedModule_of_isArtinianRing_quotient inferInstance m h2

-- Transfer along the swap automorphism of `ZMod 3 × ZMod 3`.
example (I₀ : MaximalSpectrum (ZMod 3 × ZMod 3)) :
    let swapRing : (ZMod 3 × ZMod 3) ≃+* (ZMod 3 × ZMod 3) :=
      { toFun p := (p.2, p.1)
        invFun p := (p.2, p.1)
        left_inv _ := rfl
        right_inv _ := rfl
        map_mul' _ _ := rfl
        map_add' _ _ := rfl }
    let swapLin :
        (ZMod 3 × ZMod 3) →ₛₗ[(swapRing : (ZMod 3 × ZMod 3) →+* (ZMod 3 × ZMod 3))]
          (ZMod 3 × ZMod 3) :=
      { toFun p := (p.2, p.1)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    Function.Bijective (swapRing.localizedMapOfRingEquiv swapLin I₀.asIdeal) := by
  intro swapRing swapLin
  refine swapRing.localizedMapOfRingEquiv_bijective swapLin I₀.asIdeal
    ⟨fun p q h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h), fun p ↦ ⟨(p.2, p.1), rfl⟩⟩
