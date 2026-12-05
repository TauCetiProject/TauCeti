/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Galois
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import TauCeti.RingTheory.Hilbert90.TameLevel
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.FieldTheory.Galois.PrimeDegree
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level

/-!
# Tame levels for the Galois action on integral finite adeles

For a finite Galois extension `E' / E` of number fields of prime degree `p` admitting an algebraic
integer of trace `1`, a non-identity automorphism `σ ∈ Gal(E' / E)` acts on the ring of integral
finite adeles `Ô_{E'}` by a ring automorphism `integralAdeleEquiv E' E' σ.toRingEquiv` of order
`p`.

We prove that there exists a nonzero natural number `C` (the absolute norm of the principal ideal
`(σ x - x)` for any integer `x ∈ 𝓞 E'` moved by `σ`) such that `σ` is tame on `Ô_{E'}` at every
`σ`-fixed level `m ∈ Ô_{E'}` whose residue vanishes at every finite place `v` of `E'` dividing `C`
whose inertia group is all of `Gal(E' / E)` (`exists_isTameAtLevel_integralAdeleEquiv`).

## Main results

* `TauCeti.GlobalNumberFields.exists_isTameAtLevel_integralAdeleEquiv`: existence of a nonzero
  integer `C` controlling tameness of a prime-order Galois automorphism on `Ô_{E'}`.

## Attribution

Adapted from `New.exists_isTameAtLevel_intAdeleMap` in
`src/Lib/GaloisRep/BaseChange/CongruenceLevelMatching.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
CM-field base-change steps to arbitrary prime-degree Galois extensions of number fields admitting an
algebraic integer of trace `1`.
-/

public section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

/-- For a prime-degree Galois extension `E' / E` of number fields admitting an algebraic integer of
trace `1` and a non-identity automorphism `σ ∈ Gal(E' / E)`, there exists a nonzero integer `C`
such that `σ` acts tamely on `Ô_{E'}` at every `σ`-fixed level `m` whose residue vanishes at every
finite place of `E'` dividing `C` with full inertia group `Gal(E' / E)`. -/
theorem exists_isTameAtLevel_integralAdeleEquiv {E E' : Type*}
    [Field E] [Field E'] [NumberField E'] [Algebra E E']
    (hp : Nat.Prime (Module.finrank E E')) {σ : E' ≃ₐ[E] E'} (hσ : σ ≠ 1)
    (he : ∃ e : 𝓞 E', Algebra.trace E E' (e : E') = 1) :
    ∃ C : ℕ, C ≠ 0 ∧ ∀ m : integralAdeles (𝓞 E') E',
      integralAdeleEquiv E' E' σ.toRingEquiv m = m →
      (∀ v : HeightOneSpectrum (𝓞 E'), (C : 𝓞 E') ∈ v.asIdeal →
        (∀ g : E' ≃ₐ[E] E', g ∈ v.asIdeal.inertia (E' ≃ₐ[E] E')) →
        IsLocalRing.residue (v.adicCompletionIntegers E') (integralProj E' v m) = 0) →
      TauCeti.TameHilbert90.IsTameAtLevel
        (integralAdeleEquiv E' E' σ.toRingEquiv).toRingHom (Module.finrank E E') m := by
  have : FiniteDimensional E E' := FiniteDimensional.of_finrank_pos hp.pos
  have : IsGalois E E' := TauCeti.isGalois_of_prime_finrank_of_exists_aut_ne_one E E' hp ⟨σ, hσ⟩
  let φ := integralAdeleEquiv E' E' σ.toRingEquiv
  let ι := algebraMap (𝓞 E') (integralAdeles (𝓞 E') E')
  have hhom_pow (i : ℕ) (a : integralAdeles (𝓞 E') E') : (φ.toRingHom ^ i) a = (φ ^ i) a := by
    rw [RingHom.coe_pow]
    exact (congr_fun (RingAut.coe_pow φ i) a).symm
  have hpow_one : φ.toRingHom ^ Module.finrank E E' = RingHom.id _ := RingHom.ext fun a ↦ by
    rw [hhom_pow, integralAdeleEquiv_pow_finrank_eq_one, RingAut.one_eq_refl, RingEquiv.refl_apply,
      RingHom.id_apply]
  have hbij := TauCeti.bijective_pow_of_prime_natCard hp (IsGalois.card_aut_eq_finrank E E') hσ
  obtain ⟨e, he_tr⟩ := he
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 E', σ • x ≠ x := by
    by_contra hall; push Not at hall
    refine hσ (AlgEquiv.ext fun y ↦ ?_)
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E') y
    rw [map_div₀, AlgEquiv.one_apply]
    exact congrArg₂ (· / ·) (congrArg Subtype.val (hall a)) (congrArg Subtype.val (hall b))
  have hC_ne : (Ideal.span {σ • x - x}).absNorm ≠ 0 := by
    simpa [Ideal.absNorm_eq_zero_iff, sub_eq_zero] using hx
  refine ⟨(Ideal.span {σ • x - x}).absNorm, hC_ne,
    fun m hm h_red ↦ ⟨hm, ?_, hpow_one, hp.pos, ?_⟩⟩
  · refine ⟨ι e, 0, ?_⟩
    have h_sum : ∑ i ∈ Finset.range (Module.finrank E E'), (φ.toRingHom ^ i) (ι e) = 1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ (hhom_pow i _).trans
          (integralAdeleEquiv_pow_algebraMap σ i e), ← map_sum ι, Finset.sum_range]
      refine Subtype.ext ?_
      rw [Subalgebra.coe_algebraMap, OneMemClass.coe_one,
        IsScalarTower.algebraMap_apply (𝓞 E') E', map_sum (algebraMap (𝓞 E') E')]
      have htr : ∑ j : Fin (Module.finrank E E'), algebraMap (𝓞 E') E' ((σ ^ j.val) • e) = 1 := by
        simpa [← trace_eq_sum_automorphisms, he_tr] using
          hbij.sum_comp fun τ : E' ≃ₐ[E] E' ↦ τ (e : E')
      rw [htr, map_one]
    rw [h_sum, sub_self, mul_zero]
  · rintro i ⟨hi_pos, hi_lt⟩ P _ hP
    have hi_ne : σ ^ i ≠ 1 := by
      simpa [hi_pos.ne'] using hbij.injective.ne (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨0, hp.pos⟩)
    have hi_mem : σ ^ i ∈ (P.comap ι).inertia (E' ≃ₐ[E] E') := fun y ↦ by
      rw [Submodule.mem_toAddSubgroup, Ideal.mem_comap, map_sub,
        ← integralAdeleEquiv_pow_algebraMap, ← hhom_pow]
      exact hP (ι y)
    have h_inertia : ∀ g : E' ≃ₐ[E] E', g ∈ (P.comap ι).inertia (E' ≃ₐ[E] E') :=
      (TauCeti.bijective_pow_of_prime_natCard hp
        (IsGalois.card_aut_eq_finrank E E') hi_ne).surjective.forall.mpr fun j ↦
          pow_mem hi_mem j.val
    have hC_mem : ((Ideal.span {σ • x - x}).absNorm : 𝓞 E') ∈ P.comap ι :=
      (Ideal.span_singleton_le_iff_mem _).mpr (h_inertia σ x) (Ideal.absNorm_mem _)
    let u : HeightOneSpectrum (𝓞 E') :=
      ⟨P.comap ι, inferInstance, fun h_bot ↦ (Nat.cast_ne_zero.mpr hC_ne) (h_bot.le hC_mem)⟩
    exact Ideal.map_comap_le (completedIdeal_def E' u.asIdeal ▸
      (u.residue_integralProj_eq_zero_iff m).mp (h_red u hC_mem h_inertia))

end TauCeti.GlobalNumberFields
