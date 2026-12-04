/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Galois
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.Hilbert90.TameLevel
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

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

* `TauCeti.GlobalNumberFields.integralAdeleEquiv`: the ring equivalence on integral finite adeles
  induced by a field isomorphism `K ≃+* L`.
* `TauCeti.GlobalNumberFields.coe_integralAdeleEquiv`: compatibility of `integralAdeleEquiv` with
  `finiteAdeleEquiv`.
* `TauCeti.GlobalNumberFields.integralAdeleEquiv_pow`: iterates of `integralAdeleEquiv` correspond
  to powers of the field automorphism.
* `TauCeti.GlobalNumberFields.integralAdeleEquiv_pow_algebraMap`: powers of `integralAdeleEquiv`
  for a Galois automorphism commute with the diagonal embedding of `𝓞 E'`.
* `TauCeti.GlobalNumberFields.integralAdeleEquiv_pow_finrank_eq_one`: the `[E' : E]`-th power of
  `integralAdeleEquiv` for a Galois automorphism is the identity.
* `TauCeti.GlobalNumberFields.mem_completedIdeal_asIdeal_iff_residue_eq_zero`: an integral finite
  adele lies in the completed prime ideal `v Ô` if and only if its projection at `v` has zero
  residue.
* `TauCeti.GlobalNumberFields.bijective_pow_of_ne_one_of_prime_finrank`: in a prime-degree Galois
  extension, the powers of any non-identity automorphism enumerate the Galois group.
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

section IntegralAdeleEquiv

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

/-- The ring equivalence on integral finite adeles induced by a field isomorphism `e : K ≃+* L`. -/
noncomputable def integralAdeleEquiv (e : K ≃+* L) :
    integralAdeles (𝓞 K) K ≃+* integralAdeles (𝓞 L) L where
  toFun x := ⟨finiteAdeleEquiv K L e x.val, finiteAdeleEquiv_mem_integralAdeles e x.property⟩
  invFun y := ⟨(finiteAdeleEquiv K L e).symm y.val, by
    simpa [← finiteAdeleEquiv_symm] using finiteAdeleEquiv_mem_integralAdeles e.symm y.property⟩
  left_inv x := Subtype.ext ((finiteAdeleEquiv K L e).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((finiteAdeleEquiv K L e).apply_symm_apply y.val)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The underlying finite adele of `integralAdeleEquiv K L e x` is `finiteAdeleEquiv K L e x`. -/
@[simp]
theorem coe_integralAdeleEquiv (e : K ≃+* L) (x : integralAdeles (𝓞 K) K) :
    (integralAdeleEquiv K L e x : FiniteAdeleRing (𝓞 L) L) = finiteAdeleEquiv K L e x := by
  rfl

/-- Powers of `integralAdeleEquiv K K e` agree with `integralAdeleEquiv K K (e ^ i)`. -/
@[simp]
theorem integralAdeleEquiv_pow (e : K ≃+* K) (i : ℕ) :
    (integralAdeleEquiv K K e).toRingHom ^ i = (integralAdeleEquiv K K (e ^ i)).toRingHom := by
  induction i with
  | zero =>
    refine RingHom.ext fun x ↦ Subtype.ext ?_
    rw [pow_zero, pow_zero, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, coe_integralAdeleEquiv]
    exact congrArg (fun f : FiniteAdeleRing (𝓞 K) K ≃+* _ ↦ f x.val) (finiteAdeleEquiv_pow K e 0)
  | succ n ih =>
    refine RingHom.ext fun x ↦ Subtype.ext ?_
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, ih]
    have hfin := congrArg (fun f : FiniteAdeleRing (𝓞 K) K ≃+* _ ↦ f x.val)
      (finiteAdeleEquiv_pow K e (n + 1))
    have hfin_n := congrArg
      (fun f : FiniteAdeleRing (𝓞 K) K ≃+* _ ↦ f (finiteAdeleEquiv K K e x.val))
      (finiteAdeleEquiv_pow K e n)
    rw [pow_succ] at hfin
    simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, coe_integralAdeleEquiv] using
      hfin_n.symm.trans hfin

end IntegralAdeleEquiv

/-- Powers of the Galois automorphism on integral finite adeles commute with the diagonal embedding
of the ring of integers. -/
theorem integralAdeleEquiv_pow_algebraMap {E E' : Type*} [Field E] [Field E'] [NumberField E']
    [Algebra E E'] (σ : E' ≃ₐ[E] E') (i : ℕ) (y : 𝓞 E') :
    ((integralAdeleEquiv E' E' σ.toRingEquiv).toRingHom ^ i)
        (algebraMap (𝓞 E') (integralAdeles (𝓞 E') E') y) =
      algebraMap (𝓞 E') (integralAdeles (𝓞 E') E') ((σ ^ i) • y) := by
  have hpow : (σ ^ i).toRingEquiv = σ.toRingEquiv ^ i := by
    induction i with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
  refine Subtype.ext ?_
  rw [integralAdeleEquiv_pow, ← hpow, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    coe_integralAdeleEquiv, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply (𝓞 E') E' _ y,
    IsScalarTower.algebraMap_apply (𝓞 E') E' _ ((σ ^ i) • y), finiteAdeleEquiv_algebraMap]
  rfl

/-- The `[E' : E]`-th power of `integralAdeleEquiv` for a Galois automorphism is the identity. -/
theorem integralAdeleEquiv_pow_finrank_eq_one {E E' : Type*} [Field E] [Field E'] [NumberField E']
    [Algebra E E'] [FiniteDimensional E E'] [IsGalois E E'] (σ : E' ≃ₐ[E] E') :
    (integralAdeleEquiv E' E' σ.toRingEquiv).toRingHom ^ Module.finrank E E' = 1 := by
  have hpow : (σ ^ Module.finrank E E').toRingEquiv = σ.toRingEquiv ^ Module.finrank E E' := by
    induction Module.finrank E E' with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
  have hσp : σ.toRingEquiv ^ Module.finrank E E' = 1 := by
    rw [← hpow, ← IsGalois.card_aut_eq_finrank E E',
      orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard σ)]
    rfl
  refine RingHom.ext fun y ↦ Subtype.ext ?_
  rw [integralAdeleEquiv_pow, hσp, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    coe_integralAdeleEquiv]
  exact congrArg (fun f : FiniteAdeleRing (𝓞 E') E' ≃+* _ ↦ f y.val) (finiteAdeleEquiv_refl E')

/-- An integral finite adele lies in the completed prime ideal `v Ô` if and only if its local
component at `v` has zero residue. -/
theorem mem_completedIdeal_asIdeal_iff_residue_eq_zero {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (m : integralAdeles R K) :
    m ∈ completedIdeal K v.asIdeal ↔
      IsLocalRing.residue (v.adicCompletionIntegers K) (integralProj K v m) = 0 := by
  let φ : integralAdeles R K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue _).comp (integralProj K v)
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hmax : (completedIdeal K v.asIdeal).IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
      ((quotientEquivQuotientCompletedIdeal (K := K) v.ne_bot).symm.toMulEquiv.isField
        (Field.toIsField _))
  have hle : completedIdeal K v.asIdeal ≤ RingHom.ker φ := by
    rw [completedIdeal_def]
    refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu_eq⟩
    have hlt : Valued.v ((u : v.adicCompletionIntegers K) : v.adicCompletion K) < 1 := by
      rw [hu_eq, coe_integralProj_apply, Subalgebra.coe_algebraMap,
        IsScalarTower.algebraMap_apply R K (FiniteAdeleRing R K), algebraMap_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap]
      exact (v.intValuation_lt_one_iff_mem r).mpr hr
    have hinv : Valued.v (((u⁻¹ : (v.adicCompletionIntegers K)ˣ) : v.adicCompletion K)) ≤ 1 :=
      (u⁻¹ : (v.adicCompletionIntegers K)ˣ).val.property
    have hone : Valued.v ((u : v.adicCompletionIntegers K) : v.adicCompletion K) *
        Valued.v (((u⁻¹ : (v.adicCompletionIntegers K)ˣ) : v.adicCompletion K)) = 1 := by
      rw [← map_mul, ← Subring.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one]
    have hmul_le : Valued.v ((u : v.adicCompletionIntegers K) : v.adicCompletion K) *
        Valued.v (((u⁻¹ : (v.adicCompletionIntegers K)ˣ) : v.adicCompletion K)) ≤
        Valued.v ((u : v.adicCompletionIntegers K) : v.adicCompletion K) :=
      calc
        _ ≤ Valued.v ((u : v.adicCompletionIntegers K) : v.adicCompletion K) * 1 := by gcongr
        _ = _ := mul_one _
    exact (lt_of_le_of_lt hmul_le hlt).ne hone
  rw [hmax.eq_of_le (RingHom.ker_ne_top φ) hle, RingHom.mem_ker, RingHom.comp_apply]

/-- In a prime-degree Galois extension `E' / E`, the powers `τ ^ j` (`j < [E' : E]`) of any
non-identity automorphism `τ ∈ Gal(E' / E)` enumerate `Gal(E' / E)`. -/
theorem bijective_pow_of_ne_one_of_prime_finrank {E E' : Type*} [Field E] [Field E']
    [Algebra E E'] [FiniteDimensional E E'] [IsGalois E E']
    (hp : Nat.Prime (Module.finrank E E')) {τ : E' ≃ₐ[E] E'} (hτ : τ ≠ 1) :
    Function.Bijective (fun j : Fin (Module.finrank E E') ↦ τ ^ j.val) := by
  have hcard : Nat.card (E' ≃ₐ[E] E') = Module.finrank E E' := IsGalois.card_aut_eq_finrank E E'
  have hord : orderOf τ = Module.finrank E E' :=
    (hp.eq_one_or_self_of_dvd _ (hcard ▸ orderOf_dvd_natCard τ)).resolve_left (by simp [hτ])
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab ↦ Fin.ext ?_, by rw [Fintype.card_fin, Fintype.card_eq_nat_card, hcard]⟩
  have hlt : ∀ {u v : ℕ}, u ≤ v → v < Module.finrank E E' → τ ^ u = τ ^ v → u = v := by
    intro u v huv hv heq
    have h1 : τ ^ (v - u) = 1 := by
      rw [← mul_left_inj (τ ^ u), ← pow_add, Nat.sub_add_cancel huv, one_mul, heq]
    have hsub := Nat.eq_zero_of_dvd_of_lt (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1) (by omega)
    omega
  rcases le_total a.val b.val with h | h
  · exact hlt h b.isLt hab
  · exact (hlt h a.isLt hab.symm).symm

/-- For a prime-degree Galois extension `E' / E` of number fields admitting an algebraic integer of
trace `1` and a non-identity automorphism `σ ∈ Gal(E' / E)`, there exists a nonzero integer `C`
such that `σ` acts tamely on `Ô_{E'}` at every `σ`-fixed level `m` whose residue vanishes at every
finite place of `E'` dividing `C` with full inertia group `Gal(E' / E)`. -/
theorem exists_isTameAtLevel_integralAdeleEquiv {E E' : Type*}
    [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E'] [IsGalois E E']
    (hp : Nat.Prime (Module.finrank E E')) {σ : E' ≃ₐ[E] E'} (hσ : σ ≠ 1)
    (he : ∃ e : 𝓞 E', Algebra.trace E E' (e : E') = 1) :
    ∃ C : ℕ, C ≠ 0 ∧ ∀ m : integralAdeles (𝓞 E') E',
      integralAdeleEquiv E' E' σ.toRingEquiv m = m →
      (∀ v : HeightOneSpectrum (𝓞 E'), (C : 𝓞 E') ∈ v.asIdeal →
        (∀ g : E' ≃ₐ[E] E', g ∈ v.asIdeal.inertia (E' ≃ₐ[E] E')) →
        IsLocalRing.residue (v.adicCompletionIntegers E') (integralProj E' v m) = 0) →
      TauCeti.TameHilbert90.IsTameAtLevel
        (integralAdeleEquiv E' E' σ.toRingEquiv).toRingHom (Module.finrank E E') m := by
  have : IsGaloisGroup (E' ≃ₐ[E] E') (𝓞 E) (𝓞 E') :=
    IsGaloisGroup.of_isFractionRing (E' ≃ₐ[E] E') (𝓞 E) (𝓞 E') E E'
  obtain ⟨e, he_tr⟩ := he
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 E', σ • x ≠ x :=
    not_forall.mp ((IsGaloisGroup.faithful (𝓞 E) (B := 𝓞 E')).eq_of_smul_eq_smul.mt hσ)
  have hC_ne : (Ideal.span {σ • x - x}).absNorm ≠ 0 := by
    simpa [Ideal.absNorm_eq_zero_iff, sub_eq_zero] using hx
  refine ⟨(Ideal.span {σ • x - x}).absNorm, hC_ne,
    fun m hm h_red ↦ ⟨hm, ?_, integralAdeleEquiv_pow_finrank_eq_one σ, hp.pos, ?_⟩⟩
  · refine ⟨algebraMap (𝓞 E') (integralAdeles (𝓞 E') E') e, 0, ?_⟩
    have h_sum : ∑ i ∈ Finset.range (Module.finrank E E'),
        ((integralAdeleEquiv E' E' σ.toRingEquiv).toRingHom ^ i)
          (algebraMap (𝓞 E') (integralAdeles (𝓞 E') E') e) = 1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ integralAdeleEquiv_pow_algebraMap σ i e,
        ← map_sum (algebraMap (𝓞 E') (integralAdeles (𝓞 E') E')), Finset.sum_range]
      refine Subtype.ext ?_
      rw [Subalgebra.coe_algebraMap, OneMemClass.coe_one,
        IsScalarTower.algebraMap_apply (𝓞 E') E', map_sum (algebraMap (𝓞 E') E')]
      have htr : ∑ j : Fin (Module.finrank E E'), algebraMap (𝓞 E') E' ((σ ^ j.val) • e) = 1 := by
        simpa [← trace_eq_sum_automorphisms, he_tr] using
          (bijective_pow_of_ne_one_of_prime_finrank hp hσ).sum_comp fun τ : E' ≃ₐ[E] E' ↦ τ (e : E')
      rw [htr, map_one]
    rw [h_sum, sub_self, mul_zero]
  · rintro i ⟨hi_pos, hi_lt⟩ P _ hP
    have hi_ne : σ ^ i ≠ 1 := by
      simpa [hi_pos.ne'] using (bijective_pow_of_ne_one_of_prime_finrank hp hσ).injective.ne
        (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨0, hp.pos⟩)
    have hi_mem : σ ^ i ∈ (P.comap (algebraMap (𝓞 E') (integralAdeles (𝓞 E') E'))).inertia
        (E' ≃ₐ[E] E') := fun y ↦ by
      rw [Submodule.mem_toAddSubgroup, Ideal.mem_comap, map_sub,
        ← integralAdeleEquiv_pow_algebraMap]
      exact hP (algebraMap (𝓞 E') (integralAdeles (𝓞 E') E') y)
    have h_inertia : ∀ g : E' ≃ₐ[E] E',
        g ∈ (P.comap (algebraMap (𝓞 E') (integralAdeles (𝓞 E') E'))).inertia (E' ≃ₐ[E] E') :=
      (bijective_pow_of_ne_one_of_prime_finrank hp hi_ne).surjective.forall.mpr fun j ↦
        pow_mem hi_mem j.val
    have hC_mem : ((Ideal.span {σ • x - x}).absNorm : 𝓞 E') ∈
        P.comap (algebraMap (𝓞 E') (integralAdeles (𝓞 E') E')) :=
      (Ideal.span_singleton_le_iff_mem _).mpr (h_inertia σ x) (Ideal.absNorm_mem _)
    let u : HeightOneSpectrum (𝓞 E') :=
      ⟨P.comap (algebraMap (𝓞 E') (integralAdeles (𝓞 E') E')), inferInstance,
        fun h_bot ↦ (Nat.cast_ne_zero.mpr hC_ne) (h_bot.le hC_mem)⟩
    exact Ideal.map_comap_le (completedIdeal_def E' u.asIdeal ▸
      (mem_completedIdeal_asIdeal_iff_residue_eq_zero u m).mpr (h_red u hC_mem h_inertia))

end TauCeti.GlobalNumberFields
