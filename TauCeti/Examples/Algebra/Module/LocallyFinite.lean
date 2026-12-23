/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Module.LocallyFinite

/-!
# Locally finite modules and localization along an algebra map: checks

These examples check the behavior of `TauCeti.IsLocallyFinite` and
`TauCeti.IsLocallyFinite.atPrimeEquivDirectSumOver`:

* the Laurent polynomial ring `𝔽₃[U^{±1}]` over itself is not locally finite;
* the zero module yields an empty direct-sum index type;
* the toy module `𝔽₃[U]/(U - 1) × 𝔽₃[U]/(U - 2)` over `𝔽₃[U^{±1}]` is locally finite and has
  two distinct maximal ideals lying over `(0) ⊂ 𝔽₃` in its support;
* a simple module supported at a maximal ideal lying over `𝔪' ≠ 𝔪` has nontrivial localization
  there, but vanishes after localizing at `𝔪`.
-/

public section

namespace TauCeti

/-- Non-example: `𝔽₃[U^{±1}]` is not locally finite as a module over itself. -/
example : ¬ IsLocallyFinite (LaurentPolynomial (ZMod 3)) (LaurentPolynomial (ZMod 3)) := by
  intro h
  have := h.finite_span_singleton (1 : LaurentPolynomial (ZMod 3))
  have htop : (LaurentPolynomial (ZMod 3) ∙ (1 : LaurentPolynomial (ZMod 3))) = ⊤ :=
    Ideal.span_singleton_one
  have : Finite (LaurentPolynomial (ZMod 3)) :=
    Finite.of_equiv (LaurentPolynomial (ZMod 3) ∙ (1 : LaurentPolynomial (ZMod 3)))
      ((LinearEquiv.ofEq _ _ htop).toEquiv.trans Submodule.topEquiv.toEquiv)
  have hinj : Function.Injective (LaurentPolynomial.T : ℤ → LaurentPolynomial (ZMod 3)) := by
    intro a b hab
    have hcoeff := congrArg (fun p : LaurentPolynomial (ZMod 3) ↦ p.coeff a) hab
    by_cases h : a = b
    · exact h
    · simp [LaurentPolynomial.T_apply, h] at hcoeff
  have := Finite.of_injective _ hinj
  exact not_finite ℤ

/-- The zero module gives an empty direct-sum index type over any prime ideal. -/
example {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (𝔭 : Ideal A) [𝔭.IsPrime] :
    IsEmpty {𝔐 : MaximalSpectrum B //
      𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal PUnit)} :=
  ⟨fun ⟨_, _, hnt⟩ ↦ not_subsingleton_iff_nontrivial.mpr hnt inferInstance⟩

/-- Toy case: for `A = 𝔽₃`, `B = 𝔽₃[U^{±1}]`, and `M = B ⧸ (U - 1) × B ⧸ (U - 2)`, `M` is locally
finite and its localization at `⊥` splits over the two distinct maximal ideals `(U - 1)` and
`(U - 2)` lying over `⊥`. -/
example :
    let B := LaurentPolynomial (ZMod 3)
    let ev₁ : B →+* ZMod 3 := LaurentPolynomial.eval₂ (RingHom.id (ZMod 3)) (1 : (ZMod 3)ˣ)
    let ev₂ : B →+* ZMod 3 := LaurentPolynomial.eval₂ (RingHom.id (ZMod 3)) (-1 : (ZMod 3)ˣ)
    let 𝔐₁ : Ideal B := RingHom.ker ev₁
    let 𝔐₂ : Ideal B := RingHom.ker ev₂
    ∃ (_ : 𝔐₁.IsMaximal) (_ : 𝔐₂.IsMaximal),
      𝔐₁ ≠ 𝔐₂ ∧
      𝔐₁.under (ZMod 3) = ⊥ ∧
      𝔐₂.under (ZMod 3) = ⊥ ∧
      IsLocallyFinite B ((B ⧸ 𝔐₁) × (B ⧸ 𝔐₂)) ∧
      Nontrivial (LocalizedModule.AtPrime 𝔐₁ ((B ⧸ 𝔐₁) × (B ⧸ 𝔐₂))) ∧
      Nontrivial (LocalizedModule.AtPrime 𝔐₂ ((B ⧸ 𝔐₁) × (B ⧸ 𝔐₂))) := by
  let B := LaurentPolynomial (ZMod 3)
  let ev (u : (ZMod 3)ˣ) : B →+* ZMod 3 := LaurentPolynomial.eval₂ (RingHom.id (ZMod 3)) u
  let 𝔐₁ : Ideal B := RingHom.ker (ev 1)
  let 𝔐₂ : Ideal B := RingHom.ker (ev (-1))
  have heval_C (u : (ZMod 3)ˣ) (c : ZMod 3) : ev u (LaurentPolynomial.C c) = c :=
    LaurentPolynomial.eval₂_C (RingHom.id (ZMod 3)) u c
  have heval_T (u : (ZMod 3)ˣ) : ev u (LaurentPolynomial.T 1) = (u : ZMod 3) := by
    rw [show ev u (LaurentPolynomial.T 1) =
      LaurentPolynomial.eval₂ (RingHom.id (ZMod 3)) u (LaurentPolynomial.T 1) from rfl,
      LaurentPolynomial.eval₂_T, zpow_one]
  have hsurj (u : (ZMod 3)ˣ) : Function.Surjective (ev u) := fun c ↦
    ⟨LaurentPolynomial.C c, heval_C u c⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmax (u : (ZMod 3)ˣ) : (RingHom.ker (ev u)).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _
      ((RingHom.quotientKerEquivOfSurjective (hsurj u)).toMulEquiv.isField (Field.toIsField _))
  have hunder (u : (ZMod 3)ˣ) : (RingHom.ker (ev u)).under (ZMod 3) = ⊥ := by
    ext c
    simp only [Ideal.mem_under, RingHom.mem_ker, Ideal.mem_bot,
      show algebraMap (ZMod 3) B c = LaurentPolynomial.C c from rfl, heval_C]
  have hne : 𝔐₁ ≠ 𝔐₂ := fun h ↦ by
    have hmem : LaurentPolynomial.T 1 - 1 ∈ 𝔐₁ := by
      simp [𝔐₁, heval_T]
    rw [h] at hmem
    simp only [𝔐₂, RingHom.mem_ker, map_sub, map_one, heval_T, Units.val_neg, Units.val_one] at hmem
    have h3 : (3 : ZMod 3) = 0 := by simpa using ZMod.natCast_self 3
    exact one_ne_zero (by calc (1 : ZMod 3) = 3 + (-1 - 1) := by ring
      _ = 0 := by rw [h3, hmem, add_zero])
  have hfin (u : (ZMod 3)ˣ) : Finite (B ⧸ RingHom.ker (ev u)) :=
    Finite.of_equiv (ZMod 3) (RingHom.quotientKerEquivOfSurjective (hsurj u)).symm.toEquiv
  have : 𝔐₁.IsMaximal ∧ 𝔐₂.IsMaximal ∧ Finite (B ⧸ 𝔐₁) ∧ Finite (B ⧸ 𝔐₂) :=
    ⟨hmax 1, hmax (-1), hfin 1, hfin (-1)⟩
  obtain ⟨hmax₁, hmax₂, hfin₁, hfin₂⟩ := this
  have hnt (u : (ZMod 3)ˣ) (hu : (RingHom.ker (ev u)).IsMaximal) :
      Nontrivial (LocalizedModule.AtPrime (RingHom.ker (ev u)) (B ⧸ RingHom.ker (ev u))) := by
    refine ⟨⟨LocalizedModule.mk 1 1, 0, fun heq ↦ ?_⟩⟩
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (RingHom.ker (ev u)).primeCompl
      (LocalizedModule.mkLinearMap _ _)).mp heq
    exact s.property (Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [← mul_one (Ideal.Quotient.mk _ (s : B))]; exact hs))
  have := hnt 1 hmax₁
  have := hnt (-1) hmax₂
  exact ⟨hmax₁, hmax₂, hne, hunder 1, hunder (-1), inferInstance,
    (LocalizedModule.map_surjective 𝔐₁.primeCompl
      (LinearMap.fst B (B ⧸ 𝔐₁) (B ⧸ 𝔐₂)) Prod.fst_surjective).nontrivial,
    (LocalizedModule.map_surjective 𝔐₂.primeCompl
      (LinearMap.snd B (B ⧸ 𝔐₁) (B ⧸ 𝔐₂)) Prod.snd_surjective).nontrivial⟩

/-- A locally finite module supported at a maximal ideal lying over `𝔪' ≠ 𝔪` vanishes after
localizing at `𝔪`, while its localization at `𝔐` is nontrivial. -/
example {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {𝔪 𝔪' : Ideal A} [𝔪.IsMaximal] [𝔪'.IsMaximal] (hne : 𝔪' ≠ 𝔪)
    {𝔐 : Ideal B} [𝔐.IsMaximal] (hover : 𝔐.under A = 𝔪') [Finite (B ⧸ 𝔐)] :
    IsLocallyFinite B (B ⧸ 𝔐) ∧
      Nontrivial (LocalizedModule.AtPrime 𝔐 (B ⧸ 𝔐)) ∧
      Subsingleton (LocalizedModule.AtPrime 𝔪 (B ⧸ 𝔐)) := by
  refine ⟨inferInstance, ⟨⟨LocalizedModule.mk 1 1, 0, fun heq ↦ ?_⟩⟩, ?_⟩
  · obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff 𝔐.primeCompl
      (LocalizedModule.mkLinearMap 𝔐.primeCompl (B ⧸ 𝔐))).mp heq
    have h1 : Ideal.Quotient.mk 𝔐 (s : B) = 0 := by
      rw [← mul_one (Ideal.Quotient.mk 𝔐 (s : B))]
      exact hs
    exact s.property (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  rw [IsLocallyFinite.subsingleton_atPrime_iff_forall_over (A := A) (B := B) (M := B ⧸ 𝔐) 𝔪]
  intro 𝔔 _ h𝔔
  have hnot : 𝔐 ≠ 𝔔 := fun heq ↦ hne (by rw [← hover, heq, h𝔔])
  have hnotle : ¬ 𝔐 ≤ 𝔔 := fun hle ↦ hnot (‹𝔐.IsMaximal›.eq_of_le ‹𝔔.IsMaximal›.ne_top hle)
  obtain ⟨r, hr, hr𝔔⟩ := not_le_iff_exists_mem_notMem.mp hnotle
  exact (LocalizedModule.subsingleton_iff (S := 𝔔.primeCompl) (M := B ⧸ 𝔐)).mpr fun y ↦
    ⟨r, hr𝔔, by
      induction y using Submodule.Quotient.induction_on with
      | _ b =>
        rw [Algebra.smul_def, show algebraMap B (B ⧸ 𝔐) r = Ideal.Quotient.mk 𝔐 r from rfl,
          show Submodule.Quotient.mk b = Ideal.Quotient.mk 𝔐 b from rfl, ← map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (𝔐.mul_mem_right b hr)⟩

end TauCeti
