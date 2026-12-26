/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Module.LocallyFinite
import TauCeti.Algebra.DirectSum.Prod

/-!
# Locally finite modules and localization along an algebra map: checks

These examples check the behavior of `TauCeti.Module.IsLocallyFinite` and
`TauCeti.Module.IsLocallyFinite.atPrimeEquivDirectSumOver`:

* the Laurent polynomial ring `𝔽₃[U^{±1}]` over itself is not locally finite;
* the zero module yields an empty direct-sum index type;
* the toy module `𝔽₃[U]/(U - 1) × 𝔽₃[U]/(U - 2)` over `𝔽₃[U^{±1}]` is locally finite, has
  supported maximal ideals precisely `(U - 1)` and `(U - 2)` lying over `(0) ⊂ 𝔽₃`, and its
  localization at `(0)` splits as the product of the two localizations;
* a simple module supported at a maximal ideal lying over `𝔪' ≠ 𝔪` has nontrivial localization
  there, but vanishes after localizing at `𝔪`.
-/

public section

namespace TauCeti.Examples.LocallyFinite

/-- Non-example: `𝔽₃[U^{±1}]` is not locally finite as a module over itself. -/
example : ¬ Module.IsLocallyFinite (LaurentPolynomial (ZMod 3)) (LaurentPolynomial (ZMod 3)) := by
  intro h
  have := h.finite_span_singleton (1 : LaurentPolynomial (ZMod 3))
  have htop : (LaurentPolynomial (ZMod 3) ∙ (1 : LaurentPolynomial (ZMod 3))) = ⊤ :=
    Ideal.span_singleton_one
  have : Finite (LaurentPolynomial (ZMod 3)) :=
    Finite.of_equiv (LaurentPolynomial (ZMod 3) ∙ (1 : LaurentPolynomial (ZMod 3)))
      ((LinearEquiv.ofEq _ _ htop).toEquiv.trans Submodule.topEquiv.toEquiv)
  have := Finite.of_injective _
    (AddMonoidAlgebra.single_left_injective (M := ℤ) (one_ne_zero : (1 : ZMod 3) ≠ 0))
  exact not_finite ℤ

/-- The zero module gives an empty direct-sum index type over any prime ideal. -/
example {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (𝔭 : Ideal A) [𝔭.IsPrime] :
    IsEmpty {𝔐 : MaximalSpectrum B //
      𝔐.asIdeal.under A = 𝔭 ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal PUnit)} :=
  ⟨fun ⟨_, _, hnt⟩ ↦ not_subsingleton_iff_nontrivial.mpr hnt inferInstance⟩

private theorem nontrivial_atPrime_prod_quotient_iff {B : Type*} [CommRing B]
    {𝔐₁ 𝔐₂ : Ideal B} (hmax₁ : 𝔐₁.IsMaximal) (hmax₂ : 𝔐₂.IsMaximal)
    (𝔐 : Ideal B) [𝔐.IsMaximal] :
    Nontrivial (LocalizedModule.AtPrime 𝔐 ((B ⧸ 𝔐₁) × (B ⧸ 𝔐₂))) ↔ 𝔐 = 𝔐₁ ∨ 𝔐 = 𝔐₂ := by
  rw [← Module.mem_support_iff (p := ⟨𝔐, inferInstance⟩)]
  rw [Module.support_of_exact (f := LinearMap.inl B _ _) (g := LinearMap.snd B _ _)
    Function.Exact.inl_snd LinearMap.inl_injective Prod.snd_surjective]
  simp only [Set.mem_union, Module.support_of_algebra, PrimeSpectrum.mem_zeroLocus,
    Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, SetLike.coe_subset_coe]
  exact ⟨fun h ↦ h.imp
      (fun h₁ ↦ (hmax₁.eq_of_le ‹𝔐.IsMaximal›.ne_top h₁).symm)
      (fun h₂ ↦ (hmax₂.eq_of_le ‹𝔐.IsMaximal›.ne_top h₂).symm),
    fun h ↦ h.imp Eq.ge Eq.ge⟩

/-- Toy case: for `A = 𝔽₃`, `B = 𝔽₃[U^{±1}]`, and `M = B ⧸ (U - 1) × B ⧸ (U - 2)`, `M` is locally
finite, its supported maximal ideals are precisely `(U - 1)` and `(U - 2)` (both lying over `⊥`),
and `Module.IsLocallyFinite.atPrimeEquivDirectSumOver` splits `LocalizedModule.AtPrime ⊥ M` as the
product of its localizations at `(U - 1)` and `(U - 2)`. -/
theorem laurentPolynomial_prod_quotient_splitting :
    let B := LaurentPolynomial (ZMod 3)
    let ev₁ : B →+* ZMod 3 := LaurentPolynomial.eval₂ (RingHom.id (ZMod 3)) (1 : (ZMod 3)ˣ)
    let ev₂ : B →+* ZMod 3 := LaurentPolynomial.eval₂ (RingHom.id (ZMod 3)) (-1 : (ZMod 3)ˣ)
    let 𝔐₁ : Ideal B := RingHom.ker ev₁
    let 𝔐₂ : Ideal B := RingHom.ker ev₂
    let M := (B ⧸ 𝔐₁) × (B ⧸ 𝔐₂)
    ∃ (_ : (⊥ : Ideal (ZMod 3)).IsPrime) (_ : 𝔐₁.IsMaximal) (_ : 𝔐₂.IsMaximal),
      𝔐₁ ≠ 𝔐₂ ∧
      𝔐₁.under (ZMod 3) = ⊥ ∧
      𝔐₂.under (ZMod 3) = ⊥ ∧
      Module.IsLocallyFinite B M ∧
      (∀ (𝔐 : Ideal B) [𝔐.IsMaximal],
        Nontrivial (LocalizedModule.AtPrime 𝔐 M) ↔ 𝔐 = 𝔐₁ ∨ 𝔐 = 𝔐₂) ∧
      Nonempty (LocalizedModule.AtPrime (⊥ : Ideal (ZMod 3)) M ≃ₗ[ZMod 3]
        LocalizedModule.AtPrime 𝔐₁ M × LocalizedModule.AtPrime 𝔐₂ M) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  extract_lets B ev₁ ev₂ 𝔐₁ 𝔐₂ M
  -- Evaluation at any unit of `𝔽₃` is surjective, so its kernel is maximal and contracts to `⊥`.
  let ev (u : (ZMod 3)ˣ) : B →+* ZMod 3 := LaurentPolynomial.eval₂ (RingHom.id (ZMod 3)) u
  have hsurj u : Function.Surjective (ev u) := fun c ↦ ⟨.C c, LaurentPolynomial.eval₂_C _ u c⟩
  have hmax u : (RingHom.ker (ev u)).IsMaximal := Ideal.Quotient.maximal_of_isField _
    ((RingHom.quotientKerEquivOfSurjective (hsurj u)).toMulEquiv.isField (Field.toIsField _))
  have hunder u : (RingHom.ker (ev u)).under (ZMod 3) = ⊥ := Ideal.ext fun c ↦ by
    rw [Ideal.mem_under, RingHom.mem_ker, Ideal.mem_bot]
    dsimp only [ev, B]
    rw [LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [LaurentPolynomial.eval₂_C, RingHom.id_apply]
  -- The two evaluation kernels are distinguished by `U - 1`.
  have hne : 𝔐₁ ≠ 𝔐₂ := fun h ↦ by
    have h1 : (.T 1 - 1 : B) ∈ 𝔐₁ := RingHom.mem_ker.mpr <| by
      dsimp only [ev₁]
      rw [map_sub, map_one, LaurentPolynomial.eval₂_T]
      simp
    have h0 : (.T 1 - 1 : B) ∈ 𝔐₂ := h ▸ h1
    rw [RingHom.mem_ker] at h0
    dsimp only [ev₂] at h0
    rw [map_sub, map_one, LaurentPolynomial.eval₂_T, zpow_one, Units.val_neg, Units.val_one] at h0
    have h3 : (3 : ZMod 3) = 0 := by simpa using ZMod.natCast_self 3
    exact one_ne_zero (by rw [show (1 : ZMod 3) = 3 + (-1 - 1) by ring, h3, h0, add_zero])
  have ⟨hmax₁, hmax₂⟩ : 𝔐₁.IsMaximal ∧ 𝔐₂.IsMaximal := ⟨hmax 1, hmax (-1)⟩
  have hfin u := Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective (hsurj u)).symm.toEquiv
  have ⟨_, _⟩ : Finite (B ⧸ 𝔐₁) ∧ Finite (B ⧸ 𝔐₂) := ⟨hfin 1, hfin (-1)⟩
  -- The supported maximal ideals of `M` are precisely `𝔐₁` and `𝔐₂`.
  have hsupp (𝔐 : Ideal B) [𝔐.IsMaximal] :
      Nontrivial (LocalizedModule.AtPrime 𝔐 M) ↔ 𝔐 = 𝔐₁ ∨ 𝔐 = 𝔐₂ :=
    nontrivial_atPrime_prod_quotient_iff hmax₁ hmax₂ 𝔐
  let ι := {𝔐 : MaximalSpectrum B //
    𝔐.asIdeal.under (ZMod 3) = ⊥ ∧ Nontrivial (LocalizedModule.AtPrime 𝔐.asIdeal M)}
  let i₁ : ι := ⟨⟨𝔐₁, hmax₁⟩, hunder 1, (hsupp 𝔐₁).mpr (Or.inl rfl)⟩
  let i₂ : ι := ⟨⟨𝔐₂, hmax₂⟩, hunder (-1), (hsupp 𝔐₂).mpr (Or.inr rfl)⟩
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg (fun i : ι ↦ i.val.asIdeal) h)
  have hi_mem (i : ι) : i = i₁ ∨ i = i₂ := ((hsupp i.val.asIdeal).mp i.property.2).imp
    (Subtype.ext ∘ MaximalSpectrum.ext) (Subtype.ext ∘ MaximalSpectrum.ext)
  exact ⟨inferInstance, hmax₁, hmax₂, hne, hunder 1, hunder (-1), inferInstance, hsupp,
    ⟨(Module.IsLocallyFinite.atPrimeEquivDirectSumOver B M ⊥).trans
      (DirectSum.linearEquivProdOfSubsingleton (ZMod 3)
        (fun i : ι ↦ LocalizedModule.AtPrime i.val.asIdeal M) hi_ne
        fun i h₁ h₂ ↦ ((hi_mem i).elim h₁ h₂).elim)⟩⟩

/-- A locally finite module supported at a maximal ideal lying over `𝔪' ≠ 𝔪` vanishes after
localizing at `𝔪`, while its localization at `𝔐` is nontrivial. -/
example {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {𝔪 𝔪' : Ideal A} [𝔪.IsMaximal] [𝔪'.IsMaximal] (hne : 𝔪' ≠ 𝔪)
    {𝔐 : Ideal B} [𝔐.IsMaximal] (hover : 𝔐.under A = 𝔪') [Finite (B ⧸ 𝔐)] :
    Module.IsLocallyFinite B (B ⧸ 𝔐) ∧
      Nontrivial (LocalizedModule.AtPrime 𝔐 (B ⧸ 𝔐)) ∧
      Subsingleton (LocalizedModule.AtPrime 𝔪 (B ⧸ 𝔐)) := by
  refine ⟨inferInstance, (Module.mem_support_iff (p := ⟨𝔐, inferInstance⟩)).mp ?_, ?_⟩
  · simp [Module.support_of_algebra, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  rw [Module.IsLocallyFinite.subsingleton_atPrime_iff_forall_over B (B ⧸ 𝔐) 𝔪]
  intro 𝔔 _ h𝔔
  have hnot : 𝔐 ≠ 𝔔 := fun heq ↦ hne (by rw [← hover, heq, h𝔔])
  have hnotle : ¬ 𝔐 ≤ 𝔔 := fun hle ↦ hnot (‹𝔐.IsMaximal›.eq_of_le ‹𝔔.IsMaximal›.ne_top hle)
  obtain ⟨r, hr, hr𝔔⟩ := not_le_iff_exists_mem_notMem.mp hnotle
  exact (LocalizedModule.subsingleton_iff (S := 𝔔.primeCompl) (M := B ⧸ 𝔐)).mpr fun y ↦
    ⟨r, hr𝔔, by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (𝔐.mul_mem_right b hr)⟩

end TauCeti.Examples.LocallyFinite
