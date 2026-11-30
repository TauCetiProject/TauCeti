/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Density of most Frobenii and properness of the localized Frobenius filter

Let `F` be a number field and `G_F = Field.absoluteGaloisGroup F` with the Krull topology.
Using Chebotarev's density theorem for primes of residue degree one over `ℚ`
(`NumberField.Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_inertiaDeg_eq_one`), every
nonempty open subset of `G_F` contains the geometric Frobenius of a Frobenius datum
(`TauCeti.GaloisRep.FrobeniusDatum F`) outside any prescribed finite set of finite places of `F`.

Consequently, any property of `s ∈ G_F` that holds for most Frobenius data `(w, Q, s)` holds on a
dense subset of `G_F` (`TauCeti.GaloisRep.dense_of_mostFrobenii`), and the localized filter
`mostFrobeniiAt F g` is proper (`TauCeti.GaloisRep.instNeBotMostFrobeniiAt`), supplying the
nontriviality needed for uniqueness of limits of characteristic polynomials along most Frobenii.

## Main results

* `TauCeti.GaloisRep.exists_isArithFrobAtIntegralPrime_restrictNormalHom_eq`: lifting an
  unramified arithmetic Frobenius from a finite Galois subextension `L / F` to `G_F`.
* `TauCeti.GaloisRep.exists_frobeniusDatum_mem_of_isOpen`: every nonempty open subset of `G_F`
  contains the Frobenius element of a Frobenius datum avoiding any finite set of places.
* `TauCeti.GaloisRep.dense_of_mostFrobenii`: a property holding for most Frobenius data holds on a
  dense subset of `G_F`.
* `TauCeti.GaloisRep.instNeBotMostFrobeniiAt`, `TauCeti.GaloisRep.instNeBotMostFrobenii`: the
  filters `mostFrobeniiAt F g` and `mostFrobenii F` are proper (`NeBot`).

## Provenance

Adapted from `New.dense_of_mostFrobenii` and the `NeBot (mostFrobeniiAt E g)` instance in
`src/Lib/GaloisRep/Main/Defs.lean` of `grh-lean` (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Filter Topology NumberField IsDedekindDomain
open scoped Pointwise

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F] [NumberField F]

/-- Given a finite normal subextension `L / F` inside `F^alg`, a height-one prime `w` of `𝓞 F`,
and an unramified prime `𝔓` of `𝓞 L` above `w` with arithmetic Frobenius `τ₀ ∈ Gal(L/F)`, there
exist a maximal ideal `Q` of `integralClosure (𝓞 F) F^alg` over `w` and an arithmetic Frobenius
`σ ∈ G_F` at `Q` whose restriction to `L` equals `τ₀`. -/
theorem exists_isArithFrobAtIntegralPrime_restrictNormalHom_eq
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [Normal F L]
    [NumberField L] {w : HeightOneSpectrum (𝓞 F)} (𝔓 : w.asIdeal.primesOver (𝓞 L))
    (hur : Algebra.IsUnramifiedAt (𝓞 F) 𝔓.val) {τ₀ : L ≃ₐ[F] L}
    (h𝔓_frob : IsArithFrobAt (𝓞 F) τ₀ 𝔓.val) :
    ∃ (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) (_ : Q.IsMaximal),
      Q.under (𝓞 F) = w.asIdeal ∧ ∃ σ : Field.absoluteGaloisGroup F,
        IsArithFrobAtIntegralPrime σ Q ∧ AlgEquiv.restrictNormalHom L σ = τ₀ := by
  have _ : 𝔓.val.IsPrime := 𝔓.property.left
  have _ : 𝔓.val.LiesOver w.asIdeal := 𝔓.property.right
  have _ : 𝔓.val.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot 𝔓.val) inferInstance
  let ι : 𝓞 L →+* integralClosure (𝓞 F) (AlgebraicClosure F) :=
    RingHom.codRestrict ((algebraMap L (AlgebraicClosure F)).comp (algebraMap (𝓞 L) L)) _
      fun x ↦ IsIntegral.tower_top (R := ℤ) (A := 𝓞 F)
        (x.property.map (IsScalarTower.toAlgHom ℤ L (AlgebraicClosure F)))
  let _ : Algebra (𝓞 L) (integralClosure (𝓞 F) (AlgebraicClosure F)) := ι.toAlgebra
  have _ : IsScalarTower (𝓞 F) (𝓞 L) (integralClosure (𝓞 F) (AlgebraicClosure F)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsIntegral (𝓞 L) (integralClosure (𝓞 F) (AlgebraicClosure F)) :=
    Algebra.IsIntegral.tower_top (𝓞 F)
  have h_inj : Function.Injective
      (algebraMap (𝓞 L) (integralClosure (𝓞 F) (AlgebraicClosure F))) := fun a b hab ↦
    Subtype.ext ((algebraMap L (AlgebraicClosure F)).injective
      (congrArg (Subtype.val : integralClosure (𝓞 F) (AlgebraicClosure F) → _) hab))
  obtain ⟨Q, hQ_max, hQ_over⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure (𝓞 F) (AlgebraicClosure F))
      𝔓.val (by rw [(RingHom.injective_iff_ker_eq_bot _).mp h_inj]; exact bot_le)
  have hQ_under : Q.under (𝓞 F) = w.asIdeal := by
    rw [← Ideal.under_under (B := 𝓞 L) (A := 𝓞 F) Q, hQ_over,
      ← Ideal.LiesOver.over (p := w.asIdeal) (P := 𝔓.val)]
  have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ w.ne_bot (hQ_under ▸ hbot ▸ Ideal.comap_bot_of_injective _
    fun a b hab ↦ (FaithfulSMul.algebraMap_injective (𝓞 F) (AlgebraicClosure F))
      (congrArg (Subtype.val : integralClosure (𝓞 F) (AlgebraicClosure F) → _) hab))
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q hQ_ne_bot
  have hσ_L : IsArithFrobAt (𝓞 F) (AlgEquiv.restrictNormalHom L σ) 𝔓.val := by
    intro x
    have hx := (isArithFrobAtIntegralPrime_iff.mp hσ) (algebraMap (𝓞 L) _ x)
    rw [hQ_under, Ideal.LiesOver.over (p := w.asIdeal) (P := 𝔓.val)] at hx
    rw [← hQ_over, Ideal.mem_comap]
    convert hx using 1
    apply Subtype.ext
    rw [map_sub, map_pow, Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_sub,
      Subalgebra.coe_pow, hQ_over, toAlgHom_toIntegralClosure]
    congr 1
    exact AlgEquiv.restrictNormalHom_apply L σ x.val
  exact ⟨Q, hQ_max, hQ_under, σ, hσ,
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hσ_L h𝔓_frob⟩

/-- **Chebotarev existence of Frobenius data in open sets.** Let `O ⊆ G_F` be a nonempty open set
and `P` a property holding for all but finitely many finite places of `F`. Then there is a
Frobenius datum `x : FrobeniusDatum F` with `P x.place` and `x.frob ∈ O`. -/
theorem exists_frobeniusDatum_mem_of_isOpen {O : Set (Field.absoluteGaloisGroup F)}
    (hO : IsOpen O) (hO_ne : O.Nonempty) {P : HeightOneSpectrum (𝓞 F) → Prop}
    (hP : ∀ᶠ w in cofinite, P w) :
    ∃ x : FrobeniusDatum F, P x.place ∧ x.frob ∈ O := by
  obtain ⟨g, hg⟩ := hO_ne
  have h1 : (1 : Field.absoluteGaloisGroup F) ∈ (fun τ ↦ g⁻¹ * τ) ⁻¹' O⁻¹ := by
    simp [Set.mem_inv, hg]
  obtain ⟨L, hLfin, hLnorm, hLsub⟩ :=
    (_root_.krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) _).mp
      ((hO.inv.preimage (continuous_const_mul g⁻¹)).mem_nhds h1)
  have _ : FiniteDimensional F L := hLfin
  have _ : Normal F L := hLnorm
  have _ : NumberField L := { to_finiteDimensional := Module.Finite.trans F L }
  have _ : IsGalois F L := {}
  let τ₀ : L ≃ₐ[F] L := AlgEquiv.restrictNormalHom L g⁻¹
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet_inter_setOf_inertiaDeg_eq_one
    F L (ConjClasses.mk τ₀)
  obtain ⟨w, ⟨hw_frob, hdeg⟩, hwP⟩ := (hinf.sdiff (Filter.mem_cofinite.mp hP)).nonempty
  obtain ⟨hur, hartin⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp hw_frob
  have hprime : (Nat.card (𝓞 F ⧸ w.asIdeal)).Prime := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, absNorm_eq_rationalPrimeBelow_pow w,
      hdeg, pow_one]
    exact prime_rationalPrimeBelow w
  obtain ⟨𝔓, h𝔓_frob⟩ := NumberField.exists_isArithFrobAt_of_artinSymbol_eq_mk w.asIdeal hur hartin
  have _ : 𝔓.val.IsPrime := 𝔓.property.left
  have _ : 𝔓.val.LiesOver w.asIdeal := 𝔓.property.right
  obtain ⟨Q, hQ_max, hQ_under, σ, hσ, h_eq⟩ :=
    exists_isArithFrobAtIntegralPrime_restrictNormalHom_eq L 𝔓 (hur 𝔓.val) h𝔓_frob
  let g' : Gal(AlgebraicClosure F / F) := g
  let σ' : Gal(AlgebraicClosure F / F) := σ
  have h_fix : g' * σ' ∈ L.fixingSubgroup := by
    rw [← L.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, h_eq, ← map_mul, mul_inv_cancel,
      map_one]
  have hσ_mem : σ⁻¹ ∈ O := by
    have hmem : g⁻¹ * (g * σ) ∈ O⁻¹ := hLsub h_fix
    rwa [inv_mul_cancel_left, Set.mem_inv] at hmem
  exact ⟨⟨w, hprime, Q, hQ_max, hQ_under, σ⁻¹, by simpa using hσ⟩, not_not.mp hwP, hσ_mem⟩

/-- If a property holds for the Frobenius element of most Frobenius data over `F`, then it holds on
a dense subset of `Field.absoluteGaloisGroup F`. -/
theorem dense_of_mostFrobenii {p : Field.absoluteGaloisGroup F → Prop}
    (h : ∀ᶠ x : FrobeniusDatum F in mostFrobenii F, p x.frob) :
    Dense {s : Field.absoluteGaloisGroup F | p s} := by
  refine dense_iff_inter_open.mpr fun V hV hV_ne ↦ ?_
  obtain ⟨O, hOV, hO, hO_ne, h_cof⟩ := mem_mostFrobenii_iff.mp h V hV hV_ne
  obtain ⟨x, hx_good, hx_mem⟩ := exists_frobeniusDatum_mem_of_isOpen hO hO_ne h_cof
  exact ⟨x.frob, hOV hx_mem, hx_good x rfl hx_mem⟩

/-- The localized filter `mostFrobeniiAt F g` is proper (`NeBot`) for every `g ∈ G_F`. -/
instance instNeBotMostFrobeniiAt (g : Field.absoluteGaloisGroup F) :
    NeBot (mostFrobeniiAt F g) := by
  rw [mostFrobeniiAt_def]
  exact neBot_inf_comap_iff_map.mpr
    (inf_neBot_iff.mpr fun _ h_most _ ↦ (dense_of_mostFrobenii h_most).inter_nhds_nonempty)

/-- The filter `mostFrobenii F` is proper (`NeBot`). -/
instance instNeBotMostFrobenii : NeBot (mostFrobenii F) :=
  neBot_of_le (mostFrobeniiAt_le_mostFrobenii (1 : Field.absoluteGaloisGroup F))

end TauCeti.GaloisRep
