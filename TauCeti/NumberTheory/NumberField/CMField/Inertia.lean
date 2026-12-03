/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.Ideal.Pointwise

/-!
# Inertness in a CM field through complex conjugation

Let `K` be a CM field with maximal real subfield `K⁺`, so that `K / K⁺` is Galois with group
`{1, c}`, `c` the complex conjugation (`NumberField.IsCMField.complexConj`). For a prime `P` of
`𝓞 K` unramified over `K⁺`, the decomposition group of `P` has order the inertia degree of `P`
over `K⁺` (`Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg`). So the place of `K⁺` below
`P` is inert in `K`, that is `P` has inertia degree `2 = [K : K⁺]`, exactly when the decomposition
group is all of `{1, c}` (`Ideal.ramificationIdx_mul_inertiaDeg_eq_natCard_iff_forall_smul_eq`),
that is when `c` fixes `P`.

By multiplicativity of inertia degrees in the tower `ℤ ⊆ 𝓞 K⁺ ⊆ 𝓞 K`, for `P` unramified over `ℚ`
the condition `f(P | ℤ) = 2 f(w | ℤ)` on the place `w` of `K⁺` below `P`, which is the form of
inertness in `IsDedekindDomain.HeightOneSpectrum.IsFriendly`, holds exactly when `c` fixes `P`.
This is the relative form, for the CM field `E_K` over `K⁺`, of the decomposition-group description
of friendly places (Lawrence–Venkatesh, §2.4, Definition 2.7).

## Main results

* `NumberField.IsCMField.inertiaDeg_eq_two_iff_complexConj_smul_eq`: a prime of a CM field
  unramified over `K⁺` has inertia degree `2` over `K⁺` exactly when complex conjugation fixes it.
* `NumberField.IsCMField.inertiaDeg_eq_two_mul_iff_complexConj_smul_eq`: a prime `P` of a CM field
  unramified over `ℚ` satisfies `f(P | ℤ) = 2 f(w | ℤ)`, for `w` the prime of `K⁺` below it,
  exactly when complex conjugation fixes `P`.
* `NumberField.IsCMField.under_complexConj_smul`: for CM fields `K ⊆ E`, contracting a prime of
  `E` to `K` intertwines the two complex conjugations.
* `NumberField.IsCMField.complexConj_smul_under_eq_of_isScalarTower`: an equation between
  contractions of ideals that holds for the complex conjugation of a CM field `E` also holds for
  that of a CM subfield `K ⊆ E`.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, §2.4,
  Definition 2.7.
-/

public section

open NumberField

open scoped Pointwise

namespace NumberField.IsCMField

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

/-- **Inertness in `K / K⁺` through complex conjugation.** A prime `P` of a CM field `K`
unramified over the maximal real subfield `K⁺` has inertia degree `2` over `K⁺`, that is lies
over a place of `K⁺` inert in `K`, exactly when complex conjugation fixes `P`. -/
theorem inertiaDeg_eq_two_iff_complexConj_smul_eq (P : Ideal (𝓞 K)) [P.IsPrime]
    (he : P.ramificationIdx (𝓞 (maximalRealSubfield K)) = 1) :
    P.inertiaDeg (𝓞 (maximalRealSubfield K)) = 2 ↔ complexConj K • P = P := by
  have hcard : Nat.card (K ≃ₐ[maximalRealSubfield K] K) = 2 :=
    (Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K) ▸
      IsGalois.card_aut_eq_finrank (maximalRealSubfield K) K
  have hG := Ideal.ramificationIdx_mul_inertiaDeg_eq_natCard_iff_forall_smul_eq
    (R := 𝓞 (maximalRealSubfield K)) (G := K ≃ₐ[maximalRealSubfield K] K) P
  rw [he, one_mul] at hG
  rw [← hcard, hG]
  refine ⟨fun h ↦ h _, fun h g ↦ ?_⟩
  -- `c` generates the Galois group, so it fixes `P` only if every element does
  have hg : g ∈ Subgroup.zpowers (complexConj K) := by
    rw [zpowers_complexConj_eq_top]
    exact Subgroup.mem_top g
  exact MulAction.mem_stabilizer_iff.mp
    (Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr h) hg)

/-- **Inertness over `ℤ` through complex conjugation.** Let `P` be a prime ideal of the ring of
integers of a CM field `K`, unramified over `ℚ`, and `w` the prime of `K⁺` below it. Then
`f(P | ℤ) = 2 f(w | ℤ)`, which says that `w` is inert in `K`, exactly when complex conjugation
fixes `P`. -/
theorem inertiaDeg_eq_two_mul_iff_complexConj_smul_eq (P : Ideal (𝓞 K)) [P.IsPrime]
    (he : P.ramificationIdx ℤ = 1) :
    P.inertiaDeg ℤ = 2 * (P.under (𝓞 (maximalRealSubfield K))).inertiaDeg ℤ ↔
      complexConj K • P = P := by
  set w := P.under (𝓞 (maximalRealSubfield K))
  rw [Ideal.ramificationIdx_tower w P, mul_eq_one] at he
  rw [← inertiaDeg_eq_two_iff_complexConj_smul_eq P he.2, Ideal.inertiaDeg_tower w P, mul_comm,
    Nat.mul_left_inj (Ideal.inertiaDeg_pos w ℤ).ne']

/-- **Contraction to a CM subfield intertwines complex conjugations.** For CM fields `K ⊆ E`
and an ideal `Q` of `𝓞 E`, the contraction of `complexConj E • Q` to `𝓞 K` is `complexConj K`
applied to the contraction of `Q`. -/
theorem under_complexConj_smul {E : Type*} [Field E] [NumberField E] [IsCMField E] [Algebra K E]
    (Q : Ideal (𝓞 E)) :
    (complexConj E • Q).under (𝓞 K) = complexConj K • Q.under (𝓞 K) :=
  Ideal.under_smul_eq_smul_under (fun x ↦ (complexConj_smul_algebraMap_ringOfIntegers E x).symm) Q

/-- **Contraction along a tower of CM fields.** For CM fields `K ⊆ E` inside a field `L` and
ideals `P, P'` of `𝓞 L`, if the complex conjugation of `E` carries the contraction of `P` to `𝓞 E`
to that of `P'`, then the complex conjugation of `K` carries the contraction of `P` to `𝓞 K` to
that of `P'`. -/
theorem complexConj_smul_under_eq_of_isScalarTower {E L : Type*} [Field E] [NumberField E]
    [IsCMField E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    {P P' : Ideal (𝓞 L)} (h : complexConj E • P.under (𝓞 E) = P'.under (𝓞 E)) :
    complexConj K • P.under (𝓞 K) = P'.under (𝓞 K) := by
  rw [← Ideal.under_under (B := 𝓞 E) P, ← under_complexConj_smul, h, Ideal.under_under]

end NumberField.IsCMField
