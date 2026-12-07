/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv

import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Frobenius orbits and regularity of finite-field multiplicative characters

Let `k` be a finite field of cardinality `q = Nat.card k`, and let `L` be a finite field extension
of `k` of degree `d = Module.finrank k L`. The `q`-th power Frobenius acts on `MulChar L R` by
`χ ↦ χ ^ q`, partitioning the multiplicative characters of `L` into finite Frobenius orbits
`MulChar.frobeniusOrbit k χ`. A character `χ` is *regular* over `k` (`MulChar.IsFrobeniusRegular`)
when its `d` Frobenius conjugates `χ ^ (q ^ i)` (`0 ≤ i < d`) are pairwise distinct, equivalently
when its Frobenius orbit has cardinality `d`.

When `K` is a nontrivial commutative `L`-algebra and `T : MulChar K ℂ` has trivial kernel on `Lˣ`,
the group isomorphism `MulChar.thetaCharHom T : Lˣ →* MulChar L ℂ` intertwines the `q`-th power
Frobenius on `Lˣ` with `χ ↦ χ ^ q` on `MulChar L ℂ`. Consequently, the characters
`θ_P := T.thetaCharHom u` attached to roots `u : Lˣ` of monic irreducible polynomials `P ∈ k[X]`
of degree `d` with `P(0) ≠ 0` are precisely the regular characters of `L`, their Frobenius orbits
depend only on `P`, and distinct polynomials `P` yield distinct Frobenius orbits.

## Main definitions

* `MulChar.frobeniusOrbit`: the Frobenius orbit `{χ ^ (q ^ i) | i : ℕ}` of a character `χ` over a
  finite field `k`.
* `MulChar.IsFrobeniusRegular`: a character `χ` of a finite extension `L / k` is regular over `k`
  if its `Module.finrank k L` Frobenius conjugates `χ ^ (q ^ i)` are pairwise distinct.

## Main results

* `MulChar.mem_frobeniusOrbit`, `MulChar.self_mem_frobeniusOrbit`: membership characterization and
  reflexivity of Frobenius orbits.
* `MulChar.pow_card_pow_finrank_eq_self`: `χ ^ (q ^ d) = χ` on a degree-`d` extension `L / k`.
* `MulChar.frobeniusOrbit_eq_range_fin`: `frobeniusOrbit k χ` is the range of
  `i : Fin d ↦ χ ^ (q ^ i)`.
* `MulChar.frobeniusOrbit_eq_of_mem`: Frobenius orbits partition `MulChar L R`.
* `MulChar.isFrobeniusRegular_iff_ncard_frobeniusOrbit`: `χ` is regular over `k` iff its
  Frobenius orbit has cardinality `Module.finrank k L`.
* `MulChar.isFrobeniusRegular_thetaCharHom_iff`: `T.thetaCharHom u` is regular over `k` iff
  `(minpoly k (u : L)).natDegree = Module.finrank k L`.
* `MulChar.isFrobeniusRegular_thetaCharHom_of_irreducible`: for monic irreducible `P ∈ k[X]` of
  degree `Module.finrank k L` and root `u : Lˣ`, `T.thetaCharHom u` is regular over `k`.
* `MulChar.frobeniusOrbit_thetaCharHom_eq_of_aeval_eq_zero`: roots `u₁, u₂ : Lˣ` of the same
  irreducible polynomial `P ∈ k[X]` give the same Frobenius orbit.
* `MulChar.eq_of_mem_frobeniusOrbit_thetaCharHom`: monic irreducible polynomials `P₁, P₂ ∈ k[X]`
  whose roots yield characters in the same Frobenius orbit are equal.
* `MulChar.existsUnique_monic_irreducible_of_isFrobeniusRegular`: every regular character of `L`
  arises from a unique monic irreducible `P ∈ k[X]` of degree `Module.finrank k L` with
  `P.coeff 0 ≠ 0`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* New comparison results built on `MulChar.thetaCharHom` and `MulChar.thetaCharMulEquiv` from
  `TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv` (whose underlying `thetaChar` construction is
  adapted from `src/Lib/LocalGL/Green/TauFunctions.lean` in `grh-lean`,
  https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace MulChar

section General

variable (k : Type*)

/-- The Frobenius orbit `{χ ^ (|k| ^ i) | i : ℕ}` of a multiplicative character `χ` over a finite
field `k`. -/
noncomputable def frobeniusOrbit {L R : Type*} [CommMonoid L] [CommMonoidWithZero R]
    (χ : MulChar L R) : Set (MulChar L R) :=
  Set.range (fun i : ℕ ↦ χ ^ Nat.card k ^ i)

/-- Membership in `MulChar.frobeniusOrbit`. -/
@[simp]
theorem mem_frobeniusOrbit {L R : Type*} [CommMonoid L] [CommMonoidWithZero R]
    {χ ψ : MulChar L R} :
    ψ ∈ frobeniusOrbit k χ ↔ ∃ i : ℕ, χ ^ Nat.card k ^ i = ψ := Iff.rfl

/-- Every character lies in its own Frobenius orbit. -/
theorem self_mem_frobeniusOrbit {L R : Type*} [CommMonoid L] [CommMonoidWithZero R]
    (χ : MulChar L R) : χ ∈ frobeniusOrbit k χ :=
  ⟨0, by simp⟩

variable [Field k] [Finite k]

/-- A multiplicative character `χ` of a finite field extension `L / k` is *regular* over `k` if
its `Module.finrank k L` Frobenius conjugates `χ ^ (|k| ^ i)` are pairwise distinct. -/
def IsFrobeniusRegular {L R : Type*} [Field L] [Algebra k L] [CommMonoidWithZero R]
    (χ : MulChar L R) : Prop :=
  Function.Injective (fun i : Fin (Module.finrank k L) ↦ χ ^ Nat.card k ^ (i : ℕ))

variable {L R : Type*} [Field L] [Finite L] [Algebra k L] [CommMonoidWithZero R]

/-- On a finite field extension `L / k` of degree `d`, every multiplicative character satisfies
`χ ^ (|k| ^ d) = χ`. -/
theorem pow_card_pow_finrank_eq_self (χ : MulChar L R) :
    χ ^ Nat.card k ^ Module.finrank k L = χ := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite L
  have hcard : Nat.card k ^ Module.finrank k L = Fintype.card L := by
    rw [Nat.card_eq_fintype_card, ← Module.card_eq_pow_finrank]
  ext x
  rw [MulChar.pow_apply_coe, hcard, ← map_pow, FiniteField.pow_card]

/-- On a finite extension `L / k` of degree `d`, the Frobenius orbit of `χ` is the range of the
first `d` Frobenius powers `χ ^ (|k| ^ i)`. -/
theorem frobeniusOrbit_eq_range_fin (χ : MulChar L R) :
    frobeniusOrbit k χ =
      Set.range (fun i : Fin (Module.finrank k L) ↦ χ ^ Nat.card k ^ (i : ℕ)) := by
  have hd : 0 < Module.finrank k L := Module.finrank_pos
  have hpow : ∀ m : ℕ, χ ^ Nat.card k ^ (m * Module.finrank k L) = χ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, pow_add, pow_mul, ih, pow_card_pow_finrank_eq_self]
  ext ψ
  simp only [mem_frobeniusOrbit, Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i, hi⟩⟩
  refine ⟨⟨i % Module.finrank k L, Nat.mod_lt i hd⟩, ?_⟩
  rw [← hi]
  conv_rhs => rw [← Nat.div_add_mod i (Module.finrank k L)]
  rw [pow_add, pow_mul, mul_comm (Module.finrank k L), hpow]

/-- If `ψ` lies in the Frobenius orbit of `χ`, then `ψ` and `χ` have the same Frobenius orbit. -/
theorem frobeniusOrbit_eq_of_mem {χ ψ : MulChar L R} (h : ψ ∈ frobeniusOrbit k χ) :
    frobeniusOrbit k ψ = frobeniusOrbit k χ := by
  rw [frobeniusOrbit_eq_range_fin] at h
  obtain ⟨⟨i, hi⟩, rfl⟩ := h
  ext τ
  simp only [mem_frobeniusOrbit]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨i + j, by rwa [pow_add, pow_mul]⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  refine ⟨(Module.finrank k L - i) + j, ?_⟩
  rw [← pow_mul, ← pow_add, ← add_assoc, Nat.add_sub_of_le hi.le, pow_add, pow_mul,
    pow_card_pow_finrank_eq_self, hj]

/-- A multiplicative character of `L` is regular over `k` if and only if its Frobenius orbit has
cardinality `Module.finrank k L`. -/
theorem isFrobeniusRegular_iff_ncard_frobeniusOrbit (χ : MulChar L R) :
    IsFrobeniusRegular k χ ↔ (frobeniusOrbit k χ).ncard = Module.finrank k L := by
  rw [frobeniusOrbit_eq_range_fin, IsFrobeniusRegular]
  constructor
  · intro hinj
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro hcard
    classical
    have hfin : (Finset.image
        (fun i : Fin (Module.finrank k L) ↦ χ ^ Nat.card k ^ (i : ℕ)) Finset.univ).card =
        (Finset.univ : Finset (Fin (Module.finrank k L))).card := by
      rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, hcard,
        Finset.card_fin]
    have hinj := (Finset.card_image_iff (s := (Finset.univ : Finset (Fin (Module.finrank k L))))).mp
      hfin
    exact fun i j hij ↦ hinj (Finset.mem_univ i) (Finset.mem_univ j) hij

end General

section ThetaChar

variable {k L K : Type*} [Field k] [Finite k] [Field L] [Finite L] [Algebra k L]
  [CommRing K] [Nontrivial K] [Algebra L K] (T : MulChar K ℂ)

/-- When `T : MulChar K ℂ` has trivial kernel on `Lˣ`, `T.thetaCharHom u` is regular over `k` if
and only if `u : Lˣ` has degree `Module.finrank k L` over `k`. -/
theorem isFrobeniusRegular_thetaCharHom_iff
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) (u : Lˣ) :
    IsFrobeniusRegular k (T.thetaCharHom u) ↔
      (minpoly k (u : L)).natDegree = Module.finrank k L := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite L
  have hstep : (fun i : Fin (Module.finrank k L) ↦ T.thetaCharHom u ^ Nat.card k ^ (i : ℕ)) =
      T.thetaCharHom ∘ (fun i : Fin (Module.finrank k L) ↦ u ^ Nat.card k ^ (i : ℕ)) :=
    funext fun i ↦ (map_pow (T.thetaCharHom (k := L)) u _).symm
  have hinj_iff : IsFrobeniusRegular k (T.thetaCharHom u) ↔
      Function.Injective (fun σ : L ≃ₐ[k] L ↦ σ (u : L)) := by
    rw [IsFrobeniusRegular, hstep, Function.Injective.of_comp_iff (T.thetaCharHom_injective hT),
      ← Function.Injective.of_comp_iff Units.val_injective]
    have hval : (Units.val ∘ fun i : Fin (Module.finrank k L) ↦ u ^ Nat.card k ^ (i : ℕ)) =
        (fun σ : L ≃ₐ[k] L ↦ σ (u : L)) ∘ (fun i : Fin (Module.finrank k L) ↦
          FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ (i : ℕ)) :=
      funext fun i ↦ by
        simp [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
          Nat.card_eq_fintype_card]
    rw [hval]
    exact (Equiv.ofBijective _
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L)).injective_comp _
  rw [hinj_iff, ← Field.primitive_element_iff_minpoly_natDegree_eq k (u : L)]
  constructor
  · intro hinj
    have hfix : (IntermediateField.adjoin k {(u : L)}).fixingSubgroup = ⊥ := by
      ext σ
      simp only [IntermediateField.mem_fixingSubgroup_iff, Subgroup.mem_bot]
      refine ⟨fun h ↦ hinj (by simpa using h _ (IntermediateField.subset_adjoin k _ rfl)), ?_⟩
      rintro rfl _ _; rfl
    have hfixed := IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin k {(u : L)})
    rw [hfix, IntermediateField.fixedField_bot] at hfixed
    exact hfixed.symm
  · intro hadj σ₁ σ₂ hσ
    refine AlgEquiv.ext fun x ↦ ?_
    have hx : x ∈ IntermediateField.adjoin k {(u : L)} := hadj.symm ▸ IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy => rcases Set.mem_singleton_iff.mp hy with rfl; exact hσ
    | algebraMap r => rw [AlgEquiv.commutes, AlgEquiv.commutes]
    | add _ _ _ _ hy hz => rw [map_add, map_add, hy, hz]
    | mul _ _ _ _ hy hz => rw [map_mul, map_mul, hy, hz]
    | inv _ _ hy => rw [map_inv₀, map_inv₀, hy]

/-- For a monic irreducible polynomial `P ∈ k[X]` of degree `Module.finrank k L` and a root
`u : Lˣ` of `P`, the character `T.thetaCharHom u` is regular over `k`. -/
theorem isFrobeniusRegular_thetaCharHom_of_irreducible
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) {P : k[X]} (hP : P.Monic)
    (hirr : Irreducible P) (hdeg : P.natDegree = Module.finrank k L) {u : Lˣ}
    (hu : aeval (u : L) P = 0) :
    IsFrobeniusRegular k (T.thetaCharHom u) := by
  rw [T.isFrobeniusRegular_thetaCharHom_iff hT u,
    ← minpoly.eq_of_irreducible_of_monic hirr hu hP]
  exact hdeg

/-- Any two roots `u₁, u₂ : Lˣ` of the same irreducible polynomial `P ∈ k[X]` determine the same
Frobenius orbit of characters of `L`. -/
theorem frobeniusOrbit_thetaCharHom_eq_of_aeval_eq_zero {P : k[X]} (hirr : Irreducible P)
    {u₁ u₂ : Lˣ} (hu₁ : aeval (u₁ : L) P = 0) (hu₂ : aeval (u₂ : L) P = 0) :
    frobeniusOrbit k (T.thetaCharHom u₁) = frobeniusOrbit k (T.thetaCharHom u₂) := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite L
  have hmin : minpoly k (u₂ : L) = minpoly k (u₁ : L) := by
    have hdvd₁ : minpoly k (u₁ : L) ∣ P := minpoly.dvd k (u₁ : L) hu₁
    have hdvd₂ : minpoly k (u₂ : L) ∣ P := minpoly.dvd k (u₂ : L) hu₂
    have hass₁ : Associated (minpoly k (u₁ : L)) P :=
      associated_of_dvd_dvd hdvd₁ ((minpoly.irreducible (.of_finite k _)).dvd_symm hirr hdvd₁)
    have hass₂ : Associated (minpoly k (u₂ : L)) P :=
      associated_of_dvd_dvd hdvd₂ ((minpoly.irreducible (.of_finite k _)).dvd_symm hirr hdvd₂)
    exact Polynomial.eq_of_monic_of_associated (minpoly.monic (.of_finite k _))
      (minpoly.monic (.of_finite k _)) (hass₂.trans hass₁.symm)
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := k) (E := L)).mp hmin
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).surjective σ
  dsimp only at hσ hi
  have hu : u₂ = u₁ ^ Nat.card k ^ (i : ℕ) := by
    apply Units.val_injective
    rw [← hσ, ← hi, AlgEquiv.smul_def, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Nat.card_eq_fintype_card, Units.val_pow_eq_pow_val]
  symm
  refine frobeniusOrbit_eq_of_mem k ?_
  exact (mem_frobeniusOrbit k).mpr ⟨i, by rw [← map_pow, ← hu]⟩

/-- Monic irreducible polynomials `P₁, P₂ ∈ k[X]` whose roots in `Lˣ` give characters in the same
Frobenius orbit are equal. -/
theorem eq_of_mem_frobeniusOrbit_thetaCharHom
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) {P₁ P₂ : k[X]}
    (hP₁ : P₁.Monic) (hirr₁ : Irreducible P₁) (hP₂ : P₂.Monic) (hirr₂ : Irreducible P₂)
    {u₁ u₂ : Lˣ} (hu₁ : aeval (u₁ : L) P₁ = 0) (hu₂ : aeval (u₂ : L) P₂ = 0)
    (horb : T.thetaCharHom u₂ ∈ frobeniusOrbit k (T.thetaCharHom u₁)) :
    P₁ = P₂ := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite L
  obtain ⟨i, hi⟩ := (mem_frobeniusOrbit k).mp horb
  rw [← map_pow] at hi
  have hu : u₁ ^ Nat.card k ^ i = u₂ := T.thetaCharHom_injective hT hi
  have hu₂_root : aeval (u₂ : L) P₁ = 0 := by
    have hpow : (u₂ : L) = ((FiniteField.frobeniusAlgEquivOfAlgebraic k L) ^ i) (u₁ : L) := by
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
        ← Nat.card_eq_fintype_card]
      simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hu.symm
    rw [hpow, ← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply, hu₁, map_zero]
  rw [minpoly.eq_of_irreducible_of_monic hirr₁ hu₂_root hP₁,
    minpoly.eq_of_irreducible_of_monic hirr₂ hu₂ hP₂]

/-- Every regular multiplicative character `χ` of `L` over `k` arises from a unique monic
irreducible polynomial `P ∈ k[X]` of degree `Module.finrank k L` with `P.coeff 0 ≠ 0` via
`T.thetaCharMulEquiv hT χ`. -/
theorem existsUnique_monic_irreducible_of_isFrobeniusRegular
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) {χ : MulChar L ℂ}
    (hreg : IsFrobeniusRegular k χ) :
    ∃! P : k[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0 ∧
      aeval (T.thetaCharMulEquiv hT χ : L) P = 0 := by
  let u : Lˣ := T.thetaCharMulEquiv hT χ
  have hχ : T.thetaCharHom u = χ := by
    rw [← T.coe_thetaCharMulEquiv_symm hT]
    exact (T.thetaCharMulEquiv hT).symm_apply_apply χ
  have hreg_u : IsFrobeniusRegular k (T.thetaCharHom u) := hχ.symm ▸ hreg
  have hint : IsIntegral k (u : L) := .of_finite k (u : L)
  refine ⟨minpoly k (u : L), ⟨minpoly.monic hint, minpoly.irreducible hint,
    (T.isFrobeniusRegular_thetaCharHom_iff hT u).mp hreg_u, ?_, minpoly.aeval k (u : L)⟩, ?_⟩
  · intro h0
    have hX : X ∣ minpoly k (u : L) := Polynomial.X_dvd_iff.mpr h0
    have hasso : Associated X (minpoly k (u : L)) :=
      associated_of_dvd_dvd hX (Polynomial.irreducible_X.dvd_symm (minpoly.irreducible hint) hX)
    have hmem : minpoly k (u : L) = X :=
      Polynomial.eq_of_monic_of_associated (minpoly.monic hint) Polynomial.monic_X hasso.symm
    have : (u : L) = 0 := by simpa [hmem] using minpoly.aeval k (u : L)
    exact u.ne_zero this
  · rintro P ⟨hP, hirr, -, -, hu⟩
    exact minpoly.eq_of_irreducible_of_monic hirr hu hP

end ThetaChar

end MulChar
