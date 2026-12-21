/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

import Mathlib.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedNorm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.BaseChange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.Descent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TwistedConjugacy
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.RingTheory.Valuation.Basic

/-!
# Pro-`p` Iwahori double-coset matching polynomials

For valued fields `K, K'` with compact valuation subrings and rank-one value groups, a
valuation-preserving endomorphism `σ : K →+* K` with `σ ^ p = 1` (`p > 0`), and a
valuation-compatible `ι : K' →+* K` whose range contains the `σ`-fixed elements and satisfies norm
surjectivity on `1`-units, we construct a matching polynomial `z : K[X]` relating
`I₁' · diag(s) · I₁'` and `I₁ · diag(t) · I₁` whenever `ι(diag(s)) = N_σ(diag(t))` and `t` has
strictly increasing valuations.

Adapted from `New.IsIwahoriMatchingPolynomial` and `New.proIwahori_doubleCoset_match` in
`Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to arbitrary finite linearly ordered index types and rank-one valued fields.
-/

public section

namespace TauCeti

open Matrix Finset DoubleCoset Polynomial

section Matching

variable {K K' Γ₀ Γ₀' m : Type*} [Field K] [Field K'] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [LinearOrderedCommGroupWithZero Γ₀'] [Valued K' Γ₀'] [Fintype m] [LinearOrder m]

/-- A polynomial `z : K[X]` matches `I₁' · diag(s) · I₁'` and `I₁ · diag(t) · I₁` at `P : K[X]`. -/
structure IsIwahoriMatchingPolynomial (σ : K →+* K) (p : ℕ) (ι : K' →+* K) (s : m → K'ˣ)
    (t : m → Kˣ) (P z : K[X]) : Prop where
  /-- The twisted norm `N_σ(z)` is congruent to `X` modulo `P`. -/
  dvd_twistedNorm_sub_X :
    P ∣ MonoidHom.twistedNorm (Polynomial.mapRingHom σ : K[X] →* K[X]) p z - X
  /-- For `γ = ι(x) = N_σ(a)` with `γ.charpoly = P` and `a = z(γ)`, double-coset membership
  matches. -/
  mem_doubleCoset_iff : ∀ γ a : GL m K, (γ : Matrix m m K).charpoly = P →
    (a : Matrix m m K) = aeval (γ : Matrix m m K) z →
    ∀ x : GL m K', GeneralLinearGroup.map ι x = γ →
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p a = γ →
      (x ∈ doubleCoset (GeneralLinearGroup.diagonal s) ((iwahoriOne m (Valued.v
          (R := K')).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K')))
        ((iwahoriOne m (Valued.v (R := K')).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K'))) ↔
       a ∈ doubleCoset (GeneralLinearGroup.diagonal t)
           ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K)))
        ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))))
  /-- Every `δ ∈ I₁ · diag(t) · I₁` with twisted norm `γ` satisfies `a⁻¹ * δ ∈ I₁`. -/
  inv_mul_mem_map_iwahoriOne : ∀ γ a : GL m K, (γ : Matrix m m K).charpoly = P →
    (a : Matrix m m K) = aeval (γ : Matrix m m K) z →
    ∀ δ ∈ doubleCoset (GeneralLinearGroup.diagonal t) ((iwahoriOne m (Valued.v
        (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
      ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))),
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p δ = γ →
      a⁻¹ * δ ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))

/-- Any `x ∈ I₁' · diag(s) · I₁'` is mapped by `ι` to an `I₁`-conjugate of `N_σ(diag(t * d))` for
some `diag(d) ∈ I₁`. -/
theorem exists_conj_map_eq_twistedNorm_diagGL_of_mem_doubleCoset [MulArchimedean Γ₀'ˣ]
    [CompactSpace (Valued.v (R := K')).valuationSubring] {σ : K →+* K} {p : ℕ} {ι : K' →+* K}
    (h_val : (Valued.v.comap ι).IsEquiv Valued.v)
    (h_norms : ∀ x : K', Valued.v (ι x - 1) < 1 →
      ∃ y : Kˣ, Valued.v ((y : K) - 1) < 1 ∧ ∏ i ∈ range p, (σ ^ i) (y : K) = ι x)
    {t : m → Kˣ} {s : m → K'ˣ} (hs_mono : StrictMono fun i : m ↦ Valued.v (s i : K'))
    (hs_norm : GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal s) =
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (GeneralLinearGroup.diagonal t))
    {x : GL m K'} (hx : x ∈ doubleCoset (GeneralLinearGroup.diagonal s)
      ((iwahoriOne m (Valued.v (R := K')).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K')))
      ((iwahoriOne m (Valued.v (R := K')).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K')))) :
    ∃ k ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)),
      ∃ d : m → Kˣ, GeneralLinearGroup.diagonal d ∈ (iwahoriOne m (Valued.v
          (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K)) ∧
        k⁻¹ * GeneralLinearGroup.map ι x * k =
          MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p
              (GeneralLinearGroup.diagonal (t * d)) := by
  obtain ⟨k, hk, e, he_mem, h_conj⟩ :=
    exists_inv_mul_mul_map_eq_diagGL_mul hs_mono (RingHom.id K') (fun _ ↦ rfl)
      Function.surjective_id hx
  choose d hd hd_norm using fun i : m ↦ h_norms (e i) (by
    rw [← map_one ι, ← map_sub]
    exact h_val.lt_one_iff_lt_one.mpr
      ((Valuation.isEquiv_valuation_valuationSubring Valued.v).lt_one_iff_lt_one.mpr
        ((diagGL_mem_map_iwahoriOne_iff _).mp he_mem i)))
  have h_val_sub :=
    ((Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).symm.comap ι).trans
      (h_val.trans (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K'))))
  refine ⟨GeneralLinearGroup.map ι k, h_val_sub.map_mem_map_iwahoriOne_iff.mpr hk, d,
    (diagGL_mem_map_iwahoriOne_iff _).mpr fun i ↦
      (Valuation.isEquiv_valuation_valuationSubring Valued.v).lt_one_iff_lt_one.mp (hd i), ?_⟩
  apply Units.ext
  have h1 := congrArg (fun g : GL m K' ↦ ((GeneralLinearGroup.map ι g : GL m K) : Matrix m m K))
    h_conj
  simp only [map_mul, map_inv, GeneralLinearGroup.map_id, MonoidHom.id_apply] at h1
  rw [h1, GeneralLinearGroup.twistedNorm_diagGL_val, Units.val_mul,
    GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply,
        GeneralLinearGroup.coe_diagonal_apply, GeneralLinearGroup.coe_diagonal_apply,
    Matrix.diagonal_map (map_zero ι), Matrix.diagonal_map (map_zero ι),
    Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  have hsi : ι (s i : K') = ∏ l ∈ range p, (σ ^ l) (t i : K) := by
    simpa [GeneralLinearGroup.twistedNorm_diagGL_val] using
      congrArg (fun g : GL m K ↦ (g : Matrix m m K) i i) hs_norm
  simp only [Pi.mul_apply, Units.val_mul, map_mul, prod_mul_distrib, hsi, hd_norm i]

private theorem eq_of_prod_pow_apply_diagGL_eq {σ : K →+* K} {p : ℕ}
    (hv : ∀ x : K, Valued.v (σ x) = Valued.v x) (hp : 0 < p) {t d d' : m → Kˣ}
    (ht_mono : StrictMono fun i : m ↦ Valued.v (t i : K))
    (hd : GeneralLinearGroup.diagonal d ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (hd' : GeneralLinearGroup.diagonal d' ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) {i j : m}
    (h_eq : ∏ l ∈ range p, (σ ^ l) ((t * d) i : K) = ∏ l ∈ range p, (σ ^ l) ((t * d') j : K)) :
    i = j := by
  have hval (e : m → Kˣ)
      (he : GeneralLinearGroup.diagonal e ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))) (a : m) :
      Valued.v (∏ l ∈ range p, (σ ^ l) ((t * e) a : K)) = Valued.v (t a : K) ^ p := by
    have hu := (Valuation.isEquiv_valuation_valuationSubring Valued.v).eq_one_iff_eq_one.mpr
      (valuation_eq_one_of_diagGL_mem_map_iwahoriOne he a)
    rw [Valued.v.map_prod_range_pow_apply hv]; simp [hu]
  by_contra hne
  have hpow := (hval d hd i).symm.trans ((congrArg Valued.v h_eq).trans (hval d' hd' j))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_pow_left₀ (ht_mono hlt) zero_le hp.ne').ne hpow
  · exact (pow_lt_pow_left₀ (ht_mono hgt) zero_le hp.ne').ne hpow.symm

/-- **Matching polynomials for pro-`p` Iwahori double cosets.** Every characteristic polynomial `P`
arising from `ι(I₁' · diag(s) · I₁')` or `N_σ(I₁ · diag(t) · I₁)` admits a matching polynomial
`z : K[X]`. -/
theorem exists_iwahoriMatchingPolynomial [MulArchimedean Γ₀ˣ]
    [CompactSpace (Valued.v (R := K)).valuationSubring] [MulArchimedean Γ₀'ˣ]
    [CompactSpace (Valued.v (R := K')).valuationSubring] {σ : K →+* K} {p : ℕ}
    (hv : ∀ x : K, Valued.v (σ x) = Valued.v x) (hσ : σ ^ p = 1) (hp : 0 < p) {ι : K' →+* K}
    (h_range : ∀ x : K, σ x = x → x ∈ ι.range) (h_val : (Valued.v.comap ι).IsEquiv Valued.v)
    (h_norms : ∀ x : K', Valued.v (ι x - 1) < 1 →
      ∃ y : Kˣ, Valued.v ((y : K) - 1) < 1 ∧ ∏ i ∈ range p, (σ ^ i) (y : K) = ι x)
    {t : m → Kˣ} {s : m → K'ˣ} (ht_mono : StrictMono fun i : m ↦ Valued.v (t i : K))
    (hs_norm : GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal s) =
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (GeneralLinearGroup.diagonal t)) (P : K[X])
    (hP : P ∈ (fun γ : GL m K ↦ (γ : Matrix m m K).charpoly) ''
      (GeneralLinearGroup.map ι '' doubleCoset (GeneralLinearGroup.diagonal s)
          ((iwahoriOne m (Valued.v (R := K')).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K')))
          ((iwahoriOne m (Valued.v (R := K')).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K'))) ∪
        MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p '' doubleCoset
            (GeneralLinearGroup.diagonal t)
          ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K)))
          ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))))) :
    ∃ z : K[X], IsIwahoriMatchingPolynomial σ p ι s t P z := by
  let I₁ := (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K))
  have hs_mono := strictMono_valuation_of_map_diagGL_eq_twistedNorm hv hp h_val ht_mono hs_norm
  let ν (d : m → Kˣ) := MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p
      (GeneralLinearGroup.diagonal (t * d))
  let ρ (d : m → Kˣ) (i : m) : K := ∏ l ∈ range p, (σ ^ l) ((t * d) i : K)
  obtain ⟨γ₀, hγ₀_mem, rfl⟩ := hP
  obtain ⟨k₀, -, d₀, hd₀, h_conj₀⟩ :
      ∃ k ∈ I₁, ∃ d : m → Kˣ, GeneralLinearGroup.diagonal d ∈ I₁ ∧ k⁻¹ * γ₀ * k = ν d :=
    hγ₀_mem.elim (fun ⟨_, hx, h⟩ ↦ h ▸
      exists_conj_map_eq_twistedNorm_diagGL_of_mem_doubleCoset h_val h_norms hs_mono hs_norm hx)
      fun ⟨_, hδ, h⟩ ↦ let ⟨k, hk, d, hd, _, hn⟩ :=
        exists_twisted_conj_diagGL_and_twistedNorm_conj hv hσ hp ht_mono hδ; ⟨k, hk, d, hd, h ▸ hn⟩
  have hP_eq : (γ₀ : Matrix m m K).charpoly = (diagonal (ρ d₀)).charpoly := by
    dsimp only [ν] at h_conj₀
    rw [← GeneralLinearGroup.twistedNorm_diagGL_val σ p (t * d₀), ← h_conj₀]; simp [coe_units_inv]
  have h_inj {d : m → Kˣ} (hd : GeneralLinearGroup.diagonal d ∈ I₁) {i j : m} (h : ρ d i =
      ρ d₀ j) : i = j :=
    eq_of_prod_pow_apply_diagGL_eq hv hp ht_mono hd hd₀ h
  let z : K[X] := Lagrange.interpolate Finset.univ (ρ d₀) fun i ↦ ((t * d₀) i : K)
  have hz (i : m) : z.eval (ρ d₀ i) = ((t * d₀) i : K) :=
    Lagrange.eval_interpolate_at_node _ (fun a _ b _ hab ↦ h_inj hd₀ hab) (mem_univ i)
  have h_root {γ a : GL m K} (hγ : (γ : Matrix m m K).charpoly = (diagonal (ρ d₀)).charpoly)
      (ha : (a : Matrix m m K) = aeval (γ : Matrix m m K) z) {d : m → Kˣ} (k : GL m K)
      (hd : GeneralLinearGroup.diagonal d ∈ I₁) (hc : k⁻¹ * γ * k = ν d) : k *
          GeneralLinearGroup.diagonal (t * d₀) * k⁻¹ = a := by
    rw [Units.ext_iff, ha, Matrix.aeval_eq_conj_diagonal_eval_of_charpoly_eq hγ
      (by rw [← coe_units_inv, ← Units.val_mul, ← Units.val_mul, hc,
        GeneralLinearGroup.twistedNorm_diagGL_val]) (fun _ _ h ↦ h_inj hd h) z,
      funext hz, Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, coe_units_inv]
  simp only [hP_eq]
  refine ⟨z, Matrix.charpoly_diagonal_dvd_twistedNorm_sub_X hσ (fun _ _ h ↦ h_inj hd₀ h)
    (fun _ ↦ rfl) hz, ?_, ?_⟩
  · rintro _ a hγ ha x rfl ha_norm
    refine ⟨fun hx_mem ↦ ?_, fun ha_mem ↦ ?_⟩
    · obtain ⟨k, hk, d, hd, hc⟩ := exists_conj_map_eq_twistedNorm_diagGL_of_mem_doubleCoset
        h_val h_norms hs_mono hs_norm hx_mem
      exact mem_doubleCoset.mpr ⟨k, hk, GeneralLinearGroup.diagonal d₀ * k⁻¹,
          mul_mem hd₀ (inv_mem hk), by
        simp only [← h_root hγ ha k hd hc, map_mul, mul_assoc]⟩
    · obtain ⟨k, hk, d, hd, h_twist, hn⟩ :=
        exists_twisted_conj_diagGL_and_twistedNorm_conj hv hσ hp ht_mono ha_mem
      exact mem_doubleCoset_iwahoriOne_of_conj_map_eq_twistedNorm hv h_range h_val hs_norm hk hd
        h_twist (h_root hγ ha k hd (ha_norm ▸ hn)) (ha_norm ▸ hn)
  · intro γ a hγ ha δ hδ hδ_norm
    obtain ⟨k, hk, d, hd, h_twist, hn⟩ :=
      exists_twisted_conj_diagGL_and_twistedNorm_conj hv hσ hp ht_mono hδ
    exact inv_mul_mem_map_iwahoriOne_of_twisted_conj hv hk hd₀ hd h_twist
      (h_root hγ ha k hd (hδ_norm ▸ hn))

end Matching

end TauCeti
