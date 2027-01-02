/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Data.ZMod.CappedValuation
public import TauCeti.NumberTheory.ArithmeticStatistics.FormDensity.LocalDensity

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Data.ZMod.GCD
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Counting forms with a singular primitive zero

For a finite quotient ring `S` of `R`, singularity at a fixed primitive point over `S`
cuts the number of degree-`d` coefficient vectors over `R` by a factor of at least
`(#S) ^ (#σ)` when `d > 0`. Indeed, adding a variable linear form times a fixed form
taking value one at the point gives that many disjoint translates. Counting incidences
and using all unit multiples of each witness then saves a factor of `#Sˣ` even when
the point varies. In degree zero this last bound holds because a constant form with a zero
over `S` vanishes over `S`.

Taking `R = ℤ/p^r` and `S = ℤ/p^e` bounds the number of forms having a primitive zero
with gradient valuation at least `e`. This controls the large valuations that occur
in lower bounds for local densities.

## Reference

T. Browning, P. Le Boudec, W. Sawin, *The Hasse principle for random Fano hypersurfaces*,
arXiv:2006.02356v1, Lemma 5.6, pp. 55–56.
-/

public section

open Finset MvPolynomial

namespace TauCeti.FormDensity

variable {σ R S : Type*} [Fintype σ] [DecidableEq σ] [NonAssocRing R] {d : ℕ}

-- Recover the linear factor from the value and first derivatives of the product.
private theorem exists_separating_forms [CommSemiring S] [IsLeftCancelAdd S] {x : σ → S}
    (hx : Module.IsUnimodular S x) (hd : d ≠ 0) :
    ∃ b : (σ → S) → Monomials σ d → S, ∀ v w,
      eval x (form (b v)) = eval x (form (b w)) →
      (∀ i, eval x (pderiv i (form (b v))) = eval x (pderiv i (form (b w)))) → v = w := by
  obtain ⟨c, hc⟩ := TauCeti.Module.isUnimodular_pi_iff.mp
    (isUnimodular_veronese (d := d - 1) hx)
  have hc' : eval x (form c) = 1 := by rw [eval_form, dotProduct_comm]; exact hc
  let L (v : σ → S) := (Matrix.replicateRow Unit v).toMvPolynomial ()
  have hD (v) (i) : pderiv i (L v) = C (v i) := by
    simp only [L, Matrix.pderiv_toMvPolynomial, Matrix.replicateRow_apply]
  have hdeg (v) : (form c * L v).IsHomogeneous d := by
    simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)] using
      (form_isHomogeneous c).mul
        (Matrix.toMvPolynomial_isHomogeneous (Matrix.replicateRow Unit v) ())
  refine ⟨fun v m ↦ (form c * L v).coeff m.val, fun v w hv hgrad ↦ ?_⟩
  simp only [form_coeff (hdeg _), map_mul, hc', one_mul] at hv
  funext i
  simpa only [form_coeff (hdeg _), pderiv_mul, hD, map_add, map_mul, eval_C,
    hc', hv, one_mul, add_right_inj] using hgrad i

/-- At a prescribed primitive point over a commutative quotient `S` of a finite ring `R`, which need
not be commutative or associative, simultaneous vanishing of a form of degree `d ≠ 0` and all its
partial derivatives costs a factor of at least `(#S) ^ (#σ)`. -/
theorem card_mul_le_of_singular_at [CommSemiring S] [Fintype R] [Fintype S] {φ : R →+* S}
    (hφ : Function.Surjective φ) (hd : d ≠ 0) {x : σ → S} (hx : Module.IsUnimodular S x)
    {t : Finset (Monomials σ d → R)}
    (ht : ∀ a ∈ t, eval x (form (φ ∘ a)) = 0 ∧
      ∀ i, eval x (pderiv i (form (φ ∘ a))) = 0) :
    #t * Fintype.card (σ → S) ≤ Fintype.card (Monomials σ d → R) := by
  -- As a quotient of `R`, the semiring `S` has negatives, so addition in it is cancellative.
  have : IsLeftCancelAdd S := ⟨fun a b c h ↦ by
    obtain ⟨a, rfl⟩ := hφ a
    simpa [← add_assoc, ← map_add] using congrArg (φ (-a) + ·) h⟩
  obtain ⟨b, hb⟩ := exists_separating_forms hx hd
  choose lift hlift using fun v ↦ hφ.comp_left (b v)
  let f : t × (σ → S) → Monomials σ d → R := fun z ↦ z.1.val + lift z.2
  suffices Function.Injective f by
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f this
  rintro ⟨a, v⟩ ⟨a', w⟩ heq
  -- Reduction sends each translate to the corresponding sum over S.
  have he := congrArg (fun u ↦ form (φ ∘ u)) heq
  dsimp only [f] at he
  simp only [map_comp_add, hlift, form_add] at he
  obtain ⟨ha, ha'⟩ := ht a a.property
  obtain ⟨hw, hw'⟩ := ht a' a'.property
  have hvw : v = w := by
    apply hb
    · simpa only [map_add, ha, hw, zero_add] using congrArg (eval x) he
    · intro i
      simpa only [map_add, ha' i, hw' i, zero_add] using
        congrArg (fun F ↦ eval x (pderiv i F)) he
  subst w
  exact Prod.ext (Subtype.ext (add_right_cancel heq)) rfl

-- A form of degree zero is constant, so a zero forces its coefficient into the kernel of `φ`, and
-- adding a lift of each element of `S` gives `#S` disjoint translates.
private theorem card_mul_card_le_of_exists_eval_eq_zero [CommSemiring S] [Fintype R] [Fintype S]
    {φ : R →+* S} (hφ : Function.Surjective φ) {t : Finset (Monomials σ 0 → R)}
    (ht : ∀ a ∈ t, ∃ x : σ → S, eval x (form (φ ∘ a)) = 0) :
    #t * Fintype.card S ≤ Fintype.card (Monomials σ 0 → R) := by
  let m₀ : Monomials σ 0 := ⟨0, by simp⟩
  have hzero (a) (ha : a ∈ t) : φ (a m₀) = 0 := by
    obtain ⟨x, hx⟩ := ht a ha
    rwa [totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous _).mpr (form_isHomogeneous _)), eval_C,
      coeff_form_coe (φ ∘ a) m₀] at hx
  choose lift hlift using hφ
  let f : t × S → Monomials σ 0 → R := fun z ↦ z.1.val + Function.const _ (lift z.2)
  suffices Function.Injective f by
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f this
  rintro ⟨a, u⟩ ⟨a', v⟩ heq
  obtain rfl : u = v := by
    simpa [f, hlift, hzero a a.property, hzero a' a'.property] using congrArg φ (congrFun heq m₀)
  exact Prod.ext (Subtype.ext (add_right_cancel heq)) rfl

/-- If every form in a family has a singular primitive zero after reduction to `S`,
the family has size at most the total number of coefficient vectors divided by `#Sˣ`. -/
theorem card_mul_card_units_le_of_exists_singular [CommRing S] [Fintype R] [Fintype S] [Fintype Sˣ]
    {φ : R →+* S} (hφ : Function.Surjective φ)
    {t : Finset (Monomials σ d → R)}
    (ht : ∀ a ∈ t, ∃ x ∈ primitiveZeros (φ ∘ a),
      ∀ i, eval x (pderiv i (form (φ ∘ a))) = 0) :
    #t * Fintype.card Sˣ ≤ Fintype.card (Monomials σ d → R) := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  · refine (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective _ Units.val_injective)).trans
      (card_mul_card_le_of_exists_eval_eq_zero hφ fun a ha ↦ ?_)
    obtain ⟨x, hx, -⟩ := ht a ha
    exact ⟨x, (mem_primitiveZeros.mp hx).2⟩
  let rel (a : Monomials σ d → R) (x : σ → S) :=
    eval x (form (φ ∘ a)) = 0 ∧ ∀ i, eval x (pderiv i (form (φ ∘ a))) = 0
  let pts := primitiveVectors σ S
  let n := Fintype.card (Monomials σ d → R) / Fintype.card (σ → S)
  -- Each witness gives a free orbit of singular points under the units.
  have above (a) (ha : a ∈ t) : Fintype.card Sˣ ≤ #(pts.bipartiteAbove rel a) := by
    obtain ⟨x, hx, hgrad⟩ := ht a ha
    obtain ⟨hprim, hzero⟩ := mem_primitiveZeros.mp hx
    have hu := mem_primitiveVectors.mp hprim
    rw [← card_univ]
    apply card_le_card_of_injOn (fun u : Sˣ ↦ (u : S) • x)
    · intro u _
      refine (mem_bipartiteAbove rel).mpr ⟨mem_primitiveVectors.mpr
        ((Units.isUnimodular_smul_iff u).mpr hu), ?_, fun i ↦ ?_⟩
      · rw [(form_isHomogeneous _).eval_smul, hzero, mul_zero]
      · rw [(form_isHomogeneous _).pderiv.eval_smul, hgrad, mul_zero]
    · intro u _ v _ h
      exact Units.ext (hu.smul_left_injective h)
  have below (x) (hx : x ∈ pts) : #(t.bipartiteBelow rel x) ≤ n := by
    apply (Nat.le_div_iff_mul_le Fintype.card_pos).mpr
    exact card_mul_le_of_singular_at hφ hd (mem_primitiveVectors.mp hx)
      fun _ ha ↦ ((mem_bipartiteBelow rel).mp ha).2
  calc
    _ ≤ #pts * n := card_mul_le_card_mul rel above below
    _ ≤ Fintype.card (σ → S) * n := Nat.mul_le_mul_right _ (card_le_univ _)
    _ ≤ _ := Nat.mul_div_le _ _

/-- **High gradient stratum count** (Browning–Le Boudec–Sawin, Lemma 5.6).
The bound holds for the entire tail of gradient valuations witnessed at primitive zeros,
even allowing imprimitive coefficients. -/
theorem card_le_of_le_cappedValuation_pderiv {p r e : ℕ} [Fact p.Prime]
    {t : Finset (Monomials σ d → ZMod (p ^ r))}
    (ht : ∀ a ∈ t, ∃ x ∈ primitiveZeros a,
      e ≤ ZMod.cappedValuation (fun i ↦ eval x (pderiv i (form a)))) :
    #t ≤ 2 * p ^ (r * #(Monomials σ d) - e) := by
  have hp : p.Prime := Fact.out
  by_cases her : e ≤ r
  · let φ := ZMod.castHom (pow_dvd_pow p her) (ZMod (p ^ e))
    have hred (a) (ha : a ∈ t) : ∃ y ∈ primitiveZeros (φ ∘ a),
        ∀ i, eval y (pderiv i (form (φ ∘ a))) = 0 := by
      obtain ⟨x, hx, hg⟩ := ht a ha
      obtain ⟨hu, hf⟩ := mem_primitiveZeros.mp hx
      refine ⟨φ ∘ x, mem_primitiveZeros.mpr ⟨mem_primitiveVectors.mpr
        ((mem_primitiveVectors.mp hu).ringHom_comp φ), ?_⟩, fun i ↦ ?_⟩
      · rw [eval_form_comp, hf, map_zero]
      · rw [← map_form, pderiv_map, eval_map, ← eval₂_comp]
        exact (ZMod.castHom_eq_zero_iff_dvd_val _ _).mpr
          (((ZMod.le_cappedValuation_iff _).mp hg).2 i)
    have h := card_mul_card_units_le_of_exists_singular
      (ZMod.castHom_surjective (pow_dvd_pow p her)) hred
    rw [ZMod.card_units_eq_totient, Fintype.card_fun, Fintype.card_coe, ZMod.card, ← pow_mul] at h
    have hu : p ^ e ≤ 2 * (p ^ e).totient := by
      cases e with
      | zero => simp
      | succ k =>
        rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_left_comm]
        exact Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
    apply le_of_mul_le_mul_right _ (pow_pos hp.pos e)
    calc
      _ ≤ #t * (2 * (p ^ e).totient) := Nat.mul_le_mul_left _ hu
      _ ≤ 2 * p ^ (r * #(Monomials σ d)) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ h
      _ ≤ _ := by
        rw [mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
  · have hempty : t = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
      obtain ⟨_, _, h⟩ := ht a ha
      exact her (h.trans (ZMod.cappedValuation_le _))
    simp [hempty]

end TauCeti.FormDensity
