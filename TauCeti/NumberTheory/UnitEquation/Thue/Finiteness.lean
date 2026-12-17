/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import TauCeti.Algebra.Polynomial.Homogenize.Squarefree
import TauCeti.Data.Int.GCD
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Structure
import TauCeti.NumberTheory.UnitEquation.TwoVariables
import TauCeti.RingTheory.DedekindDomain.SelmerGroup

/-!
# Mahler's theorem on Thue–Mahler equations

`MvPolynomial.finite_thueMahler` proves finiteness for squarefree binary forms of degree at
least three over the integers. Work in the splitting field of the dehomogenization. Outside
a fixed finite set of places, every linear factor takes integral values on integer pairs.
When the product is a unit there, each factor is a unit there too.

Siegel's identity in determinant form turns three of these factors into a two-variable
unit equation, even when one of them is the second variable. A ratio of two factors recovers
a primitive integer pair up to sign. The exponents are then unique by the description of
rational S-units.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes, 2019, Chapter 8, Theorem 8.10.
-/

open Finset Filter IsDedekindDomain NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Three pairwise nonproportional factors taking S-unit values leave only finitely many
primitive integer pairs. -/
private theorem finite_linear_units (D : Finset (HeightOneSpectrum (𝓞 K)))
    {k l m : K × K} (hkl : k.1 * l.2 - k.2 * l.1 ≠ 0)
    (hkm : k.1 * m.2 - k.2 * m.1 ≠ 0) (hml : m.1 * l.2 - m.2 * l.1 ≠ 0) :
    {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧ ∀ r ∈ ({k, l, m} : Set (K × K)),
      ∃ u : Kˣ, u ∈ (D : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
        (u : K) = r.1 * p.1 + r.2 * p.2}.Finite := by
  let a := Units.mk0 _ (div_ne_zero hml hkl)
  let b := Units.mk0 _ (div_ne_zero hkm hkl)
  -- The first ratio determines the primitive pair up to simultaneous negation.
  have fiber (t : K) : {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧
      k.1 * p.1 + k.2 * p.2 = t * (m.1 * p.1 + m.2 * p.2)}.Finite := by
    by_contra h
    obtain ⟨p, hp⟩ := Set.Infinite.nonempty h
    refine h (((Set.finite_singleton (-p)).insert p).subset fun q hq ↦ ?_)
    have he : p.1 * q.2 = p.2 * q.1 := by
      have h : (p.1 : K) * q.2 = (p.2 : K) * q.1 := by
        apply mul_left_cancel₀ hkm
        linear_combination (m.1 * q.1 + m.2 * q.2) * hp.2 - (m.1 * p.1 + m.2 * p.2) * hq.2
      exact_mod_cast h
    rcases Int.eq_or_eq_neg_of_isCoprime_mul_eq hp.1 hq.1 he with h | h
    · exact .inl (Prod.ext h.1 h.2)
    · exact .inr (Prod.ext h.1 h.2)
  refine ((finite_setOf_unit_add_unit_eq_one D a b).biUnion
    (fun u _ ↦ fiber (u.1 : K))).subset ?_
  rintro p ⟨hp, hu⟩
  obtain ⟨x, hx, ex⟩ := hu k (by simp)
  obtain ⟨y, hy, ey⟩ := hu l (by simp)
  obtain ⟨z, hz, ez⟩ := hu m (by simp)
  refine Set.mem_iUnion₂.mpr ⟨(x / z, y / z), ⟨div_mem hx hz, div_mem hy hz, ?_⟩, hp, ?_⟩
  · -- Siegel's identity, with determinants in place of differences of roots.
    simp only [a, b, Units.val_mk0, Units.val_div_eq_div_val]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
      div_eq_one_iff_eq (mul_ne_zero hkl z.ne_zero),
      ex, ey, ez]
    ring
  · rw [Units.val_div_eq_div_val, ← ex, ← ez, div_mul_cancel₀ _ z.ne_zero]

/-- Outside finitely many places the scalar and the primes are units and every coefficient
is integral. This exceptional set is independent of the point and the exponents. -/
private theorem eventually_linear_units {a : K} (ha : a ≠ 0) (T : Finset (K × K))
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ (x y : ℤ) (z : S → ℤ),
      v.valuation K (a * ∏ r ∈ T, (r.1 * x + r.2 * y)) =
        v.valuation K (∏ p : S, ((p : ℕ) : K) ^ z p) →
      ∀ r ∈ T, v.valuation K (r.1 * x + r.2 * y) = 1 := by
  have unit {c : K} (hc : c ≠ 0) :
      ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, v.valuation K c = 1 :=
    eventually_cofinite.mpr (HeightOneSpectrum.finite_setOfPred_valuation_ne_one hc)
  have integral (c : K) :
      ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, v.valuation K c ≤ 1 := by
    simpa only [eventually_cofinite, not_le, HeightOneSpectrum.Support] using
      HeightOneSpectrum.Support.finite (𝓞 K) c
  have factors : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ r ∈ T, v.valuation K r.1 ≤ 1 ∧ v.valuation K r.2 ≤ 1 :=
    (eventually_all_finset T).mpr fun r _ ↦ (integral r.1).and (integral r.2)
  have primes : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ p : S, v.valuation K (p.val : K) = 1 :=
    eventually_all.mpr fun p ↦ unit (Nat.cast_ne_zero.mpr (hS p p.property).ne_zero)
  filter_upwards [unit ha, factors, primes] with v hva hvT hvS x y z h
  have hint (n : ℤ) : v.valuation K (n : K) ≤ 1 := by
    simpa only [map_intCast] using v.valuation_le_one (K := K) (n : 𝓞 K)
  simp only [map_mul, hva, one_mul, map_prod, map_zpow₀, hvS, one_zpow, prod_const_one] at h
  refine (Finset.prod_eq_one_iff_of_le_one ?_).mp h
  intro r hr
  apply (v.valuation K).map_add_le <;> rw [map_mul]
  · exact (mul_le_of_le_one_left zero_le (hvT r hr).1).trans (hint x)
  · exact (mul_le_of_le_one_left zero_le (hvT r hr).2).trans (hint y)

/-- Apply the unit equation to three factors of the split form. -/
private theorem finite_of_split (f : ℤ × ℤ → ℤ) {a : K} (ha : a ≠ 0)
    {T : Finset (K × K)} (hT : 2 < #T)
    (hdet : (T : Set (K × K)).Pairwise fun k l ↦ k.1 * l.2 - k.2 * l.1 ≠ 0)
    (hfac : ∀ p, (f p : K) = a * ∏ r ∈ T, (r.1 * p.1 + r.2 * p.2))
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    {p : ℤ × ℤ | IsCoprime p.1 p.2 ∧ ∃ z : S → ℤ,
      ((|f p| : ℤ) : ℚ) = ∏ q : S, ((q : ℕ) : ℚ) ^ z q}.Finite := by
  classical
  obtain ⟨k, l, m, hk, hl, hm, hkl, hkm, hlm⟩ := two_lt_card_iff.mp hT
  have hD := eventually_cofinite.mp (eventually_linear_units ha T hS)
  refine (finite_linear_units hD.toFinset (hdet hk hl hkl) (hdet hk hm hkm)
    (hdet hm hl hlm.symm)).subset ?_
  rintro p ⟨hp, z, he⟩
  have heK := congrArg (algebraMap ℚ K) he
  simp only [map_intCast, map_prod, map_zpow₀, map_natCast] at heK
  have hn : (f p : K) ≠ 0 := by
    have hprod : ∏ q : S, ((q : ℕ) : K) ^ z q ≠ 0 := prod_ne_zero_iff.mpr fun q _ ↦
      zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hS q q.property).ne_zero)
    rw [← heK] at hprod
    simpa using hprod
  rw [hfac p, mul_ne_zero_iff, prod_ne_zero_iff] at hn
  refine ⟨hp, fun r hr ↦ ?_⟩
  have hrT : r ∈ T := by
    rcases hr with rfl | rfl | rfl
    · exact hk
    · exact hl
    · exact hm
  refine ⟨Units.mk0 _ (hn.2 r hrT), fun v hv ↦ ?_, rfl⟩
  simp only [mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
  refine hv p.1 p.2 z ?_ r hrT
  rw [← hfac p, ← heK]
  rcases abs_choice (f p) with h | h <;> simp [h]

end TauCeti.NumberField

namespace MvPolynomial

/-- **Mahler's theorem on Thue–Mahler equations.** For an integral binary form of degree
at least three that is squarefree over the rationals, there are only finitely many primitive
pairs with absolute value of the form equal to a product of powers of the given primes.
The integer exponents are included in the solution. For an empty prime set this gives
finiteness for absolute value one. -/
public theorem finite_thueMahler (F : MvPolynomial (Fin 2) ℤ) {n : ℕ} (hn : 3 ≤ n)
    (hF : F.IsHomogeneous n) (hsq : Squarefree (F.map (Int.castRingHom ℚ)))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    {xz : (ℤ × ℤ) × (S → ℤ) | IsCoprime xz.1.1 xz.1.2 ∧
      ((|eval ![xz.1.1, xz.1.2] F| : ℤ) : ℚ) = ∏ p : S, ((p : ℕ) : ℚ) ^ xz.2 p}.Finite := by
  let g : Polynomial ℚ := aeval ![Polynomial.X, 1] (F.map (Int.castRingHom ℚ))
  let K := g.SplittingField
  have hQ := hF.map (Int.castRingHom ℚ)
  obtain ⟨a, ha, T, hT, hdet, -, hfac⟩ :=
    (hQ.map (algebraMap ℚ K)).exists_linear_factors
      (by
        rw [aeval_X_one_map]
        exact (Polynomial.SplittingField.splits g).natDegree_eq_card_roots.symm)
      (fun a b _ ↦ hQ.not_sq_dvd_map_of_squarefree hsq _ a b)
  have hcast (p : ℤ × ℤ) : (eval ![p.1, p.2] F : K) =
      a * ∏ r ∈ T, (r.1 * p.1 + r.2 * p.2) := by
    have h := congrArg (eval ((algebraMap ℚ K) ∘ Int.castRingHom ℚ ∘ ![p.1, p.2])) hfac
    rw [← map_eval, ← map_eval] at h
    simpa using h
  refine Set.Finite.of_injOn (f := Prod.fst) ?_ ?_
    (TauCeti.NumberField.finite_of_split (fun p ↦ eval ![p.1, p.2] F)
      ha (hT.symm ▸ hn) hdet hcast hS)
  · exact fun x hx ↦ ⟨hx.1, x.2, hx.2⟩
  -- Recover the exponents from the rational S-unit with positive sign.
  rintro ⟨p, z⟩ ⟨-, hz⟩ ⟨q, w⟩ ⟨-, hw⟩ (rfl : p = q)
  have h : (TauCeti.sUnitsRatMulEquiv hS).symm (1, Multiplicative.ofAdd z) =
      (TauCeti.sUnitsRatMulEquiv hS).symm (1, Multiplicative.ofAdd w) := by
    apply Subtype.ext
    apply Units.ext
    simpa using hz.symm.trans hw
  have he := (TauCeti.sUnitsRatMulEquiv hS).symm.injective h
  exact Prod.ext rfl (congrArg (fun t ↦ t.2.toAdd) he)

end MvPolynomial
