/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Base change of irreducible polynomials over finite fields

Let `k ⊆ k'` be finite fields of degree `l = [k' : k]`, and let `P ∈ k[X]` be monic irreducible of
degree `m` with a root `x` in an extension field `K` of `k'`. Put `d = gcd(m, l)`.

Over `k'`, the minimal polynomial of `x` has degree `m / d`
(`Irreducible.natDegree_minpoly_baseChange`), the `d` polynomials
`minpoly k' (x ^ |k| ^ i)` (`0 ≤ i < d`) are pairwise distinct
(`Irreducible.pairwise_ne_minpoly_pow_card_pow`), and their product is `P.map (algebraMap k k')`
(`Irreducible.map_eq_prod_minpoly_pow_card_pow`).

In particular:
* When `gcd(m, l) = 1` (e.g. `l` prime and `l ∤ m`), `P.map (algebraMap k k')` remains irreducible
  (`Irreducible.map_of_coprime_finrank`) and equals `minpoly k' x`
  (`Irreducible.map_eq_minpoly_of_coprime_finrank`).
* When `l ∣ m`, each factor `minpoly k' (x ^ |k| ^ i)` (`0 ≤ i < l`) has degree `m / l`, so
  `|k'| ^ (m / l) = |k| ^ m` (`Irreducible.card_pow_natDegree_minpoly_eq_of_dvd`).

## Main results

* `Irreducible.natDegree_minpoly_baseChange`: `(minpoly k' x).natDegree = P.natDegree / gcd(m, l)`.
* `Irreducible.pairwise_ne_minpoly_pow_card_pow`: the `gcd(m, l)` minimal polynomials
  `minpoly k' (x ^ |k| ^ i)` are pairwise distinct.
* `Irreducible.map_eq_prod_minpoly_pow_card_pow`: factorization of `P.map (algebraMap k k')` into
  the `gcd(m, l)` minimal polynomials `minpoly k' (x ^ |k| ^ i)`.
* `Irreducible.map_eq_minpoly_of_coprime_finrank` and `Irreducible.map_of_coprime_finrank`:
  irreducibility of `P.map (algebraMap k k')` when `Nat.Coprime P.natDegree (Module.finrank k k')`.
* `Irreducible.card_pow_natDegree_minpoly_eq_of_dvd`: `|k'| ^ deg(minpoly k' (x ^ |k|^i)) = |k|^m`
  when `Module.finrank k k' ∣ P.natDegree`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press (1997),
  Theorem 3.46.
-/

public section

open Polynomial TauCeti.FiniteField
open scoped BigOperators

namespace Irreducible

variable {k k' K : Type*} [Field k] [Finite k] [Field k'] [Finite k'] [Algebra k k']
  [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]

/-- Over a finite field extension `k'/k`, a root `x ∈ K` of an irreducible polynomial `P ∈ k[X]`
has `k'`-minimal polynomial of degree `P.natDegree / gcd(P.natDegree, [k' : k])`. -/
theorem natDegree_minpoly_baseChange {P : k[X]} (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) :
    (minpoly k' x).natDegree = P.natDegree / Nat.gcd P.natDegree (Module.finrank k k') := by
  classical
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  have : Module.Finite k k' := Module.Finite.of_finite
  have hx_int : IsIntegral k' x :=
    IsIntegral.tower_top (R := k)
      ⟨normalize P, monic_normalize hP.ne_zero,
        by rw [normalize_apply, eval₂_mul, ← aeval_def, hx, zero_mul]⟩
  have hQ_irr : Irreducible (minpoly k' x) := minpoly.irreducible hx_int
  have hcard : Fintype.card k' = Fintype.card k ^ Module.finrank k k' := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := k) (V := k')]
  set m := P.natDegree
  set l := Module.finrank k k'
  set d := Nat.gcd m l
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left l hP.natDegree_pos
  have hdvd_iff (n : ℕ) : m ∣ l * n ↔ m / d ∣ n := by
    constructor
    · intro h
      have h' : d * (m / d) ∣ d * ((l / d) * n) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m l), ← mul_assoc,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)]
        exact h
      exact (Nat.coprime_div_gcd_div_gcd hd_pos).dvd_of_dvd_mul_left
        ((Nat.mul_dvd_mul_iff_left hd_pos).mp h')
    · rintro ⟨t, rfl⟩
      refine ⟨(l / d) * t, ?_⟩
      calc l * (m / d * t) = (l / d * d) * (m / d * t) := by
            rw [Nat.div_mul_cancel (Nat.gcd_dvd_right m l)]
        _ = (d * (m / d)) * (l / d * t) := by ring
        _ = m * (l / d * t) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m l)]
  have hiff (n : ℕ) : (minpoly k' x).natDegree ∣ n ↔ m / d ∣ n := by
    rw [← pow_card_pow_eq_self_iff hQ_irr (minpoly.aeval k' x), hcard, ← pow_mul,
      pow_card_pow_eq_self_iff hP hx, hdvd_iff]
  exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)

/-- For an irreducible polynomial `P ∈ k[X]` with root `x ∈ K`, the `gcd(deg P, [k' : k])`
minimal polynomials `minpoly k' (x ^ |k| ^ i)` are pairwise distinct. -/
theorem pairwise_ne_minpoly_pow_card_pow {P : k[X]} (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) :
    Function.Injective fun i : Fin (Nat.gcd P.natDegree (Module.finrank k k')) ↦
      minpoly k' (x ^ (Nat.card k ^ (i : ℕ))) := by
  classical
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  have : Module.Finite k k' := Module.Finite.of_finite
  have hcard : Fintype.card k' = Fintype.card k ^ Module.finrank k k' := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := k) (V := k')]
  intro i j hij
  dsimp only at hij
  have hx_i : aeval (x ^ (Nat.card k ^ (i : ℕ))) P = 0 := aeval_pow_card_pow_eq_zero hx i
  have hQ_i : Irreducible (minpoly k' (x ^ (Nat.card k ^ (i : ℕ)))) :=
    minpoly.irreducible (IsIntegral.tower_top (R := k)
      ⟨normalize P, monic_normalize hP.ne_zero,
        by rw [normalize_apply, eval₂_mul, ← aeval_def, hx_i, zero_mul]⟩)
  have hmem : x ^ (Nat.card k ^ (j : ℕ)) ∈
      (minpoly k' (x ^ (Nat.card k ^ (i : ℕ)))).aroots K := by
    rw [mem_aroots]
    refine ⟨hQ_i.ne_zero, ?_⟩
    rw [hij]
    exact minpoly.aeval k' _
  rw [aroots_eq_map_pow_card_pow hQ_i (minpoly.aeval k' _), Multiset.mem_map] at hmem
  obtain ⟨r, -, hr⟩ := hmem
  rw [hcard, ← pow_mul, ← pow_mul, Nat.card_eq_fintype_card, ← pow_add,
    pow_card_pow_eq_pow_card_pow_iff hP hx] at hr
  have hdvd : Nat.gcd P.natDegree (Module.finrank k k') ∣ P.natDegree := Nat.gcd_dvd_left _ _
  have hdvd_l : Nat.gcd P.natDegree (Module.finrank k k') ∣ Module.finrank k k' :=
    Nat.gcd_dvd_right _ _
  have hmod : (i : ℕ) ≡ (j : ℕ) [MOD Nat.gcd P.natDegree (Module.finrank k k')] := by
    have h1 := hr.of_dvd hdvd
    have h2 : Module.finrank k k' * r ≡ 0 [MOD Nat.gcd P.natDegree (Module.finrank k k')] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdvd_l r)
    simpa using (Nat.ModEq.add_left (i : ℕ) h2).symm.trans h1
  exact Fin.ext (by
    rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact hmod)

/-- Over a finite field extension `k'/k`, a monic irreducible polynomial `P ∈ k[X]` with root
`x ∈ K` factors in `k'[X]` as the product of the `gcd(deg P, [k' : k])` distinct minimal
polynomials `minpoly k' (x ^ |k| ^ i)`. -/
theorem map_eq_prod_minpoly_pow_card_pow {P : k[X]} (hP : Irreducible P) (hPm : P.Monic) {x : K}
    (hx : aeval x P = 0) :
    P.map (algebraMap k k') =
      ∏ i : Fin (Nat.gcd P.natDegree (Module.finrank k k')),
        minpoly k' (x ^ (Nat.card k ^ (i : ℕ))) := by
  have : Module.Finite k k' := Module.Finite.of_finite
  set d := Nat.gcd P.natDegree (Module.finrank k k')
  let Q : Fin d → k'[X] := fun i ↦ minpoly k' (x ^ (Nat.card k ^ (i : ℕ)))
  have hQ_irr (i : Fin d) : Irreducible (Q i) :=
    minpoly.irreducible (IsIntegral.tower_top (R := k)
      ⟨P, hPm, aeval_pow_card_pow_eq_zero hx i⟩)
  have hQ_monic (i : Fin d) : (Q i).Monic :=
    minpoly.monic (IsIntegral.tower_top (R := k) ⟨P, hPm, aeval_pow_card_pow_eq_zero hx i⟩)
  have hQ_dvd (i : Fin d) : Q i ∣ P.map (algebraMap k k') :=
    minpoly.dvd k' _ (by rw [aeval_map_algebraMap]; exact aeval_pow_card_pow_eq_zero hx i)
  have hprod_dvd : (∏ i : Fin d, Q i) ∣ P.map (algebraMap k k') := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) (fun i _ ↦ hQ_dvd i)
    refine (hQ_irr i).coprime_iff_not_dvd.mpr fun h ↦ hij ?_
    have hassoc := (hQ_irr i).associated_of_dvd (hQ_irr j) h
    exact hP.pairwise_ne_minpoly_pow_card_pow hx
      (eq_of_monic_of_associated (hQ_monic i) (hQ_monic j) hassoc)
  have hdeg : (∏ i : Fin d, Q i).natDegree = (P.map (algebraMap k k')).natDegree := by
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ hQ_monic i),
      natDegree_map_eq_of_injective (algebraMap k k').injective]
    simp only [Q, hP.natDegree_minpoly_baseChange (aeval_pow_card_pow_eq_zero hx _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ ↦ hQ_monic i)
    (hPm.map _) hprod_dvd hdeg.ge

/-- When `deg P` is coprime to `[k' : k]`, a monic irreducible `P ∈ k[X]` with root `x ∈ K`
remains the `k'`-minimal polynomial of `x`. -/
theorem map_eq_minpoly_of_coprime_finrank {P : k[X]} (hP : Irreducible P) (hPm : P.Monic)
    (hcop : Nat.Coprime P.natDegree (Module.finrank k k')) {x : K} (hx : aeval x P = 0) :
    P.map (algebraMap k k') = minpoly k' x := by
  have h := hP.map_eq_prod_minpoly_pow_card_pow (k' := k') hPm hx
  rw [hcop.gcd_eq_one] at h
  simpa using h

/-- An irreducible polynomial `P ∈ k[X]` over a finite field remains irreducible over a finite
extension `k'/k` whenever `Nat.Coprime P.natDegree (Module.finrank k k')`. -/
theorem map_of_coprime_finrank {P : k[X]} (hP : Irreducible P)
    (hcop : Nat.Coprime P.natDegree (Module.finrank k k')) :
    Irreducible (P.map (algebraMap k k')) := by
  classical
  have hPm : (normalize P).Monic := monic_normalize hP.ne_zero
  have hP_norm : Irreducible (normalize P) := (associated_normalize P).irreducible hP
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure k') (normalize P)
    (by simp [degree_eq_natDegree hP_norm.ne_zero, hP.natDegree_pos.ne'])
  have hmap := hP_norm.map_eq_minpoly_of_coprime_finrank (k' := k') hPm (by simpa using hcop) hx
  have hirr : Irreducible ((normalize P).map (algebraMap k k')) := by
    rw [hmap]
    exact minpoly.irreducible (IsIntegral.tower_top (R := k) ⟨normalize P, hPm, hx⟩)
  exact ((associated_normalize P).symm.map (mapRingHom (algebraMap k k'))).irreducible hirr

/-- When `[k' : k] ∣ deg P`, every factor `minpoly k' (x ^ |k| ^ i)` of `P.map (algebraMap k k')`
generates a field of the same cardinality `|k| ^ deg P`. -/
theorem card_pow_natDegree_minpoly_eq_of_dvd {P : k[X]} (hP : Irreducible P)
    (hdvd : Module.finrank k k' ∣ P.natDegree) {x : K} (hx : aeval x P = 0) (i : ℕ) :
    Nat.card k' ^ (minpoly k' (x ^ (Nat.card k ^ i))).natDegree = Nat.card k ^ P.natDegree := by
  have : Module.Finite k k' := Module.Finite.of_finite
  rw [hP.natDegree_minpoly_baseChange (aeval_pow_card_pow_eq_zero hx i),
    Nat.gcd_eq_right hdvd, Module.natCard_eq_pow_finrank (K := k) (V := k'), ← pow_mul,
    Nat.mul_div_cancel' hdvd]

end Irreducible
