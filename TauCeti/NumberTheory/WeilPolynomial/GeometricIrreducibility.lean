/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Power
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.LinearAlgebra.End.MulGenerator

/-!
# Irreducibility of Weil powers

For a monic irreducible polynomial `P` over a field `k`, the Weil power `TauCeti.weilPower hP r`
is a power of the minimal polynomial of `root P ^ r`. This file derives when it is irreducible,
and defines geometric irreducibility of a monic polynomial: every positive Weil power is
irreducible. These are the polynomial inputs for deciding whether an isogeny class stays simple
over the finite extensions of the base field.

## Main definitions

* `TauCeti.IsGeometricallyIrreducible`: every positive Weil power of `P` is irreducible.

## Main results

* `TauCeti.weilPower_eq_minpoly_pow`: `weilPower hP r` is `minpoly k (root P ^ r)` to the power
  `[k[X]/(P) : k(root P ^ r)]`.
* `TauCeti.irreducible_weilPower_iff_injOn`: if `P` is irreducible and separable, `weilPower hP r`
  is irreducible exactly when `α ↦ α ^ r` is injective on the roots of `P` in a splitting field.
* `TauCeti.isGeometricallyIrreducible_iff_pairwise_not_isOfFinOrder`: such a `P` is geometrically
  irreducible exactly when no ratio of two different roots is a root of unity.
* `TauCeti.isGeometricallyIrreducible_map_iff`: geometric irreducibility over the fraction field
  of an integrally closed domain, such as `ℤ`, can be tested over the domain.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), Chapter 2.
-/

public section

namespace TauCeti

open Polynomial IntermediateField

/-- If a Weil power of a monic polynomial `P` over a commutative ring without zero divisors is
irreducible, then `P` is irreducible. -/
theorem irreducible_of_irreducible_weilPower {R : Type*} [CommRing R] [NoZeroDivisors R]
    {P : R[X]} (hP : P.Monic) {r : ℕ} (h : Irreducible (weilPower hP r)) : Irreducible P := by
  rw [(monic_weilPower hP r).irreducible_iff_natDegree] at h
  refine hP.irreducible_iff_natDegree.mpr ⟨?_, fun f g hf hg hfg ↦ ?_⟩
  · rintro rfl
    exact h.1 ((monic_weilPower hP r).natDegree_eq_zero.mp (by simp))
  · subst hfg
    simpa using h.2 _ _ (monic_weilPower hf r) (monic_weilPower hg r) (weilPower_mul hf hg r).symm

/-- Irreducibility of the `r * s`-th Weil power implies irreducibility of the `r`-th one. -/
theorem irreducible_weilPower_of_irreducible_weilPower_mul {R : Type*} [CommRing R]
    [NoZeroDivisors R] {P : R[X]} (hP : P.Monic) {r s : ℕ}
    (h : Irreducible (weilPower hP (r * s))) : Irreducible (weilPower hP r) :=
  irreducible_of_irreducible_weilPower (monic_weilPower hP r) (r := s) (by simpa using h)

variable {k : Type*} [Field k] {P : k[X]}

/-- For a monic irreducible polynomial `P`, the `r`-th Weil power is the minimal polynomial of
`root P ^ r` raised to the degree of `k[X]/(P)` over `k(root P ^ r)`. -/
theorem weilPower_eq_minpoly_pow (hP : P.Monic) [Fact (Irreducible P)] (r : ℕ) :
    weilPower hP r =
      minpoly k (AdjoinRoot.root P ^ r) ^
        Module.finrank k⟮AdjoinRoot.root P ^ r⟯ (AdjoinRoot P) := by
  have := (AdjoinRoot.powerBasis' hP).finite
  rw [weilPower_def, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix,
    charpoly_lmul_eq_minpoly_pow]

/-- A Weil power of a monic irreducible polynomial over a field is a positive power of a monic
irreducible polynomial. -/
theorem exists_weilPower_eq_pow_of_irreducible (hP : P.Monic) (hPi : Irreducible P) (r : ℕ) :
    ∃ (m : k[X]) (e : ℕ), m.Monic ∧ Irreducible m ∧ 0 < e ∧ weilPower hP r = m ^ e := by
  have := Fact.mk hPi
  have := (AdjoinRoot.powerBasis' hP).finite
  have hint : IsIntegral k (AdjoinRoot.root P ^ r) := .of_finite k _
  exact ⟨_, _, minpoly.monic hint, minpoly.irreducible hint, Module.finrank_pos,
    weilPower_eq_minpoly_pow hP r⟩

/-- A Weil power of a monic irreducible polynomial over a field is squarefree exactly when it is
irreducible. -/
theorem squarefree_weilPower_iff_irreducible (hP : P.Monic) (hPi : Irreducible P) (r : ℕ) :
    Squarefree (weilPower hP r) ↔ Irreducible (weilPower hP r) := by
  refine ⟨fun h ↦ ?_, Irreducible.squarefree⟩
  obtain ⟨m, e, -, hm, he, heq⟩ := exists_weilPower_eq_pow_of_irreducible hP hPi r
  rw [heq] at h ⊢
  obtain rfl | rfl := h.eq_zero_or_one_of_pow_of_not_isUnit hm.not_isUnit
  · exact absurd he (lt_irrefl 0)
  · rwa [pow_one]

/-- If the `r`-th Weil power of `P` is irreducible, then `α ↦ α ^ r` is injective on the roots of
`P` in any domain over `k`. -/
theorem injOn_pow_rootSet_of_irreducible_weilPower (hP : P.Monic) {r : ℕ}
    (h : Irreducible (weilPower hP r)) (L : Type*) [CommRing L] [IsDomain L] [Algebra k L] :
    Set.InjOn (· ^ r) (P.rootSet L) := by
  have := Fact.mk (irreducible_of_irreducible_weilPower hP h)
  have := (AdjoinRoot.powerBasis' hP).finite
  have hint : IsIntegral k (AdjoinRoot.root P ^ r) := .of_finite k _
  rw [weilPower_eq_minpoly_pow hP r] at h
  have htop : k⟮AdjoinRoot.root P ^ r⟯ = ⊤ :=
    finrank_eq_one_iff_eq_top.mp (by_contra fun hne ↦ not_irreducible_pow hne h)
  -- So the root of `P` is a polynomial `g` in its `r`-th power.
  have hmem : AdjoinRoot.root P ∈ Algebra.adjoin k {AdjoinRoot.root P ^ r} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨g, hg⟩ := hmem
  have hdvd : P ∣ g.comp (X ^ r) - X := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, aeval_comp, aeval_X_pow, aeval_X,
      sub_eq_zero]
    exact hg
  have key : ∀ α ∈ P.rootSet L, aeval (α ^ r) g = α := fun α hα ↦ by
    have := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (mem_rootSet.mp hα).2
    rwa [map_sub, aeval_comp, aeval_X_pow, aeval_X, sub_eq_zero] at this
  intro α hα β hβ hαβ
  rw [← key α hα, ← key β hβ]
  exact congrArg (fun x ↦ aeval x g) hαβ

/-- For a monic irreducible separable polynomial `P` which splits over a field `L`, the `r`-th
Weil power is irreducible exactly when `α ↦ α ^ r` is injective on the roots of `P` in `L`. -/
theorem irreducible_weilPower_iff_injOn (hP : P.Monic) (hPi : Irreducible P) (hsep : P.Separable)
    {L : Type*} [Field L] [Algebra k L] (hs : (P.map (algebraMap k L)).Splits) (r : ℕ) :
    Irreducible (weilPower hP r) ↔ Set.InjOn (· ^ r) (P.rootSet L) := by
  refine ⟨fun h ↦ injOn_pow_rootSet_of_irreducible_weilPower hP h L, fun h ↦ ?_⟩
  have hsr : ((weilPower hP r).map (algebraMap k L)).Splits := by
    rw [map_weilPower_of_splits hP hs]
    refine Splits.multisetProd fun f hf ↦ ?_
    obtain ⟨α, -, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have hnodup : ((weilPower hP r).aroots L).Nodup := by
    rw [aroots_weilPower_of_splits hP hs]
    refine ((nodup_aroots_iff_of_splits hP.ne_zero hs).mpr hsep).map_on fun α hα β hβ hαβ ↦ ?_
    exact h (mem_rootSet'.mpr (mem_aroots'.mp hα)) (mem_rootSet'.mpr (mem_aroots'.mp hβ)) hαβ
  rw [← squarefree_weilPower_iff_irreducible hP hPi]
  exact ((nodup_aroots_iff_of_splits (monic_weilPower hP r).ne_zero hsr).mp hnodup).squarefree

/-- A monic polynomial `P` over a field is *geometrically irreducible* if every positive Weil power
of `P` is irreducible. For an integer polynomial, use its image over `ℚ`
(`isGeometricallyIrreducible_map_iff`). -/
def IsGeometricallyIrreducible (hP : P.Monic) : Prop :=
  ∀ r, 0 < r → Irreducible (weilPower hP r)

/-- The defining property of `IsGeometricallyIrreducible`. -/
theorem isGeometricallyIrreducible_iff (hP : P.Monic) :
    IsGeometricallyIrreducible hP ↔ ∀ r, 0 < r → Irreducible (weilPower hP r) := by
  rw [IsGeometricallyIrreducible]

/-- A geometrically irreducible polynomial is irreducible. -/
theorem IsGeometricallyIrreducible.irreducible {hP : P.Monic}
    (h : IsGeometricallyIrreducible hP) : Irreducible P := by
  simpa using (isGeometricallyIrreducible_iff hP).mp h 1 one_pos

/-- A monic polynomial of degree one is geometrically irreducible. -/
theorem isGeometricallyIrreducible_of_natDegree_eq_one (hP : P.Monic) (h : P.natDegree = 1) :
    IsGeometricallyIrreducible hP :=
  (isGeometricallyIrreducible_iff hP).mpr fun r _ ↦ irreducible_of_degree_eq_one <| by
    rw [degree_eq_natDegree (monic_weilPower hP r).ne_zero, natDegree_weilPower, h, Nat.cast_one]

/-- The polynomial `1` is not geometrically irreducible. -/
@[simp]
theorem not_isGeometricallyIrreducible_one :
    ¬IsGeometricallyIrreducible (monic_one : (1 : k[X]).Monic) :=
  fun h ↦ not_irreducible_one h.irreducible

/-- Positive Weil powers preserve geometric irreducibility, and reflect it. -/
@[simp]
theorem isGeometricallyIrreducible_weilPower_iff (hP : P.Monic) {r : ℕ} (hr : 0 < r) :
    IsGeometricallyIrreducible (monic_weilPower hP r) ↔ IsGeometricallyIrreducible hP := by
  simp only [isGeometricallyIrreducible_iff, weilPower_weilPower]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ h _ (Nat.mul_pos hr hs)⟩
  exact irreducible_weilPower_of_irreducible_weilPower_mul hP (s := r) (mul_comm r s ▸ h s hs)

/-- A monic irreducible separable polynomial `P` which splits over a field `L` is geometrically
irreducible exactly when no ratio of two different roots of `P` in `L` is a root of unity. -/
theorem isGeometricallyIrreducible_iff_pairwise_not_isOfFinOrder (hP : P.Monic)
    (hPi : Irreducible P) (hsep : P.Separable) {L : Type*} [Field L] [Algebra k L]
    (hs : (P.map (algebraMap k L)).Splits) :
    IsGeometricallyIrreducible hP ↔
      (P.rootSet L).Pairwise fun α β ↦ ¬IsOfFinOrder (α / β) := by
  simp only [isGeometricallyIrreducible_iff,
    irreducible_weilPower_iff_injOn hP hPi hsep hs, isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro h α hα β hβ hne ⟨r, hr, hpow⟩
    have hβ0 : β ≠ 0 := by
      rintro rfl
      simp [hr.ne'] at hpow
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero r hβ0)] at hpow
    exact hne (h r hr hα hβ hpow)
  · intro h r hr α hα β hβ (hαβ : α ^ r = β ^ r)
    by_contra hne
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_pow hr.ne', pow_eq_zero_iff hr.ne'] at hαβ
      exact hne hαβ
    exact h hα hβ hne ⟨r, hr, by rw [div_pow, hαβ, div_self (pow_ne_zero r hβ0)]⟩

/-- Over an integrally closed domain `R` with fraction field `K`, the image in `K[X]` of a monic
polynomial `P` is geometrically irreducible exactly when every positive Weil power of `P` is
irreducible over `R`. -/
theorem isGeometricallyIrreducible_map_iff {R K : Type*} [CommRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {P : R[X]}
    (hP : P.Monic) :
    IsGeometricallyIrreducible (hP.map (algebraMap R K)) ↔
      ∀ r, 0 < r → Irreducible (weilPower hP r) := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain _
  rw [isGeometricallyIrreducible_iff]
  refine forall₂_congr fun r _ ↦ ?_
  rw [← map_weilPower]
  exact ((monic_weilPower hP r).irreducible_iff_irreducible_map_fraction_map).symm

end TauCeti
