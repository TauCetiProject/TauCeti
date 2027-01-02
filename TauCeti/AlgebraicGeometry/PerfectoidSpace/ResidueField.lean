/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Integers
public import TauCeti.RingTheory.Perfectoid.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Basic

import TauCeti.AlgebraicGeometry.PerfectoidSpace.SpaTilt
import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.Perfectoid.Integral.Map
import TauCeti.RingTheory.Perfectoid.Pair
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.Precision

/-!
# Completed residue fields of perfectoid Tate rings

Let `A` be a perfectoid Tate ring at a prime `p`, `A⁺` a ring of integral elements and `x` a point
of `Spa (A, A⁺)`. The completed residue field of `x` is again a perfectoid Tate ring, and its
valuation ring is an integral perfectoid ring. The point `x` may have any rank.

The valuation ring is integrally closed, so the only point is that Frobenius is surjective modulo a
pseudouniformiser. Elements of the completed residue field are approximated by fractions `a / s` of
elements of `A`. By the approximation lemma, `a` and `s` can be replaced by sharps of elements of
the tilt of `A`, and sharps have `p`-th roots.

## Main results

* `TauCeti.PerfectoidSpace.isPerfectoidTateRing_residueFieldCompletion`: the completed residue field
  at a point of the adic spectrum of a perfectoid Tate ring is a perfectoid Tate ring.
* `TauCeti.PerfectoidSpace.isIntegralPerfectoid_residueFieldIntegers`: its valuation ring is an
  integral perfectoid ring.

## References

* P. Scholze, *Perfectoid spaces*, Corollary 6.7.
* P. Scholze, [*Étale cohomology of diamonds*](https://arxiv.org/abs/1709.07343), §7.
-/

public section

namespace TauCeti.PerfectoidSpace

open Huber Perfectoid ValuationSpectrum
open scoped ResidueFieldIntegers

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

variable [IsPerfectoidTateRing p A] (P : Pair A) (x : spa P.plus)

/-- A fraction `a / s` of value at most one in the completed residue field is a `p`-th power up to
an error of value at most `|p|`: replace `a` and `s` by sharps. -/
private theorem exists_valued_div_sub_pow_le {a s : A} (hs : x.val.valuation s ≠ 0)
    (ha : x.val.valuation a ≤ x.val.valuation s) :
    ∃ y, Valued.v (residueFieldCompletionMap x.val a / residueFieldCompletionMap x.val s - y ^ p) ≤
      x.val.valuation p := by
  have := IsPerfectoidTateRing.isUniform p (R := A)
  have hp := IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p (R := A)
  have : Fact (IsTopologicallyNilpotent (p : A)) := ⟨hp⟩
  have hx : x.val.valuation.IsContinuous :=
    (isContinuous_def _).mp ((mem_spa_iff _ _).mp x.property).1
  have hp1 : x.val.valuation p < 1 := hx.lt_one_of_isTopologicallyNilpotent hp
  -- a unit `c` with `|c(x)| ≤ |s(x)|`, for the approximation lemma
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨n, hn⟩ := (hx.cofinalValue_of_isTopologicallyNilpotent
    hϖ.isTopologicallyNilpotent).exists_pow_lt hs
  have hcs : x.val.valuation (ϖ ^ n) ≤ x.val.valuation s := by rw [map_pow]; exact hn.le
  obtain ⟨a', ha'⟩ :=
    exists_forall_valuation_sub_coeff_zero_le (p := p) P a (hϖ.isUnit.pow n)
  obtain ⟨s', hs'⟩ :=
    exists_forall_valuation_sub_coeff_zero_le (p := p) P s (hϖ.isUnit.pow n)
  obtain ⟨ha₁, -⟩ := ha' x.val x.property
  obtain ⟨hs₁, -⟩ := hs' x.val x.property
  rw [max_eq_left hcs] at hs₁
  replace ha₁ : x.val.valuation (a - uniformTilt.coeff p A 0 a') ≤
      x.val.valuation p * x.val.valuation s :=
    ha₁.trans (by gcongr; exact max_le ha hcs)
  have hs₂ : x.val.valuation (uniformTilt.coeff p A 0 s') = x.val.valuation s := by
    have := x.val.valuation.map_sub_eq_of_lt_left
      (hs₁.trans_lt (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr hs) hp1))
    simpa using this
  set φ := residueFieldCompletionMap x.val
  have hroot (b : uniformTilt p A) :
      φ (uniformTilt.coeff p A 1 b) ^ p = φ (uniformTilt.coeff p A 0 b) := by
    rw [← map_pow, uniformTilt.coeff_pow_p]
  refine ⟨φ (uniformTilt.coeff p A 1 a') / φ (uniformTilt.coeff p A 1 s'), ?_⟩
  rw [div_pow, hroot, hroot]
  have hv (b : A) : Valued.v (φ b) = x.val.valuation b := valued_residueFieldCompletionMap _ _
  have hs0 := pos_iff_ne_zero.mpr hs
  rw [← hv, map_sub] at ha₁ hs₁
  refine (Valued.v.map_div_sub_div_le ha₁ hs₁
    (by rw [hv, hs₂]; exact mul_lt_of_lt_one_left hs0 hp1)).trans ?_
  rw [hv, hv, hs₂]
  refine max_le ?_ (mul_div_cancel_right₀ _ hs).le
  calc x.val.valuation a * (x.val.valuation p * x.val.valuation s / x.val.valuation s ^ 2)
      ≤ x.val.valuation s * (x.val.valuation p * x.val.valuation s / x.val.valuation s ^ 2) := by
        gcongr
    _ = x.val.valuation p := by field_simp

/-- **The completed residue fields of a perfectoid Tate ring are perfectoid**, at every point of its
adic spectrum, whatever the rank. -/
instance isPerfectoidTateRing_residueFieldCompletion :
    IsPerfectoidTateRing p (residueFieldValuation x.val).Completion := by
  obtain ⟨ϖ, hϖ, c, hc, -⟩ :=
    P.isRingOfIntegralElements.exists_pseudoUniformizer_natCast_eq_pow_mul (p := p)
  let v := Valued.v (R := (residueFieldValuation x.val).Completion)
  have hV := (residueFieldCompletionPair x.val).isRingOfIntegralElements
  let e := ResidueFieldIntegers.ringEquivPlus P x
  let ϖ' := e (algebraMap P.plus _ ϖ)
  have hϖ' : IsPseudoUniformizer (ϖ' : (residueFieldValuation x.val).Completion) := by
    rw [ResidueFieldIntegers.coe_ringEquivPlus]
    exact ResidueFieldIntegers.isPseudoUniformizer_algebraMap (O := P.plus)
      hϖ.isTopologicallyNilpotent (ResidueFieldIntegers.algebraMap_ne_zero hϖ.isUnit)
  have hint : v.Integers (residueFieldCompletionPair x.val).plus := by
    rw [residueFieldCompletionPair_plus]
    -- the elements and the algebra structure of a valuation subring are by definition those of the
    -- underlying subring
    exact Valuation.valuationSubring.integers _
  have hdvd : ϖ' ^ p ∣ (p : (residueFieldCompletionPair x.val).plus) := by
    simpa [ϖ'] using map_dvd (e.toRingHom.comp (algebraMap P.plus _)) (Dvd.intro c hc.symm)
  have hp : x.val.valuation p ≤ v (algebraMap _ _ (ϖ' ^ p)) := by
    have h := hint.le_iff_dvd.2 hdvd
    rwa [map_natCast, ← map_natCast (residueFieldCompletionMap x.val),
      valued_residueFieldCompletionMap] at h
  have := hV.isIntegrallyClosedIn
  refine .of_bijective_frobeniusModPow hV.isOpen
    (by rw [residueFieldCompletionPair_plus]; exact isBounded_valuationSubring _) hϖ' hdvd
    ⟨frobeniusModPow_injective (B := (residueFieldValuation x.val).Completion) hdvd hϖ'.isUnit,
      (frobeniusModPow_surjective_iff hdvd).mpr fun z ↦ ?_⟩
  have hz : v (algebraMap _ (residueFieldValuation x.val).Completion z) ≤ 1 := hint.map_le_one z
  have hϖ1 := hint.map_le_one (ϖ' ^ p)
  -- approximate `z` by a fraction, and that fraction by a `p`-th power
  obtain ⟨a, s, hs, has⟩ := exists_valued_sub_div_le x.val
    (algebraMap _ _ z) (c := algebraMap _ _ (ϖ' ^ p))
    (by rw [map_pow]; exact (hϖ'.isUnit.pow p).ne_zero)
  have has1 : x.val.valuation a ≤ x.val.valuation s := by
    have := v.map_sub_le hz (has.trans hϖ1)
    rwa [sub_sub_cancel, map_div₀, valued_residueFieldCompletionMap,
      valued_residueFieldCompletionMap, div_le_one₀ (pos_iff_ne_zero.mpr hs)] at this
  obtain ⟨y, hy⟩ := exists_valued_div_sub_pow_le (p := p) P x hs has1
  have hzy := v.map_add_le has (hy.trans hp)
  rw [sub_add_sub_cancel] at hzy
  have hy1 : v y ≤ 1 := by
    have := v.map_sub_le hz (hzy.trans hϖ1)
    rw [sub_sub_cancel, map_pow] at this
    exact (pow_le_one_iff (Fact.out : p.Prime).ne_zero).mp this
  obtain ⟨y, rfl⟩ := hint.exists_of_le_one hy1
  exact ⟨y, hint.dvd_of_le (by rwa [map_sub, map_pow])⟩

/-- **The valuation ring of the completed residue field is integral perfectoid**, at every point of
the adic spectrum of a perfectoid Tate ring. -/
instance isIntegralPerfectoid_residueFieldIntegers :
    IsIntegralPerfectoid p (ResidueFieldIntegers P x) :=
  have := (residueFieldCompletionPair x.val).isRingOfIntegralElements.isIntegralPerfectoid (p := p)
  .of_ringEquiv (ResidueFieldIntegers.ringEquivPlus P x).symm

end TauCeti.PerfectoidSpace
