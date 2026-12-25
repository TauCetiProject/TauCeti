/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Classification.Basic
public import TauCeti.Algebra.Category.FiniteIsocrystal.Splitting
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Reduced
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Simple
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.Frobenius
import TauCeti.RingTheory.Isocrystal.DecentBasis.LaurentSeries
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.RootsOfUnity.MinimalPeriod

/-!
# Equal-characteristic isocrystals

This file specializes results on finite isocrystals to `k((X))`, with Frobenius fixing `X` and
raising each coefficient to `p^f`.

Every epimorphism of finite isocrystals over `k((X))` has a Frobenius-equivariant
section when `k` is algebraically closed and `f > 0`. The identity on the target is fixed by
Frobenius conjugation. Surjectivity of the Lang map on linear maps into the
kernel gives a fixed lift of this identity, hence an equivariant section.

For perfect `k`, the standard block `D(s, r)` with `π = X` and `r > 0` is simple exactly when `s`
and `r` are coprime: the `X`-adic valuation supplies the hypotheses of
`TauCeti.FiniteIsocrystal.simple_standardBlock_iff`.

For algebraically closed `k` and `f > 0`, every `n ≠ 0` is the minimal period under `σ` of some
constant. So the decompositions of
`TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Reduced` apply over `k((X))`.

For algebraically closed `k`, `f > 0` and `π = X`, every finite isocrystal is the direct sum of the
blocks `D(q.num, q.den)` over the elements `q` of exactly one finite multiset of rational numbers.
This is the Dieudonné–Manin classification of
`TauCeti.Algebra.Category.FiniteIsocrystal.Classification.Basic` for the complete discrete valuation
ring `k⟦X⟧`.

## Main results

* `TauCeti.FiniteIsocrystal.isSplitEpi_of_epi`: epimorphisms split for algebraically closed `k`
  and `f > 0`.
* `TauCeti.FiniteIsocrystal.splittingOfShortExact`: short exact sequences split under the same
  hypotheses.
* `TauCeti.FiniteIsocrystal.exists_minimalPeriod_eq_of_coefficientFrobenius`: every `n ≠ 0` is a
  minimal period under `σ`, for algebraically closed `k` and `f > 0`.
* `TauCeti.FiniteIsocrystal.existsUnique_nonempty_iso_standardBlockSum_of_coefficientFrobenius`: the
  Dieudonné–Manin classification over `k((X))`.
* `TauCeti.FiniteIsocrystal.simple_standardBlock_iff_of_coefficientFrobenius`: for perfect `k`,
  `D(s, r)` with `r > 0` is simple iff `s` and `r` are coprime.
-/

public section

open CategoryTheory Function
open scoped LaurentSeries MonoidalCategory PowerSeries

universe u

namespace TauCeti.FiniteIsocrystal

variable {k E : Type*} [Field k] [CommRing E] [Algebra E k⸨X⸩]
  {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {f : ℕ}
  {σ : k⸨X⸩ ≃ₐ[E] k⸨X⸩} {D D' : FiniteIsocrystal σ}

/-- Every epimorphism of equal-characteristic finite isocrystals over an algebraically
closed residue field splits when Frobenius fixes `X` and raises each coefficient to
`p^f` for `f > 0`. In particular, every short exact sequence of such isocrystals splits. -/
theorem isSplitEpi_of_epi (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f)
    (hf : 0 < f) (g : D ⟶ D') [Epi g] : IsSplitEpi g := by
  apply isSplitEpi_of_surjective_sum_mul_iterate _ g
  intro s a ha
  simpa only [hσ] using
    LaurentSeries.surjective_sum_mul_coefficientFrobenius (p := p) hf a ha

/-- A short exact sequence of finite isocrystals over an algebraically closed residue field
splits for positive coefficient Frobenius. -/
noncomputable def splittingOfShortExact
    (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f)
    (hf : 0 < f) (S : ShortComplex (FiniteIsocrystal σ)) (hS : S.ShortExact) : S.Splitting :=
  splittingOfShortExactOfSurjectiveSumMulIterate (fun s a ha => by
    simpa only [hσ] using
      LaurentSeries.surjective_sum_mul_coefficientFrobenius (p := p) hf a ha) S hS

/-! ### The Dieudonné–Manin classification -/

/-- **The Dieudonné–Manin classification of finite isocrystals over `k((X))`.** Let `k` be
algebraically closed of characteristic `p`, and let `σ` be the `p ^ f`-power Frobenius on
coefficients, with `f > 0`. Every finite isocrystal over `σ` is the direct sum of the standard
blocks `D(q.num, q.den)`, with respect to `X`, over the elements `q` of exactly one finite multiset
of rational numbers. -/
theorem existsUnique_nonempty_iso_standardBlockSum_of_coefficientFrobenius
    (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f) (hf : 0 < f)
    {hX : (HahnSeries.single 1 1 : k⸨X⸩) ≠ 0} (D : FiniteIsocrystal σ) :
    ∃! S : Multiset ℚ, Nonempty (D ≅ standardBlockSum σ hX S) := by
  simpa only [nonempty_iso_standardBlockSum_iff] using
    LaurentSeries.existsUnique_hasBlockSlopes (p := p) hf.ne' (fun x => by
      rw [← hσ, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv])
      D.frobenius_injective

/-! ### Simplicity of the standard blocks -/

section Simple

variable {k : Type u} [Field k] {p : ℕ} [ExpChar k p] [PerfectRing k p] {f : ℕ}
  {E : Type*} [CommRing E] [Algebra E k⸨X⸩] {σ : k⸨X⸩ ≃ₐ[E] k⸨X⸩}

/-- **Simplicity of the equal-characteristic standard blocks.** Over `k((X))`, with `σ` the
coefficient `p ^ f`-Frobenius and `π = X`, the standard block `D(s, r)` with `r > 0` is simple
exactly when `s` and `r` are coprime. -/
theorem simple_standardBlock_iff_of_coefficientFrobenius
    (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f)
    {hX : (HahnSeries.single 1 1 : k⸨X⸩) ≠ 0} {s : ℤ} {r : ℕ} [NeZero r] :
    Simple (standardBlock σ hX s r) ↔ s.natAbs.Coprime r := by
  have hσx (x : k⸨X⸩) : σ x = LaurentSeries.coefficientFrobenius p f x := by
    rw [← hσ, AlgEquiv.coe_toRingEquiv]
  refine simple_standardBlock_iff (v := Valued.v) (fun x => ?_)
    LaurentSeries.isUniformizer_single_one ?_
  · rw [hσx, LaurentSeries.valuation_coefficientFrobenius]
  · rw [hσx, LaurentSeries.coefficientFrobenius_single, one_pow]

end Simple

/-! ### Elements of every period -/

/-- Over `k((X))` with `k` algebraically closed, let `σ` raise each coefficient to `p ^ f` for
`f > 0`. Then every `n ≠ 0` is the minimal period under `σ` of some element, a constant. So the
decompositions `TauCeti.FiniteIsocrystal.standardBlockPiIso`, `standardBlockReducedPiIso` and
`standardBlockTensorReducedIso` apply to `σ`. -/
theorem exists_minimalPeriod_eq_of_coefficientFrobenius
    (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f) (hf : 0 < f) (n : ℕ)
    (hn : n ≠ 0) : ∃ c : k⸨X⸩, Function.minimalPeriod σ c = n := by
  obtain ⟨x, hx⟩ := IsSepClosed.exists_minimalPeriod_pow_eq k (q := p ^ f)
    (Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt)
    (by rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hf.ne']) hn
  have h : Function.Semiconj (HahnSeries.single (0 : ℤ)) (fun y : k => y ^ p ^ f) σ := fun y => by
    rw [← AlgEquiv.coe_toRingEquiv, hσ, LaurentSeries.coefficientFrobenius_single]
  refine ⟨HahnSeries.single 0 x, (Function.minimalPeriod_eq_minimalPeriod_iff.2 fun m => ?_).trans
    hx⟩
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [← (h.iterate_right m).eq x, (HahnSeries.single_injective (0 : ℤ)).eq_iff]

end TauCeti.FiniteIsocrystal
