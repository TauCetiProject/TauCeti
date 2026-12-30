/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.NumberTheory.Redei.ConicField.Basic
public import TauCeti.NumberTheory.Redei.Symbol
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.NumberTheory.NumberField.LocalGlobal.SquareRoot
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Splitting of odd primes in conic fields

Let `F = ℚ(√a, √b, √β)`, with `β = x + y √a`, be the conic field of `(a, b)` at `(x, y, z)`
(`TauCeti.IsConicFieldOf`). Whether an odd prime `p` has residue degree one in `F`, that is, whether
its split defect (`TauCeti.splitDefect`) vanishes, can be read off from `β` at a place of `ℚ(√a)`
above `p`.

## Main results

* `TauCeti.IsConicFieldOf.splitDefect_eq_zero_iff_isSquare`: at a place `v` of residue degree one of
  `ℚ(√a)` above `p`, where `β` has even valuation and `b` is a square or has odd valuation, the
  split defect of `F` at `p` vanishes exactly when `β` is a square at `v`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Lemma 8.1;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField IsDedekindDomain NumberField WithZero

namespace TauCeti.IsConicFieldOf

variable {L : Type*} [Field L] [NumberField L] {F : Type*} [Field F] [NumberField F]
  {a b x y z : ℚ} {α : L} {p : ℕ} [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 L))
  [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]

/-- **Splitting in a conic field.** Let `F` be a conic field of `(a, b)` at `(x, y, z)`, and `v` a
place of residue degree one of `ℚ(√a)` above an odd prime `p`. If `β = x + y √a` has even valuation
at `v`, and `b` is a square at `v` or has odd valuation there, then the primes of `F` above `p` have
residue degree one exactly when `β` is a square at `v`. -/
theorem splitDefect_eq_zero_iff_isSquare (h : IsConicFieldOf a b x y z F) (hp2 : p ≠ 2)
    (hα : α ^ 2 = algebraMap ℚ L a) (htop : adjoin ℚ {α} = ⊤) (ha : ¬IsSquare a)
    (hf : v.asIdeal.inertiaDeg ℤ = 1)
    (hev : Even (log (v.valuation L (algebraMap ℚ L x + algebraMap ℚ L y * α))))
    (hb : IsSquare (algebraMap L (v.adicCompletion L) (algebraMap ℚ L b)) ∨
      Odd (log (v.valuation L (algebraMap ℚ L b)))) :
    splitDefect F p = 0 ↔
      IsSquare (algebraMap L (v.adicCompletion L) (algebraMap ℚ L x + algebraMap ℚ L y * α)) := by
  have := h.isGalois
  obtain ⟨φ⟩ := h.nonempty_algHom hα htop
  let _ : Algebra L F := φ.toRingHom.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ L F
  obtain ⟨-, -, -, sb, -, -, hsb, -⟩ := isConicFieldOf_iff.mp h
  have hsa : algebraMap L F α ^ 2 = algebraMap ℚ F a := by
    rw [← map_pow, hα, ← IsScalarTower.algebraMap_apply]
  obtain ⟨r, hr, htopF⟩ := h.exists_sq_eq_and_adjoin_eq_top ha hsa hsb
  obtain ⟨⟨P, hP, hPv⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 F)))
  let w : HeightOneSpectrum (𝓞 F) := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : w.asIdeal.LiesOver v.asIdeal := hPv
  have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := .trans w.asIdeal v.asIdeal _
  rw [splitDefect_eq_zero_iff_inertiaDeg_eq_one w.asIdeal, Ideal.inertiaDeg_tower v.asIdeal, hf,
    one_mul]
  refine v.inertiaDeg_eq_one_iff_isSquare w (w.asIdeal.two_notMem_of_liesOver hp.out hp2) (r := r)
    (sb := sb) ?_ ?_ (fun σ hσb hσr ↦ ?_) hev hb
  · rw [hr, map_add, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  · rw [hsb, ← IsScalarTower.algebraMap_apply]
  · refine AlgEquiv.restrictScalars_injective ℚ
      (TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htopF ?_)
    rintro _ (rfl | rfl | rfl)
    exacts [σ.commutes α, hσb, hσr]

end TauCeti.IsConicFieldOf
