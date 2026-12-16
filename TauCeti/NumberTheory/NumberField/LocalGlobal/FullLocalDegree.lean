/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Radical

/-!
# Extensions of number fields with full local degrees at prescribed places

Let `K` be a number field, `S` a finite set of finite places of `K` and `n ≥ 1`. This file
constructs an extension `L/K` of degree `n` whose local degree is `n` at every place above a place
of `S`, and which has no real place when `n` is even
(`TauCeti.NumberField.exists_forall_finrank_adicCompletion_eq`).

The extension is a radical one. Weak approximation gives `b ∈ Kˣ` which is a uniformizer at every
place of `S` and negative at every real place of `K`. In `L = K(ⁿ√b)` every place of `S` is totally
ramified, and for `n` even `L` has no real place (`NumberField.isTotallyComplex_of_pow_eq_of_neg`).

Such an extension splits every Brauer class of `K` that is killed by `n` and ramified only at `S`
and at the infinite places. For that purpose `L/K` need not be Galois. A cyclic `L/K` with the same
local degrees also exists, by the Grunwald–Wang theorem; that is a deeper statement and is not
proved here.

## Main results

* `TauCeti.NumberField.exists_forall_finrank_adicCompletion_eq`: the extension of degree `n` with
  full local degree at the places of `S`, totally complex for `n` even.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §§3 and 6.
* B. Poonen, *Rational Points on Varieties*, Theorem 1.5.36.
-/

public section

universe u

open IsDedekindDomain NumberField Polynomial
open scoped AdicCompletionExtension IntermediateField

namespace TauCeti.NumberField

/-- **Extensions with full local degree at prescribed places.** For a finite set `S` of finite
places of a number field `K` and `n ≠ 0` there is an extension `L/K` of degree `n` whose local
degree `[L_w : K_v]` is `n` at every place `w` above a place `v ∈ S`, and which is totally complex
if `n` is even. -/
theorem exists_forall_finrank_adicCompletion_eq (K : Type u) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ} (hn : n ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      Module.finrank K L = n ∧
      (∀ v ∈ S, ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
        Module.finrank (v.adicCompletion K) (w.adicCompletion L) = n) ∧
      (Even n → IsTotallyComplex L) := by
  classical
  -- Enlarging `S` strengthens the conclusion, so `S` may be assumed to contain a place `v₀`.
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K)
  let v₀ : HeightOneSpectrum (𝓞 K) :=
    ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField K)⟩
  -- `b` is a uniformizer at the places of `S ∪ {v₀}` and negative at the real places.
  obtain ⟨b, hbS, hbsign⟩ := GlobalNumberFields.exists_fieldUnit_valuation_eq_and_signHom_eq
    (insert v₀ S) (fun _ ↦ -1) (fun _ ↦ -1)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (b : K))
    (Nat.pos_of_ne_zero hn)
  have hyint : IsIntegral K y := .of_pow (Nat.pos_of_ne_zero hn) (hy ▸ isIntegral_algebraMap)
  let L := K⟮y⟯
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hyint
  have : NumberField L := NumberField.of_module_finite K L
  have hyL : IntermediateField.AdjoinSimple.gen K y ^ n = algebraMap K L (b : K) :=
    Subtype.ext (by simpa using hy)
  have hle : Module.finrank K L ≤ n := by
    rw [IntermediateField.adjoin.finrank hyint, ← natDegree_X_pow_sub_C (n := n) (a := (b : K))]
    exact natDegree_le_of_dvd (minpoly.dvd K y (by simp [hy])) (X_pow_sub_C_ne_zero
      (Nat.pos_of_ne_zero hn) _)
  have hloc (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ insert v₀ S) (w : HeightOneSpectrum (𝓞 L))
      [w.asIdeal.LiesOver v.asIdeal] :
      Module.finrank (v.adicCompletion K) (w.adicCompletion L) = n :=
    v.finrank_adicCompletion_eq_of_pow_eq w (hbS v hv) (isCoprime_one_right.neg_right) hyL hle
  refine ⟨L, inferInstance, inferInstance, inferInstance, hle.antisymm ?_, fun v hv w _ ↦
    hloc v (Finset.mem_insert_of_mem hv) w, fun hn ↦ isTotallyComplex_of_pow_eq_of_neg hn
      (fun w hw ↦ ?_) hyL⟩
  · obtain ⟨w₀, hw₀⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v₀
    have : w₀.asIdeal.LiesOver v₀.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.1 hw₀
    exact (hloc v₀ (Finset.mem_insert_self _ _) w₀).ge.trans
      (v₀.finrank_adicCompletion_le_finrank w₀)
  · exact (GlobalNumberFields.signHom_apply_eq_neg_one_iff b ⟨w, hw⟩).1 (congrFun hbsign _)

end TauCeti.NumberField
