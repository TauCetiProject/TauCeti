/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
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

* `TauCeti.NumberField.exists_intermediateField_finrank_adicCompletion_eq` gives the same
  local degrees inside a specified real completion by taking a positive radical.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §§3 and 6.
* B. Poonen, *Rational Points on Varieties*, Theorem 1.5.36.
-/

public section

universe u

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension IntermediateField

namespace TauCeti.NumberField

open scoped Classical in
private theorem radical_full_local_degree {K : Type u} [Field K] [NumberField K]
    {E : Type*} [Field E] [Algebra K E] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (v₀ : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : n ≠ 0) {b : K}
    (hbS : ∀ v ∈ insert v₀ S, v.valuation K b = WithZero.exp (-1)) {y : E}
    (hy : y ^ n = algebraMap K E b) :
    ∃ (_ : NumberField K⟮y⟯), Module.finrank K K⟮y⟯ = n ∧
      ∀ v ∈ S, ∀ (w : HeightOneSpectrum (𝓞 K⟮y⟯)) [w.asIdeal.LiesOver v.asIdeal],
        Module.finrank (v.adicCompletion K) (w.adicCompletion K⟮y⟯) = n := by
  let L := K⟮y⟯
  have : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional
      (.of_pow (Nat.pos_of_ne_zero hn) (hy ▸ isIntegral_algebraMap))
  have : NumberField L := NumberField.of_module_finite K L
  have hyL : IntermediateField.AdjoinSimple.gen K y ^ n = algebraMap K L (b : K) :=
    (IntermediateField.AdjoinSimple.gen_pow_eq_algebraMap_iff (F := K)).mpr hy
  -- `L/K` has degree `n`, as `b` has order `1` at `v₀`.
  have hL : Module.finrank K L = n :=
    (v₀.valuation K).finrank_eq_of_pow_eq_of_gcd_ord_eq_one
      (IntermediateField.adjoin_adjoinSimple_gen_eq_top y) hyL
      (by simp [Valuation.ord_def, hbS v₀ (Finset.mem_insert_self _ _)])
  exact ⟨inferInstance, hL, fun v hv w _ ↦
    v.finrank_adicCompletion_eq_of_pow_eq w (hbS v (Finset.mem_insert_of_mem hv))
      (isCoprime_one_right.neg_right) hyL hL.le⟩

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
  -- A place `v₀`, added to `S`, at which `b` has order `1` fixes the degree of `L/K`.
  let v₀ := Classical.arbitrary (HeightOneSpectrum (𝓞 K))
  -- `b` is a uniformizer at the places of `S ∪ {v₀}` and negative at the real places.
  obtain ⟨b, hbS, hbsign⟩ := GlobalNumberFields.exists_fieldUnit_valuation_eq_and_signHom_eq
    (insert v₀ S) (fun _ ↦ -1) (fun _ ↦ -1)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (b : K))
    (Nat.pos_of_ne_zero hn)
  obtain ⟨_, hL, hloc⟩ := radical_full_local_degree S v₀ hn hbS hy
  have hyL : IntermediateField.AdjoinSimple.gen K y ^ n = algebraMap K K⟮y⟯ (b : K) :=
    (IntermediateField.AdjoinSimple.gen_pow_eq_algebraMap_iff (F := K)).mpr hy
  refine ⟨K⟮y⟯, inferInstance, inferInstance, inferInstance, hL, hloc,
    fun hn ↦ isTotallyComplex_of_pow_eq_of_neg hn
      (fun w hw ↦ ?_) hyL⟩
  exact (GlobalNumberFields.signHom_apply_eq_neg_one_iff b ⟨w, hw⟩).1 (congrFun hbsign _)

/-- A degree-`n` extension inside a given real completion, of full local degree at each
place above `S`. In particular it admits a real embedding extending the specified one even
when `n` is even. -/
theorem exists_intermediateField_finrank_adicCompletion_eq {K : Type u} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ} (hn : n ≠ 0)
    {w : InfinitePlace K} (hw : w.IsReal) :
    ∃ (L : IntermediateField K w.Completion) (_ : NumberField L), Module.finrank K L = n ∧
      ∀ v ∈ S, ∀ (u : HeightOneSpectrum (𝓞 L)) [u.asIdeal.LiesOver v.asIdeal],
        Module.finrank (v.adicCompletion K) (u.adicCompletion L) = n := by
  classical
  let v₀ := Classical.arbitrary (HeightOneSpectrum (𝓞 K))
  obtain ⟨b, hbS, hsign⟩ := GlobalNumberFields.exists_fieldUnit_valuation_eq_and_signHom_eq
    (insert v₀ S) (fun _ ↦ -1) (fun _ ↦ 1)
  have hb := (GlobalNumberFields.signHom_apply_eq_one_iff b ⟨w, hw⟩).1 (congrFun hsign _)
  obtain ⟨y, hy⟩ := InfinitePlace.Completion.surjective_extensionEmbeddingOfIsReal hw
    ((InfinitePlace.embedding_of_isReal hw (b : K)) ^ (n⁻¹ : ℝ))
  refine ⟨K⟮y⟯, radical_full_local_degree S v₀ hn hbS (y := y) ?_⟩
  apply (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).injective
  rw [map_pow, hy, InfinitePlace.Completion.extensionEmbeddingOfIsReal_algebraMap,
    Real.rpow_inv_natCast_pow hb.le hn]

end TauCeti.NumberField
