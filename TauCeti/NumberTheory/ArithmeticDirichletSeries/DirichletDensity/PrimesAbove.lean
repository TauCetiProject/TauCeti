/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.NumberTheory.NumberField.DirichletDensityBounds
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.Analysis.SpecialFunctions.Log.OneDivSub
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Contraction
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum

/-!
# Density bounds for the primes above a set of primes

Let `L / K` be an extension of number fields, `S` a set of primes of `K` and `S_L` the set of primes
of `L` above `S`, which is `IsDedekindDomain.HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S`. At most
`[L : K]` primes of `L` lie above a prime of `K`, and none of them has smaller norm, so

`∑_{𝔓 ∈ S_L} N𝔓 ^ (-s) ≤ [L : K] * ∑_{𝔭 ∈ S} N𝔭 ^ (-s)` for `s > 1`.

Hence passing from `S` to `S_L` multiplies the upper and the lower Dirichlet density by at most
`[L : K]`. There is no bound in the other direction: the primes of `K` that do not split completely
in a Galois extension `L / K` have density `1 - 1 / [L : K]`, and the primes of `L` above them have
density zero. But sets of density zero and of density one do keep their density.

## Main results

* `NumberField.Set.primeIdealZetaSum_primesAbove_le`: the inequality of prime sums.
* `NumberField.Set.IsUpperDirichletDensityBound.primesAbove`: an upper density bound `b` for `S`
  gives the upper bound `[L : K] * b` for `S_L`.
* `NumberField.Set.IsLowerDirichletDensityBound.of_primesAbove`: a lower density bound `a` for `S_L`
  gives the lower bound `a / [L : K]` for `S`.
* `NumberField.Set.IsLowerDirichletDensityBound.of_primesAbove_sup`: a lower density bound `a` over
  a compositum `L L₀` gives the lower bound `a / [L₀ : K]` over `L`, uniformly in `L`.
* `NumberField.Set.HasDirichletDensity.primesAbove_zero` and
  `NumberField.Set.HasDirichletDensity.primesAbove_one`: if `S` has density zero, or one, then so
  does `S_L`.
* `NumberField.Set.HasDirichletDensity.primesAbove_symmDiff`: if `S` and `T` differ by a set of
  density zero, then so do `S_L` and `T_L`.

## References

* A. Ivanov, *Stable sets of primes in number fields*, Algebra & Number Theory 10 (2016), Lemma 2.3
  computes the density of `S_L`; the bounds here are the ones that hold for every `S`.
-/

public section

open Filter IsDedekindDomain NumberField
open scoped Topology symmDiff

namespace NumberField.Set

variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  {S T : Set (HeightOneSpectrum (𝓞 K))}

/-- **The prime sum over the primes above a set.** For `s > 1`, the prime sum over the primes of `L`
above `S` is at most `[L : K]` times the prime sum over `S`. -/
theorem primeIdealZetaSum_primesAbove_le (S : Set (HeightOneSpectrum (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S).primeIdealZetaSum s ≤
      Module.finrank K L * S.primeIdealZetaSum s := by
  refine primeIdealZetaSum_le_mul_of_encard_fiber_le (π := HeightOneSpectrum.under (𝓞 K))
    (fun 𝔓 h𝔓 ↦ (HeightOneSpectrum.mem_primesAbove_iff _ _ S 𝔓).mp h𝔓) (fun 𝔓 _ ↦ ?_)
    (fun 𝔭 _ ↦ ?_) (by linarith) (TauCeti.summable_absNorm_rpow_subtype_of_one_lt S hs)
  · rw [← Ideal.absNorm_pow_inertiaDeg (𝔓.under (𝓞 K)).asIdeal 𝔓.asIdeal]
    exact Nat.le_self_pow (Ideal.inertiaDeg_pos _ _).ne' _
  · exact (Set.encard_le_encard Set.inter_subset_right).trans
      (𝔭.encard_setOf_under_eq_le_finrank (E := L))

/-- **Upper density bounds in a finite extension.** If `b` is an upper Dirichlet-density bound for
`S`, then `[L : K] * b` is one for the primes of `L` above `S`. -/
theorem IsUpperDirichletDensityBound.primesAbove {b : ℝ} (h : IsUpperDirichletDensityBound S b) :
    IsUpperDirichletDensityBound (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S)
      (Module.finrank K L * b) := by
  have hn : (0 : ℝ) < Module.finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  rw [isUpperDirichletDensityBound_iff_eventually_div_log_one_div_sub_one_lt] at h ⊢
  intro ε hε
  filter_upwards [h (ε / Module.finrank K L) (by positivity), self_mem_nhdsWithin,
    (Real.tendsto_log_one_div_sub_atTop 1).eventually_gt_atTop 0] with s hs (h1 : 1 < s) hlog
  rw [div_lt_iff₀ hlog] at hs ⊢
  calc _ ≤ Module.finrank K L * S.primeIdealZetaSum s := primeIdealZetaSum_primesAbove_le L S h1
    _ < Module.finrank K L * ((b + ε / Module.finrank K L) * Real.log (1 / (s - 1))) := by gcongr
    _ = (Module.finrank K L * b + ε) * Real.log (1 / (s - 1)) := by field_simp

/-- **Lower density bounds from a finite extension.** If `a` is a lower Dirichlet-density bound for
the primes of `L` above `S`, then `a / [L : K]` is one for `S`. -/
theorem IsLowerDirichletDensityBound.of_primesAbove {a : ℝ}
    (h : IsLowerDirichletDensityBound (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S) a) :
    IsLowerDirichletDensityBound S (a / Module.finrank K L) := by
  have hn : (0 : ℝ) < Module.finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  rw [isLowerDirichletDensityBound_iff_eventually_lt_div_log_one_div_sub_one] at h ⊢
  intro ε hε
  filter_upwards [h (Module.finrank K L * ε) (by positivity), self_mem_nhdsWithin,
    (Real.tendsto_log_one_div_sub_atTop 1).eventually_gt_atTop 0] with s hs (h1 : 1 < s) hlog
  rw [lt_div_iff₀ hlog] at hs ⊢
  refine lt_of_mul_lt_mul_left ?_ hn.le
  calc Module.finrank K L * ((a / Module.finrank K L - ε) * Real.log (1 / (s - 1)))
      = (a - Module.finrank K L * ε) * Real.log (1 / (s - 1)) := by field_simp
    _ < _ := hs
    _ ≤ Module.finrank K L * S.primeIdealZetaSum s := primeIdealZetaSum_primesAbove_le L S h1

/-- If `a` is a lower density bound for the primes of the compositum `L ⊔ L₀` above `S`, then
`a / [L₀ : K]` is one for the primes of `L` above `S`. The loss does not depend on `L`. -/
theorem IsLowerDirichletDensityBound.of_primesAbove_sup {Ω : Type*} [Field Ω] [Algebra K Ω]
    (L L₀ : IntermediateField K Ω) [NumberField L] [NumberField ↥(L ⊔ L₀)] {a : ℝ}
    (h : IsLowerDirichletDensityBound
      (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 ↥(L ⊔ L₀)) S) a) :
    IsLowerDirichletDensityBound (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S)
      (a / Module.finrank K L₀) := by
  rcases le_total a 0 with ha | ha
  · exact (isLowerDirichletDensityBound_zero _).mono
      (div_nonpos_of_nonpos_of_nonneg ha (Nat.cast_nonneg _))
  let := (IntermediateField.inclusion (le_sup_left : L ≤ L ⊔ L₀)).toAlgebra
  have : IsScalarTower K L ↥(L ⊔ L₀) := .of_algebraMap_eq fun _ ↦ rfl
  -- `[L ⊔ L₀ : L] ≤ [L₀ : K]`, by the tower law.
  have hfin : Module.finrank L ↥(L ⊔ L₀) ≤ Module.finrank K L₀ := by
    refine Nat.le_of_mul_le_mul_left ?_ (Module.finrank_pos (R := K) (M := L))
    exact (Module.finrank_mul_finrank K L ↥(L ⊔ L₀)).trans_le
      (IntermediateField.finrank_sup_le L L₀)
  have htower : HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 ↥(L ⊔ L₀)) S =
      HeightOneSpectrum.primesAbove (𝓞 L) (𝓞 ↥(L ⊔ L₀))
        (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S) := by
    ext
    simp
  rw [htower] at h
  have hpos : 0 < Module.finrank L ↥(L ⊔ L₀) := Module.finrank_pos
  exact h.of_primesAbove.mono (by gcongr)

/-- If `S` has Dirichlet density zero, so does the set of primes of `L` above `S`. -/
theorem HasDirichletDensity.primesAbove_zero (h : S.HasDirichletDensity 0) :
    (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S).HasDirichletDensity 0 :=
  hasDirichletDensity_of_upperBound_of_lowerBound
    (by simpa using h.isUpperDirichletDensityBound.primesAbove L)
    (isLowerDirichletDensityBound_zero _)

/-- If `S` and `T` differ by a set of Dirichlet density zero, so do the sets of primes of `L` above
them. -/
theorem HasDirichletDensity.primesAbove_symmDiff (h : (S ∆ T).HasDirichletDensity 0) :
    (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S ∆
      HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) T).HasDirichletDensity 0 :=
  (h.primesAbove_zero L).zero_of_subset fun 𝔓 h𝔓 ↦ by simpa [Set.mem_symmDiff] using h𝔓

variable {L} in
omit [NumberField K] in
/-- If the primes of `L` above `S` have Dirichlet density `δ`, the primes of `L` above the
complement of `S` have density `1 - δ`. -/
theorem HasDirichletDensity.primesAbove_compl {δ : ℝ}
    (h : (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S).HasDirichletDensity δ) :
    (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) Sᶜ).HasDirichletDensity (1 - δ) := by
  convert h.compl
  ext
  simp

/-- If `S` has Dirichlet density one, so does the set of primes of `L` above `S`. -/
theorem HasDirichletDensity.primesAbove_one (h : S.HasDirichletDensity 1) :
    (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S).HasDirichletDensity 1 := by
  have h0 := ((sub_self (1 : ℝ) ▸ h.compl).primesAbove_zero L).primesAbove_compl
  rwa [compl_compl, sub_zero] at h0

end NumberField.Set
