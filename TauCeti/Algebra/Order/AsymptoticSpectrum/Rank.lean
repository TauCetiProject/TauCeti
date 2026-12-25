/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact
public import TauCeti.Algebra.Order.AsymptoticSpectrum.Duality
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecificLimits.NatPowLe
import TauCeti.Analysis.Subadditive

/-!
# Rank, subrank and their asymptotic versions

For a Strassen preorder `≤` on `R`, the rank `R(a)` of `a` is the least natural number `r` with
`a ≤ r`, and the subrank `Q(a)` is the largest natural number `s` with `s ≤ a`. For graphs under
the cohomomorphism preorder these are the clique cover number and the independence number; for
tensors under restriction they are tensor rank and subrank. The asymptotic rank and subrank are

`asympRank a = inf_n R(aⁿ)^(1/n)` and `asympSubrank a = sup_n Q(aⁿ)^(1/n)`,

and the duality theorem identifies them with the extreme values of the asymptotic spectrum at `a`.

The asymptotic spectrum is compact: every spectral point lies in the product of the intervals
`[0, R(a)]`, and the conditions defining it are closed. For every `a`, `R(aⁿ)` is submultiplicative
in `n`, so by Fekete's lemma `R(aⁿ)^(1/n)` tends to the asymptotic rank. If moreover `1 ≤ a`, the
asymptotic rank is the largest value `φ a` over the spectrum: every `φ a` is at most it, and
conversely every spectral point is at most `x = max φ a` on `a`, so by duality `aᵐ ≲ ⌈xᵐ⌉`, which
bounds the `m`-th power of the asymptotic rank by `⌈xᵐ⌉ ≤ 2 xᵐ`. Dually, if `1 ≤ a` then `Q(aⁿ)`
is positive and supermultiplicative, so `Q(aⁿ)^(1/n)` tends to the asymptotic subrank, and if `a`
is also gapped (`TauCeti.IsGapped`: some power of `a` is at least `2`, or some spectral point takes
the value `1` at `a`), the asymptotic subrank is the least value `φ a` over the spectrum. Neither
extreme value statement holds without `1 ≤ a` (for `1/2` in `ℚ≥0` the asymptotic rank is `1`),
and the subrank statement can fail for elements that are not gapped (Wigderson–Zuiddam,
Remark 3.32).

## Main definitions

* `TauCeti.abstractRank le a`, `TauCeti.abstractSubrank le a`: the rank and the subrank.
* `TauCeti.asympRank le a`, `TauCeti.asympSubrank le a`: the asymptotic rank and subrank.
* `TauCeti.IsGapped le a`: `a` is gapped.

## Main results

* `TauCeti.isCompact_asymptoticSpectrum`: the asymptotic spectrum of a Strassen preorder is
  compact.
* `TauCeti.tendsto_abstractRank_npowRec_rpow`: `R(aⁿ)^(1/n)` tends to the asymptotic rank.
* `TauCeti.asympRank_pow_le_asympRank_of_asympLE`: if `aᵐ ≲ b` asymptotically, the `m`-th power
  of the asymptotic rank of `a` is at most the asymptotic rank of `b`.
* `TauCeti.isGreatest_asympRank`: for `1 ≤ a`, the asymptotic rank is the largest value of a
  spectral point at `a`.
* `TauCeti.tendsto_abstractSubrank_npowRec_rpow`: for `1 ≤ a`, `Q(aⁿ)^(1/n)` tends to the
  asymptotic subrank.
* `TauCeti.isLeast_asympSubrank`: for `1 ≤ a` gapped, the asymptotic subrank is the least value
  of a spectral point at `a`.

## References

* J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*, PhD thesis,
  University of Amsterdam, 2018, §2.8 and Corollary 2.13.
* J. Zuiddam, *The asymptotic spectrum of graphs and the Shannon capacity*, Combinatorica 39
  (2019), Corollary 3.1.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Definitions 2.5, 2.6, 3.27, Theorems 3.25, 3.26, Lemmas 3.28, 3.33 and Corollaries 3.30, 3.31.
-/

public section

open Filter Topology

namespace TauCeti

variable {R : Type*} [Zero R] [One R] [Add R] [Mul R] {le : R → R → Prop}

/-! ### Rank and subrank -/

/-- The rank of `a` for `le`: the least natural number `r` with `a ≤ r`. For a Strassen preorder
such an `r` exists (`TauCeti.le_unaryCast_abstractRank`). -/
noncomputable def abstractRank (le : R → R → Prop) (a : R) : ℕ :=
  sInf {r : ℕ | le a (Nat.unaryCast r)}

/-- The subrank of `a` for `le`: the largest natural number `s` with `s ≤ a`. For a Strassen
preorder these `s` are bounded by the rank, so the supremum is attained
(`TauCeti.unaryCast_abstractSubrank_le`). -/
noncomputable def abstractSubrank (le : R → R → Prop) (a : R) : ℕ :=
  sSup {s : ℕ | le (Nat.unaryCast s) a}

section Rank

variable (hP : IsStrassenPreorder le)
include hP

/-- An element of a Strassen preorder lies below its rank. -/
theorem le_unaryCast_abstractRank (a : R) : le a (Nat.unaryCast (abstractRank le a)) := by
  obtain ⟨r, hr⟩ := hP.exists_le_natCast_mul (hP.toClasses a) one_ne_zero
  exact Nat.sInf_mem (s := {r : ℕ | le a (Nat.unaryCast r)})
    ⟨r, hP.toClasses_le_toClasses.1 (by simpa using hr)⟩

/-- The rank of `a` is at most `r` exactly when `a ≤ r`. -/
theorem abstractRank_le_iff {a : R} {r : ℕ} :
    abstractRank le a ≤ r ↔ le a (Nat.unaryCast r) :=
  ⟨fun h => hP.trans_le _ _ _ (le_unaryCast_abstractRank hP a) ((hP.unaryCast_le_iff _ _).2 h),
    fun h => Nat.sInf_le h⟩

/-- The subrank of an element of a Strassen preorder lies below it. -/
theorem unaryCast_abstractSubrank_le (a : R) : le (Nat.unaryCast (abstractSubrank le a)) a :=
  Nat.sSup_mem (s := {s : ℕ | le (Nat.unaryCast s) a})
    ⟨0, hP.toClasses_le_toClasses.1 (by simpa using hP.zero_le _)⟩
    ⟨abstractRank le a, fun _ hs =>
      (hP.unaryCast_le_iff _ _).1 (hP.trans_le _ _ _ hs (le_unaryCast_abstractRank hP a))⟩

/-- The subrank of `a` is at least `s` exactly when `s ≤ a`. -/
theorem le_abstractSubrank_iff {a : R} {s : ℕ} :
    s ≤ abstractSubrank le a ↔ le (Nat.unaryCast s) a := by
  refine ⟨fun h => hP.trans_le _ _ _ ((hP.unaryCast_le_iff _ _).2 h)
    (unaryCast_abstractSubrank_le hP a), fun h => le_csSup ⟨abstractRank le a, fun _ hs =>
      (hP.unaryCast_le_iff _ _).1 (hP.trans_le _ _ _ hs (le_unaryCast_abstractRank hP a))⟩ h⟩

/-- The subrank is at most the rank. -/
theorem abstractSubrank_le_abstractRank (a : R) : abstractSubrank le a ≤ abstractRank le a :=
  (hP.unaryCast_le_iff _ _).1 <|
    hP.trans_le _ _ _ (unaryCast_abstractSubrank_le hP a) (le_unaryCast_abstractRank hP a)

/-- The rank is monotone. -/
theorem abstractRank_mono {a b : R} (h : le a b) : abstractRank le a ≤ abstractRank le b :=
  (abstractRank_le_iff hP).2 (hP.trans_le _ _ _ h (le_unaryCast_abstractRank hP b))

/-- The subrank is monotone. -/
theorem abstractSubrank_mono {a b : R} (h : le a b) :
    abstractSubrank le a ≤ abstractSubrank le b :=
  (le_abstractSubrank_iff hP).2 (hP.trans_le _ _ _ (unaryCast_abstractSubrank_le hP a) h)

/-- The rank of the natural number `n` is `n`. -/
@[simp]
theorem abstractRank_unaryCast (n : ℕ) : abstractRank le (Nat.unaryCast n) = n :=
  le_antisymm ((abstractRank_le_iff hP).2 (hP.refl_le _))
    ((hP.unaryCast_le_iff _ _).1 (le_unaryCast_abstractRank hP _))

/-- The subrank of the natural number `n` is `n`. -/
@[simp]
theorem abstractSubrank_unaryCast (n : ℕ) : abstractSubrank le (Nat.unaryCast n) = n :=
  le_antisymm ((hP.unaryCast_le_iff _ _).1 (unaryCast_abstractSubrank_le hP _))
    ((le_abstractSubrank_iff hP).2 (hP.refl_le _))

/-- The class of `a` lies below its rank. -/
private theorem toClasses_le_abstractRank (a : R) :
    hP.toClasses a ≤ (abstractRank le a : hP.Classes) := by
  simpa using (hP.toClasses_le_toClasses).2 (le_unaryCast_abstractRank hP a)

/-- A bound on the class of `a` bounds the rank of `a`. -/
private theorem abstractRank_le_of_toClasses_le {a : R} {r : ℕ}
    (h : hP.toClasses a ≤ (r : hP.Classes)) : abstractRank le a ≤ r :=
  (abstractRank_le_iff hP).2 ((hP.toClasses_le_toClasses).1 (by simpa using h))

/-- The subrank of `a` lies below the class of `a`. -/
private theorem abstractSubrank_le_toClasses (a : R) :
    (abstractSubrank le a : hP.Classes) ≤ hP.toClasses a := by
  simpa using (hP.toClasses_le_toClasses).2 (unaryCast_abstractSubrank_le hP a)

/-- A natural number below the class of `a` is at most the subrank of `a`. -/
private theorem le_abstractSubrank_of_le_toClasses {a : R} {s : ℕ}
    (h : (s : hP.Classes) ≤ hP.toClasses a) : s ≤ abstractSubrank le a :=
  (le_abstractSubrank_iff hP).2 ((hP.toClasses_le_toClasses).1 (by simpa using h))

/-- The rank is subadditive. -/
theorem abstractRank_add_le (a b : R) :
    abstractRank le (a + b) ≤ abstractRank le a + abstractRank le b :=
  abstractRank_le_of_toClasses_le hP <| by
    rw [hP.toClasses_add, Nat.cast_add]
    exact add_le_add (toClasses_le_abstractRank hP a) (toClasses_le_abstractRank hP b)

/-- The rank is submultiplicative. -/
theorem abstractRank_mul_le (a b : R) :
    abstractRank le (a * b) ≤ abstractRank le a * abstractRank le b :=
  abstractRank_le_of_toClasses_le hP <| by
    rw [hP.toClasses_mul, Nat.cast_mul]
    exact mul_le_mul (toClasses_le_abstractRank hP a) (toClasses_le_abstractRank hP b)
      (hP.zero_le _) (hP.zero_le _)

/-- The subrank is superadditive. -/
theorem abstractSubrank_add_abstractSubrank_le (a b : R) :
    abstractSubrank le a + abstractSubrank le b ≤ abstractSubrank le (a + b) :=
  le_abstractSubrank_of_le_toClasses hP <| by
    rw [hP.toClasses_add, Nat.cast_add]
    exact add_le_add (abstractSubrank_le_toClasses hP a) (abstractSubrank_le_toClasses hP b)

/-- The subrank is supermultiplicative. -/
theorem abstractSubrank_mul_abstractSubrank_le (a b : R) :
    abstractSubrank le a * abstractSubrank le b ≤ abstractSubrank le (a * b) :=
  le_abstractSubrank_of_le_toClasses hP <| by
    rw [hP.toClasses_mul, Nat.cast_mul]
    exact mul_le_mul (abstractSubrank_le_toClasses hP a) (abstractSubrank_le_toClasses hP b)
      (Nat.cast_nonneg' _) (hP.zero_le _)

/-- The rank of a power is at most the power of the rank. -/
theorem abstractRank_npowRec_le (a : R) (n : ℕ) :
    abstractRank le (npowRec n a) ≤ abstractRank le a ^ n :=
  abstractRank_le_of_toClasses_le hP <| by
    rw [hP.toClasses_npowRec, Nat.cast_pow]
    exact pow_le_pow_left₀ (hP.zero_le _) (toClasses_le_abstractRank hP a) n

/-- The ranks of the powers of `a` are submultiplicative in the exponent. -/
private theorem abstractRank_npowRec_add_le (a : R) (m n : ℕ) :
    abstractRank le (npowRec (m + n) a) ≤
      abstractRank le (npowRec m a) * abstractRank le (npowRec n a) :=
  abstractRank_le_of_toClasses_le hP <| by
    have hm := toClasses_le_abstractRank hP (npowRec m a)
    have hn := toClasses_le_abstractRank hP (npowRec n a)
    rw [hP.toClasses_npowRec] at hm hn ⊢
    rw [pow_add, Nat.cast_mul]
    exact mul_le_mul hm hn (hP.zero_le _) (Nat.cast_nonneg' _)

/-- The subranks of the powers of `a` are supermultiplicative in the exponent. -/
private theorem abstractSubrank_npowRec_mul_abstractSubrank_npowRec_le (a : R) (m n : ℕ) :
    abstractSubrank le (npowRec m a) * abstractSubrank le (npowRec n a) ≤
      abstractSubrank le (npowRec (m + n) a) :=
  le_abstractSubrank_of_le_toClasses hP <| by
    have hm := abstractSubrank_le_toClasses hP (npowRec m a)
    have hn := abstractSubrank_le_toClasses hP (npowRec n a)
    rw [hP.toClasses_npowRec] at hm hn ⊢
    rw [pow_add, Nat.cast_mul]
    exact mul_le_mul hm hn (Nat.cast_nonneg' _) (hP.zero_le _)

/-- If `1 ≤ a`, every power of `a` has subrank at least `1`. -/
private theorem one_le_abstractSubrank_npowRec {a : R} (ha : le 1 a) (n : ℕ) :
    1 ≤ abstractSubrank le (npowRec n a) :=
  le_abstractSubrank_of_le_toClasses hP <| by
    rw [← hP.toClasses_le_toClasses, hP.toClasses_one] at ha
    rw [hP.toClasses_npowRec, Nat.cast_one]
    exact one_le_pow₀ ha

/-- A spectral point is at most the rank. -/
theorem AsymptoticSpectrum.apply_le_abstractRank {φ : R → ℝ} (hφ : φ ∈ asymptoticSpectrum le)
    (a : R) : φ a ≤ abstractRank le a := by
  simpa [AsymptoticSpectrum.map_unaryCast hφ (hP.zero_add_equiv 0)] using
    AsymptoticSpectrum.mono hφ (le_unaryCast_abstractRank hP a)

/-- A spectral point is at least the subrank. -/
theorem AsymptoticSpectrum.abstractSubrank_le_apply {φ : R → ℝ}
    (hφ : φ ∈ asymptoticSpectrum le) (a : R) : (abstractSubrank le a : ℝ) ≤ φ a := by
  simpa [AsymptoticSpectrum.map_unaryCast hφ (hP.zero_add_equiv 0)] using
    AsymptoticSpectrum.mono hφ (unaryCast_abstractSubrank_le hP a)

end Rank

/-! ### Compactness of the asymptotic spectrum -/

/-- The asymptotic spectrum of a Strassen preorder is compact: it is a closed subset of the
product of the intervals `[0, R(a)]`. -/
theorem isCompact_asymptoticSpectrum (hP : IsStrassenPreorder le) :
    IsCompact (asymptoticSpectrum le) :=
  (isCompact_univ_pi fun a => isCompact_Icc (a := (0 : ℝ)) (b := abstractRank le a))
    |>.of_isClosed_subset (isClosed_asymptoticSpectrum le) fun _ hφ a _ =>
      ⟨(Nat.cast_nonneg _).trans (AsymptoticSpectrum.abstractSubrank_le_apply hP hφ a),
        AsymptoticSpectrum.apply_le_abstractRank hP hφ a⟩

/-! ### The asymptotic rank -/

/-- The asymptotic rank of `a`: the infimum over `n ≥ 1` of `R(aⁿ)^(1/n)`. -/
noncomputable def asympRank (le : R → R → Prop) (a : R) : ℝ :=
  ⨅ n : ℕ, (abstractRank le (npowRec (n + 1) a) : ℝ) ^ ((n + 1 : ℕ) : ℝ)⁻¹

/-- The defining formula of the asymptotic rank. -/
theorem asympRank_def (le : R → R → Prop) (a : R) : asympRank le a =
    ⨅ n : ℕ, (abstractRank le (npowRec (n + 1) a) : ℝ) ^ ((n + 1 : ℕ) : ℝ)⁻¹ :=
  (rfl)

/-- The asymptotic rank is nonnegative. -/
theorem asympRank_nonneg (le : R → R → Prop) (a : R) : 0 ≤ asympRank le a :=
  Real.iInf_nonneg fun _ => by positivity

/-- The asymptotic rank is at most `R(aⁿ)^(1/n)` for every `n ≥ 1`. -/
theorem asympRank_le_rpow (le : R → R → Prop) (a : R) {n : ℕ} (hn : n ≠ 0) :
    asympRank le a ≤ (abstractRank le (npowRec n a) : ℝ) ^ (n : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hbdd : BddBelow (Set.range fun n : ℕ =>
      (abstractRank le (npowRec (n + 1) a) : ℝ) ^ ((n + 1 : ℕ) : ℝ)⁻¹) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  exact ciInf_le hbdd m

/-- The `n`-th power of the asymptotic rank is at most the rank of the `n`-th power, `n ≥ 1`. -/
theorem asympRank_pow_le_abstractRank (le : R → R → Prop) (a : R) {n : ℕ} (hn : n ≠ 0) :
    asympRank le a ^ n ≤ abstractRank le (npowRec n a) :=
  (pow_le_pow_left₀ (asympRank_nonneg le a) (asympRank_le_rpow le a hn) n).trans_eq
    (Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn)

/-- A nonnegative `y` is at most the asymptotic rank of `a` exactly when `yⁿ ≤ R(aⁿ)` for every
`n ≥ 1`. -/
theorem le_asympRank_iff {a : R} {y : ℝ} (hy : 0 ≤ y) :
    y ≤ asympRank le a ↔ ∀ n ≠ 0, y ^ n ≤ abstractRank le (npowRec n a) := by
  refine ⟨fun h n hn => (pow_le_pow_left₀ hy h n).trans (asympRank_pow_le_abstractRank le a hn),
    fun h => le_ciInf fun n => ?_⟩
  have hpow := h (n + 1) n.succ_ne_zero
  calc y = (y ^ (n + 1)) ^ ((n + 1 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hy n.succ_ne_zero).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hpow (by positivity)

/-- A spectral point is at most the asymptotic rank. -/
theorem AsymptoticSpectrum.apply_le_asympRank (hP : IsStrassenPreorder le) {φ : R → ℝ}
    (hφ : φ ∈ asymptoticSpectrum le) (a : R) : φ a ≤ asympRank le a := by
  have h0 : 0 ≤ φ a :=
    (Nat.cast_nonneg _).trans (AsymptoticSpectrum.abstractSubrank_le_apply hP hφ a)
  refine (le_asympRank_iff h0).2 fun n _ => ?_
  simpa only [AsymptoticSpectrum.map_npowRec hφ] using
    AsymptoticSpectrum.apply_le_abstractRank hP hφ (npowRec n a)

/-- `R(aⁿ)^(1/n)` tends to the asymptotic rank (Fekete's lemma). -/
theorem tendsto_abstractRank_npowRec_rpow (hP : IsStrassenPreorder le) (a : R) :
    Tendsto (fun n : ℕ => (abstractRank le (npowRec n a) : ℝ) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (asympRank le a)) := by
  have hsub : Submultiplicative fun n => (abstractRank le (npowRec n a) : ℝ) := fun m n => by
    beta_reduce
    exact_mod_cast abstractRank_npowRec_add_le hP a m n
  have hnn n : 0 ≤ (abstractRank le (npowRec n a) : ℝ) := Nat.cast_nonneg _
  have hlim := hsub.tendsto_lim hnn
  have heq : hsub.lim = asympRank le a :=
    le_antisymm (le_ciInf fun n => hsub.lim_le_rpow hnn n.succ_ne_zero)
      (ge_of_tendsto hlim ((eventually_ne_atTop 0).mono fun _ hn => asympRank_le_rpow le a hn))
  rwa [heq] at hlim

/-- If `aᵐ ≲ b` asymptotically, then the `m`-th power of the asymptotic rank of `a` is at most the
asymptotic rank of `b`. In particular (`m = 1`) the asymptotic rank is monotone for the asymptotic
preorder. -/
theorem asympRank_pow_le_asympRank_of_asympLE (hP : IsStrassenPreorder le) {a b : R} {m : ℕ}
    (h : asympLE le (npowRec m a) b) : asympRank le a ^ m ≤ asympRank le b := by
  obtain ⟨g, hg, hle⟩ := (asympLE_iff_toClasses hP).1 h
  have hrank N : abstractRank le (npowRec (m * N) a) ≤ 2 ^ g N * abstractRank le (npowRec N b) :=
    abstractRank_le_of_toClasses_le hP <| by
      have hb := toClasses_le_abstractRank hP (npowRec N b)
      have hN := hle N
      rw [hP.toClasses_npowRec] at hb hN
      rw [hP.toClasses_npowRec, pow_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact hN.trans (mul_le_mul_of_nonneg_left hb (hP.zero_le _))
  have hpow n : asympRank le a ^ n ≤ abstractRank le (npowRec n a) := by
    rcases eq_or_ne n 0 with rfl | hn
    · have h1 := toClasses_le_abstractRank hP (npowRec 0 a)
      rw [hP.toClasses_npowRec, pow_zero] at h1
      rw [pow_zero]
      exact_mod_cast h1
    · exact asympRank_pow_le_abstractRank le a hn
  -- Take `N`-th roots in `R(a)^(mN) ≤ 2^(g N) R(bᴺ)` and let `N` tend to infinity.
  have hlim : Tendsto (fun N : ℕ => (2 : ℝ) ^ ((g N : ℝ) / N) *
      (abstractRank le (npowRec N b) : ℝ) ^ (N : ℝ)⁻¹) atTop (𝓝 (asympRank le b)) := by
    simpa using ((Real.continuousAt_const_rpow (a := 2) two_ne_zero).tendsto.comp hg).mul
      (tendsto_abstractRank_npowRec_rpow hP b)
  refine ge_of_tendsto hlim ((eventually_ne_atTop 0).mono fun N hN => ?_)
  have ha : 0 ≤ asympRank le a ^ m := pow_nonneg (asympRank_nonneg le a) m
  calc asympRank le a ^ m = ((asympRank le a ^ m) ^ N) ^ (N : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast ha hN).symm
    _ ≤ (2 ^ g N * (abstractRank le (npowRec N b) : ℝ)) ^ (N : ℝ)⁻¹ := by
        refine Real.rpow_le_rpow (pow_nonneg ha N) ?_ (by positivity)
        rw [← pow_mul]
        exact (hpow _).trans (by exact_mod_cast hrank N)
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two, div_eq_mul_inv]

/-- The asymptotic rank is monotone. -/
theorem asympRank_mono (hP : IsStrassenPreorder le) {a b : R} (h : le a b) :
    asympRank le a ≤ asympRank le b := by
  have h1 : le (npowRec 1 a) b := by
    rw [← hP.toClasses_le_toClasses] at h ⊢
    simpa using h
  simpa using asympRank_pow_le_asympRank_of_asympLE hP (asympLE_of_le hP h1)

/-- The asymptotic rank of the natural number `n` is `n`. -/
@[simp]
theorem asympRank_unaryCast (hP : IsStrassenPreorder le) (n : ℕ) :
    asympRank le (Nat.unaryCast n) = n := by
  refine le_antisymm ?_ ((le_asympRank_iff (Nat.cast_nonneg n)).2 fun k _ => ?_)
  · have h : abstractRank le (npowRec 1 (Nat.unaryCast n)) ≤ n :=
      abstractRank_le_of_toClasses_le hP (by simp)
    simpa using (asympRank_pow_le_abstractRank le _ one_ne_zero).trans (Nat.cast_le (α := ℝ).2 h)
  have h := toClasses_le_abstractRank hP (npowRec k (Nat.unaryCast n))
  rw [hP.toClasses_npowRec, hP.toClasses_unaryCast] at h
  exact_mod_cast h

/-- For `1 ≤ a`, the asymptotic rank of `a` is the largest value at `a` of a point of the
asymptotic spectrum. -/
theorem isGreatest_asympRank (hP : IsStrassenPreorder le) {a : R} (ha : le 1 a) :
    IsGreatest ((fun φ => φ a) '' asymptoticSpectrum le) (asympRank le a) := by
  obtain ⟨φ₀, hφ₀, hmax⟩ := (isCompact_asymptoticSpectrum hP).exists_isMaxOn
    hP.asymptoticSpectrum_nonempty (continuous_apply a).continuousOn
  have hx1 : 1 ≤ φ₀ a := by
    simpa [AsymptoticSpectrum.map_one hφ₀] using AsymptoticSpectrum.mono hφ₀ ha
  -- Every `aᵐ` is asymptotically below `⌈(φ₀ a)ᵐ⌉`, which bounds the `m`-th power of the
  -- asymptotic rank by `2 (φ₀ a)ᵐ`.
  have hle : asympRank le a ≤ φ₀ a := by
    refine Real.le_of_forall_pow_le_two_pow_mul (f := fun _ => 1)
      (by simpa using tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) fun m => ?_
    have hc : asympLE le (npowRec m a) (Nat.unaryCast ⌈φ₀ a ^ m⌉₊) :=
      (asympLE_iff_forall_mem_asymptoticSpectrum hP _ _).2 fun φ hφ => by
        rw [AsymptoticSpectrum.map_npowRec hφ,
          AsymptoticSpectrum.map_unaryCast hφ (hP.zero_add_equiv 0)]
        exact (pow_le_pow_left₀
          ((Nat.cast_nonneg _).trans (AsymptoticSpectrum.abstractSubrank_le_apply hP hφ a))
          (isMaxOn_iff.1 hmax φ hφ) m).trans (Nat.le_ceil _)
    have hpow : 1 ≤ φ₀ a ^ m := one_le_pow₀ hx1
    calc asympRank le a ^ m ≤ ⌈φ₀ a ^ m⌉₊ := by
          simpa [hP] using asympRank_pow_le_asympRank_of_asympLE hP hc
      _ ≤ φ₀ a ^ m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 2 ^ 1 * φ₀ a ^ m := by linarith
  refine ⟨⟨φ₀, hφ₀, le_antisymm (AsymptoticSpectrum.apply_le_asympRank hP hφ₀ a) hle⟩, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  exact AsymptoticSpectrum.apply_le_asympRank hP hφ a

/-! ### The asymptotic subrank -/

/-- The asymptotic subrank of `a`: the supremum over `n ≥ 1` of `Q(aⁿ)^(1/n)`. -/
noncomputable def asympSubrank (le : R → R → Prop) (a : R) : ℝ :=
  ⨆ n : ℕ, (abstractSubrank le (npowRec (n + 1) a) : ℝ) ^ ((n + 1 : ℕ) : ℝ)⁻¹

/-- The defining formula of the asymptotic subrank. -/
theorem asympSubrank_def (le : R → R → Prop) (a : R) : asympSubrank le a =
    ⨆ n : ℕ, (abstractSubrank le (npowRec (n + 1) a) : ℝ) ^ ((n + 1 : ℕ) : ℝ)⁻¹ :=
  (rfl)

/-- An element of a Strassen preorder is gapped when some power of it is at least `2`, or some
point of the asymptotic spectrum takes the value `1` at it. -/
def IsGapped (le : R → R → Prop) (a : R) : Prop :=
  (∃ k : ℕ, le (Nat.unaryCast 2) (npowRec k a)) ∨ ∃ φ ∈ asymptoticSpectrum le, φ a = 1

/-- The defining property of a gapped element. -/
theorem isGapped_iff {a : R} : IsGapped le a ↔
    (∃ k : ℕ, le (Nat.unaryCast 2) (npowRec k a)) ∨ ∃ φ ∈ asymptoticSpectrum le, φ a = 1 :=
  Iff.rfl

section Subrank

variable (hP : IsStrassenPreorder le)
include hP

/-- The roots `Q(aⁿ)^(1/n)`, `n ≥ 1`, are bounded by the rank of `a`. -/
private theorem abstractSubrank_rpow_le_abstractRank (a : R) {n : ℕ} (hn : n ≠ 0) :
    (abstractSubrank le (npowRec n a) : ℝ) ^ (n : ℝ)⁻¹ ≤ abstractRank le a := by
  have h : (abstractSubrank le (npowRec n a) : ℝ) ≤ (abstractRank le a : ℝ) ^ n := by
    exact_mod_cast (abstractSubrank_le_abstractRank hP _).trans (abstractRank_npowRec_le hP a n)
  calc (abstractSubrank le (npowRec n a) : ℝ) ^ (n : ℝ)⁻¹
      ≤ ((abstractRank le a : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)
    _ = abstractRank le a := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hn

private theorem bddAbove_asympSubrank (a : R) : BddAbove (Set.range fun n : ℕ =>
    (abstractSubrank le (npowRec (n + 1) a) : ℝ) ^ ((n + 1 : ℕ) : ℝ)⁻¹) :=
  ⟨abstractRank le a, by
    rintro _ ⟨n, rfl⟩
    exact abstractSubrank_rpow_le_abstractRank hP a n.succ_ne_zero⟩

/-- The asymptotic subrank is at least `Q(aⁿ)^(1/n)` for every `n ≥ 1`. -/
theorem abstractSubrank_rpow_le_asympSubrank (a : R) {n : ℕ} (hn : n ≠ 0) :
    (abstractSubrank le (npowRec n a) : ℝ) ^ (n : ℝ)⁻¹ ≤ asympSubrank le a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact le_ciSup (bddAbove_asympSubrank hP a) m

/-- The asymptotic subrank is nonnegative. -/
theorem asympSubrank_nonneg (a : R) : 0 ≤ asympSubrank le a :=
  (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans
    (abstractSubrank_rpow_le_asympSubrank hP a one_ne_zero)

/-- The subrank of the `n`-th power is at most the `n`-th power of the asymptotic subrank. -/
theorem abstractSubrank_le_asympSubrank_pow (a : R) (n : ℕ) :
    abstractSubrank le (npowRec n a) ≤ asympSubrank le a ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h : abstractSubrank le (npowRec 0 a) ≤ 1 := (abstractSubrank_le_abstractRank hP _).trans
      (abstractRank_le_of_toClasses_le hP (by simp))
    simpa using h
  calc (abstractSubrank le (npowRec n a) : ℝ)
      = ((abstractSubrank le (npowRec n a) : ℝ) ^ (n : ℝ)⁻¹) ^ n :=
        (Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn).symm
    _ ≤ asympSubrank le a ^ n := pow_le_pow_left₀ (by positivity)
        (abstractSubrank_rpow_le_asympSubrank hP a hn) n

/-- The asymptotic subrank of `a` is at most `y` exactly when `Q(aⁿ) ≤ yⁿ` for every `n ≥ 1`. -/
theorem asympSubrank_le_iff {a : R} {y : ℝ} :
    asympSubrank le a ≤ y ↔ ∀ n ≠ 0, (abstractSubrank le (npowRec n a) : ℝ) ≤ y ^ n := by
  refine ⟨fun h n _ => (abstractSubrank_le_asympSubrank_pow hP a n).trans
    (pow_le_pow_left₀ (asympSubrank_nonneg hP a) h n), fun h => ciSup_le fun n => ?_⟩
  have hy : 0 ≤ y := by simpa using (Nat.cast_nonneg _).trans (h 1 one_ne_zero)
  calc (abstractSubrank le (npowRec (n + 1) a) : ℝ) ^ ((n + 1 : ℕ) : ℝ)⁻¹
      ≤ (y ^ (n + 1)) ^ ((n + 1 : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (h (n + 1) n.succ_ne_zero) (by positivity)
    _ = y := Real.pow_rpow_inv_natCast hy n.succ_ne_zero

/-- A spectral point is at least the asymptotic subrank. -/
theorem AsymptoticSpectrum.asympSubrank_le_apply {φ : R → ℝ} (hφ : φ ∈ asymptoticSpectrum le)
    (a : R) : asympSubrank le a ≤ φ a :=
  (asympSubrank_le_iff hP).2 fun n _ => by
    simpa only [AsymptoticSpectrum.map_npowRec hφ] using
      AsymptoticSpectrum.abstractSubrank_le_apply hP hφ (npowRec n a)

/-- The asymptotic subrank is at most the asymptotic rank. -/
theorem asympSubrank_le_asympRank (a : R) : asympSubrank le a ≤ asympRank le a := by
  obtain ⟨φ, hφ⟩ := hP.asymptoticSpectrum_nonempty
  exact (AsymptoticSpectrum.asympSubrank_le_apply hP hφ a).trans
    (AsymptoticSpectrum.apply_le_asympRank hP hφ a)

/-- The asymptotic subrank is monotone. -/
theorem asympSubrank_mono {a b : R} (h : le a b) : asympSubrank le a ≤ asympSubrank le b := by
  refine (asympSubrank_le_iff hP).2 fun n _ =>
    le_trans ?_ (abstractSubrank_le_asympSubrank_pow hP b n)
  have hpow : le (npowRec n a) (npowRec n b) := by
    rw [← hP.toClasses_le_toClasses] at h ⊢
    simpa using pow_le_pow_left₀ (hP.zero_le _) h n
  exact_mod_cast abstractSubrank_mono hP hpow

/-- The asymptotic subrank of the natural number `n` is `n`. -/
@[simp]
theorem asympSubrank_unaryCast (n : ℕ) : asympSubrank le (Nat.unaryCast n) = n := by
  refine le_antisymm ((asympSubrank_le_asympRank hP _).trans_eq (asympRank_unaryCast hP n)) ?_
  have h : n ≤ abstractSubrank le (npowRec 1 (Nat.unaryCast n)) :=
    le_abstractSubrank_of_le_toClasses hP (by simp)
  simpa using (Nat.cast_le (α := ℝ).2 h).trans (abstractSubrank_le_asympSubrank_pow hP _ 1)

/-- For `1 ≤ a`, `Q(aⁿ)^(1/n)` tends to the asymptotic subrank (Fekete's lemma for
supermultiplicative sequences). -/
theorem tendsto_abstractSubrank_npowRec_rpow {a : R} (ha : le 1 a) :
    Tendsto (fun n : ℕ => (abstractSubrank le (npowRec n a) : ℝ) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (asympSubrank le a)) := by
  rw [asympSubrank_def]
  refine (iSup_pos_and_tendsto_rpow_inv_of_supermultiplicative
    (q := fun n => (abstractSubrank le (npowRec n a) : ℝ)) (C := abstractRank le a)
    (fun n => ?_) (fun m n => ?_) fun n => ?_).2
  · exact_mod_cast one_le_abstractSubrank_npowRec hP ha n
  · exact_mod_cast abstractSubrank_npowRec_mul_abstractSubrank_npowRec_le hP a m n
  · exact_mod_cast (abstractSubrank_le_abstractRank hP _).trans (abstractRank_npowRec_le hP a n)

/-- If `2 ≤ aᵏ` and `y ≤ φ a` for every spectral point `φ`, then `⌊yᵐ⌋ ≤ Sᵐ` for every `m`,
where `S` is the asymptotic subrank of `a`: by duality `⌊yᵐ⌋ ≲ aᵐ`, and the subexponential
factor `2^(g N)` of `⌊yᵐ⌋ᴺ ≲ a^(mN)` is absorbed by `a^(k g N)`. -/
private theorem floor_pow_le_asympSubrank_pow {a : R} {k : ℕ}
    (hk : le (Nat.unaryCast 2) (npowRec k a)) {y : ℝ} (hy : 0 ≤ y)
    (hmin : ∀ φ ∈ asymptoticSpectrum le, y ≤ φ a) (m : ℕ) :
    (⌊y ^ m⌋₊ : ℝ) ≤ asympSubrank le a ^ m := by
  set S := asympSubrank le a
  have hc : asympLE le (Nat.unaryCast ⌊y ^ m⌋₊) (npowRec m a) :=
    (asympLE_iff_forall_mem_asymptoticSpectrum hP _ _).2 fun φ hφ => by
      rw [AsymptoticSpectrum.map_npowRec hφ,
        AsymptoticSpectrum.map_unaryCast hφ (hP.zero_add_equiv 0)]
      exact (Nat.floor_le (by positivity)).trans (pow_le_pow_left₀ hy (hmin φ hφ) m)
  obtain ⟨g, hg, hle⟩ := (asympLE_iff_toClasses hP).1 hc
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (S ^ k) one_lt_two
  refine Real.le_of_forall_pow_le_two_pow_mul (f := fun N => j * g N)
    (by simpa [mul_div_assoc] using hg.const_mul (j : ℝ)) fun N => ?_
  have h2 : (2 : hP.Classes) ≤ hP.toClasses a ^ k := by
    simpa using (hP.toClasses_le_toClasses).2 hk
  -- In the classes, `⌊yᵐ⌋ᴺ ≤ 2^(g N) a^(mN) ≤ a^(k g N + m N)`.
  have hsub : ⌊y ^ m⌋₊ ^ N ≤ abstractSubrank le (npowRec (k * g N + m * N) a) :=
    le_abstractSubrank_of_le_toClasses hP <| by
      have h := hle N
      simp only [hP.toClasses_unaryCast, hP.toClasses_npowRec] at h
      rw [hP.toClasses_npowRec, pow_add, pow_mul, Nat.cast_pow]
      calc ((⌊y ^ m⌋₊ : ℕ) : hP.Classes) ^ N ≤ 2 ^ g N * (hP.toClasses a ^ m) ^ N := h
        _ ≤ (hP.toClasses a ^ k) ^ g N * (hP.toClasses a ^ m) ^ N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two h2 _) (hP.zero_le _)
        _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm m N]
  have hS : 0 ≤ S := asympSubrank_nonneg hP a
  calc (⌊y ^ m⌋₊ : ℝ) ^ N ≤ abstractSubrank le (npowRec (k * g N + m * N) a) := by
        exact_mod_cast hsub
    _ ≤ S ^ (k * g N + m * N) := abstractSubrank_le_asympSubrank_pow hP a _
    _ = (S ^ k) ^ g N * (S ^ m) ^ N := by rw [pow_add, pow_mul, pow_mul]
    _ ≤ ((2 : ℝ) ^ j) ^ g N * (S ^ m) ^ N := by gcongr
    _ = 2 ^ (j * g N) * (S ^ m) ^ N := by rw [← pow_mul]

/-- For `1 ≤ a` gapped, the asymptotic subrank of `a` is the least value at `a` of a point of the
asymptotic spectrum. -/
theorem isLeast_asympSubrank {a : R} (ha : le 1 a) (hg : IsGapped le a) :
    IsLeast ((fun φ => φ a) '' asymptoticSpectrum le) (asympSubrank le a) := by
  obtain ⟨φ₀, hφ₀, hmin⟩ := (isCompact_asymptoticSpectrum hP).exists_isMinOn
    hP.asymptoticSpectrum_nonempty (continuous_apply a).continuousOn
  have hmin' : ∀ φ ∈ asymptoticSpectrum le, φ₀ a ≤ φ a := isMinOn_iff.1 hmin
  have hS1 : 1 ≤ asympSubrank le a := by
    have h1 := abstractSubrank_rpow_le_asympSubrank hP a one_ne_zero
    rw [Nat.cast_one, inv_one, Real.rpow_one] at h1
    exact le_trans (by exact_mod_cast one_le_abstractSubrank_npowRec hP ha 1) h1
  have hle : φ₀ a ≤ asympSubrank le a := by
    rcases hg with ⟨k, hk⟩ | ⟨φ₁, hφ₁, h1⟩
    · have hy : 0 ≤ φ₀ a :=
        (Nat.cast_nonneg _).trans (AsymptoticSpectrum.abstractSubrank_le_apply hP hφ₀ a)
      refine Real.le_of_forall_pow_le_two_pow_mul (f := fun _ => 1)
        (by simpa using tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)) fun m => ?_
      have hfl := floor_pow_le_asympSubrank_pow hP hk hy hmin' m
      have hpow : 1 ≤ asympSubrank le a ^ m := one_le_pow₀ hS1
      calc φ₀ a ^ m ≤ ⌊φ₀ a ^ m⌋₊ + 1 := (Nat.lt_floor_add_one _).le
        _ ≤ 2 ^ 1 * asympSubrank le a ^ m := by linarith
    · exact (hmin' φ₁ hφ₁).trans (h1.trans_le hS1)
  refine ⟨⟨φ₀, hφ₀, le_antisymm hle (AsymptoticSpectrum.asympSubrank_le_apply hP hφ₀ a)⟩, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  exact AsymptoticSpectrum.asympSubrank_le_apply hP hφ a

end Subrank

end TauCeti
