/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Uniqueness of leading monomials

Let `g` be a function of a variable `z` in a nontrivially normed field, with values in a normed
space, such that `g z = z ^ n • a + o(‖z‖ ^ n)` at the origin. The coefficient `a` is determined by
`g` and `n` (`Asymptotics.eq_of_isLittleO_sub_pow_smul`). If `a ≠ 0`, then `n` is the order of
vanishing of `g`: `g = o(‖z‖ ^ m)` exactly for `m < n`
(`Asymptotics.isLittleO_norm_pow_iff_lt_of_isLittleO_sub_pow_smul`). So the pair `(n, a)` with
`a ≠ 0` is unique (`Asymptotics.eq_and_eq_of_isLittleO_sub_pow_smul`).
-/

public section

open Filter Topology

namespace Asymptotics

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g : 𝕜 → E} {m n : ℕ} {a b : E}

/-- The coefficient of `z ^ n` in an expansion to order `n` is unique. -/
theorem eq_of_isLittleO_sub_pow_smul (ha : (fun z ↦ g z - z ^ n • a) =o[𝓝 0] fun z ↦ ‖z‖ ^ n)
    (hb : (fun z ↦ g z - z ^ n • b) =o[𝓝 0] fun z ↦ ‖z‖ ^ n) : a = b := by
  have h : (fun z : 𝕜 ↦ z ^ n • (a - b)) =o[𝓝 0] fun z ↦ z ^ n := by
    refine isLittleO_norm_right.1 (((hb.sub ha).congr_left fun z ↦ ?_).congr_right
      fun z ↦ (norm_pow z n).symm)
    rw [smul_sub]
    abel
  have hne : ∃ᶠ z in 𝓝 (0 : 𝕜), ‖z ^ n‖ ≠ 0 :=
    ((eventually_mem_nhdsWithin (a := (0 : 𝕜)) (s := {0}ᶜ)).frequently.filter_mono
      nhdsWithin_le_nhds).mono fun z hz ↦ norm_ne_zero_iff.2 (pow_ne_zero n hz)
  exact sub_eq_zero.1 ((isLittleO_smul_const_self_iff (.of_forall fun _ ↦ norm_nonneg _) hne
    (norm_smul · _)).1 h)

/-- If `g` has the nonzero leading monomial `z ^ n • a`, then `g` is `o(‖z‖ ^ m)` exactly for
`m < n`. -/
theorem isLittleO_norm_pow_iff_lt_of_isLittleO_sub_pow_smul (ha : a ≠ 0)
    (hg : (fun z ↦ g z - z ^ n • a) =o[𝓝 0] fun z ↦ ‖z‖ ^ n) :
    (g =o[𝓝 0] fun z ↦ ‖z‖ ^ m) ↔ m < n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hle
    refine ha (eq_of_isLittleO_sub_pow_smul hg ?_)
    simpa using h.trans_isBigO (isBigO_norm_pow_norm_pow_nhds_zero_of_le hle)
  · have hpow : (fun z : 𝕜 ↦ z ^ n • a) =o[𝓝 0] fun z ↦ ‖z‖ ^ m := by
      refine (isBigO_smul_const_self (fun z : 𝕜 ↦ z ^ n) a
        fun r ↦ (norm_smul r a).le).trans_isLittleO ?_
      simpa only [← norm_pow] using (isLittleO_pow_pow (𝕜 := 𝕜) h).norm_right
    refine ((hg.trans_isBigO (isBigO_norm_pow_norm_pow_nhds_zero_of_le h.le)).add hpow).congr_left
      fun z ↦ sub_add_cancel _ _

/-- **Uniqueness of the leading monomial.** A function has at most one leading monomial
`z ^ n • a` with `a ≠ 0`: both the exponent and the coefficient are determined. -/
theorem eq_and_eq_of_isLittleO_sub_pow_smul (ha : a ≠ 0) (hb : b ≠ 0)
    (hga : (fun z ↦ g z - z ^ m • a) =o[𝓝 0] fun z ↦ ‖z‖ ^ m)
    (hgb : (fun z ↦ g z - z ^ n • b) =o[𝓝 0] fun z ↦ ‖z‖ ^ n) : m = n ∧ a = b := by
  have h (l : ℕ) : l < m ↔ l < n :=
    (isLittleO_norm_pow_iff_lt_of_isLittleO_sub_pow_smul ha hga).symm.trans
      (isLittleO_norm_pow_iff_lt_of_isLittleO_sub_pow_smul hb hgb)
  obtain rfl : m = n := eq_of_forall_lt_iff h
  exact ⟨rfl, eq_of_isLittleO_sub_pow_smul hga hgb⟩

end Asymptotics
