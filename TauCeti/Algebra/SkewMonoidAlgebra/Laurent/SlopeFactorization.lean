/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.LaurentSeries.Valuation.Basic
import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Reversal
import TauCeti.RingTheory.LaurentSeries.Convergence

/-!
# Formal threshold slope factorization of skew Laurent operators

Over a division ring `K` with a sequentially complete `ℤ`-invariant additive valuation `v`, any
skew Laurent operator `P ∈ K[Φ, Φ⁻¹; σ]` with singleton Newton face `{d}` at geometric slope `γ`
factors uniquely as `P = Q * R` (`Q` supported in `≥ 0` of face `{0}`; `R` supported in `≤ d`
with `R_d = 1` of face `{d}`), and symmetrically as `P = R' * Q'` (`Q'` with constant term `1`).
This specializes to formal Laurent series `k⸨X⸩` with `LaurentSeries.realAddVal k` and
automorphisms induced by `TauCeti.LaurentSeries.rescale q`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §§2.2.2–2.3.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci. Toulouse
  Math. (6) **16** (2007), §§1.3–1.4, Proposition 1.3 and Corollary 1.5.
-/

public noncomputable section

open Multiplicative TauCeti
open scoped LaurentSeries

namespace SkewMonoidAlgebra

section DivisionRing

variable {K : Type*} [DivisionRing K] {v : AddValuation K (WithTop ℝ)}

private def IsTiltedBound (v : AddValuation K (WithTop ℝ)) (γ r : ℝ)
    (f : SkewMonoidAlgebra K (Multiplicative ℤ)) : Prop :=
  ∀ i : ℤ, ((r + γ * i : ℝ) : WithTop ℝ) ≤ v (f.coeff (ofAdd i))

private theorem isTiltedBound_add {γ r : ℝ} {f g : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hf : IsTiltedBound v γ r f) (hg : IsTiltedBound v γ r g) :
    IsTiltedBound v γ r (f + g) := fun i ↦ by simpa using v.map_le_add (hf i) (hg i)

private theorem isTiltedBound_sub {γ r : ℝ} {f g : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hf : IsTiltedBound v γ r f) (hg : IsTiltedBound v γ r g) :
    IsTiltedBound v γ r (f - g) := fun i ↦ by
  simpa [sub_eq_add_neg] using v.map_le_add (hf i) (by simpa using hg i)

private theorem isTiltedBound_mono {γ r₁ r₂ : ℝ} {f : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hr : r₁ ≤ r₂) (hf : IsTiltedBound v γ r₂ f) : IsTiltedBound v γ r₁ f := fun i ↦
  le_trans (WithTop.coe_le_coe.mpr (by gcongr)) (hf i)

private theorem isTiltedBound_mul [MulSemiringAction (Multiplicative ℤ) K]
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {γ r₁ r₂ : ℝ} {f g : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hf : IsTiltedBound v γ r₁ f) (hg : IsTiltedBound v γ r₂ g) :
    IsTiltedBound v γ (r₁ + r₂) (f * g) := fun i ↦ by
  classical
  rw [coeff_mul_left, Finsupp.sum]; refine v.map_le_sum fun a _ ↦ ?_
  rw [v.map_mul, hv, ← ofAdd_toAdd a, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub,
    show r₁ + r₂ + γ * i = (r₁ + γ * a.toAdd) + (r₂ + γ * (i - a.toAdd : ℤ)) by push_cast; ring,
    WithTop.coe_add]
  exact add_le_add (by simpa using hf a.toAdd) (hg (i - a.toAdd))

private theorem eq_zero_of_forall_isTiltedBound {γ : ℝ}
    {f : SkewMonoidAlgebra K (Multiplicative ℤ)} (hf : ∀ r : ℝ, IsTiltedBound v γ r f) :
    f = 0 := by
  apply coeff_injective; ext a; obtain ⟨i, rfl⟩ := ofAdd.surjective a; by_contra h
  have hb := hf ((v (f.coeff (ofAdd i))).untop₀ - γ * i + 1) i
  conv_rhs at hb => rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr h)]
  rw [WithTop.coe_le_coe] at hb; linarith

private theorem exists_isTiltedBound {γ : ℝ} (f : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    ∃ r : ℝ, IsTiltedBound v γ r f := by
  classical
  by_cases hf : f = 0; · exact ⟨0, fun _ ↦ by simp [hf]⟩
  let g (i : ℤ) : ℝ := (v (f.coeff (ofAdd i))).untop₀ - γ * i
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image (f.support.image toAdd) g
    ⟨_, Finset.mem_image_of_mem _ (Finset.ne_empty_iff_nonempty.mp
      (mt support_eq_empty.mp hf)).choose_spec⟩
  refine ⟨g i₀, fun i ↦ ?_⟩
  by_cases hi : ofAdd i ∈ f.support; swap; · simp [notMem_support_iff.mp hi]
  rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (mem_support_iff.mp hi)), WithTop.coe_le_coe]
  exact (by have := hmin i (Finset.mem_image.mpr ⟨ofAdd i, hi, rfl⟩); dsimp [g] at this; linarith)

private theorem exists_pos_isTiltedBound_sub_single_of_newtonFace_eq_singleton
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ : ℝ} {d : ℤ}
    (hface : P.newtonFace v γ = {d}) (hcoeff : P.coeff (ofAdd d) = 1) :
    ∃ ε : ℝ, 0 < ε ∧ IsTiltedBound v γ (-γ * d + ε) (P - single (ofAdd d) 1) := by
  classical
  obtain ⟨c, hc, hcd⟩ := mem_newtonFace.mp (hface ▸ Set.mem_singleton d)
  rw [hcoeff, v.map_one, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hcd
  let S := (P.support.image toAdd).erase d
  by_cases hS : S.Nonempty
  · let g (i : ℤ) : ℝ := (v (P.coeff (ofAdd i))).untop₀ - (-γ * d + γ * i)
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S g hS
    obtain ⟨a, ha, hai⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hi₀).2
    have hlt := lt_of_le_of_ne (coe_le_intSupportingValue_iff.mp hc.ge i₀) fun h ↦ by
      have : i₀ ∈ P.newtonFace v γ := (mem_newtonFace_iff_of_intSupportingValue_eq hc).mpr h.symm
      simp [hface, (Finset.mem_erase.mp hi₀).1] at this
    rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (mem_support_iff.mp (by simpa [← hai]
      using ha))), WithTop.coe_lt_coe] at hlt
    refine ⟨g i₀, sub_pos.mpr (by linarith), fun i ↦ ?_⟩
    rw [coeff_sub, Finsupp.sub_apply, coeff_single_apply]
    by_cases hid : ofAdd d = ofAdd i; · obtain rfl := ofAdd.injective hid; simp [hcoeff]
    by_cases hi : P.coeff (ofAdd i) = 0; · simp [hid, hi]
    rw [ite_eq_right hid, sub_zero, ← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hi),
      WithTop.coe_le_coe]
    have := hmin i (Finset.mem_erase.mpr ⟨fun h ↦ hid (congrArg ofAdd h.symm),
      Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr hi, rfl⟩⟩); dsimp [g] at this; linarith
  · refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
    rw [coeff_sub, Finsupp.sub_apply, coeff_single_apply]
    by_cases hid : ofAdd d = ofAdd i; · obtain rfl := ofAdd.injective hid; simp [hcoeff]
    have hi0 : P.coeff (ofAdd i) = 0 := by_contra fun hi ↦ hS ⟨i, Finset.mem_erase.mpr
      ⟨fun h ↦ hid (congrArg ofAdd h.symm), Finset.mem_image.mpr
        ⟨_, mem_support_iff.mpr hi, rfl⟩⟩⟩
    simp [hid, hi0]

private theorem newtonFace_eq_singleton_of_isTiltedBound_val_zero
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ ε : ℝ} {d : ℤ} (hε : 0 < ε)
    (hv0 : v (P.coeff (ofAdd d)) = 0)
    (hb : ∀ i : ℤ, i ≠ d → ((-γ * d + ε + γ * i : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd i))) :
    P.newtonFace v γ = {d} := by
  have hd : v (P.coeff (ofAdd d)) = (((-γ * d) + γ * d : ℝ) : WithTop ℝ) := by simp [hv0]
  have hle (i : ℤ) : (((-γ * d) + γ * i : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd i)) := by
    by_cases hid : i = d; · subst hid; exact hd.ge
    exact le_trans (WithTop.coe_le_coe.mpr (by linarith)) (hb i hid)
  have hc := intSupportingValue_eq_of_forall_le_of_eq hle hd
  ext i; rw [mem_newtonFace_iff_of_intSupportingValue_eq hc, Set.mem_singleton_iff]
  refine ⟨fun hi ↦ by_contra fun hid ↦ ?_, fun hi ↦ hi ▸ hd⟩
  have hbi := hb i hid; rw [hi, WithTop.coe_le_coe] at hbi; linarith

private theorem newtonFace_eq_singleton_zero_of_isTiltedBound_sub_one
    {Q : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ ε : ℝ} (hε : 0 < ε)
    (hb : IsTiltedBound v γ ε (Q - 1)) : Q.newtonFace v γ = {0} ∧ Q.coeff 1 ≠ 0 := by
  have hb0 : (ε : WithTop ℝ) ≤ v (Q.coeff 1 - 1) := by
    have h := hb 0; rwa [coeff_sub, Finsupp.sub_apply, one_def, coeff_single_apply, ofAdd_zero,
      ite_eq_left rfl, Int.cast_zero, mul_zero, add_zero] at h
  have hq0 : v (Q.coeff 1) = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt0 | hgt0
    · have hle := v.map_add (Q.coeff 1 - 1) 1
      rw [sub_add_cancel, min_eq_right (le_trans (v.map_one ▸ WithTop.coe_le_coe.mpr hε.le) hb0),
        v.map_one] at hle; exact absurd (hlt0.trans_le hle) (lt_irrefl _)
    · have h2 := v.map_add (Q.coeff 1) (-(Q.coeff 1 - 1))
      rw [← sub_eq_add_neg, sub_sub_cancel, v.map_one, v.map_neg] at h2
      exact absurd (lt_of_lt_of_le (lt_min hgt0 (lt_of_lt_of_le (WithTop.coe_pos.mpr hε) hb0)) h2)
        (lt_irrefl _)
  refine ⟨newtonFace_eq_singleton_of_isTiltedBound_val_zero hε (by simpa [ofAdd_zero] using hq0)
    fun i hi ↦ by
      have hbi := hb i; rw [coeff_sub, Finsupp.sub_apply, one_def, coeff_single_apply,
        ite_eq_right (fun h ↦ hi (ofAdd.injective (by simpa using h)).symm), sub_zero] at hbi
      simpa using hbi,
    fun hz ↦ by rw [hz, v.map_zero] at hq0; exact WithTop.top_ne_zero hq0⟩

private theorem newtonFace_eq_image_add_of_val_shift
    {P Q : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ : ℝ} (c : ℝ) {k : ℤ} (hP : P ≠ 0)
    (hshift : ∀ i : ℤ, v (Q.coeff (ofAdd i)) = (c : WithTop ℝ) + v (P.coeff (ofAdd (i - k)))) :
    Q.newtonFace v γ = (· + k) '' P.newtonFace v γ := by
  obtain ⟨hlP, _⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace hP v γ
  obtain ⟨a, ha, ha_eq⟩ := mem_newtonFace.mp hlP.1
  let d : ℝ := a + c - γ * k
  have hline (i : ℤ) : d + γ * i = c + (a + γ * (i - k : ℤ)) := by dsimp [d]; push_cast; ring
  have hle (i : ℤ) : ((d + γ * i : ℝ) : WithTop ℝ) ≤ v (Q.coeff (ofAdd i)) := by
    rw [hshift, hline, WithTop.coe_add]
    exact add_le_add_right (coe_le_intSupportingValue_iff.mp ha.ge (i - k)) _
  have hd := intSupportingValue_eq_of_forall_le_of_eq hle (by
    rw [hshift, add_sub_cancel_right, ha_eq, hline, add_sub_cancel_right]; simp [WithTop.coe_add])
  ext i; rw [mem_newtonFace_iff_of_intSupportingValue_eq hd]
  refine ⟨fun hi ↦ ⟨i - k, (mem_newtonFace_iff_of_intSupportingValue_eq ha).mpr ?_, by ring⟩, ?_⟩
  · rw [hshift, hline, WithTop.coe_add] at hi; exact WithTop.add_left_cancel WithTop.coe_ne_top hi
  · rintro ⟨j, hj, rfl⟩; rw [mem_newtonFace_iff_of_intSupportingValue_eq ha] at hj
    rw [hshift, add_sub_cancel_right, hj, hline, add_sub_cancel_right]; simp [WithTop.coe_add]

private theorem newtonFace_single_mul [MulSemiringAction (Multiplicative ℤ) K]
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) (k : ℤ) {c : K} (hc : c ≠ 0) :
    (single (ofAdd k) c * P).newtonFace v γ = (· + k) '' P.newtonFace v γ := by
  by_cases hP : P = 0; · subst hP; simp
  refine newtonFace_eq_image_add_of_val_shift (v c).untop₀ hP fun i ↦ ?_
  rw [coeff_single_mul, v.map_mul, hv, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub,
    WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hc)]

private theorem newtonFace_mul_single [MulSemiringAction (Multiplicative ℤ) K]
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) (k : ℤ) {c : K} (hc : c ≠ 0) :
    (P * single (ofAdd k) c).newtonFace v γ = (· + k) '' P.newtonFace v γ := by
  by_cases hP : P = 0; · subst hP; simp
  refine newtonFace_eq_image_add_of_val_shift (v c).untop₀ hP fun i ↦ ?_
  rw [coeff_mul_single, v.map_mul, hv, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg,
    WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hc), add_comm]

end DivisionRing

section Ring

variable {K : Type*} [Ring K] {v : AddValuation K (WithTop ℝ)}

/-- If `Q` has no negative-exponent terms and its Newton face at `γ` is `{0}`, then its Newton face
at every geometric slope `σ ≤ γ` is `{0}`. -/
theorem newtonFace_eq_singleton_zero_of_le {Q : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ σ : ℝ}
    (hsupp : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0)
    (hface : Q.newtonFace v γ = {0}) (hσ : σ ≤ γ) : Q.newtonFace v σ = {0} := by
  obtain ⟨c, hc, hc0⟩ := mem_newtonFace.mp (hface ▸ Set.mem_singleton 0)
  rw [Int.cast_zero, mul_zero, add_zero, ofAdd_zero] at hc0
  have hle (i : ℤ) : ((c + σ * i : ℝ) : WithTop ℝ) ≤ v (Q.coeff (ofAdd i)) := by
    by_cases hi : i < 0; · simp [hsupp i hi]
    have : (0 : ℝ) ≤ i := Int.cast_nonneg_iff.mpr (not_lt.mp hi)
    exact le_trans (WithTop.coe_le_coe.mpr (by nlinarith))
      (coe_le_intSupportingValue_iff.mp hc.ge i)
  have hcσ := intSupportingValue_eq_of_forall_le_of_eq hle (i := 0) (by simpa using hc0)
  ext i; rw [mem_newtonFace_iff_of_intSupportingValue_eq hcσ, Set.mem_singleton_iff]
  refine ⟨fun hi ↦ by_contra fun hne ↦ ?_,
    fun hi ↦ by rw [hi, Int.cast_zero, mul_zero, add_zero, ofAdd_zero]; exact hc0⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hsupp i hlt, v.map_zero] at hi; exact WithTop.coe_ne_top hi.symm
  · have hlt_v := lt_of_le_of_ne (coe_le_intSupportingValue_iff.mp hc.ge i) fun h ↦ by
      have : i ∈ Q.newtonFace v γ := (mem_newtonFace_iff_of_intSupportingValue_eq hc).mpr h.symm
      simp [hface, hgt.ne'] at this
    have : (0 : ℝ) ≤ i := Int.cast_nonneg_iff.mpr hgt.le
    rw [hi, WithTop.coe_lt_coe] at hlt_v; nlinarith

/-- If `Q` has no negative-exponent terms and its Newton face at `γ` is `{0}`, then it has
multiplicity zero at every geometric slope `σ ≤ γ`. -/
theorem newtonSlopeMultiplicity_eq_zero_of_le {Q : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ σ : ℝ}
    (hsupp : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0)
    (hface : Q.newtonFace v γ = {0}) (hσ : σ ≤ γ) : Q.newtonSlopeMultiplicity v σ = 0 := by
  rw [newtonSlopeMultiplicity_def, newtonFace_eq_singleton_zero_of_le hsupp hface hσ]; simp

/-- If `R` has no terms of exponent greater than `d` and its Newton face at `γ` is `{d}`, then
its Newton face at every geometric slope `γ ≤ σ` is `{d}`. -/
theorem newtonFace_eq_singleton_of_ge {R : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ σ : ℝ} {d : ℤ}
    (hsupp : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0)
    (hface : R.newtonFace v γ = {d}) (hσ : γ ≤ σ) : R.newtonFace v σ = {d} := by
  obtain ⟨c, hc, hcd⟩ := mem_newtonFace.mp (hface ▸ Set.mem_singleton d)
  let c' : ℝ := c + (γ - σ) * d
  have hcd' : v (R.coeff (ofAdd d)) = ((c' + σ * d : ℝ) : WithTop ℝ) := by
    rw [hcd]; congr 1; dsimp [c']; ring
  have hle (i : ℤ) : ((c' + σ * i : ℝ) : WithTop ℝ) ≤ v (R.coeff (ofAdd i)) := by
    by_cases hi : d < i; · simp [hsupp i hi]
    have : (i : ℝ) - d ≤ 0 := sub_nonpos.mpr (Int.cast_le.mpr (not_lt.mp hi))
    exact le_trans (WithTop.coe_le_coe.mpr (by dsimp [c']; nlinarith))
      (coe_le_intSupportingValue_iff.mp hc.ge i)
  have hcσ := intSupportingValue_eq_of_forall_le_of_eq hle hcd'
  ext i; rw [mem_newtonFace_iff_of_intSupportingValue_eq hcσ, Set.mem_singleton_iff]
  refine ⟨fun hi ↦ by_contra fun hne ↦ ?_, fun hi ↦ hi ▸ hcd'⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_v := lt_of_le_of_ne (coe_le_intSupportingValue_iff.mp hc.ge i) fun h ↦ by
      have : i ∈ R.newtonFace v γ := (mem_newtonFace_iff_of_intSupportingValue_eq hc).mpr h.symm
      simp [hface, hlt.ne] at this
    have : (i : ℝ) - d ≤ 0 := sub_nonpos.mpr (Int.cast_le.mpr hlt.le)
    rw [hi, WithTop.coe_lt_coe] at hlt_v; dsimp [c'] at hlt_v; nlinarith
  · rw [hsupp i hgt, v.map_zero] at hi; exact WithTop.coe_ne_top hi.symm

/-- If `R` has no terms of exponent greater than `d` and its Newton face at `γ` is `{d}`, then
it has multiplicity zero at every geometric slope `γ ≤ σ`. -/
theorem newtonSlopeMultiplicity_eq_zero_of_ge {R : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ σ : ℝ}
    {d : ℤ} (hsupp : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0)
    (hface : R.newtonFace v γ = {d}) (hσ : γ ≤ σ) : R.newtonSlopeMultiplicity v σ = 0 := by
  rw [newtonSlopeMultiplicity_def, newtonFace_eq_singleton_of_ge hsupp hface hσ]; simp

end Ring

section WindowLimit

variable {K : Type*} [DivisionRing K] {v : AddValuation K (WithTop ℝ)}

private def splitBelow (d : ℤ) (f : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    SkewMonoidAlgebra K (Multiplicative ℤ) := ⟨f.coeff.filter (fun a ↦ a.toAdd < d)⟩

private def splitAbove (d : ℤ) (f : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    SkewMonoidAlgebra K (Multiplicative ℤ) := ⟨f.coeff.filter (fun a ↦ d ≤ a.toAdd)⟩

private theorem splitAbove_add_splitBelow (d : ℤ) (f : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    splitAbove d f + splitBelow d f = f := by
  apply coeff_injective; ext a; simp only [coeff_add, Finsupp.add_apply, splitAbove, splitBelow,
    Finsupp.filter_apply]; by_cases h : d ≤ a.toAdd <;> simp [h, not_lt.mpr, not_le.mp]

private theorem isTiltedBound_splitBelow {γ r : ℝ} {d : ℤ}
    {f : SkewMonoidAlgebra K (Multiplicative ℤ)} (hf : IsTiltedBound v γ r f) :
    IsTiltedBound v γ r (splitBelow d f) := fun i ↦ by
  simp only [splitBelow, Finsupp.filter_apply, toAdd_ofAdd]; split_ifs; exacts [hf i, by simp]

private theorem isTiltedBound_splitAbove_mul_single [MulSemiringAction (Multiplicative ℤ) K]
    {γ r : ℝ} {d : ℤ} {f : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hf : IsTiltedBound v γ r f) :
    IsTiltedBound v γ (r + γ * d) (splitAbove d f * single (ofAdd d)⁻¹ 1) := fun i ↦ by
  rw [coeff_mul_single, inv_inv, ← ofAdd_add, smul_one, mul_one]
  simp only [splitAbove, Finsupp.filter_apply, toAdd_ofAdd]
  split_ifs; exacts [by convert hf (i + d) using 2; push_cast; ring, by simp]

private theorem exists_limit_of_isTiltedBound_succ
    (hcomplete : ∀ u : ℕ → K,
      (∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (u (n + 1) - u n)) →
      ∃ x : K, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (x - u n))
    {a b : ℤ} {γ c ε : ℝ} (hε : 0 < ε) {F : ℕ → SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hsupp : ∀ m (i : ℤ), i < a ∨ b < i → (F m).coeff (ofAdd i) = 0)
    (hstep : ∀ m : ℕ, IsTiltedBound v γ (c + (m + 1 : ℕ) * ε) (F (m + 1) - F m)) :
    ∃ L : SkewMonoidAlgebra K (Multiplicative ℤ),
      (∀ i : ℤ, i < a ∨ b < i → L.coeff (ofAdd i) = 0) ∧
      ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsTiltedBound v γ M (L - F n) := by
  classical
  have hlim (i : ℤ) : ∃ x : K, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      (M : WithTop ℝ) ≤ v (x - (F n).coeff (ofAdd i)) :=
    hcomplete (fun m ↦ (F m).coeff (ofAdd i)) fun M ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt ((M - c - γ * i) / ε); refine ⟨N, fun n hn ↦ ?_⟩
      have hleN : (N : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : N ≤ n + 1)
      have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN hleN)
      have hs := hstep n i; rw [coeff_sub, Finsupp.sub_apply] at hs
      exact le_trans (WithTop.coe_le_coe.mpr (by linarith)) hs
  choose lim hlim using hlim
  let L : SkewMonoidAlgebra K (Multiplicative ℤ) := ∑ i ∈ Finset.Icc a b, single (ofAdd i) (lim i)
  have hL_coeff (i : ℤ) : L.coeff (ofAdd i) = if i ∈ Finset.Icc a b then lim i else 0 := by
    have hsum (s : Finset ℤ) : (∑ j ∈ s, single (ofAdd j) (lim j)).coeff (ofAdd i) =
        ∑ j ∈ s, (single (ofAdd j) (lim j)).coeff (ofAdd i) := by
      induction s using Finset.induction_on <;> simp [*]
    rw [show L = ∑ j ∈ Finset.Icc a b, single (ofAdd j) (lim j) from rfl, hsum]
    split_ifs with hi
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [coeff_single_apply, ite_eq_right fun h ↦ hji (ofAdd.injective h)]) (absurd hi ·)]; simp
    · exact Finset.sum_eq_zero fun j hj ↦ by
        rw [coeff_single_apply, ite_eq_right fun h ↦ hi (by cases ofAdd.injective h; exact hj)]
  refine ⟨L, fun i hi ↦ by
      rw [hL_coeff, ite_eq_right fun h ↦ by simp [Finset.mem_Icc] at h; omega], fun M ↦ ?_⟩
  choose N hN using fun i : ℤ ↦ hlim i (M + γ * i)
  refine ⟨Finset.sup (Finset.Icc a b) N, fun n hn i ↦ ?_⟩
  rw [coeff_sub, Finsupp.sub_apply, hL_coeff]; split_ifs with hi
  exacts [hN i n (le_trans (Finset.le_sup hi) hn),
    by rw [hsupp n i (by simp [Finset.mem_Icc] at hi; omega), sub_zero, v.map_zero]; exact le_top]

private theorem mul_eq_of_tendsto_isTiltedBound [MulSemiringAction (Multiplicative ℤ) K]
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {γ rQ : ℝ} {P Q R : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {Qm Rm : ℕ → SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hbQ : ∀ n, IsTiltedBound v γ rQ (Qm n))
    (hQ : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsTiltedBound v γ M (Q - Qm n))
    (hR : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsTiltedBound v γ M (R - Rm n))
    (hP : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, IsTiltedBound v γ M (P - Qm n * Rm n)) :
    Q * R = P := by
  apply sub_eq_zero.mp; apply eq_zero_of_forall_isTiltedBound (v := v) (γ := γ); intro M
  obtain ⟨rR, hrR⟩ := exists_isTiltedBound (v := v) (γ := γ) R
  obtain ⟨N₁, hN₁⟩ := hQ (M - rR); obtain ⟨N₂, hN₂⟩ := hR (M - rQ); obtain ⟨N₃, hN₃⟩ := hP M
  let n := max N₁ (max N₂ N₃)
  rw [show Q * R - P = (Q - Qm n) * R + Qm n * (R - Rm n) - (P - Qm n * Rm n) by
    simp only [sub_mul, mul_sub]; abel]
  exact isTiltedBound_sub (isTiltedBound_add
    (by simpa [sub_add_cancel] using isTiltedBound_mul hv (hN₁ n (le_max_left _ _)) hrR)
    (by simpa [add_sub_cancel] using isTiltedBound_mul hv (hbQ n) (hN₂ n
      (le_trans (le_max_left _ _) (le_max_right _ _)))))
    (hN₃ n (le_trans (le_max_right _ _) (le_max_right _ _)))

end WindowLimit

private theorem coeff_mul_extreme {K : Type*} [Semiring K] [MulSemiringAction (Multiplicative ℤ) K]
    {Q R : SkewMonoidAlgebra K (Multiplicative ℤ)} {a d : ℤ}
    (hQ : ∀ x ∈ Q.coeff.support, x ≠ ofAdd a → R.coeff (x⁻¹ * ofAdd (a + d)) = 0) :
    (Q * R).coeff (ofAdd (a + d)) = Q.coeff (ofAdd a) * (ofAdd a • R.coeff (ofAdd d)) := by
  classical
  rw [coeff_mul_left, Finsupp.sum]
  have hz : ∀ x ∈ Q.coeff.support, x ≠ ofAdd a →
      Q.coeff x * x • R.coeff (x⁻¹ * ofAdd (a + d)) = 0 := fun x hx hxa ↦ by
    rw [hQ x hx hxa, smul_zero, mul_zero]
  by_cases ha : ofAdd a ∈ Q.coeff.support
  · rw [Finset.sum_eq_single (ofAdd a) hz (absurd ha ·), ← ofAdd_neg, ← ofAdd_add,
      neg_add_cancel_left]
  · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
    exact Finset.sum_eq_zero fun x hx ↦ hz x hx (fun h ↦ ha (h ▸ hx))

/-- Support bounds for a threshold factorization `P = Q * R`. -/
theorem coeff_eq_zero_of_mul_eq {K : Type*} [Semiring K] [NoZeroDivisors K]
    [MulSemiringAction (Multiplicative ℤ) K]
    {P Q R : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b d : ℤ} (hPR : Q * R = P)
    (hPs : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (hQs : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) (hQ0 : Q.coeff 1 ≠ 0)
    (hRs : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) (hRd : R.coeff (ofAdd d) ≠ 0) :
    (∀ i : ℤ, i < 0 ∨ b - d < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ i : ℤ, i < a ∨ d < i → R.coeff (ofAdd i) = 0) := by
  classical
  refine ⟨fun i hi ↦ hi.elim (hQs i) fun hgt ↦ by_contra fun hQne ↦ ?_,
    fun i hi ↦ hi.elim (fun hlt ↦ by_contra fun hRne ↦ ?_) (hRs i)⟩
  · have hiS : i ∈ Q.support.image toAdd :=
      Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr hQne, rfl⟩
    let u := (Q.support.image toAdd).max' ⟨i, hiS⟩
    have hbu := lt_of_lt_of_le hgt (Finset.le_max' _ i hiS)
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (Finset.max'_mem _ ⟨i, hiS⟩)
    have hext := coeff_mul_extreme (Q := Q) (R := R) (a := u) (d := d) fun y hy hyu ↦ by
      have hlt : y.toAdd < u := lt_of_le_of_ne
        (Finset.le_max' _ y.toAdd (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
        fun h ↦ hyu (toAdd.injective (by simpa [u] using h))
      rw [← ofAdd_toAdd y, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub, hRs _ (by omega)]
    rw [hPR, hPs (u + d) (Or.inr (by omega))] at hext
    exact absurd hext.symm (mul_ne_zero
      (mem_support_iff.mp (by rwa [← ofAdd_toAdd x, hxu] at hx)) fun h ↦ hRd (by
        have := congrArg ((ofAdd u)⁻¹ • ·) h; rwa [inv_smul_smul, smul_zero] at this))
  · have hiS : i ∈ R.support.image toAdd :=
      Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr hRne, rfl⟩
    let l := (R.support.image toAdd).min' ⟨i, hiS⟩
    have hla := lt_of_le_of_lt (Finset.min'_le _ i hiS) hlt
    obtain ⟨x, hx, hxl⟩ := Finset.mem_image.mp (Finset.min'_mem _ ⟨i, hiS⟩)
    have hext := coeff_mul_extreme (Q := Q) (R := R) (a := 0) (d := l) fun y hy hy0 ↦ by
      have hgt : 0 < y.toAdd := lt_of_le_of_ne
        (not_lt.mp fun h ↦ (mem_support_iff.mp hy) (hQs y.toAdd h))
        fun h ↦ hy0 (toAdd.injective (by simpa using h)).symm
      rw [← ofAdd_toAdd y, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub, zero_add]
      exact by_contra fun h0 ↦ (show l - y.toAdd < l by omega).not_ge
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, mem_support_iff.mpr h0, rfl⟩))
    rw [zero_add, hPR, hPs l (Or.inl hla)] at hext
    exact absurd hext.symm (mul_ne_zero hQ0
      (by simpa using mem_support_iff.mp (by rwa [← ofAdd_toAdd x, hxl] at hx)))

section ThresholdFactorization

variable {K : Type*} [DivisionRing K] [MulSemiringAction (Multiplicative ℤ) K]
  {v : AddValuation K (WithTop ℝ)}

private theorem coeff_mul_eq_zero_outside
    {f g : SkewMonoidAlgebra K (Multiplicative ℤ)} {a₁ b₁ a₂ b₂ : ℤ}
    (hf : ∀ i : ℤ, i < a₁ ∨ b₁ < i → f.coeff (ofAdd i) = 0)
    (hg : ∀ i : ℤ, i < a₂ ∨ b₂ < i → g.coeff (ofAdd i) = 0)
    {i : ℤ} (hi : i < a₁ + a₂ ∨ b₁ + b₂ < i) : (f * g).coeff (ofAdd i) = 0 := by
  classical
  rw [coeff_mul_left, Finsupp.sum]; refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hx' : a₁ ≤ x.toAdd ∧ x.toAdd ≤ b₁ := by_contra fun h ↦
    (mem_support_iff.mp hx) (hf x.toAdd (by omega))
  rw [show x⁻¹ * ofAdd i = ofAdd (i - x.toAdd) by
    rw [ofAdd_sub, ofAdd_toAdd, div_eq_mul_inv, mul_comm], hg _ (by omega), smul_zero, mul_zero]

private def henselStep (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (d : ℤ) :
    ℕ → SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ)
  | 0 => (1, single (ofAdd d) 1)
  | m + 1 =>
    let QR := henselStep P d m; let E := P - QR.1 * QR.2
    (QR.1 + splitAbove d E * single (ofAdd d)⁻¹ 1, QR.2 + splitBelow d E)

private theorem henselStep_supp
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b d : ℤ} (ha : a ≤ d) (hb : d ≤ b)
    (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0) (m : ℕ) :
    let Q := (henselStep P d m).1; let R := (henselStep P d m).2
    (∀ i : ℤ, i < 0 ∨ b - d < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ i : ℤ, i < a ∨ d < i → R.coeff (ofAdd i) = 0) ∧ R.coeff (ofAdd d) = 1 := by
  induction m with
  | zero => exact ⟨fun i _ ↦ by
      rw [henselStep, one_def, coeff_single_apply,
        ite_eq_right fun h ↦ by have := congrArg toAdd h; simp at this; omega],
    fun i hi ↦ by
      rw [henselStep, coeff_single_apply, ite_eq_right fun h ↦ by cases ofAdd.injective h; omega],
    by simp [henselStep]⟩
  | succ m ih =>
    obtain ⟨hQs, hRs, hRd⟩ := ih
    set Q := (henselStep P d m).1; set R := (henselStep P d m).2; set E := P - Q * R
    have hEs : ∀ i : ℤ, i < a ∨ b < i → E.coeff (ofAdd i) = 0 := fun i hi ↦ by
      rw [coeff_sub, Finsupp.sub_apply, hsupp i hi, coeff_mul_eq_zero_outside hQs hRs (by omega),
        sub_zero]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, by
      dsimp [henselStep]; rw [coeff_add, Finsupp.add_apply, hRd, splitBelow, Finsupp.filter_apply,
        toAdd_ofAdd, ite_eq_right (lt_irrefl d), add_zero]⟩
    · dsimp [henselStep]; rw [coeff_add, Finsupp.add_apply, hQs i hi, coeff_mul_single, inv_inv,
        ← ofAdd_add, smul_one, mul_one, splitAbove, Finsupp.filter_apply, toAdd_ofAdd]
      split_ifs; exacts [by rw [hEs (i + d) (by omega), add_zero], add_zero 0]
    · dsimp [henselStep]; rw [coeff_add, Finsupp.add_apply, hRs i hi, splitBelow,
        Finsupp.filter_apply, toAdd_ofAdd]
      rcases hi with hia | hdi
      · split_ifs; exacts [by rw [hEs i (Or.inl hia), add_zero], add_zero 0]
      · rw [ite_eq_right (by omega), add_zero]

private theorem henselStep_bound
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {d : ℤ} {γ ε : ℝ} (hε : 0 < ε)
    (hinit : IsTiltedBound v γ (-γ * d + ε) (P - single (ofAdd d) 1)) (m : ℕ) :
    let Q := (henselStep P d m).1; let R := (henselStep P d m).2
    IsTiltedBound v γ ε (Q - 1) ∧
      IsTiltedBound v γ (-γ * d + ε) (R - single (ofAdd d) 1) ∧
      IsTiltedBound v γ (-γ * d + (m + 1 : ℕ) * ε) (P - Q * R) := by
  induction m with
  | zero => exact ⟨fun _ ↦ by simp [henselStep], fun _ ↦ by simp [henselStep],
    by simpa [henselStep] using hinit⟩
  | succ m ih =>
    obtain ⟨hQb, hRb, hEb⟩ := ih
    set Q := (henselStep P d m).1; set R := (henselStep P d m).2; set E := P - Q * R
    set U := splitAbove d E * single (ofAdd d)⁻¹ 1; set V := splitBelow d E
    have hUb : IsTiltedBound v γ ((m + 1 : ℕ) * ε) U := by
      convert isTiltedBound_splitAbove_mul_single (v := v) hEb using 2; ring
    have hVb : IsTiltedBound v γ (-γ * d + (m + 1 : ℕ) * ε) V := isTiltedBound_splitBelow hEb
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have hE_eq : P - (Q + U) * (R + V) =
        -(Q - 1) * V - U * (R - single (ofAdd d) 1) - U * V := by
      have hUV : U * single (ofAdd d) 1 + V = E := by
        dsimp [U, V]; rw [mul_assoc, single_mul_single, inv_mul_cancel, smul_one, mul_one,
          ← one_def, mul_one, splitAbove_add_splitBelow]
      rw [show P = E + Q * R by dsimp [E]; abel, ← hUV]
      simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, neg_mul]; abel
    refine ⟨?_, ?_, ?_⟩
    · dsimp [henselStep]; rw [add_sub_right_comm]
      exact isTiltedBound_add hQb (isTiltedBound_mono (by nlinarith) hUb)
    · dsimp [henselStep]; rw [add_sub_right_comm]
      exact isTiltedBound_add hRb (isTiltedBound_mono (by nlinarith) hVb)
    · -- Expose the recursive step so `hE_eq` applies directly to the residual.
      change IsTiltedBound v γ (-γ * d + (m + 1 + 1 : ℕ) * ε) (P - (Q + U) * (R + V))
      rw [hE_eq]; exact isTiltedBound_sub (isTiltedBound_sub
        (isTiltedBound_mono (by push_cast; linarith) (isTiltedBound_mul hv
          (fun i ↦ by rw [coeff_neg, Finsupp.neg_apply, v.map_neg]; exact hQb i) hVb))
        (isTiltedBound_mono (by push_cast; linarith) (isTiltedBound_mul hv hUb hRb)))
        (isTiltedBound_mono (by push_cast; nlinarith) (isTiltedBound_mul hv hUb hVb))

private theorem exists_mul_of_newtonFace_eq_singleton_normalized
    (hcomplete : ∀ u : ℕ → K,
      (∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (u (n + 1) - u n)) →
      ∃ x : K, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (x - u n))
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {a b d : ℤ} (ha : a ≤ d) (hb : d ≤ b)
    (hsupp : ∀ i : ℤ, i < a ∨ b < i → P.coeff (ofAdd i) = 0)
    (hcoeff : P.coeff (ofAdd d) = 1) {γ : ℝ} (hface : P.newtonFace v γ = {d}) :
    ∃ Q R : SkewMonoidAlgebra K (Multiplicative ℤ),
      Q * R = P ∧ (∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) ∧ Q.newtonFace v γ = {0} ∧
      (∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) ∧ R.coeff (ofAdd d) = 1 ∧
      R.newtonFace v γ = {d} := by
  obtain ⟨ε, hε, hinit⟩ :=
    exists_pos_isTiltedBound_sub_single_of_newtonFace_eq_singleton hface hcoeff
  have hsup := henselStep_supp ha hb hsupp; have hinv := henselStep_bound hv hε hinit
  obtain ⟨Q, hQs, hQlim⟩ := exists_limit_of_isTiltedBound_succ hcomplete (c := 0) hε
    (fun m ↦ (hsup m).1) fun m ↦ by
      dsimp [henselStep]; rw [add_sub_cancel_left]
      exact isTiltedBound_mono (by linarith)
        (isTiltedBound_splitAbove_mul_single (d := d) (hinv m).2.2)
  obtain ⟨R, hRs, hRlim⟩ := exists_limit_of_isTiltedBound_succ hcomplete hε (fun m ↦ (hsup m).2.1)
    fun m ↦ by
      dsimp [henselStep]; rw [add_sub_cancel_left]; exact isTiltedBound_splitBelow (hinv m).2.2
  have hQR : Q * R = P := by
    refine mul_eq_of_tendsto_isTiltedBound hv (rQ := min 0 ε) (fun n ↦ ?_) hQlim hRlim fun M ↦ ?_
    · simpa using isTiltedBound_add (isTiltedBound_mono (min_le_right 0 ε) (hinv n).1)
        (isTiltedBound_mono (f := (1 : SkewMonoidAlgebra K (Multiplicative ℤ)))
          (min_le_left 0 ε) fun i ↦ by
            by_cases h : i = 0; · subst h; simp
            rw [one_def, coeff_single_apply, ite_eq_right fun h0 ↦ h (by
              simpa using (congrArg toAdd h0).symm), v.map_zero]; exact le_top)
    · obtain ⟨N, hN⟩ := exists_nat_gt ((M + γ * d) / ε); refine ⟨N, fun n hn ↦ ?_⟩
      have hleN : (N : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : N ≤ n + 1)
      have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN hleN)
      exact isTiltedBound_mono (by linarith) (hinv n).2.2
  have hQb : IsTiltedBound v γ ε (Q - 1) := by
    obtain ⟨N, hN⟩ := hQlim ε; simpa using isTiltedBound_add (hN N le_rfl) (hinv N).1
  have hRb : IsTiltedBound v γ (-γ * d + ε) (R - single (ofAdd d) 1) := by
    obtain ⟨N, hN⟩ := hRlim (-γ * d + ε); simpa using isTiltedBound_add (hN N le_rfl) (hinv N).2.1
  have hRd : R.coeff (ofAdd d) = 1 := by
    by_contra hne; obtain ⟨N, hN⟩ := hRlim ((v (R.coeff (ofAdd d) - 1)).untop₀ - γ * d + 1)
    have h1 := hN N le_rfl d; rw [coeff_sub, Finsupp.sub_apply, (hsup N).2.2] at h1
    conv_rhs at h1 => rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (sub_ne_zero.mpr hne))]
    rw [WithTop.coe_le_coe] at h1; linarith
  exact ⟨Q, R, hQR, fun i hi ↦ hQs i (Or.inl hi),
    (newtonFace_eq_singleton_zero_of_isTiltedBound_sub_one hε hQb).1,
    fun i hi ↦ hRs i (Or.inr hi), hRd,
    newtonFace_eq_singleton_of_isTiltedBound_val_zero hε (by simp [hRd]) fun i hid ↦ by
      have hbi := hRb i; rwa [coeff_sub, Finsupp.sub_apply, coeff_single_apply,
        ite_eq_right fun h ↦ hid (ofAdd.injective h).symm, sub_zero] at hbi⟩

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem exists_min_tilted_pair {γ : ℝ} {d : ℤ}
    {dQ dR : SkewMonoidAlgebra K (Multiplicative ℤ)} (hdisj : dQ ≠ 0 ∨ dR ≠ 0) :
    ∃ r : ℝ, IsTiltedBound v γ r dQ ∧ IsTiltedBound v γ (-γ * d + r) dR ∧
      ((∃ i : ℤ, dQ.coeff (ofAdd i) ≠ 0 ∧
          v (dQ.coeff (ofAdd i)) = ((r + γ * i : ℝ) : WithTop ℝ)) ∨
       (∃ j : ℤ, dR.coeff (ofAdd j) ≠ 0 ∧
          v (dR.coeff (ofAdd j)) = ((-γ * d + r + γ * j : ℝ) : WithTop ℝ))) := by
  classical
  let fQ (i : ℤ) := (v (dQ.coeff (ofAdd i))).untop₀ - γ * i
  let fR (j : ℤ) := (v (dR.coeff (ofAdd j))).untop₀ + γ * d - γ * j
  let T : Finset ℝ := (dQ.support.image toAdd).image fQ ∪ (dR.support.image toAdd).image fR
  have hT : T.Nonempty := by
    rcases hdisj with h | h <;>
      obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp h)
    exacts [⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha))⟩,
      ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha))⟩]
  refine ⟨T.min' hT, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · by_cases hi : dQ.coeff (ofAdd i) = 0; · simp [hi]
    rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hi), WithTop.coe_le_coe]
    have := Finset.min'_le T (fQ i) (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr hi, rfl⟩)))
    dsimp [fQ] at this ⊢; linarith
  · by_cases hj : dR.coeff (ofAdd j) = 0; · simp [hj]
    rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hj), WithTop.coe_le_coe]
    have := Finset.min'_le T (fR j) (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨ofAdd j, mem_support_iff.mpr hj, rfl⟩)))
    dsimp [fR] at this ⊢; linarith
  · rcases Finset.mem_union.mp (Finset.min'_mem T hT) with h1 | h2 <;>
      [obtain ⟨_, hi₀, hr⟩ := Finset.mem_image.mp h1;
       obtain ⟨_, hi₀, hr⟩ := Finset.mem_image.mp h2] <;>
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi₀
    · exact Or.inl ⟨a.toAdd, by simpa using mem_support_iff.mp ha, by
        rw [ofAdd_toAdd, ← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (mem_support_iff.mp ha)),
          WithTop.coe_eq_coe]; dsimp [fQ] at hr; linarith⟩
    · exact Or.inr ⟨a.toAdd, by simpa using mem_support_iff.mp ha, by
        rw [ofAdd_toAdd, ← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (mem_support_iff.mp ha)),
          WithTop.coe_eq_coe]; dsimp [fR] at hr; linarith⟩

private theorem eq_of_mul_eq_of_isTiltedBound_one
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {γ ε : ℝ} {d : ℤ} (hε : 0 < ε)
    {Q₁ R₁ Q₂ R₂ : SkewMonoidAlgebra K (Multiplicative ℤ)} (hmul : Q₁ * R₁ = Q₂ * R₂)
    (hQ₁s : ∀ i : ℤ, i < 0 → Q₁.coeff (ofAdd i) = 0)
    (hQ₂s : ∀ i : ℤ, i < 0 → Q₂.coeff (ofAdd i) = 0)
    (hR₁s : ∀ i : ℤ, d < i → R₁.coeff (ofAdd i) = 0)
    (hR₂s : ∀ i : ℤ, d < i → R₂.coeff (ofAdd i) = 0)
    (hR₁d : R₁.coeff (ofAdd d) = 1) (hR₂d : R₂.coeff (ofAdd d) = 1)
    (hQ₁b : IsTiltedBound v γ ε (Q₁ - 1))
    (hR₂b : IsTiltedBound v γ (-γ * d + ε) (R₂ - single (ofAdd d) 1)) : Q₁ = Q₂ ∧ R₁ = R₂ := by
  set dQ := Q₂ - Q₁; set dR := R₁ - R₂; by_contra hne
  obtain ⟨r, hrQ, hrR, hmin⟩ := exists_min_tilted_pair (v := v) (γ := γ) (d := d) <| by_contra
    fun h ↦ by push Not at h; exact hne ⟨(sub_eq_zero.mp h.1).symm, sub_eq_zero.mp h.2⟩
  have hbound : IsTiltedBound v γ (-γ * d + r + ε) (dQ * single (ofAdd d) 1 - dR) := by
    have h0 : dQ * R₂ - Q₁ * dR = 0 := by dsimp [dQ, dR]; simp only [sub_mul, mul_sub, hmul]; abel
    rw [show dQ * single (ofAdd d) 1 - dR = (Q₁ - 1) * dR - dQ * (R₂ - single (ofAdd d) 1) by
      rw [← sub_zero (dQ * single (ofAdd d) 1 - dR), ← h0]; simp only [sub_mul, mul_sub, one_mul]
      abel]
    exact isTiltedBound_sub (isTiltedBound_mono (by linarith) (isTiltedBound_mul hv hQ₁b hrR))
      (isTiltedBound_mono (by linarith) (isTiltedBound_mul hv hrQ hR₂b))
  rcases hmin with ⟨i, hi, hvi⟩ | ⟨j, hj, hvj⟩
  · have : 0 ≤ i := not_lt.mp fun h ↦ hi (by simp [hQ₁s _ h, hQ₂s _ h])
    have hdr0 : dR.coeff (ofAdd (i + d)) = 0 := by
      rw [show dR = R₁ - R₂ from rfl, coeff_sub, Finsupp.sub_apply]
      rcases eq_or_lt_of_le (show d ≤ i + d by omega) with he | hgt
      exacts [by rw [← he, hR₁d, hR₂d, sub_self], by rw [hR₁s _ hgt, hR₂s _ hgt, sub_self]]
    have hbi := hbound (i + d)
    rw [coeff_sub, Finsupp.sub_apply, hdr0, sub_zero, coeff_mul_single, ← ofAdd_neg, ← ofAdd_add,
      add_neg_cancel_right, smul_one, mul_one, hvi, WithTop.coe_le_coe] at hbi
    push_cast at hbi; linarith
  · have : j < d := by_contra fun hge ↦ by
      rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | rfl
      exacts [hj (by simp [hR₁s _ hgt, hR₂s _ hgt]), hj (by simp [hR₁d, hR₂d])]
    have hbi := hbound j
    rw [coeff_sub, Finsupp.sub_apply, coeff_mul_single, ← ofAdd_neg, ← ofAdd_add, smul_one,
      mul_one, show dQ = Q₂ - Q₁ from rfl, coeff_sub, Finsupp.sub_apply, hQ₁s _ (by omega),
      hQ₂s _ (by omega), sub_self, zero_sub, v.map_neg, hvj, WithTop.coe_le_coe] at hbi
    linarith

/-- Uniqueness of the right-monic threshold factorization at a singleton Newton face `{d}`. -/
theorem eq_of_mul_eq_of_newtonFace_eq_singleton
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {γ : ℝ} {d : ℤ} {Q₁ R₁ Q₂ R₂ : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hmul : Q₁ * R₁ = Q₂ * R₂)
    (hQ₁s : ∀ i : ℤ, i < 0 → Q₁.coeff (ofAdd i) = 0)
    (hQ₂s : ∀ i : ℤ, i < 0 → Q₂.coeff (ofAdd i) = 0) (hQ₁f : Q₁.newtonFace v γ = {0})
    (hR₁s : ∀ i : ℤ, d < i → R₁.coeff (ofAdd i) = 0)
    (hR₂s : ∀ i : ℤ, d < i → R₂.coeff (ofAdd i) = 0)
    (hR₁d : R₁.coeff (ofAdd d) = 1) (hR₂d : R₂.coeff (ofAdd d) = 1)
    (hR₂f : R₂.newtonFace v γ = {d}) : Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hc₁ : Q₁.coeff 1 ≠ 0 := by
    have h0 := coeff_ne_zero_of_mem_newtonFace (hQ₁f ▸ Set.mem_singleton (0 : ℤ))
    rwa [ofAdd_zero] at h0
  let u : SkewMonoidAlgebra K (Multiplicative ℤ) := single 1 (Q₁.coeff 1)⁻¹
  let Q₁' := u * Q₁; let Q₂' := u * Q₂
  obtain ⟨ε₁, hε₁, hbQ⟩ := exists_pos_isTiltedBound_sub_single_of_newtonFace_eq_singleton
    (by simpa [ofAdd_zero, hQ₁f] using newtonFace_single_mul hv Q₁ γ 0 (inv_ne_zero hc₁))
    (by simp [inv_mul_cancel₀ hc₁])
  obtain ⟨ε₂, hε₂, hbR⟩ :=
    exists_pos_isTiltedBound_sub_single_of_newtonFace_eq_singleton hR₂f hR₂d
  have ⟨hQ', hR⟩ := eq_of_mul_eq_of_isTiltedBound_one (Q₁ := Q₁') (Q₂ := Q₂') hv (lt_min hε₁ hε₂)
    (by dsimp [Q₁', Q₂']; rw [mul_assoc, mul_assoc, hmul])
    (fun i hi ↦ by simp [Q₁', u, hQ₁s i hi]) (fun i hi ↦ by simp [Q₂', u, hQ₂s i hi])
    hR₁s hR₂s hR₁d hR₂d
    (isTiltedBound_mono (min_le_left ε₁ ε₂)
      (by simpa [Q₁', u, one_def, ← ofAdd_zero] using hbQ : IsTiltedBound v γ ε₁ (Q₁' - 1)))
    (isTiltedBound_mono (by linarith [min_le_right ε₁ ε₂]) hbR)
  have hu : single 1 (Q₁.coeff 1) * u = 1 := by
    dsimp [u]; rw [single_mul_single, one_mul, one_smul, mul_inv_cancel₀ hc₁, ← one_def]
  exact ⟨by dsimp [Q₁', Q₂'] at hQ'
            rw [← one_mul Q₁, ← hu, mul_assoc, hQ', ← mul_assoc, hu, one_mul], hR⟩

/-- Existence and uniqueness of the right-monic threshold factorization at `{d}`: `P = Q * R`
with `Q` supported in `≥ 0` of face `{0}` and `R` supported in `≤ d` (`R_d = 1`) of face `{d}`. -/
theorem existsUnique_mul_of_newtonFace_eq_singleton
    (hcomplete : ∀ u : ℕ → K,
      (∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (u (n + 1) - u n)) →
      ∃ x : K, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (x - u n))
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) (d : ℤ)
    (hface : P.newtonFace v γ = {d}) :
    ∃! p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ),
      p.1 * p.2 = P ∧ (∀ i : ℤ, i < 0 → p.1.coeff (ofAdd i) = 0) ∧ p.1.newtonFace v γ = {0} ∧
      (∀ i : ℤ, d < i → p.2.coeff (ofAdd i) = 0) ∧ p.2.coeff (ofAdd d) = 1 ∧
      p.2.newtonFace v γ = {d} := by
  classical
  have hc : P.coeff (ofAdd d) ≠ 0 := coeff_ne_zero_of_mem_newtonFace (hface ▸ Set.mem_singleton d)
  let c := P.coeff (ofAdd d); let P' := single 1 c⁻¹ * P
  have hS : (P'.support.image toAdd ∪ {d}).Nonempty := ⟨d, by simp⟩
  have hsupp : ∀ i : ℤ, i < (P'.support.image toAdd ∪ {d}).min' hS ∨
      (P'.support.image toAdd ∪ {d}).max' hS < i → P'.coeff (ofAdd i) = 0 := fun i hi ↦ by
    by_contra h0
    have him : i ∈ P'.support.image toAdd ∪ {d} :=
      Finset.mem_union_left {d} (Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr h0, rfl⟩)
    have := Finset.min'_le _ i him; have := Finset.le_max' _ i him; omega
  obtain ⟨Q', R, hQR, hQs, hQf, hRs, hRd, hRf⟩ := exists_mul_of_newtonFace_eq_singleton_normalized
    hcomplete hv (Finset.min'_le _ d (by simp)) (Finset.le_max' _ d (by simp)) hsupp
    (by simp [P', c, inv_mul_cancel₀ hc])
    (by simpa [ofAdd_zero, hface] using newtonFace_single_mul hv P γ 0 (inv_ne_zero hc))
  let Q := single 1 c * Q'
  have hQR' : Q * R = P := by
    dsimp [Q, P'] at hQR ⊢; rw [mul_assoc, hQR, ← mul_assoc, single_mul_single, one_mul, one_smul,
      mul_inv_cancel₀ hc, ← one_def, one_mul]
  refine ⟨(Q, R), ⟨hQR', fun i hi ↦ by simp [Q, hQs i hi],
    by simpa [ofAdd_zero, hQf] using newtonFace_single_mul hv Q' γ 0 hc, hRs, hRd, hRf⟩,
    fun p hp ↦ ?_⟩
  have huniq := eq_of_mul_eq_of_newtonFace_eq_singleton hv (hp.1.trans hQR'.symm) hp.2.1
    (fun i hi ↦ by simp [Q, hQs i hi]) hp.2.2.1 hp.2.2.2.1 hRs hp.2.2.2.2.1 hRd hRf
  ext <;> simp [huniq]

/-- A threshold factorization separates the Newton slope multiplicities below and above `γ`. -/
theorem newtonSlopeMultiplicity_eq_of_mul_of_newtonFace_eq_singleton
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P Q R : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ : ℝ} {d : ℤ} (hPR : Q * R = P)
    (hQs : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) (hQf : Q.newtonFace v γ = {0})
    (hRs : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) (hRf : R.newtonFace v γ = {d}) :
    (∀ σ ≤ γ, R.newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v σ ∧
      Q.newtonSlopeMultiplicity v σ = 0) ∧
    (∀ σ ≥ γ, Q.newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v σ ∧
      R.newtonSlopeMultiplicity v σ = 0) := by
  have hmul (σ : ℝ) : P.newtonSlopeMultiplicity v σ =
      Q.newtonSlopeMultiplicity v σ + R.newtonSlopeMultiplicity v σ := by
    rw [← hPR]; exact newtonSlopeMultiplicity_mul hv
      (fun h ↦ (Set.singleton_nonempty (0 : ℤ)).ne_empty (by simpa [h] using hQf.symm))
      (fun h ↦ (Set.singleton_nonempty d).ne_empty (by simpa [h] using hRf.symm))
  exact ⟨fun σ hσ ↦ have hq := newtonSlopeMultiplicity_eq_zero_of_le (v := v) hQs hQf hσ
      ⟨by rw [hmul σ, hq, zero_add], hq⟩,
    fun σ hσ ↦ have hr := newtonSlopeMultiplicity_eq_zero_of_ge (v := v) hRs hRf hσ
      ⟨by rw [hmul σ, hr, add_zero], hr⟩⟩

private theorem newtonFace_invReverse (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) :
    (invReverse K P).newtonFace v (-γ) = Neg.neg '' P.newtonFace v γ := by
  by_cases hP : P = 0; · subst hP; simp
  obtain ⟨hlP, _⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace hP v γ
  obtain ⟨a, ha, ha_eq⟩ := mem_newtonFace.mp hlP.1
  have hc (i : ℤ) : (invReverse K P).coeff (ofAdd i) = P.coeff (ofAdd (-i)) := by
    rw [coeff_invReverse, ofAdd_neg]
  have hle (i : ℤ) :
      ((a + (-γ) * i : ℝ) : WithTop ℝ) ≤ v ((invReverse K P).coeff (ofAdd i)) := by
    rw [hc]; simpa [neg_mul, mul_neg] using coe_le_intSupportingValue_iff.mp ha.ge (-i)
  have ha' := intSupportingValue_eq_of_forall_le_of_eq hle
    (by rw [hc, neg_neg, ha_eq]; congr 1; push_cast; ring)
  ext i; rw [mem_newtonFace_iff_of_intSupportingValue_eq ha']
  refine ⟨fun hi ↦ ⟨-i, (mem_newtonFace_iff_of_intSupportingValue_eq ha).mpr
      (by rw [hc] at hi; simpa [neg_mul, mul_neg] using hi), neg_neg i⟩, ?_⟩
  rintro ⟨j, hj, rfl⟩; rw [hc, neg_neg, (mem_newtonFace_iff_of_intSupportingValue_eq ha).mp hj]
  congr 1; push_cast; ring

private def invReverseInv (p : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    SkewMonoidAlgebra K (Multiplicative ℤ) := ⟨p.coeff.equivMapDomain (Equiv.inv _)⟩

private theorem invReverse_invReverseInv (p : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    invReverse (G := Multiplicative ℤ) K (invReverseInv p) = p := by
  apply coeff_injective; ext g; simp [invReverseInv, coeff_invReverse]

private theorem invReverseInv_invReverse (p : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    invReverseInv (invReverse (G := Multiplicative ℤ) K p) = p := by
  apply coeff_injective; ext g; simp [invReverseInv, coeff_invReverse]

private theorem eq_singleton_of_neg_image_add {S : Set ℤ} {k d : ℤ}
    (h : Neg.neg '' ((· + k) '' S) = {d}) : S = {-(d + k)} := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have : -(x + k) ∈ ({d} : Set ℤ) := h ▸ ⟨x + k, ⟨x, hx, rfl⟩, rfl⟩
    simp only [Set.mem_singleton_iff] at this ⊢; omega
  · subst hx; rcases (h ▸ rfl : d ∈ Neg.neg '' ((· + k) '' S)) with ⟨_, ⟨z, hz, rfl⟩, hzd⟩
    exact (show -(d + k) = z by change -(z + k) = d at hzd; omega) ▸ hz

omit [MulSemiringAction (Multiplicative ℤ) K] in
private noncomputable def actMul (act : MulSemiringAction (Multiplicative ℤ) K)
    (a b : SkewMonoidAlgebra K (Multiplicative ℤ)) : SkewMonoidAlgebra K (Multiplicative ℤ) :=
  letI := act; a * b

private theorem invReverse_mul_eq (x y : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    invReverse (G := Multiplicative ℤ) K (x * y) = actMul
      (MulSemiringAction.compHom K (invMonoidHom (α := Multiplicative ℤ)))
      (invReverse (G := Multiplicative ℤ) K x) (invReverse (G := Multiplicative ℤ) K y) := by
  classical
  apply coeff_injective; ext g
  rw [coeff_invReverse, coeff_mul_left]; dsimp [actMul]
  rw [@coeff_mul_left K (Multiplicative ℤ) _ _
    (MulSemiringAction.compHom K (invMonoidHom (α := Multiplicative ℤ))), Finsupp.sum, Finsupp.sum]
  refine Finset.sum_bij (fun a _ ↦ a⁻¹) (fun a ha ↦ by simpa [coeff_invReverse] using ha)
    (fun _ _ _ _ h ↦ inv_injective h)
    (fun b hb ↦ ⟨b⁻¹, by simpa [coeff_invReverse] using hb, inv_inv b⟩) fun a _ ↦ ?_
  rw [coeff_invReverse, coeff_invReverse, inv_inv]
  change x.coeff a * (a • y.coeff (a⁻¹ * g⁻¹)) = x.coeff a * ((a⁻¹)⁻¹ • y.coeff (a * g)⁻¹)
  rw [inv_inv, mul_inv_rev, mul_comm a⁻¹ g⁻¹]

private theorem mul_single_inv_mul_single (R Q : SkewMonoidAlgebra K (Multiplicative ℤ)) (d : ℤ) :
    R * single (ofAdd d)⁻¹ 1 * (single (ofAdd d) 1 * Q) = R * Q := by
  rw [mul_assoc, ← mul_assoc (single (ofAdd d)⁻¹ 1), single_mul_single, inv_mul_cancel,
    smul_one, mul_one, ← one_def, one_mul]

private theorem left_mul_to_invReverse
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P R Q Q₂ R₂ : SkewMonoidAlgebra K (Multiplicative ℤ)} {γ : ℝ} {d : ℤ}
    (hQ₂ : invReverse (G := Multiplicative ℤ) K (R * single (ofAdd d)⁻¹ 1) = Q₂)
    (hR₂ : invReverse (G := Multiplicative ℤ) K (single (ofAdd d) 1 * Q) = R₂)
    (h : R * Q = P ∧ (∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) ∧ R.newtonFace v γ = {d} ∧
      (∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) ∧ Q.coeff 1 = 1 ∧ Q.newtonFace v γ = {0}) :
    actMul (MulSemiringAction.compHom K (invMonoidHom (α := Multiplicative ℤ))) Q₂ R₂ =
        invReverse (G := Multiplicative ℤ) K P ∧
      (∀ i : ℤ, i < 0 → Q₂.coeff (ofAdd i) = 0) ∧ Q₂.newtonFace v (-γ) = {0} ∧
      (∀ i : ℤ, -d < i → R₂.coeff (ofAdd i) = 0) ∧ R₂.coeff (ofAdd (-d)) = 1 ∧
      R₂.newtonFace v (-γ) = {-d} := by
  subst hQ₂ hR₂; rcases h with ⟨hRQ, hRs, hRf, hQs, hQ0, hQf⟩
  refine ⟨by rw [← invReverse_mul_eq, mul_single_inv_mul_single, hRQ],
    fun i hi ↦ by rw [coeff_invReverse, ← ofAdd_neg (x := i), coeff_mul_single, inv_inv,
      ← ofAdd_add, smul_one, mul_one]; exact hRs _ (by omega),
    by rw [newtonFace_invReverse, ← ofAdd_neg, newtonFace_mul_single hv _ _ _ one_ne_zero, hRf]
       simp [Set.image_singleton],
    fun i hi ↦ by rw [coeff_invReverse, ← ofAdd_neg (x := i), coeff_single_mul, ← ofAdd_neg,
      ← ofAdd_add, hQs _ (by omega), smul_zero, mul_zero],
    by rw [coeff_invReverse, ← ofAdd_neg, neg_neg, coeff_single_mul, ← ofAdd_neg, ← ofAdd_add,
      neg_add_cancel, ofAdd_zero, hQ0, smul_one, mul_one],
    by rw [newtonFace_invReverse, newtonFace_single_mul hv _ _ _ one_ne_zero, hQf]
       simp [Set.image_singleton]⟩

private theorem invReverse_to_left_mul
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P R Q Q₂ R₂ : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) (d : ℤ)
    (hQ₂ : invReverse (G := Multiplicative ℤ) K (R * single (ofAdd d)⁻¹ 1) = Q₂)
    (hR₂ : invReverse (G := Multiplicative ℤ) K (single (ofAdd d) 1 * Q) = R₂)
    (h : actMul (MulSemiringAction.compHom K (invMonoidHom (α := Multiplicative ℤ))) Q₂ R₂ =
          invReverse (G := Multiplicative ℤ) K P ∧
        (∀ i : ℤ, i < 0 → Q₂.coeff (ofAdd i) = 0) ∧ Q₂.newtonFace v (-γ) = {0} ∧
        (∀ i : ℤ, -d < i → R₂.coeff (ofAdd i) = 0) ∧ R₂.coeff (ofAdd (-d)) = 1 ∧
        R₂.newtonFace v (-γ) = {-d}) :
    R * Q = P ∧ (∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) ∧ R.newtonFace v γ = {d} ∧
      (∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0) ∧ Q.coeff 1 = 1 ∧ Q.newtonFace v γ = {0} := by
  subst hQ₂ hR₂; rcases h with ⟨hRQ, hQ₂s, hQ₂f, hR₂s, hR₂d, hR₂f⟩
  refine ⟨by have h' := congrArg invReverseInv hRQ; rwa [← invReverse_mul_eq,
      mul_single_inv_mul_single, invReverseInv_invReverse, invReverseInv_invReverse] at h',
    fun i hi ↦ ?_,
    by have h' := newtonFace_mul_single hv R γ (-d) one_ne_zero
       rw [newtonFace_invReverse, ← ofAdd_neg, h'] at hQ₂f
       simpa using eq_singleton_of_neg_image_add hQ₂f,
    fun i hi ↦ ?_, ?_,
    by have h' := newtonFace_single_mul hv Q γ d one_ne_zero
       rw [newtonFace_invReverse, h'] at hR₂f; simpa using eq_singleton_of_neg_image_add hR₂f⟩
  · have h' := hQ₂s (d - i) (by omega)
    rw [coeff_invReverse, ← ofAdd_neg (x := d - i), coeff_mul_single, inv_inv, ← ofAdd_add,
      smul_one, mul_one] at h'; simpa [sub_eq_add_neg] using h'
  · have h' := hR₂s (-(i + d)) (by omega)
    rw [coeff_invReverse, ← ofAdd_neg (x := -(i + d)), neg_neg, coeff_single_mul, ← ofAdd_neg,
      ← ofAdd_add, show -d + (i + d) = i by ring, one_mul] at h'
    simpa [inv_smul_smul] using congrArg ((ofAdd d)⁻¹ • ·) h'
  · rw [coeff_invReverse, ← ofAdd_neg (x := -d), neg_neg, coeff_single_mul, ← ofAdd_neg,
      ← ofAdd_add, neg_add_cancel, ofAdd_zero, one_mul] at hR₂d
    simpa [inv_smul_smul] using congrArg ((ofAdd d)⁻¹ • ·) hR₂d

/-- Existence and uniqueness of the left threshold factorization at `{d}`: `P = R * Q` with
`R` supported in `≤ d` of face `{d}` and `Q` supported in `≥ 0` (`Q_0 = 1`) of face `{0}`. -/
theorem existsUnique_left_mul_of_newtonFace_eq_singleton
    (hcomplete : ∀ u : ℕ → K,
      (∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (u (n + 1) - u n)) →
      ∃ x : K, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ v (x - u n))
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) (d : ℤ)
    (hface : P.newtonFace v γ = {d}) :
    ∃! p : SkewMonoidAlgebra K (Multiplicative ℤ) × SkewMonoidAlgebra K (Multiplicative ℤ),
      p.1 * p.2 = P ∧ (∀ i : ℤ, d < i → p.1.coeff (ofAdd i) = 0) ∧ p.1.newtonFace v γ = {d} ∧
      (∀ i : ℤ, i < 0 → p.2.coeff (ofAdd i) = 0) ∧ p.2.coeff 1 = 1 ∧
      p.2.newtonFace v γ = {0} := by
  let e := invReverse (G := Multiplicative ℤ) K
  obtain ⟨⟨Q₂, R₂⟩, hspec, huniq⟩ := @existsUnique_mul_of_newtonFace_eq_singleton K _
    (MulSemiringAction.compHom K (invMonoidHom (α := Multiplicative ℤ)))
    v hcomplete (fun a x ↦ hv a⁻¹ x) (e P) (-γ) (-d)
    (by rw [newtonFace_invReverse, hface, Set.image_singleton])
  have hs : single (ofAdd d) (1 : K) * single (ofAdd d)⁻¹ 1 = 1 := by
    rw [single_mul_single, mul_inv_cancel, smul_one, mul_one, ← one_def]
  have hs' : single (ofAdd d)⁻¹ (1 : K) * single (ofAdd d) 1 = 1 := by
    rw [single_mul_single, inv_mul_cancel, smul_one, mul_one, ← one_def]
  let R := invReverseInv Q₂ * single (ofAdd d) 1
  let Q := single (ofAdd d)⁻¹ 1 * invReverseInv R₂
  refine ⟨(R, Q), invReverse_to_left_mul hv P R Q Q₂ R₂ γ d
    (by dsimp [R]; rw [mul_assoc, hs, mul_one]; exact invReverse_invReverseInv Q₂)
    (by dsimp [Q]; rw [← mul_assoc, hs, one_mul]; exact invReverse_invReverseInv R₂) hspec,
    fun p hp ↦ ?_⟩
  have heq := huniq (e (p.1 * single (ofAdd d)⁻¹ 1), e (single (ofAdd d) 1 * p.2))
    (left_mul_to_invReverse hv rfl rfl hp)
  have h1 := congrArg (fun x ↦ invReverseInv x * single (ofAdd d) 1) (congrArg Prod.fst heq)
  have h2 := congrArg (fun x ↦ single (ofAdd d)⁻¹ 1 * invReverseInv x) (congrArg Prod.snd heq)
  rw [invReverseInv_invReverse, mul_assoc, hs', mul_one] at h1
  rw [invReverseInv_invReverse, ← mul_assoc, hs', one_mul] at h2; exact Prod.ext h1 h2

end ThresholdFactorization

end SkewMonoidAlgebra

namespace LaurentSeries

private theorem orderTop_sub_nat_le {k : Type*} [Field k] (u : ℕ → k⸨X⸩) {D : ℤ} {N n : ℕ}
    (hN : ∀ n ≥ N, (D : WithTop ℤ) ≤ (u (n + 1) - u n).orderTop) (hn : N ≤ n) (d : ℕ) :
    (D : WithTop ℤ) ≤ (u (n + d) - u n).orderTop := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [HahnSeries.le_orderTop_iff_forall]; intro i hi
    rw [show u (n + (d + 1)) - u n = (u (n + d + 1) - u (n + d)) + (u (n + d) - u n) by abel_nf,
      HahnSeries.coeff_add, HahnSeries.le_orderTop_iff_forall.mp (hN (n + d) (by omega)) i hi,
      HahnSeries.le_orderTop_iff_forall.mp ih i hi, add_zero]

private theorem realAddVal_complete {k : Type*} [Field k] (u : ℕ → k⸨X⸩)
    (hu : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      (M : WithTop ℝ) ≤ LaurentSeries.realAddVal k (u (n + 1) - u n)) :
    ∃ x : k⸨X⸩, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      (M : WithTop ℝ) ≤ LaurentSeries.realAddVal k (x - u n) := by
  have hord (D : ℤ) : ∃ N : ℕ, ∀ n ≥ N, (D : WithTop ℤ) ≤ (u (n + 1) - u n).orderTop := by
    obtain ⟨N, hN⟩ := hu (D : ℝ); refine ⟨N, fun n hn ↦ ?_⟩
    by_cases h0 : u (n + 1) - u n = 0; · simp [h0]
    simpa [LaurentSeries.realAddVal_of_ne_zero h0, ← HahnSeries.order_eq_orderTop_of_ne_zero h0]
      using hN n hn
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (show CauchySeq u by
    rw [CauchySeq, Valued.cauchy_iff]; refine ⟨inferInstance, fun γ ↦ ?_⟩
    let D := -(WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.val) - 1)
    have hD : WithZero.exp (-D) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
      rw [← WithZero.lt_log_iff_exp_lt (by simp)]; dsimp [D]; omega
    obtain ⟨N, hN⟩ := hord D
    refine ⟨u '' Set.Ici N, Filter.image_mem_map (Filter.Ici_mem_atTop N), ?_⟩
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩; rw [Valued.v.restrict_lt_iff_lt_embedding]
    refine lt_of_le_of_lt ((_root_.LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).mpr
      fun i hi ↦ ?_) hD
    rcases le_total m n with hmn | hnm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact HahnSeries.le_orderTop_iff_forall.mp (orderTop_sub_nat_le u hN hm d) i
        (WithTop.coe_lt_coe.mpr hi)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [← neg_sub (u (n + d)) (u n), HahnSeries.coeff_neg, HahnSeries.le_orderTop_iff_forall.mp
        (orderTop_sub_nat_le u hN hn d) i (WithTop.coe_lt_coe.mpr hi), neg_zero])
  refine ⟨x, fun M ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((TauCeti.tendsto_laurentSeries_iff_orderTop_sub u x).mp hx ⌈M⌉)
  refine ⟨N, fun n hn ↦ ?_⟩; by_cases h0 : x - u n = 0; · simp [h0]
  have h := hN n hn
  rw [← neg_sub x (u n), HahnSeries.orderTop_neg, ← HahnSeries.order_eq_orderTop_of_ne_zero h0,
    WithTop.coe_le_coe] at h
  rw [LaurentSeries.realAddVal_of_ne_zero h0, WithTop.coe_le_coe]
  exact le_trans (Int.le_ceil M) (Int.cast_le.mpr h)

/-- Formal Laurent series rescaling by a unit preserves `LaurentSeries.realAddVal`. -/
theorem realAddVal_zpowers_rescale_smul {k : Type*} [CommRing k] [IsDomain k]
    (q : kˣ) (a : Multiplicative ℤ) (f : k⸨X⸩) :
    letI : MulSemiringAction (Multiplicative ℤ) k⸨X⸩ := MulSemiringAction.compHom k⸨X⸩
      (zpowersHom (RingAut k⸨X⸩) (TauCeti.LaurentSeries.rescale q).toRingEquiv)
    LaurentSeries.realAddVal k (a • f) = LaurentSeries.realAddVal k f := by
  let _ : MulSemiringAction (Multiplicative ℤ) k⸨X⸩ := MulSemiringAction.compHom k⸨X⸩
    (zpowersHom (RingAut k⸨X⸩) (TauCeti.LaurentSeries.rescale q).toRingEquiv)
  -- Unfold the `zpowersHom` action to iterate powers of `rescale q` as ring automorphisms.
  change LaurentSeries.realAddVal k
    (((TauCeti.LaurentSeries.rescale q).toRingEquiv ^ a.toAdd) f) = _
  rw [LaurentSeries.realAddVal_apply, LaurentSeries.realAddVal_apply]; congr 1
  induction a.toAdd using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm, zpow_add, zpow_one]; exact (TauCeti.LaurentSeries.orderTop_rescale q _).trans ih
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, show
      (TauCeti.LaurentSeries.rescale q).toRingEquiv⁻¹ =
        (TauCeti.LaurentSeries.rescale q⁻¹).toRingEquiv from RingEquiv.ext fun x ↦ by
          change (TauCeti.LaurentSeries.rescale q)⁻¹ x = TauCeti.LaurentSeries.rescale q⁻¹ x
          rw [← map_inv]]
    exact (TauCeti.LaurentSeries.orderTop_rescale q⁻¹ _).trans ih

end LaurentSeries

namespace SkewMonoidAlgebra

/-- Right-monic threshold factorization for skew Laurent operators over `k⸨X⸩`. -/
theorem existsUnique_mul_of_newtonFace_eq_singleton_laurentSeries
    {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℤ) k⸨X⸩]
    (hv : ∀ (a : Multiplicative ℤ) (x : k⸨X⸩),
      LaurentSeries.realAddVal k (a • x) = LaurentSeries.realAddVal k x)
    (P : SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ)) (γ : ℝ) (d : ℤ)
    (hface : P.newtonFace (LaurentSeries.realAddVal k) γ = {d}) :
    ∃! p : SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ) × SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ),
      p.1 * p.2 = P ∧ (∀ i : ℤ, i < 0 → p.1.coeff (ofAdd i) = 0) ∧
      p.1.newtonFace (LaurentSeries.realAddVal k) γ = {0} ∧
      (∀ i : ℤ, d < i → p.2.coeff (ofAdd i) = 0) ∧ p.2.coeff (ofAdd d) = 1 ∧
      p.2.newtonFace (LaurentSeries.realAddVal k) γ = {d} :=
  existsUnique_mul_of_newtonFace_eq_singleton LaurentSeries.realAddVal_complete hv P γ d hface

/-- Left threshold factorization for skew Laurent operators over `k⸨X⸩`. -/
theorem existsUnique_left_mul_of_newtonFace_eq_singleton_laurentSeries
    {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℤ) k⸨X⸩]
    (hv : ∀ (a : Multiplicative ℤ) (x : k⸨X⸩),
      LaurentSeries.realAddVal k (a • x) = LaurentSeries.realAddVal k x)
    (P : SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ)) (γ : ℝ) (d : ℤ)
    (hface : P.newtonFace (LaurentSeries.realAddVal k) γ = {d}) :
    ∃! p : SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ) × SkewMonoidAlgebra k⸨X⸩ (Multiplicative ℤ),
      p.1 * p.2 = P ∧ (∀ i : ℤ, d < i → p.1.coeff (ofAdd i) = 0) ∧
      p.1.newtonFace (LaurentSeries.realAddVal k) γ = {d} ∧
      (∀ i : ℤ, i < 0 → p.2.coeff (ofAdd i) = 0) ∧ p.2.coeff 1 = 1 ∧
      p.2.newtonFace (LaurentSeries.realAddVal k) γ = {0} :=
  existsUnique_left_mul_of_newtonFace_eq_singleton LaurentSeries.realAddVal_complete hv P γ d hface

end SkewMonoidAlgebra
