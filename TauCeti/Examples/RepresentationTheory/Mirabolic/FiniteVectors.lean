/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.Mirabolic.FiniteVectors
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# A compactly supported `P`-finite function on `ℚ_p`

The mirabolic group `P(ℚ_p)` acts on the functions `ℚ_p → L` by translating the argument,
`(g f)(x) = f(g⁻¹ x)` (`Representation.funLeft` of the trivial representation). The function
`f = p · 1_{pℤ_p} - 1_{ℤ_p}` is a nonzero vector of `Π_c^{P-fin}` for this action:

* it is invariant under `u(p)` and under `diag(ℤ_p^×, 1)`, so it is `P`-finite;
* `∑_{i < p} u(i) f = 0`, because every `x ∈ ℤ_p` lies in exactly one of the cosets `i + pℤ_p`
  with `0 ≤ i < p`; so `f` has infinite slope.

By contrast, `1_{ℤ_p}` is also invariant under `u(1)` and `diag(ℤ_p^×, 1)`, but
`∑_{i < p^n} u(i)` multiplies it by `p^n`, as in the trivial representation
(`Representation.infiniteSlope_trivial`).
-/

public section

namespace TauCeti.MirabolicFiniteChecks

open Finset Multiplicative SemidirectProduct

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L]

variable (p L) in
/-- The function `p · 1_{pℤ_p} - 1_{ℤ_p}` on `ℚ_p`. -/
noncomputable def indicatorDiff (x : ℚ_[p]) : L :=
  (if ‖x‖ < 1 then (p : L) else 0) - if ‖x‖ ≤ 1 then 1 else 0

/-- The translation action of `P(ℚ_p)` on the functions `ℚ_p → L`. -/
noncomputable abbrev translationRep :
    Representation L (AffineGroup ℚ_[p]) (ℚ_[p] → L) :=
  (Representation.trivial L (AffineGroup ℚ_[p]) L).funLeft ℚ_[p]

/-- `indicatorDiff` is nonzero: its value at `1` is `-1`. -/
theorem indicatorDiff_ne_zero : indicatorDiff p L ≠ 0 := fun h ↦ by
  simpa [indicatorDiff] using congrFun h 1

private lemma norm_natCast_le_one (i : ℕ) : ‖(i : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (i : ℤ)

/-- Adding an element of `pℤ_p` does not change `indicatorDiff`. -/
private lemma indicatorDiff_add {c : ℚ_[p]} (hc : ‖c‖ < 1) (x : ℚ_[p]) :
    indicatorDiff p L (c + x) = indicatorDiff p L x := by
  have hlt : ‖c + x‖ < 1 ↔ ‖x‖ < 1 := by
    refine ⟨fun h ↦ ?_, fun h ↦ (IsUltrametricDist.norm_add_le_max c x).trans_lt (max_lt hc h)⟩
    simpa using (IsUltrametricDist.norm_add_le_max (c + x) (-c)).trans_lt
      (max_lt h (by simpa using hc))
  have hle : ‖c + x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
    refine ⟨fun h ↦ ?_, fun h ↦ (IsUltrametricDist.norm_add_le_max c x).trans
      (max_le hc.le h)⟩
    simpa using (IsUltrametricDist.norm_add_le_max (c + x) (-c)).trans
      (max_le h (by simpa using hc.le))
  simp only [indicatorDiff, hlt, hle]

/-- For `x ∈ ℤ_p`, exactly one `i < p` has `x - i ∈ pℤ_p`. -/
private lemma sum_ite_norm_neg_natCast_add_lt_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    ∑ i ∈ range p, (if ‖-(i : ℚ_[p]) + x‖ < 1 then (p : L) else 0) = p := by
  set z : ℤ_[p] := Padic.lift x hx
  have h (i : ℕ) (hi : i ∈ range p) :
      ‖-(i : ℚ_[p]) + x‖ < 1 ↔ i = (PadicInt.toZMod z).val := by
    have hxz : -(i : ℚ_[p]) + x = ((z - i : ℤ_[p]) : ℚ_[p]) := by
      simp [z, PadicInt.coe_lift, neg_add_eq_sub]
    rw [hxz, ← PadicInt.norm_def, ← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero]
    constructor
    · intro h
      rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]
    · rintro rfl
      exact (ZMod.natCast_zmod_val _).symm
  rw [sum_congr rfl fun i hi ↦ if_congr (h i hi) rfl rfl, sum_ite_eq' (range p)]
  simp only [mem_range, ZMod.val_lt, ↓reduceIte]

/-- `∑_{i < p} u(i)` kills `indicatorDiff`. -/
private lemma sum_indicatorDiff_neg_natCast_add (x : ℚ_[p]) :
    ∑ i ∈ range p, indicatorDiff p L (-(i : ℚ_[p]) + x) = 0 := by
  by_cases hx : ‖x‖ ≤ 1
  · have hle (i : ℕ) : ‖-(i : ℚ_[p]) + x‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ x).trans
        (max_le (by simpa using norm_natCast_le_one i) hx)
    simp only [indicatorDiff, hle, ite_true, sum_sub_distrib,
      sum_ite_norm_neg_natCast_add_lt_one hx, sum_const, card_range, nsmul_eq_mul, mul_one,
      sub_self]
  · have hgt (i : ℕ) : ¬‖-(i : ℚ_[p]) + x‖ ≤ 1 := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        ((by simpa using norm_natCast_le_one i : ‖-(i : ℚ_[p])‖ ≤ 1).trans_lt
          (not_le.mp hx)).ne, max_eq_right
        ((by simpa using norm_natCast_le_one i : ‖-(i : ℚ_[p])‖ ≤ 1).trans (not_le.mp hx).le)]
      exact hx
    refine sum_eq_zero fun i _ ↦ ?_
    simp [indicatorDiff, hgt i, (not_le.mp (hgt i)).not_gt]

/-- The function `p · 1_{pℤ_p} - 1_{ℤ_p}` lies in `Π_c^{P-fin}` for the translation action of
`P(ℚ_p)` on functions on `ℚ_p`. -/
theorem indicatorDiff_mem_compactMirabolicFinite :
    indicatorDiff p L ∈ (translationRep (p := p) (L := L)).compactMirabolicFinite := by
  rw [Representation.compactMirabolicFinite_eq_inf, Submodule.mem_inf,
    Representation.mem_mirabolicFinite_iff, Representation.mem_infiniteSlope_iff]
  refine ⟨⟨⟨1, 1, ?_⟩, ?_⟩, ⟨1, 1, 0, ?_⟩⟩
  · ext x
    have hp : ‖-(p : ℚ_[p])‖ < 1 := by simpa using Padic.norm_p_lt_one (p := p)
    simp [AffineGroup.smul_def, indicatorDiff_add hp]
  · refine Representation.IsGFinite.of_forall_apply_mem
      (W := Submodule.span L {indicatorDiff p L}) fun a ↦ ?_
    have hg : AffineGroup.map PadicInt.Coe.ringHom (inr a) =
        inr (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom a) := by
      ext <;> simp
    have h : translationRep (AffineGroup.map PadicInt.Coe.ringHom (inr a))
        (indicatorDiff p L) = indicatorDiff p L := by
      ext x
      have ha : ‖((a : ℤ_[p]) : ℚ_[p])⁻¹ * x‖ = ‖x‖ := by
        rw [norm_mul, norm_inv, ← PadicInt.norm_def, PadicInt.norm_units, inv_one, one_mul]
      simp [hg, AffineGroup.smul_def, indicatorDiff, ha]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h]
    exact Submodule.mem_span_singleton_self _
  · ext x
    simp [LinearMap.sum_apply, AffineGroup.smul_def,
      sum_indicatorDiff_neg_natCast_add]

end TauCeti.MirabolicFiniteChecks
