/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.CategoryTheory.Triangulated.Slicing.Metric
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.PreStability
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Rotation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.CategoryTheory.Triangulated.Slicing.GrothendieckGroup

/-!
# Local injectivity of the central charge

Let `σ = (Z, P)` be a pre-stability condition with respect to a class map `v : K₀(C) →+ Λ`. The
central charge of a nonzero object `A` of a slice `P θ` lies on the open ray through
`exp (iπθ)`, so after rotating by `exp (-iπφ)` its imaginary part is `|Z(v[A])| · sin (π (θ - φ))`.
Summing over the Harder–Narasimhan factors of an object `E` locates `Z(v[E])` in a half-plane:

* if every phase of `E` lies in `(φ, φ + 1)` and `E` is nonzero, then `Z(v[E])` lies strictly to the
  left of the line through `exp (iπφ)`, that is, `Im (Z(v[E]) · exp (-iπφ)) > 0`;
* if every phase of `E` lies in `[φ - 1, φ]`, then `Im (Z(v[E]) · exp (-iπφ)) ≤ 0`; if they all
  lie in `(φ - 1, φ]`, equality holds only when `E` lies in `P φ`.

Similar statements hold for a second charge `W` close to `Z`. Let `ε ≥ 0`. If
`|W(v[A]) - Z(v[A])| ≤ sin (πε) |Z(v[A])|` for the objects `A` of the slices, then `W(v[E])` lies
strictly to the left of the line through `exp (iπφ)` when `E` is nonzero with phases in
`(φ + ε, φ + 1 - ε)`, and on or to the right of it when the phases of `E` lie in
`[φ - 1 + ε, φ - ε]`.

It follows that the central charge controls the slicing. Let `σ = (Z, P)` and `τ = (W, P')` be
pre-stability conditions with this bound for `W` and `Z`, whose slicings are at distance
`d(P, P') < 1 - ε`. Then `d(P, P') ≤ ε`. Suppose that a nonzero `E ∈ P φ` has largest `P'`-phase
above `φ + ε`. Then there is a nonzero object `A` with `P'`-phases above `φ + ε` and `P`-phases at
most `φ` (`TauCeti.Slicing.exists_interval_Ioc_of_lt_phiPlus`; its proof takes for `A` a step of the
`P'`-filtration of `E`, which the statement does not record). So `W(v[A])` lies strictly to the left
of the line through `exp (iπ(φ + ε))` by the phases of `A` for `τ`, and on or to the right of it by
those for `σ`: a contradiction. The same argument bounds the largest `P`-phase of an object of
`P' φ`, and the two bounds together bound the distance. This is the case of Bayer's Lemma 2.9 in
which the slicings are assumed to be close; Bayer assumes `d(P, P') < 1/4`.

For `W = Z` and `ε = 0`, two pre-stability conditions with the same central charge whose slicings
are at distance less than `1` are equal (Bridgeland, Lemma 6.4). Bridgeland states the lemma for
locally finite stability conditions; the proof uses neither local finiteness nor the support
property, nor the octahedral axiom, so it is stated here for pre-stability conditions on a
pretriangulated category. It makes the central charge locally injective on the space of stability
conditions, the injectivity part of Bridgeland's deformation theorem, by which the central charge is
a local homeomorphism.

## Main results

* `TauCeti.PreStabilityCondition.im_map_mul_exp_pos_of_interval_Ioo`,
  `TauCeti.PreStabilityCondition.im_map_mul_exp_nonpos_of_interval_Icc`: the half-plane containing
  `W(v[E])`, for a charge `W` close to `Z`.
* `TauCeti.PreStabilityCondition.im_Z_mul_exp_pos_of_interval_Ioo`: a nonzero object with all its
  phases in `(φ, φ + 1)` has `Im (Z(v[E]) · exp (-iπφ)) > 0`.
* `TauCeti.PreStabilityCondition.im_Z_mul_exp_nonpos_of_interval_Icc`: an object with all its phases
  in `[φ - 1, φ]` has `Im (Z(v[E]) · exp (-iπφ)) ≤ 0`.
* `TauCeti.PreStabilityCondition.im_Z_mul_exp_nonneg_of_interval_Icc`: an object with all its phases
  in `[φ, φ + 1]` has `Im (Z(v[E]) · exp (-iπφ)) ≥ 0`.
* `TauCeti.PreStabilityCondition.P_of_interval_Ioc_of_im_nonneg`: an object with all its phases in
  `(φ - 1, φ]` and `Im (Z(v[E]) · exp (-iπφ)) ≥ 0` lies in `P φ`.
* `TauCeti.PreStabilityCondition.edist_slicing_le_of_edist_add_lt_one`: **Bayer, Lemma 2.9, for
  close slicings**, the bound `d(P, P') ≤ ε`.
* `TauCeti.PreStabilityCondition.eq_of_Z_eq_of_edist_lt_one`: **Bridgeland, Lemma 6.4**, two
  pre-stability conditions with the same central charge whose slicings are at distance less than
  `1` are equal.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 6.4 and its proof.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Lemma 2.9 and its proof.
-/

public section

namespace TauCeti.PreStabilityCondition

open CategoryTheory Limits Set
open scoped NNReal ENNReal

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v) {E : C}

/-- A term `r · sin (π (ψ - φ))`, with `r ≥ 0`, of the sum in
`TauCeti.PreStabilityCondition.im_Z_mul_exp_eq_sum` is `≤ 0` for a phase `ψ ∈ [φ - 1, φ]`. -/
private theorem mul_sin_nonpos {r ψ φ : ℝ} (hr : 0 ≤ r) (hψ : ψ ∈ Icc (φ - 1) φ) :
    r * Real.sin (Real.pi * (ψ - φ)) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hr (Real.sin_nonpos_of_nonpos_of_neg_pi_le
    (by nlinarith [Real.pi_pos, hψ.2]) (by nlinarith [Real.pi_pos, hψ.1]))

section Perturbation

variable {W : Λ →+ ℂ} {r : ℝ}

/-- Let `W` be a charge with `|W(v[E]) - Z(v[E])| ≤ r |Z(v[E])|` at an object `E` of the slice
`P θ`. Rotated by `exp (-iπφ)`, the imaginary part of `W(v[E])` is within `r |Z(v[E])|` of the
imaginary part `|Z(v[E])| · sin (π (θ - φ))` of `Z(v[E])`. -/
theorem abs_im_map_mul_exp_sub_le {θ : ℝ} (hE : σ.slicing.P θ E)
    (hW : ‖W (v (TriangulatedK0.of E)) - σ.Z (v (TriangulatedK0.of E))‖ ≤
      r * ‖σ.Z (v (TriangulatedK0.of E))‖) (φ : ℝ) :
    |(W (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im -
      ‖σ.Z (v (TriangulatedK0.of E))‖ * Real.sin (Real.pi * (θ - φ))| ≤
      r * ‖σ.Z (v (TriangulatedK0.of E))‖ := by
  rw [← σ.im_Z_mul_exp_of_mem hE φ, ← Complex.sub_im, ← sub_mul]
  refine (Complex.abs_im_le_norm _).trans ?_
  rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

variable {ε φ : ℝ} (hε : 0 ≤ ε)
  (hW : ∀ {θ : ℝ} {A : C}, σ.slicing.P θ A →
    ‖W (v (TriangulatedK0.of A)) - σ.Z (v (TriangulatedK0.of A))‖ ≤
      Real.sin (Real.pi * ε) * ‖σ.Z (v (TriangulatedK0.of A))‖)

include hε hW

/-- Let `ε ≥ 0`, and let `W` be a charge with `|W(v[A]) - Z(v[A])| ≤ sin (πε) |Z(v[A])|` on the
objects `A` of the slices. A nonzero object all of whose phases lie in `(φ + ε, φ + 1 - ε)` has
`W(v[E])` strictly to the left of the line through `exp (iπφ)`:
`Im (W(v[E]) · exp (-iπφ)) > 0`. -/
theorem im_map_mul_exp_pos_of_interval_Ioo (hE : ¬ IsZero E)
    (h : σ.slicing.interval (Ioo (φ + ε) (φ + 1 - ε)) E) :
    0 < (W (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im := by
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 h
  have := NeZero.of_pos (F.n_pos hE)
  rw [F.map_map_of_eq_sum_factor W v, Finset.sum_mul, Complex.im_sum]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hZ := norm_pos_iff.2 (σ.Z_ne_zero_of_mem (F.mem_factor i) (F.not_isZero_factor i))
  have hsin := Real.sin_lt_sin_of_mem_Ioo (a := Real.pi * ε) (x := Real.pi * (F.phase i - φ))
    (by nlinarith [Real.pi_pos])
    ⟨by nlinarith [Real.pi_pos, (hF i).1], by nlinarith [Real.pi_pos, (hF i).2]⟩
  have := abs_le.1 (σ.abs_im_map_mul_exp_sub_le (F.mem_factor i) (hW (F.mem_factor i)) φ)
  nlinarith [mul_lt_mul_of_pos_left hsin hZ, this.1]

/-- Let `ε ≥ 0`, and let `W` be a charge with `|W(v[A]) - Z(v[A])| ≤ sin (πε) |Z(v[A])|` on the
objects `A` of the slices. An object all of whose phases lie in `[φ - 1 + ε, φ - ε]` has `W(v[E])`
on or to the right of the line through `exp (iπφ)`: `Im (W(v[E]) · exp (-iπφ)) ≤ 0`. -/
theorem im_map_mul_exp_nonpos_of_interval_Icc
    (h : σ.slicing.interval (Icc (φ - 1 + ε) (φ - ε)) E) :
    (W (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im ≤ 0 := by
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 h
  rw [F.map_map_of_eq_sum_factor W v, Finset.sum_mul, Complex.im_sum]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hsin := Real.sin_le_sin_of_mem_Icc (a := Real.pi * ε) (x := Real.pi * (φ - F.phase i))
    (by nlinarith [Real.pi_pos])
    ⟨by nlinarith [Real.pi_pos, (hF i).2], by nlinarith [Real.pi_pos, (hF i).1]⟩
  rw [← neg_sub (F.phase i), mul_neg, Real.sin_neg] at hsin
  have := abs_le.1 (σ.abs_im_map_mul_exp_sub_le (F.mem_factor i) (hW (F.mem_factor i)) φ)
  nlinarith [mul_le_mul_of_nonneg_left hsin
    (norm_nonneg (σ.Z (v (TriangulatedK0.of (F.factor i))))), this.2]

end Perturbation

/-- A nonzero object all of whose phases lie in `(φ, φ + 1)` has central charge strictly to the left
of the line through `exp (iπφ)`: `Im (Z(v[E]) · exp (-iπφ)) > 0`. -/
theorem im_Z_mul_exp_pos_of_interval_Ioo {φ : ℝ} (hE : ¬ IsZero E)
    (h : σ.slicing.interval (Ioo φ (φ + 1)) E) :
    0 < (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im :=
  σ.im_map_mul_exp_pos_of_interval_Ioo le_rfl (by simp) hE (by simpa using h)

/-- An object all of whose phases lie in `[φ - 1, φ]` has central charge on or to the right of the
line through `exp (iπφ)`: `Im (Z(v[E]) · exp (-iπφ)) ≤ 0`. -/
theorem im_Z_mul_exp_nonpos_of_interval_Icc {φ : ℝ} (h : σ.slicing.interval (Icc (φ - 1) φ) E) :
    (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im ≤ 0 :=
  σ.im_map_mul_exp_nonpos_of_interval_Icc le_rfl (by simp) (by simpa using h)

/-- An object all of whose phases lie in `[φ, φ + 1]` has central charge on or to the left of the
line through `exp (iπφ)`: `Im (Z(v[E]) · exp (-iπφ)) ≥ 0`. -/
theorem im_Z_mul_exp_nonneg_of_interval_Icc {φ : ℝ} (h : σ.slicing.interval (Icc φ (φ + 1)) E) :
    0 ≤ (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im := by
  have := σ.im_Z_mul_exp_nonpos_of_interval_Icc (φ := φ + 1) (by simpa using h)
  rwa [mul_add_one, Complex.im_mul_exp_add_pi, neg_nonpos] at this

/-- An object all of whose phases lie in `(φ - 1, φ]` and whose central charge is on or to the left
of the line through `exp (iπφ)`, `Im (Z(v[E]) · exp (-iπφ)) ≥ 0`, lies in the slice `P φ`. -/
theorem P_of_interval_Ioc_of_im_nonneg {φ : ℝ} (h : σ.slicing.interval (Ioc (φ - 1) φ) E)
    (him : 0 ≤
      (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im) :
    σ.slicing.P φ E := by
  have him0 := le_antisymm
    (σ.im_Z_mul_exp_nonpos_of_interval_Icc (σ.slicing.interval_mono Ioc_subset_Icc_self _ h)) him
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 h
  rw [σ.im_Z_mul_exp_eq_sum F] at him0
  -- every term of the sum is `≤ 0`, so each vanishes, which forces the phase to be `φ`
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦
    mul_sin_nonpos (norm_nonneg _) (Ioc_subset_Icc_self (hF i))).1 him0
  have hle (i : Fin F.n) : Real.pi * (F.phase i - φ) ≤ 0 := by nlinarith [Real.pi_pos, (hF i).2]
  have hlt (i : Fin F.n) : -Real.pi < Real.pi * (F.phase i - φ) := by
    nlinarith [Real.pi_pos, (hF i).1]
  rw [← σ.slicing.interval_singleton, σ.slicing.interval_iff_forall_phase_mem F]
  intro i
  have hsin := (mul_eq_zero.1 (hterm i (Finset.mem_univ i))).resolve_left
    (norm_ne_zero_iff.2 (σ.Z_ne_zero_of_mem (F.mem_factor i) (F.not_isZero_factor i)))
  rw [Real.sin_eq_zero_iff_of_lt_of_lt (hlt i) ((hle i).trans_lt Real.pi_pos)] at hsin
  rw [mem_singleton_iff]
  nlinarith [Real.pi_pos]

omit [EssentiallySmall.{w} C] in
/-- For two slicings `s` and `t` at distance at most `δ`, where `δ + ε < 1`, a nonzero object of a
slice `s.P φ` whose largest `t`-phase exceeds `φ + ε` gives a nonzero object `A` with `s`-phases in
`[φ + ε - δ, φ]` and `t`-phases in `(φ + ε, φ + δ]`. -/
private theorem exists_interval_Ioc_of_edist_le {s t : Slicing C} {δ ε : ℝ≥0}
    (hδε : (δ : ℝ) + ε < 1) (h : edist s t ≤ δ) {φ : ℝ} (hE : s.P φ E) (hE₀ : ¬ IsZero E)
    (hlt : φ + ε < t.phiPlus E) :
    ∃ A, ¬ IsZero A ∧ t.interval (Ioc (φ + ε) (φ + δ)) A ∧
      s.interval (Icc (φ + ε - δ) φ) A := by
  have hts := (t.edist_le_coe_iff s).1 (by rwa [edist_comm])
  have hE' := ((t.interval_Icc_iff hE₀).1 (hts φ E hE)).2
  obtain ⟨A, hA₀, hAt, hAs⟩ := s.exists_interval_Ioc_of_lt_phiPlus t (b := φ + δ + δ) hE hE₀ hlt
    (fun χ hχ ↦ (hts χ).trans
      (t.interval_mono fun x hx ↦ mem_Ioi.2 (by linarith [hχ.1, hx.1])))
    (s.interval_le_interval_of_edist_le t h fun x hx y hy ↦
      mem_Iic.2 (by linarith [hx.2, hy.2]))
  have hAt' := t.interval_mono (Ioc_subset_Ioc_right hE') _ hAt
  have hAs' := s.interval_Icc_le_interval_Icc_of_edist_le t h _ _ _
    (t.interval_mono Ioc_subset_Icc_self _ hAt')
  exact ⟨A, hA₀, hAt', (s.interval_Icc_iff hA₀).2
    ⟨((s.interval_Icc_iff hA₀).1 hAs').1, (s.phiMinus_mem_and_phiPlus_mem hA₀ hAs).2⟩⟩

/-- **The central charge controls the slicing.** Let `σ = (Z, P)` and `τ = (W, P')` be pre-stability
conditions whose slicings are at distance less than `1 - ε`, with
`|W(v[A]) - Z(v[A])| ≤ sin (πε) |Z(v[A])|` for every object `A` of every slice of `σ`. Then the
slicings are at distance at most `ε`. For `ε = 0` this is Bridgeland's Lemma 6.4; for a general `ε`
it is the case of Bayer's Lemma 2.9 in which the slicings are assumed to be close. -/
theorem edist_slicing_le_of_edist_add_lt_one {τ : PreStabilityCondition v} {ε : ℝ≥0}
    (h : edist σ.slicing τ.slicing + ε < 1)
    (hW : ∀ {θ : ℝ} {A : C}, σ.slicing.P θ A →
      ‖τ.Z (v (TriangulatedK0.of A)) - σ.Z (v (TriangulatedK0.of A))‖ ≤
        Real.sin (Real.pi * ε) * ‖σ.Z (v (TriangulatedK0.of A))‖) :
    edist σ.slicing τ.slicing ≤ ε := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, (δ : ℝ≥0∞) = edist σ.slicing τ.slicing :=
    ⟨_, ENNReal.coe_toNNReal (ne_top_of_lt (le_self_add.trans_lt h))⟩
  have hδε : (δ : ℝ) + ε < 1 := by rw [← hδ] at h; exact_mod_cast h
  have hst : edist σ.slicing τ.slicing ≤ δ := hδ.ge
  have hts : edist τ.slicing σ.slicing ≤ δ := by rwa [edist_comm]
  refine σ.slicing.edist_le_coe_of_phiPlus_le τ.slicing 0 (fun φ _ E hE hE₀ ↦ ?_)
    fun φ _ E hE hE₀ ↦ ?_ <;> by_contra! hlt
  · -- For `τ` the charge `W(v[A])` is left of the line through `exp (iπ(φ + ε))`, for `σ` it is
    -- not.
    obtain ⟨A, hA₀, hAτ, hAσ⟩ := exists_interval_Ioc_of_edist_le hδε hst hE hE₀ hlt
    have h₁ := τ.im_Z_mul_exp_pos_of_interval_Ioo hA₀
      (τ.slicing.interval_mono
        (Ioc_subset_Ioo_right (show φ + δ < φ + ε + 1 by linarith [ε.coe_nonneg])) _ hAτ)
    exact h₁.not_ge (σ.im_map_mul_exp_nonpos_of_interval_Icc ε.coe_nonneg hW
      (σ.slicing.interval_mono (Icc_subset_Icc (by linarith) (by linarith)) _ hAσ))
  · -- For `σ` the charge `W(v[A])` is left of the line through `exp (iπφ)`, for `τ` it is not.
    obtain ⟨A, hA₀, hAσ, hAτ⟩ := exists_interval_Ioc_of_edist_le hδε hts hE hE₀ hlt
    have h₁ := σ.im_map_mul_exp_pos_of_interval_Ioo ε.coe_nonneg hW hA₀
      (σ.slicing.interval_mono
        (Ioc_subset_Ioo_right (show φ + δ < φ + 1 - ε by linarith)) _ hAσ)
    exact h₁.not_ge (τ.im_Z_mul_exp_nonpos_of_interval_Icc
      (τ.slicing.interval_mono (Icc_subset_Icc (by linarith [ε.coe_nonneg]) le_rfl) _ hAτ))

/-- **Bridgeland, Lemma 6.4.** Two pre-stability conditions with the same central charge whose
slicings are at distance less than `1` are equal. -/
theorem eq_of_Z_eq_of_edist_lt_one {τ : PreStabilityCondition v} (hZ : σ.Z = τ.Z)
    (h : edist σ.slicing τ.slicing < 1) : σ = τ := by
  refine PreStabilityCondition.ext (edist_le_zero.1 ?_) hZ
  simpa using σ.edist_slicing_le_of_edist_add_lt_one (ε := 0) (by simpa using h) (by simp [hZ])

end TauCeti.PreStabilityCondition
