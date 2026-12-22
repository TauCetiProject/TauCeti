/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.CategoryTheory.Triangulated.Slicing.Metric
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.PreStability
import TauCeti.CategoryTheory.Triangulated.Slicing.Filtration
import TauCeti.CategoryTheory.Triangulated.Slicing.GrothendieckGroup

/-!
# Local injectivity of the central charge

Let `σ = (Z, P)` be a pre-stability condition with respect to a class map `v : K₀(C) →+ Λ`. The
central charge of a nonzero object `A` of a slice `P θ` lies on the open ray through
`exp (iπθ)`, so after rotating by `exp (-iπφ)` its imaginary part is `|Z(v[A])| · sin (π (θ - φ))`.
Summing over the Harder–Narasimhan factors of an object `E` locates `Z(v[E])` in a half-plane:

* if every phase of `E` lies in `(φ, φ + 1)` and `E` is nonzero, then `Z(v[E])` lies strictly to the
  left of the line through `exp (iπφ)`, that is, `Im (Z(v[E]) · exp (-iπφ)) > 0`;
* if every phase of `E` lies in `(φ - 1, φ]`, then `Im (Z(v[E]) · exp (-iπφ)) ≤ 0`, with equality
  only when `E` lies in `P φ`.

With these, two pre-stability conditions `σ = (Z, P)` and `τ = (Z, Q)` with the same central charge
whose slicings are at distance `d(P, Q) < 1` are equal (Bridgeland, Lemma 6.4). The argument is
Bridgeland's. A nonzero `E ∈ P φ` lies in `Q ((φ - 1, φ + 1))`. If its largest `Q`-phase exceeded
`φ`, the step `A` of its `Q`-filtration made of the factors of phase above `φ` would have central
charge strictly left of `exp (iπφ)`, so it could not lie in `P ((φ - 1, φ])`, and an object of a
slice `P ψ` with `ψ > φ` would map nonzero to `A`. Its composite with `A → E` vanishes, since
`ψ > φ`, while postcomposition with `A → E` is injective on maps out of objects of
`Q ((ψ - 1, ψ + 1))`: a contradiction. So the `Q`-phases of `E` lie in `(φ - 1, φ]`, and since
`Z(v[E])` lies on the ray through `exp (iπφ)` they all equal `φ`.

Bridgeland states the lemma for locally finite stability conditions; the proof uses neither local
finiteness nor the support property, nor the octahedral axiom, so it is stated here for
pre-stability conditions on a pretriangulated category. It makes the central charge locally
injective on the space of stability conditions, the injectivity part of Bridgeland's deformation
theorem, by which the central charge is a local homeomorphism.

## Main results

* `TauCeti.PreStabilityCondition.im_Z_mul_exp_pos_of_interval_Ioo`: a nonzero object with all its
  phases in `(φ, φ + 1)` has `Im (Z(v[E]) · exp (-iπφ)) > 0`.
* `TauCeti.PreStabilityCondition.im_Z_mul_exp_nonpos_of_interval_Ioc`: an object with all its phases
  in `(φ - 1, φ]` has `Im (Z(v[E]) · exp (-iπφ)) ≤ 0`.
* `TauCeti.PreStabilityCondition.P_of_interval_Ioc_of_im_nonneg`: an object with all its phases in
  `(φ - 1, φ]` and `Im (Z(v[E]) · exp (-iπφ)) ≥ 0` lies in `P φ`.
* `TauCeti.PreStabilityCondition.eq_of_Z_eq_of_edist_lt_one`: **Bridgeland, Lemma 6.4**, two
  pre-stability conditions with the same central charge whose slicings are at distance less than
  `1` are equal.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 6.4 and its proof.
-/

public section

namespace TauCeti.PreStabilityCondition

open CategoryTheory Limits Set
open scoped NNReal ENNReal

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v) {E : C}

/-- The central charge of an object `A` of a slice `P θ`, rotated by `exp (-iπφ)`, has imaginary
part `|Z(v[A])| · sin (π (θ - φ))`. -/
private theorem im_Z_mul_exp_of_mem {θ : ℝ} {A : C} (hA : σ.slicing.P θ A) (φ : ℝ) :
    (σ.Z (v (TriangulatedK0.of A)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im =
      ‖σ.Z (v (TriangulatedK0.of A))‖ * Real.sin (Real.pi * (θ - φ)) := by
  by_cases hA' : IsZero A
  · simp [TriangulatedK0.of_eq_zero_of_isZero hA']
  obtain ⟨m, hm, h⟩ := σ.mem_ray θ A hA hA'
  rw [h, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg hm.le, mul_one, mul_sub, sub_eq_add_neg]

/-- The central charge of `E`, rotated by `exp (-iπφ)`, has imaginary part the sum of the
`|Z(v[Aᵢ])| · sin (π (φᵢ - φ))` over the factors `Aᵢ` of phase `φᵢ` of a Harder–Narasimhan
filtration of `E`. -/
private theorem im_Z_mul_exp_eq_sum (F : HNFiltration σ.slicing.P E) (φ : ℝ) :
    (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im =
      ∑ i, ‖σ.Z (v (TriangulatedK0.of (F.factor i)))‖ * Real.sin (Real.pi * (F.phase i - φ)) := by
  rw [F.map_map_of_eq_sum_factor σ.Z v, Finset.sum_mul, Complex.im_sum]
  exact Finset.sum_congr rfl fun i _ ↦ σ.im_Z_mul_exp_of_mem (F.mem_factor i) φ

/-- A nonzero object all of whose phases lie in `(φ, φ + 1)` has central charge strictly to the left
of the line through `exp (iπφ)`: `Im (Z(v[E]) · exp (-iπφ)) > 0`. -/
theorem im_Z_mul_exp_pos_of_interval_Ioo {φ : ℝ} (hE : ¬ IsZero E)
    (h : σ.slicing.interval (Ioo φ (φ + 1)) E) :
    0 < (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im := by
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 h
  have := NeZero.of_pos (F.n_pos hE)
  rw [σ.im_Z_mul_exp_eq_sum F]
  refine Finset.sum_pos (fun i _ ↦ mul_pos (norm_pos_iff.2 (σ.Z_ne_zero_of_mem (F.mem_factor i)
    (F.not_isZero_factor i))) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)) Finset.univ_nonempty
  · nlinarith [Real.pi_pos, (hF i).1]
  · nlinarith [Real.pi_pos, (hF i).2]

/-- An object all of whose phases lie in `(φ - 1, φ]` has central charge on or to the right of the
line through `exp (iπφ)`: `Im (Z(v[E]) · exp (-iπφ)) ≤ 0`. -/
theorem im_Z_mul_exp_nonpos_of_interval_Ioc {φ : ℝ} (h : σ.slicing.interval (Ioc (φ - 1) φ) E) :
    (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im ≤ 0 := by
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 h
  rw [σ.im_Z_mul_exp_eq_sum F]
  refine Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
  · nlinarith [Real.pi_pos, (hF i).2]
  · nlinarith [Real.pi_pos, (hF i).1]

/-- An object all of whose phases lie in `(φ - 1, φ]` and whose central charge is on or to the left
of the line through `exp (iπφ)`, `Im (Z(v[E]) · exp (-iπφ)) ≥ 0`, lies in the slice `P φ`. -/
theorem P_of_interval_Ioc_of_im_nonneg {φ : ℝ} (h : σ.slicing.interval (Ioc (φ - 1) φ) E)
    (him : 0 ≤
      (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im) :
    σ.slicing.P φ E := by
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 h
  rw [σ.im_Z_mul_exp_eq_sum F] at him
  -- every term of the sum is `≤ 0`, so each vanishes, which forces the phase to be `φ`
  have hle (i : Fin F.n) : Real.pi * (F.phase i - φ) ≤ 0 := by nlinarith [Real.pi_pos, (hF i).2]
  have hlt (i : Fin F.n) : -Real.pi < Real.pi * (F.phase i - φ) := by
    nlinarith [Real.pi_pos, (hF i).1]
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos
    (norm_nonneg _) (Real.sin_nonpos_of_nonpos_of_neg_pi_le (hle i) (hlt i).le)).1
    (le_antisymm (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (hle i) (hlt i).le)) him)
  rw [← σ.slicing.interval_singleton, σ.slicing.interval_iff_forall_phase_mem F]
  intro i
  have hsin := (mul_eq_zero.1 (hterm i (Finset.mem_univ i))).resolve_left
    (norm_ne_zero_iff.2 (σ.Z_ne_zero_of_mem (F.mem_factor i) (F.not_isZero_factor i)))
  rw [Real.sin_eq_zero_iff_of_lt_of_lt (hlt i) ((hle i).trans_lt Real.pi_pos)] at hsin
  rw [mem_singleton_iff]
  nlinarith [Real.pi_pos]

/-- The central charge of an object of the slice `P φ`, rotated by `exp (-iπφ)`, is real. -/
private theorem im_Z_mul_exp_eq_zero_of_mem {φ : ℝ} (hE : σ.slicing.P φ E) :
    (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im = 0 := by
  rw [σ.im_Z_mul_exp_of_mem hE φ, sub_self, mul_zero, Real.sin_zero, mul_zero]

/-- The main step of **Bridgeland's Lemma 6.4**: for pre-stability conditions `σ` and `τ` with the
same central charge whose slicings are at distance at most `ε < 1`, a nonzero object of a slice
`σ.slicing.P φ` has largest `τ`-phase at most `φ`. -/
private theorem phiPlus_le_of_Z_eq_of_edist_le {τ : PreStabilityCondition v} (hZ : σ.Z = τ.Z)
    {ε : ℝ≥0} (hε : ε < 1) (h : edist σ.slicing τ.slicing ≤ ε) {φ : ℝ}
    (hE : σ.slicing.P φ E) (hE0 : ¬ IsZero E) : τ.slicing.phiPlus E ≤ φ := by
  set s := σ.slicing
  set t := τ.slicing
  have hts : edist t s ≤ ε := by rwa [edist_comm]
  have hε' : (ε : ℝ) < 1 := by exact_mod_cast hε
  by_contra hlt
  rw [not_le] at hlt
  let F := t.hnFiltration E
  have hF := (t.interval_iff_forall_phase_mem F).1 ((t.edist_le_coe_iff s).1 hts φ E hE)
  have := NeZero.of_pos (F.n_pos hE0)
  -- the step `A = Eₖ` collects the factors of `τ`-phase greater than `φ`, in `(φ, φ + 1)`
  obtain ⟨k, hk⟩ := F.exists_castSucc_lt_iff_lt_phase φ
  have hk0 : 0 < (k : ℕ) := by
    have := (hk 0).2 (by rwa [← t.phiPlus_eq_phase F])
    exact Fin.lt_def.1 this
  have hA : t.interval (Ioo φ (φ + 1)) (F.obj k) :=
    -- the factor `i` of `F.truncate k` is the factor `Fin.castLE _ i` of `F`, of index `i < k`
    (t.interval_iff_forall_phase_mem (F.truncate k)).2 fun i ↦
      ⟨(hk _).1 (Fin.lt_def.2 i.isLt), (hF _).2.trans_lt (by linarith)⟩
  have hA0 : ¬ IsZero (F.obj k) := t.not_isZero_of_n_pos (F.truncate k) (by simpa using hk0)
  -- its central charge rules out `A ∈ σ.slicing.interval (Ioc (φ - 1) φ)`, so `φ⁺_σ(A) > φ`
  have hχ : φ < s.phiPlus (F.obj k) := by
    by_contra hle
    rw [not_lt] at hle
    have hAs := (s.interval_Icc_iff hA0).1 (s.interval_Icc_le_interval_Icc_of_edist_le t h φ
      (φ + 1) _ (t.interval_mono Ioo_subset_Icc_self _ hA))
    have h₁ := σ.im_Z_mul_exp_nonpos_of_interval_Ioc ((s.interval_iff_of_ordConnected hA0).2
      ⟨⟨by linarith, (s.phiMinus_le_phiPlus _).trans hle⟩,
        ⟨by linarith [s.phiMinus_le_phiPlus (F.obj k)], hle⟩⟩)
    have h₂ := τ.im_Z_mul_exp_pos_of_interval_Ioo hA0 hA
    rw [hZ] at h₁
    linarith
  -- a nonzero map `f : B → A` from `B ∈ σ.slicing.P χ`, `χ > φ`, vanishes in `E ∈ σ.slicing.P φ`,
  -- but postcomposition with `A → E` is injective on maps out of `B`, whose `τ`-phases exceed
  -- `χ - 1 > φ - 1`, the `τ`-phases of the later factors shifted by `-1`
  obtain ⟨B, f, hB, hf⟩ := (s.isGreatest_phiPlus hA0).1
  have hBt := (t.edist_le_coe_iff s).1 hts _ B hB
  refine hf (t.comp_ι_injective_of_leftOrthogonal F k (fun l hl X g hX ↦ ?_) ?_)
  · refine t.hom_eq_zero_of_interval (fun x hx y hy ↦ ?_) hBt (by rwa [t.interval_singleton]) g
    rw [mem_singleton_iff] at hy
    linarith [not_lt.1 (mt (hk l).2 (not_lt.2 hl)), hx.1]
  · simpa using s.hom_eq_zero hχ hB hE (f ≫ F.ι k)

/-- One inclusion in **Bridgeland's Lemma 6.4**: for pre-stability conditions `σ` and `τ` with the
same central charge whose slicings are at distance at most `ε < 1`, every slice of `σ` lies in the
slice of `τ` of the same phase. -/
private theorem P_le_P_of_Z_eq_of_edist_le {τ : PreStabilityCondition v} (hZ : σ.Z = τ.Z)
    {ε : ℝ≥0} (hε : ε < 1) (h : edist σ.slicing τ.slicing ≤ ε) (φ : ℝ) :
    σ.slicing.P φ ≤ τ.slicing.P φ := by
  intro E hE
  by_cases hE0 : IsZero E
  · exact (τ.slicing.P φ).prop_of_isZero hE0
  have hts : edist τ.slicing σ.slicing ≤ ε := by rwa [edist_comm]
  have hε' : (ε : ℝ) < 1 := by exact_mod_cast hε
  have hplus := σ.phiPlus_le_of_Z_eq_of_edist_le hZ hε h hE hE0
  have hEt := (τ.slicing.interval_Icc_iff hE0).1
    ((τ.slicing.edist_le_coe_iff σ.slicing).1 hts φ E hE)
  -- the `τ`-phases of `E` lie in `(φ - 1, φ]`, and the central charge places them at `φ`
  refine τ.P_of_interval_Ioc_of_im_nonneg ((τ.slicing.interval_iff_of_ordConnected hE0).2
    ⟨⟨by linarith, (τ.slicing.phiMinus_le_phiPlus E).trans hplus⟩,
      ⟨by linarith [τ.slicing.phiMinus_le_phiPlus E], hplus⟩⟩) ?_
  rw [← hZ, σ.im_Z_mul_exp_eq_zero_of_mem hE]

/-- **Bridgeland, Lemma 6.4.** Two pre-stability conditions with the same central charge whose
slicings are at distance less than `1` are equal. -/
theorem eq_of_Z_eq_of_edist_lt_one {τ : PreStabilityCondition v} (hZ : σ.Z = τ.Z)
    (h : edist σ.slicing τ.slicing < 1) : σ = τ := by
  obtain ⟨ε, hε, hε1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hε1' : ε < 1 := by exact_mod_cast hε1
  have hτσ : edist τ.slicing σ.slicing ≤ ε := by rw [edist_comm]; exact hε.le
  exact PreStabilityCondition.ext (Slicing.ext (funext fun φ ↦ le_antisymm
    (σ.P_le_P_of_Z_eq_of_edist_le hZ hε1' hε.le φ)
    (τ.P_le_P_of_Z_eq_of_edist_le hZ.symm hε1' hτσ φ))) hZ

end TauCeti.PreStabilityCondition
