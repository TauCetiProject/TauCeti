/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Metric
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SupportProperty
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.CategoryTheory.Triangulated.Slicing.GrothendieckGroup
import TauCeti.CategoryTheory.Triangulated.StabilityCondition.LocalInjectivity
import TauCeti.Topology.Algebra.QuadraticForm.NegDefKernel

/-!
# Bayer's bound for the distance between slicings

Let `σ = (Z, P)` and `τ = (W, P')` be pre-stability conditions with respect to a class map
`v : K₀(C) →+ Λ`, where `σ` has the support property with respect to a quadratic form `Q` on
`Λ_ℝ = ℝ ⊗[ℤ] Λ`. Bayer's Lemma 2.9 bounds the distance between the slicings by the relative
distance between the central charges on the cone `Q ≥ 0`: a bound
`|W(x) - Z(x)| ≤ sin (πε) |Z(x)|` there gives `d(P, P') ≤ ε`, provided that the slicings are known
to be at distance less than `1/2`, or to have a common heart `P((c, c + 1]) = P'((c, c + 1])`.
Some such condition is needed, since the charges only see the phases modulo `2`.

The case of close slicings is
`TauCeti.PreStabilityCondition.edist_slicing_le_of_edist_add_lt_one`. In the case of a common heart,
the charge `W(v[A])` of an object `A` of the heart lies in the half-plane of phases in
`[c, c + 1]`, and for `A` in `P θ` it lies in the sector of phases in `[θ - ε, θ + ε]`. The two
together place it on the correct side of every line through a phase of the heart that the sector
does not reach.

## The strict bound

Bayer states the lemma with strict inequalities, the hypothesis at the vectors of `Λ`:
`|W(x) - Z(x)| < sin (πε) |Z(x)|` for `x ∈ Λ` with `Q x ≥ 0` gives `d(P, P') < ε`. The distance is
a supremum over the semistable objects, and the ratio `|W - Z| / |Z|` can approach `sin (πε)` on
`Λ` without attaining it, so the conclusion from strict inequalities on `Λ` is only `d(P, P') ≤ ε`
(`TauCeti.PreStabilityCondition.SupportProperty.edist_slicing_le`). For example, on the bounded
derived category of an elliptic curve, with `Λ = ℤ²` recording rank and degree, there are semistable
objects of every primitive class, so their phases are dense in `ℝ`. Take `ε < 1/2`, a stability
condition whose charge `Z` is an isomorphism on `ℝ ⊗[ℤ] Λ` with no nonzero real value on `Λ`, and
`W = T ∘ Z` with `T(x + iy) = x cos (πε) exp (iπε) + iy`. Then `|T u - u| = |Re u| sin (πε)`, which
is less than `sin (πε) |u|` unless `u` is real, but `T` moves the real direction by the angle `πε`,
so the distance is `ε`. The strict conclusion holds when the strict inequality is assumed at every
nonzero real vector of the cone (`TauCeti.PreStabilityCondition.SupportProperty.edist_slicing_lt`),
by compactness of the set of unit vectors of the cone.

## Main results

* `TauCeti.PreStabilityCondition.edist_slicing_le_of_interval_eq`: the bound for two
  pre-stability conditions with a common heart, from a bound on the semistable objects of `σ`.
* `TauCeti.PreStabilityCondition.SupportProperty.edist_slicing_le`: **Bayer, Lemma 2.9**, with
  weak inequalities.
* `TauCeti.PreStabilityCondition.SupportProperty.edist_slicing_lt`: **Bayer, Lemma 2.9**, with
  strict inequalities, the hypothesis at real vectors.

## References

* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Lemma 2.9.
-/

public section

namespace TauCeti.PreStabilityCondition

open CategoryTheory Limits Set
open scoped NNReal ENNReal TensorProduct

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

section Heart

/-- The imaginary parts of the rotations of `w` by three angles satisfy a linear relation. -/
private theorem sin_mul_im_mul_exp (w : ℂ) (a b x : ℝ) :
    Real.sin (Real.pi * (b - a)) * (w * Complex.exp ((-(Real.pi * x) : ℝ) * Complex.I)).im =
      Real.sin (Real.pi * (b - x)) * (w * Complex.exp ((-(Real.pi * a) : ℝ) * Complex.I)).im +
        Real.sin (Real.pi * (x - a)) * (w * Complex.exp ((-(Real.pi * b) : ℝ) * Complex.I)).im := by
  simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg, mul_sub, Real.sin_sub]
  ring

/-- If `w` is on or to the left of the lines through `exp (iπa)` and `exp (iπb)`, where
`a < b < a + 1`, then it is on or to the left of the line through `exp (iπx)` for `x ∈ [a, b]`. -/
private theorem im_mul_exp_nonneg {w : ℂ} {a b x : ℝ} (hab : a < b) (hab' : b < a + 1)
    (hx : x ∈ Icc a b) (ha : 0 ≤ (w * Complex.exp ((-(Real.pi * a) : ℝ) * Complex.I)).im)
    (hb : 0 ≤ (w * Complex.exp ((-(Real.pi * b) : ℝ) * Complex.I)).im) :
    0 ≤ (w * Complex.exp ((-(Real.pi * x) : ℝ) * Complex.I)).im := by
  obtain ⟨hax, hxb⟩ := hx
  refine nonneg_of_mul_nonneg_right (a := Real.sin (Real.pi * (b - a))) ?_
    (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · rw [sin_mul_im_mul_exp]
    refine add_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) ha)
      (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) hb) <;> nlinarith [Real.pi_pos]
  all_goals nlinarith [Real.pi_pos]

/-- Rotation by a further half turn changes the sign of the imaginary part. -/
private theorem im_mul_exp_add_one (w : ℂ) (x : ℝ) :
    (w * Complex.exp ((-(Real.pi * (x + 1)) : ℝ) * Complex.I)).im =
      -(w * Complex.exp ((-(Real.pi * x) : ℝ) * Complex.I)).im := by
  simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg, mul_add, mul_one, Real.sin_add_pi, Real.cos_add_pi]
  ring

omit [EssentiallySmall.{w} C] in
/-- For two slicings `s` and `t` with a common heart `P((c, c + 1])`, an object of a slice `s.P φ`
of the heart whose largest `t`-phase exceeds `φ + ε` has a nonzero piece `A` with `s`-phases in
`(c, φ]` and `t`-phases in `(φ + ε, c + 1]`. -/
private theorem exists_interval_Ioc_of_interval_eq {s t : Slicing C} {c φ : ℝ} {ε : ℝ≥0} {E : C}
    (hst : s.interval (Ioc c (c + 1)) = t.interval (Ioc c (c + 1))) (hφ : φ ∈ Ioc c (c + 1))
    (hE : s.P φ E) (hE₀ : ¬ IsZero E) (hlt : φ + ε < t.phiPlus E) :
    φ + ε < c + 1 ∧
      ∃ A, ¬ IsZero A ∧ t.interval (Ioc (φ + ε) (c + 1)) A ∧ s.interval (Ioc c φ) A := by
  have hε := ε.coe_nonneg
  have hE' := ((t.interval_Ioc_iff hE₀).1 (hst ▸ s.P_le_interval hφ E hE)).2
  have hsub : Ioc (φ + ε) (t.phiPlus E) ⊆ Ioc c (c + 1) :=
    Ioc_subset_Ioc (by linarith [hφ.1]) hE'
  obtain ⟨A, hA₀, hAt, hAs⟩ := s.exists_interval_Ioc_of_lt_phiPlus t (b := c + 1) hE hE₀ hlt
    (fun χ hχ ↦ ((s.P_le_interval (I := Ioc c (c + 1)) ⟨hφ.1.trans hχ.1, hχ.2⟩).trans hst.le).trans
      (t.interval_mono fun x hx ↦ mem_Ioi.2 (by linarith [hx.1])))
    ((t.interval_mono hsub).trans (hst.ge.trans (s.interval_mono Ioc_subset_Iic_self)))
  exact ⟨hlt.trans_le hE', A, hA₀, t.interval_mono (Ioc_subset_Ioc_right hE') _ hAt,
    (s.interval_Ioc_iff hA₀).2 ⟨((s.interval_Ioc_iff hA₀).1 (hst ▸ t.interval_mono hsub _ hAt)).1,
      (s.phiMinus_mem_and_phiPlus_mem hA₀ hAs).2⟩⟩

variable {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v)
  {τ : PreStabilityCondition v} {ε : ℝ≥0} {c φ : ℝ} {E : C}

/-- An object of a slice of `σ` in the common heart `P((c, c + 1])` has its charge for `τ` on or to
the left of the line through `exp (iπc)`. -/
private theorem im_Z_mul_exp_nonneg_of_interval_eq
    (h : σ.slicing.interval (Ioc c (c + 1)) = τ.slicing.interval (Ioc c (c + 1)))
    (hφ : φ ∈ Ioc c (c + 1)) (hE : σ.slicing.P φ E) :
    0 ≤ (τ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * c) : ℝ) * Complex.I)).im := by
  have := τ.im_Z_mul_exp_nonpos_of_interval_Icc (E := E) (φ := c + 1) (τ.slicing.interval_mono
    (Ioc_subset_Icc_self.trans (by simp)) _ (h ▸ σ.slicing.P_le_interval hφ E hE))
  rwa [im_mul_exp_add_one, neg_nonpos] at this

variable (h : σ.slicing.interval (Ioc c (c + 1)) = τ.slicing.interval (Ioc c (c + 1)))
  (hW : ∀ {θ : ℝ} {A : C}, σ.slicing.P θ A →
    ‖τ.Z (v (TriangulatedK0.of A)) - σ.Z (v (TriangulatedK0.of A))‖ ≤
      Real.sin (Real.pi * ε) * ‖σ.Z (v (TriangulatedK0.of A))‖)

include h hW

/-- For a common heart, a semistable object of `σ` of phase `φ` in the heart has largest `τ`-phase
at most `φ + ε`. -/
private theorem phiPlus_right_le_of_interval_eq (hφ : φ ∈ Ioc c (c + 1)) (hE : σ.slicing.P φ E)
    (hE₀ : ¬ IsZero E) : τ.slicing.phiPlus E ≤ φ + ε := by
  have hε := ε.coe_nonneg
  by_contra! hlt
  -- For `τ` the charge `W(v[A])` is left of the line through `exp (iπ(φ + ε))`, for `σ` it is not.
  obtain ⟨hφ', A, hA₀, hAτ, hAσ⟩ := exists_interval_Ioc_of_interval_eq h hφ hE hE₀ hlt
  have h₁ := τ.im_Z_mul_exp_pos_of_interval_Ioo hA₀ (τ.slicing.interval_mono
    (Ioc_subset_Ioo_right (show c + 1 < φ + ε + 1 by linarith [hφ.1])) _ hAτ)
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 hAσ
  rw [F.map_map_of_eq_sum_factor τ.Z v, Finset.sum_mul, Complex.im_sum] at h₁
  refine h₁.not_ge (Finset.sum_nonpos fun i _ ↦ ?_)
  have h₂ := (abs_le.1 (σ.abs_im_map_mul_exp_sub_le (F.mem_factor i) (hW (F.mem_factor i))
    (F.phase i + ε))).2
  rw [sub_add_cancel_left, mul_neg, Real.sin_neg] at h₂
  have h₃ := σ.im_Z_mul_exp_nonneg_of_interval_eq h ⟨(hF i).1, (hF i).2.trans hφ.2⟩ (F.mem_factor i)
  -- `W(v[Aᵢ])` lies to the right of the lines through the phases `φᵢ + ε` and `c + 1`.
  have := im_mul_exp_nonneg (w := -τ.Z (v (TriangulatedK0.of (F.factor i))))
    (a := F.phase i + ε) (b := c + 1) (x := φ + ε) (by linarith [(hF i).2])
    (by linarith [(hF i).1]) ⟨by linarith [(hF i).2], hφ'.le⟩
    (by rw [neg_mul, Complex.neg_im]; linarith)
    (by rwa [neg_mul, Complex.neg_im, im_mul_exp_add_one, neg_neg])
  rwa [neg_mul, Complex.neg_im, neg_nonneg] at this

/-- For a common heart and `ε > 0`, a semistable object of `τ` of phase `φ` in the heart has largest
`σ`-phase at most `φ + ε`. -/
private theorem phiPlus_left_le_of_interval_eq (hε : 0 < ε) (hφ : φ ∈ Ioc c (c + 1))
    (hE : τ.slicing.P φ E) (hE₀ : ¬ IsZero E) : σ.slicing.phiPlus E ≤ φ + ε := by
  have hε' : (0 : ℝ) < ε := hε
  by_contra! hlt
  -- For `σ` the charge `W(v[A])` is on or left of the line through `exp (iπβ)`, where
  -- `β = φ⁻_σ(A) - ε > φ`, for `τ` it is not.
  obtain ⟨-, A, hA₀, hAσ, hAτ⟩ := exists_interval_Ioc_of_interval_eq h.symm hφ hE hE₀ hlt
  obtain ⟨β, hβ⟩ : ∃ β, β = σ.slicing.phiMinus A - ε := ⟨_, rfl⟩
  have hmem := (σ.slicing.phiMinus_mem_and_phiPlus_mem hA₀ hAσ).1
  have hφβ : φ < β := by linarith [hmem.1]
  have hsub : Ioc c φ ⊆ Ioo (β - 1) (β - 1 + 1) := fun x hx ↦
    ⟨by linarith [hx.1, hmem.2], by linarith [hx.2]⟩
  have h₁ := τ.im_Z_mul_exp_pos_of_interval_Ioo hA₀ (τ.slicing.interval_mono hsub _ hAτ)
  rw [← neg_neg (Complex.im _), ← im_mul_exp_add_one, sub_add_cancel, neg_pos] at h₁
  let F := σ.slicing.hnFiltration A
  have hF := (σ.slicing.interval_iff_forall_phase_mem F).1 hAσ
  rw [F.map_map_of_eq_sum_factor τ.Z v, Finset.sum_mul, Complex.im_sum] at h₁
  refine h₁.not_ge (Finset.sum_nonneg fun i _ ↦ ?_)
  have h₂ := (abs_le.1 (σ.abs_im_map_mul_exp_sub_le (F.mem_factor i) (hW (F.mem_factor i))
    (F.phase i - ε))).1
  rw [sub_sub_cancel] at h₂
  have := (σ.slicing.phase_mem_Icc F i).1
  -- `W(v[Aᵢ])` lies to the left of the lines through the phases `c` and `φᵢ - ε`.
  exact im_mul_exp_nonneg (a := c) (b := F.phase i - ε) (by linarith [hφ.1])
    (by linarith [(hF i).2]) ⟨by linarith [hφ.1], by linarith⟩
    (σ.im_Z_mul_exp_nonneg_of_interval_eq h ⟨by linarith [(hF i).1, hφ.1], (hF i).2⟩
      (F.mem_factor i)) (by linarith)

omit hW

/-- **Bayer, Lemma 2.9, for a common heart.** Let `σ = (Z, P)` and `τ = (W, P')` be pre-stability
conditions with `P((c, c + 1]) = P'((c, c + 1])`, and suppose that
`|W(v[A]) - Z(v[A])| ≤ sin (πε) |Z(v[A])|` for every object `A` of every slice of `σ`. Then the
slicings are at distance at most `ε`. -/
theorem edist_slicing_le_of_interval_eq
    (hW : ∀ {θ : ℝ} {A : C}, σ.slicing.P θ A →
      ‖τ.Z (v (TriangulatedK0.of A)) - σ.Z (v (TriangulatedK0.of A))‖ ≤
        Real.sin (Real.pi * ε) * ‖σ.Z (v (TriangulatedK0.of A))‖) :
    edist σ.slicing τ.slicing ≤ ε := by
  -- For `ε > 0` this bounds the largest phases on both sides.
  have key {δ : ℝ≥0} (hδ : 0 < δ) (hW : ∀ {θ : ℝ} {A : C}, σ.slicing.P θ A →
      ‖τ.Z (v (TriangulatedK0.of A)) - σ.Z (v (TriangulatedK0.of A))‖ ≤
        Real.sin (Real.pi * δ) * ‖σ.Z (v (TriangulatedK0.of A))‖) :
      edist σ.slicing τ.slicing ≤ δ :=
    σ.slicing.edist_le_coe_of_phiPlus_le τ.slicing c
      (fun _ hφ _ ↦ σ.phiPlus_right_le_of_interval_eq h hW hφ)
      fun _ hφ _ ↦ σ.phiPlus_left_le_of_interval_eq h hW hδ hφ
  rcases eq_zero_or_pos ε with rfl | hε
  · -- For `ε = 0` the bound holds with every `δ ∈ (0, 1]` in place of `ε`.
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have := key (δ := min δ 1) (lt_min hδ one_pos)
      fun hA ↦ (hW hA).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    · simpa using this.trans (ENNReal.coe_le_coe.2 (min_le_left δ 1))
    · rw [NNReal.coe_zero, mul_zero, Real.sin_zero]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (mul_le_of_le_one_right Real.pi_pos.le (mod_cast min_le_right δ 1))
  · exact key hε hW

end Heart

namespace SupportProperty

variable {Λ : Type*} [AddCommGroup Λ] {v : TriangulatedK0.{w} C →+ Λ}
  {σ τ : PreStabilityCondition v} {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)} {ε : ℝ≥0}

/-- **Bayer, Lemma 2.9.** Let `σ = (Z, P)` and `τ = (W, P')` be pre-stability conditions such that
`σ` has the support property with respect to `Q`, and suppose that
`|W(x) - Z(x)| ≤ sin (πε) |Z(x)|` for every `x ∈ Λ` with `Q (1 ⊗ x) ≥ 0`. If the slicings are at
distance less than `1/2`, or have a common heart `P((c, c + 1]) = P'((c, c + 1])`, then they are at
distance at most `ε`. -/
theorem edist_slicing_le (hσ : σ.SupportProperty Q)
    (h : edist σ.slicing τ.slicing < 2⁻¹ ∨
      ∃ c : ℝ, σ.slicing.interval (Ioc c (c + 1)) = τ.slicing.interval (Ioc c (c + 1)))
    (hW : ∀ x : Λ, 0 ≤ Q ((1 : ℝ) ⊗ₜ x) → ‖τ.Z x - σ.Z x‖ ≤ Real.sin (Real.pi * ε) * ‖σ.Z x‖) :
    edist σ.slicing τ.slicing ≤ ε := by
  rcases h with h | ⟨c, h⟩
  · rcases le_total (ε : ℝ≥0∞) 2⁻¹ with hε | hε
    · refine σ.edist_slicing_le_of_edist_add_lt_one ?_ fun hA ↦ hW _ (hσ.nonneg_of_mem hA)
      exact (ENNReal.add_lt_add_of_lt_of_le (hε.trans_lt (by simp)).ne h hε).trans_eq
        ENNReal.inv_two_add_inv_two
    · exact h.le.trans hε
  · exact σ.edist_slicing_le_of_interval_eq h fun hA ↦ hW _ (hσ.nonneg_of_mem hA)

/-- **Bayer, Lemma 2.9, with strict inequalities.** Let `σ = (Z, P)` and `τ = (W, P')` be
pre-stability conditions such that `σ` has the support property with respect to `Q`, with
`ℝ ⊗[ℤ] Λ` finite-dimensional, and suppose that `|W_ℝ(x) - Z_ℝ(x)| < sin (πε) |Z_ℝ(x)|` for every
nonzero real vector `x ∈ ℝ ⊗[ℤ] Λ` with `Q x ≥ 0`, where `ε > 0`. If the slicings are at distance
less than `1/2`, or have a common heart `P((c, c + 1]) = P'((c, c + 1])`, then they are at distance
less than `ε`.

If the strict inequality holds only at the vectors of `Λ`, the distance can be equal to `ε`; see
`TauCeti.PreStabilityCondition.SupportProperty.edist_slicing_le`. -/
theorem edist_slicing_lt [FiniteDimensional ℝ (ℝ ⊗[ℤ] Λ)] (hσ : σ.SupportProperty Q)
    (hε : 0 < ε) (h : edist σ.slicing τ.slicing < 2⁻¹ ∨
      ∃ c : ℝ, σ.slicing.interval (Ioc c (c + 1)) = τ.slicing.interval (Ioc c (c + 1)))
    (hW : ∀ x : ℝ ⊗[ℤ] Λ, x ≠ 0 → 0 ≤ Q x →
      ‖τ.realCharge x - σ.realCharge x‖ < Real.sin (Real.pi * ε) * ‖σ.realCharge x‖) :
    edist σ.slicing τ.slicing < ε := by
  have hπε : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  -- By compactness the ratio is at most some `r < sin (πε)`, which is `sin (πε')` with `ε' < ε`.
  obtain ⟨r, ⟨hr₀, hrε⟩, hr⟩ : ∃ r : ℝ, (0 ≤ r ∧ Real.arcsin r < Real.pi * ε) ∧
      ∀ x, 0 ≤ Q x → ‖τ.realCharge x - σ.realCharge x‖ ≤
        Real.sin (Real.arcsin r) * ‖σ.realCharge x‖ := by
    rcases le_or_gt (Real.sin (Real.pi * ε)) 0 with hs | hs
    · -- no nonzero vector has `Q x ≥ 0`
      refine ⟨0, ⟨le_rfl, by simpa using hπε⟩, fun x hx ↦ ?_⟩
      have : x = 0 := by
        by_contra hx₀
        exact (hW x hx₀ hx).not_ge
          ((mul_nonpos_of_nonpos_of_nonneg hs (norm_nonneg _)).trans (norm_nonneg _))
      simp [this]
    obtain ⟨r, ⟨hr₀, hrs⟩, hr⟩ := Q.exists_norm_le_mul_norm_of_norm_lt
      (S := τ.realCharge - σ.realCharge) (T := σ.realCharge) hs (by simpa using hW)
    refine ⟨r, ⟨hr₀, ?_⟩, ?_⟩
    · rcases le_or_gt (Real.pi * ε) (Real.pi / 2) with hπ | hπ
      · exact (Real.arcsin_lt_iff_lt_sin' ⟨by linarith [Real.pi_pos], hπ⟩).2 hrs
      · exact (Real.arcsin_le_pi_div_two r).trans_lt hπ
    · rw [Real.sin_arcsin (by linarith) (hrs.le.trans (Real.sin_le_one _))]
      simpa using hr
  have hε' : Real.arcsin r / Real.pi < ε := by rwa [div_lt_iff₀' Real.pi_pos]
  let ε' : ℝ≥0 := ⟨Real.arcsin r / Real.pi, div_nonneg (Real.arcsin_nonneg.2 hr₀) Real.pi_pos.le⟩
  refine (hσ.edist_slicing_le (ε := ε') h fun x hx ↦ ?_).trans_lt (ENNReal.coe_lt_coe.2 hε')
  have : Real.pi * (ε' : ℝ) = Real.arcsin r := mul_div_cancel₀ _ Real.pi_ne_zero
  rw [this]
  simpa using hr _ hx

end SupportProperty

end TauCeti.PreStabilityCondition
