/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Basic
public import Mathlib.Topology.ContinuousMap.Units

/-!
# The idempotent of an invertible linear loop

Let `A` be a complex Banach algebra. This file proves that an invertible loop `z ↦ a + z b` of
degree one on the unit circle, with `a` and `b` in `A`, is homotopic through invertible loops to
`z ↦ c ((1 - e) + z e)`, where `c = a + b` is the value at `z = 1` and `e` is an idempotent
(`TauCeti.exists_joined_const_mul_idempotent_loop`). This is the spectral separation step in the
proof of Bott periodicity.

After division by `c`, the loop has the form `1 + (z - 1) a`, for another element `a` of `A`. The
points `μ` at which `1 + (z - 1) μ` vanishes for some `z` on the unit circle are those of the
line `re μ = 1/2`, so the loop is invertible exactly when the spectrum of `a` does not meet this
line (`TauCeti.forall_isUnit_one_add_sub_one_smul_iff`). The idempotent is then the Riesz idempotent
of the part of the spectrum of `a` in the half-plane `1/2 < re μ`
(`TauCeti.linearLoopIdempotent`), and the homotopy is the segment from `a` to `e`: along it, the
spectrum moves on straight lines towards `1` on one side of the line and towards `0` on the
other.

The idempotent is determined by the homotopy class of the loop among linear loops. The idempotent
of `1 + (z - 1) e`, for `e` idempotent, is `e` itself (`IsIdempotentElem.linearLoopIdempotent_eq`),
the construction is natural for continuous homomorphisms of algebras
(`ContinuousAlgHom.map_linearLoopIdempotent`), and it follows, by applying it in the Banach algebra
`C(X, A)`, that it sends continuous families over a compact space to continuous families
(`TauCeti.continuous_linearLoopIdempotent`). Hence idempotents joined by a path of invertible linear
loops are joined by a path of idempotents (`TauCeti.exists_path_isIdempotentElem`).

## Main definitions

* `TauCeti.spectrumHalfPlaneClopens`: the part of the spectrum in the half-plane `1/2 < re μ`.
* `TauCeti.linearLoopIdempotent`: its Riesz idempotent.

## Main statements

* `TauCeti.forall_isUnit_one_add_sub_one_smul_iff`: the loop `1 + (z - 1) a` is invertible exactly
  when the spectrum of `a` does not meet the line `re μ = 1/2`.
* `TauCeti.isUnit_one_add_sub_one_smul_segment`: the homotopy to the loop of the idempotent.
* `TauCeti.exists_joined_const_mul_idempotent_loop`: the statement for loops `a + z b`.
* `TauCeti.continuous_linearLoopIdempotent`, `TauCeti.exists_path_isIdempotentElem`: continuity,
  and uniqueness of the idempotent up to a path.
-/

public section

noncomputable section

open Set TopologicalSpace Complex
open scoped unitInterval

namespace TauCeti

/-! ## Linear loops and the line `re μ = 1/2` -/

/-- The complex number `1 + (z - 1) μ` vanishes for some `z` on the unit circle exactly when `μ`
lies on the line `re μ = 1/2`. -/
theorem forall_one_add_sub_one_mul_ne_zero_iff {μ : ℂ} :
    (∀ z : ℂ, ‖z‖ = 1 → 1 + (z - 1) * μ ≠ 0) ↔ μ.re ≠ 1 / 2 := by
  -- the line is the set of points equidistant from `0` and `1`
  have hline : ‖μ - 1‖ = ‖μ‖ ↔ μ.re = 1 / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]
    constructor <;> intro h <;> linarith
  rw [Ne, ← hline]
  refine ⟨fun h hμ ↦ ?_, fun h z hz h0 ↦ h ?_⟩
  · have hμ0 : μ ≠ 0 := by
      rintro rfl
      simp at hμ
    refine h ((μ - 1) / μ) (by rw [norm_div, hμ, div_self (norm_ne_zero_iff.2 hμ0)]) ?_
    field_simp
    ring
  · rw [show μ - 1 = z * μ by linear_combination -h0, norm_mul, hz, one_mul]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The linear loop `1 + (z - 1) a` is invertible at every point `z` of the unit circle exactly when
the spectrum of `a` does not meet the line `re μ = 1/2`. -/
theorem forall_isUnit_one_add_sub_one_smul_iff {a : A} :
    (∀ z : ℂ, ‖z‖ = 1 → IsUnit (1 + (z - 1) • a)) ↔ ∀ μ ∈ spectrum ℂ a, μ.re ≠ 1 / 2 := by
  -- for `z ≠ 1` the value is a multiple of `μ - a` with `1 + (z - 1) μ = 0`
  have key {z μ : ℂ} (h0 : 1 + (z - 1) * μ = 0) :
      IsUnit (1 + (z - 1) • a) ↔ μ ∉ spectrum ℂ a := by
    have hz : 1 - z ≠ 0 := fun h ↦ by simp [show z - 1 = 0 by linear_combination -h] at h0
    have h1 : 1 + (z - 1) • a = Units.mk0 _ hz • (algebraMap ℂ A μ - a) := by
      rw [Units.smul_mk0, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul,
        show (1 - z) * μ = 1 by linear_combination -h0, one_smul, ← neg_sub z 1, neg_smul,
        sub_neg_eq_add]
    rw [h1, isUnit_smul_iff, spectrum.notMem_iff]
  refine ⟨fun h μ hμ ↦ forall_one_add_sub_one_mul_ne_zero_iff.1 fun z hz h0 ↦
    (key h0).1 (h z hz) hμ, fun h z hz ↦ ?_⟩
  rcases eq_or_ne z 1 with rfl | hz1
  · simp
  have h0 : 1 + (z - 1) * (1 - z)⁻¹ = 0 := by
    rw [← neg_sub 1 z, neg_mul, mul_inv_cancel₀ (sub_ne_zero.2 hz1.symm), add_neg_cancel]
  exact (key h0).2 fun hμ ↦ forall_one_add_sub_one_mul_ne_zero_iff.2 (h _ hμ) z hz h0

/-! ## The idempotent -/

open Classical in
/-- The part of the spectrum of `a` in the half-plane `1/2 < re μ`, as a clopen subset of the
spectrum when the spectrum does not meet the line `re μ = 1/2`
(`TauCeti.mem_spectrumHalfPlaneClopens`), and `⊥` otherwise. -/
def spectrumHalfPlaneClopens (a : A) : Clopens (spectrum ℂ a) :=
  if h : ∀ μ ∈ spectrum ℂ a, μ.re ≠ 1 / 2 then
    ⟨{x : spectrum ℂ a | 1 / 2 < (x : ℂ).re}, by
      constructor
      · rw [show {x : spectrum ℂ a | 1 / 2 < (x : ℂ).re} = {x : spectrum ℂ a | 1 / 2 ≤ (x : ℂ).re}
          from Set.ext fun x ↦ ⟨fun hx ↦ le_of_lt (mem_ofPred.1 hx),
            fun hx ↦ lt_of_le_of_ne (mem_ofPred.1 hx) (h x x.property).symm⟩]
        exact isClosed_le continuous_const (by fun_prop)
      · exact isOpen_lt continuous_const (by fun_prop)⟩
  else ⊥

theorem mem_spectrumHalfPlaneClopens {a : A} (h : ∀ μ ∈ spectrum ℂ a, μ.re ≠ 1 / 2)
    {x : spectrum ℂ a} : x ∈ spectrumHalfPlaneClopens a ↔ 1 / 2 < (x : ℂ).re := by
  rw [spectrumHalfPlaneClopens, dite_eq_left h]
  rfl

variable [CompleteSpace A]

/-- The **idempotent of the linear loop** `1 + (z - 1) a`: the Riesz idempotent of the part of the
spectrum of `a` in the half-plane `1/2 < re μ`. It is meaningful when the loop is invertible, that
is, when the spectrum of `a` does not meet the line `re μ = 1/2`
(`TauCeti.forall_isUnit_one_add_sub_one_smul_iff`), and is `0` otherwise. -/
def linearLoopIdempotent (a : A) : A :=
  rieszIdempotent a (spectrumHalfPlaneClopens a)

theorem linearLoopIdempotent_def (a : A) :
    linearLoopIdempotent a = rieszIdempotent a (spectrumHalfPlaneClopens a) :=
  (rfl)

theorem isIdempotentElem_linearLoopIdempotent (a : A) :
    IsIdempotentElem (linearLoopIdempotent a) :=
  isIdempotentElem_rieszIdempotent a _

/-- Every element commuting with `a` commutes with the idempotent of `1 + (z - 1) a`. -/
theorem _root_.Commute.linearLoopIdempotent_right {a b : A} (h : Commute b a) :
    Commute b (linearLoopIdempotent a) :=
  h.rieszIdempotent_right _

/-- **Spectral separation**: if the linear loop `1 + (z - 1) a` is invertible, then so are all
linear loops `1 + (z - 1) ((1 - t) a + t e)`, for `0 ≤ t ≤ 1`, on the segment from `a` to its
idempotent `e`. At `t = 1` this is the loop `(1 - e) + z e`. -/
theorem isUnit_one_add_sub_one_smul_segment {a : A}
    (h : ∀ μ ∈ spectrum ℂ a, μ.re ≠ 1 / 2) {t : ℝ} (ht : t ∈ I) {z : ℂ} (hz : ‖z‖ = 1) :
    IsUnit (1 + (z - 1) • ((1 - t) • a + t • linearLoopIdempotent a)) := by
  have hcalc : 1 + (z - 1) • ((1 - t) • a + t • linearLoopIdempotent a) =
      holomorphicCalculus a (1 + (z - 1) • (((1 - t : ℝ) : ℂ) •
        holomorphicGerms.ofFun id analyticOnNhd_id +
          (t : ℂ) • holomorphicGerms.indicator (spectrumHalfPlaneClopens a))) := by
    rw [map_add, map_one, map_smul, map_add, map_smul, map_smul, holomorphicCalculus_id,
      ← rieszIdempotent_def, ← linearLoopIdempotent_def, Complex.coe_smul, Complex.coe_smul]
  rw [hcalc, isUnit_holomorphicCalculus_iff]
  intro x hx
  rw [map_add, map_one, map_smul, map_add, map_smul, map_smul, holomorphicGerms.eval_ofFun,
    smul_eq_mul]
  refine forall_one_add_sub_one_mul_ne_zero_iff.2 ?_ z hz
  -- the point `(1 - t) x + t` or `(1 - t) x` lies on the same side of the line as `x`
  obtain ⟨ht0, ht1⟩ := ht
  by_cases hxK : (⟨x, hx⟩ : spectrum ℂ a) ∈ spectrumHalfPlaneClopens a
  · have hx2 : 1 / 2 < x.re := (mem_spectrumHalfPlaneClopens h).1 hxK
    rw [holomorphicGerms.eval_indicator_of_mem hxK]
    simp only [id, smul_eq_mul, mul_one, add_re, re_ofReal_mul, ofReal_re]
    rcases ht0.eq_or_lt with rfl | ht0
    · linarith
    · nlinarith
  · have hx2 : x.re < 1 / 2 :=
      lt_of_le_of_ne (not_lt.1 fun h' ↦ hxK ((mem_spectrumHalfPlaneClopens h).2 h')) (h x hx)
    rw [holomorphicGerms.eval_indicator_of_notMem hxK]
    simp only [id, smul_eq_mul, mul_zero, add_zero, re_ofReal_mul]
    rcases ht0.eq_or_lt with rfl | ht0
    · linarith
    · nlinarith

omit [CompleteSpace A] in
/-- The linear loop of an idempotent is invertible: the spectrum of an idempotent does not meet the
line `re μ = 1/2`. -/
theorem _root_.IsIdempotentElem.re_ne_half_of_mem_spectrum {e : A} (he : IsIdempotentElem e) :
    ∀ μ ∈ spectrum ℂ e, μ.re ≠ 1 / 2 := by
  intro μ hμ
  rcases he.spectrum_subset ℂ hμ with rfl | rfl <;> norm_num

/-- The idempotent of the linear loop `(1 - e) + z e` of an idempotent `e` is `e`. -/
theorem _root_.IsIdempotentElem.linearLoopIdempotent_eq {e : A} (he : IsIdempotentElem e) :
    linearLoopIdempotent e = e := by
  set p := linearLoopIdempotent e with hp
  have hpp : p * p = p := isIdempotentElem_linearLoopIdempotent e
  have hee : e * e = e := he
  have hpe : e * p = p * e := (Commute.refl e).linearLoopIdempotent_right
  -- The difference `p - e` has spectrum in `{0}`, and it is equal to its cube.
  have hcalc : 1 - (p - e) * (p - e) = holomorphicCalculus e
      (1 - (holomorphicGerms.indicator (spectrumHalfPlaneClopens e) -
        holomorphicGerms.ofFun id analyticOnNhd_id) *
        (holomorphicGerms.indicator (spectrumHalfPlaneClopens e) -
          holomorphicGerms.ofFun id analyticOnNhd_id)) := by
    simp [hp, linearLoopIdempotent_def, rieszIdempotent_def]
  have hunit : IsUnit (1 - (p - e) * (p - e)) := by
    rw [hcalc, isUnit_holomorphicCalculus_iff]
    intro x hx
    have hval : holomorphicGerms.eval x hx
        (holomorphicGerms.indicator (spectrumHalfPlaneClopens e)) = x := by
      have hmem := mem_spectrumHalfPlaneClopens he.re_ne_half_of_mem_spectrum (x := ⟨x, hx⟩)
      rcases he.spectrum_subset ℂ hx with rfl | rfl
      · exact holomorphicGerms.eval_indicator_of_notMem (by rw [hmem]; norm_num)
      · exact holomorphicGerms.eval_indicator_of_mem (by rw [hmem]; norm_num)
    simp [hval]
  have hcube : (p - e) * (1 - (p - e) * (p - e)) = 0 := by
    have h2 : p * e * e = p * e := by rw [mul_assoc, hee]
    have h4 : (p - e) * (p - e) = p - p * e - p * e + e := by
      rw [sub_mul, mul_sub, mul_sub, hpp, hee, hpe]
      abel
    rw [h4]
    simp only [mul_sub, mul_add, sub_mul, mul_one, ← mul_assoc, hpp, hee, hpe, h2]
    abel
  exact sub_eq_zero.1 (hunit.mul_left_eq_zero.1 hcube)

/-- The idempotent of a linear loop is natural for continuous homomorphisms of Banach algebras. -/
theorem _root_.ContinuousAlgHom.map_linearLoopIdempotent {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (φ : A →A[ℂ] B) {a : A}
    (h : ∀ μ ∈ spectrum ℂ a, μ.re ≠ 1 / 2) :
    φ (linearLoopIdempotent a) = linearLoopIdempotent (φ a) := by
  have hσ : spectrum ℂ (φ a) ⊆ spectrum ℂ a := AlgHom.spectrum_apply_subset φ a
  rw [linearLoopIdempotent_def, linearLoopIdempotent_def, rieszIdempotent_def, rieszIdempotent_def,
    φ.map_holomorphicCalculus]
  congr 1
  refine holomorphicGerms.eq_indicator_of_isIdempotentElem
    ((holomorphicGerms.isIdempotentElem_indicator _).map _) fun x hx ↦ ?_
  rw [holomorphicGerms.eval_restrict, holomorphicGerms.eval_indicator_eq_one_iff,
    mem_spectrumHalfPlaneClopens h, mem_spectrumHalfPlaneClopens fun μ hμ ↦ h μ (hσ hμ)]

/-- **Continuity of the idempotent of a linear loop** in families over a compact space. -/
theorem continuous_linearLoopIdempotent {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → A} (hf : Continuous f) (h : ∀ x, ∀ μ ∈ spectrum ℂ (f x), μ.re ≠ 1 / 2) :
    Continuous fun x ↦ linearLoopIdempotent (f x) := by
  -- Apply the construction in the Banach algebra `C(X, A)` and evaluate at the points of `X`.
  let F : C(X, A) := ⟨f, hf⟩
  have hF : ∀ μ ∈ spectrum ℂ F, μ.re ≠ 1 / 2 :=
    forall_isUnit_one_add_sub_one_smul_iff.1 fun z hz ↦
      (ContinuousMap.isUnit_iff_forall_isUnit _).2 fun x ↦ by
        simpa [F] using forall_isUnit_one_add_sub_one_smul_iff.2 (h x) z hz
  let ev (x : X) : C(X, A) →A[ℂ] A :=
    ⟨AlgHom.ofLinearMap (ContinuousMap.evalCLM ℂ x).toLinearMap rfl fun _ _ ↦ rfl,
      (ContinuousMap.evalCLM ℂ x).continuous⟩
  have heval (x : X) : linearLoopIdempotent (f x) = linearLoopIdempotent F x :=
    ((ev x).map_linearLoopIdempotent hF).symm
  simpa only [heval] using (linearLoopIdempotent F).continuous

/-- **Uniqueness of the idempotent up to a path**: if the loops `(1 - e) + z e` and `(1 - f) + z f`
of two idempotents are joined by a path of invertible linear loops `1 + (z - 1) (γ t)`, then `e` and
`f` are joined by a path of idempotents. -/
theorem exists_path_isIdempotentElem {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (γ : Path e f) (hγ : ∀ t, ∀ z : ℂ, ‖z‖ = 1 → IsUnit (1 + (z - 1) • γ t)) :
    ∃ δ : Path e f, ∀ t, IsIdempotentElem (δ t) :=
  ⟨⟨⟨fun t ↦ linearLoopIdempotent (γ t), continuous_linearLoopIdempotent γ.continuous fun t ↦
      forall_isUnit_one_add_sub_one_smul_iff.1 (hγ t)⟩,
    by simp [he.linearLoopIdempotent_eq], by simp [hf.linearLoopIdempotent_eq]⟩,
    fun _ ↦ isIdempotentElem_linearLoopIdempotent _⟩

/-! ## Loops on the circle -/

/-- **Invertible linear loops are homotopic to loops of idempotents**: let `u = a + z b`, with
`z = fourier 1`, be an invertible loop of degree one in the complex Banach algebra `A`. Then
`c = a + b` is invertible, and for some idempotent `e` the loop `u` is joined to the loop
`c ((1 - e) + z e)` by a path of invertible loops. -/
theorem exists_joined_const_mul_idempotent_loop {T : ℝ} [Fact (0 < T)] {a b : A}
    (u : C(AddCircle T, A)ˣ)
    (hu : ∀ x, (u : C(AddCircle T, A)) x = a + AddCircle.fourier 1 x • b) :
    ∃ (c : Aˣ) (e : A) (v : C(AddCircle T, A)ˣ), (c : A) = a + b ∧ IsIdempotentElem e ∧
      (∀ x, (v : C(AddCircle T, A)) x = c * ((1 - e) + AddCircle.fourier 1 x • e)) ∧
      Joined u v := by
  have hunit (x : AddCircle T) : IsUnit (a + AddCircle.fourier 1 x • b) := by
    rw [← hu]
    exact (ContinuousMap.isUnit_iff_forall_isUnit _).1 u.isUnit x
  obtain ⟨c, hc⟩ : IsUnit (a + b) := by simpa using hunit 0
  set y : A := ↑c⁻¹ * b with hy
  have hcy : (c : A) * y = b := by rw [hy, Units.mul_inv_cancel_left]
  have hlin (z : ℂ) : a + z • b = c * (1 + (z - 1) • y) := by
    rw [mul_add, mul_one, mul_smul_comm, hcy, hc, sub_smul, one_smul]
    abel
  have hgap : ∀ μ ∈ spectrum ℂ y, μ.re ≠ 1 / 2 :=
    forall_isUnit_one_add_sub_one_smul_iff.1 fun z hz ↦ by
      obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (Fact.out : 0 < T).ne').surjective
        ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
      have hx1 : AddCircle.fourier 1 x = z := by
        rw [AddCircle.fourier_one, ← AddCircle.homeomorphCircle_apply (Fact.out : 0 < T).ne', hx]
      have := hunit x
      rwa [hx1, hlin, Units.isUnit_units_mul] at this
  let g : C(AddCircle T, A) := (AddCircle.fourier 1 - 1 : C(AddCircle T, ℂ)) • 1
  let w : C(I, C(AddCircle T, A)) :=
    ⟨fun t ↦ ContinuousMap.const _ (c : A) * (1 + g *
      ContinuousMap.const _ ((1 - (t : ℝ)) • y + (t : ℝ) • linearLoopIdempotent y)), by
      have : Continuous fun t : I ↦ ContinuousMap.const (AddCircle T)
          ((1 - (t : ℝ)) • y + (t : ℝ) • linearLoopIdempotent y) :=
        ContinuousMap.continuous_const'.comp (by fun_prop)
      fun_prop⟩
  have hwx (t : I) (x : AddCircle T) : w t x = c * (1 + (AddCircle.fourier 1 x - 1) •
      ((1 - (t : ℝ)) • y + (t : ℝ) • linearLoopIdempotent y)) := by
    simp [w, g]
  have hw (t : I) : IsUnit (w t) := (ContinuousMap.isUnit_iff_forall_isUnit _).2 fun x ↦ by
    rw [hwx]
    exact c.isUnit.mul (isUnit_one_add_sub_one_smul_segment hgap t.property
      (by simp [AddCircle.fourier_apply]))
  let W : C(I, C(AddCircle T, A)ˣ) := ContinuousMap.unitsOfForallIsUnit hw
  refine ⟨c, linearLoopIdempotent y, W 1, hc, isIdempotentElem_linearLoopIdempotent y,
    fun x ↦ ?_, ⟨⟨W, Units.ext (ContinuousMap.ext fun x ↦ ?_), rfl⟩⟩⟩
  · change w 1 x = _
    rw [hwx]
    simp only [Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, sub_smul]
    congr 1
    abel
  · change w 0 x = _
    rw [hwx, hu, hlin]
    simp

end TauCeti
