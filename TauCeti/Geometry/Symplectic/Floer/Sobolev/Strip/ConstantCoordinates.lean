/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.SymmetricPower.Torus
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Bigon
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.Cons
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.Rectangle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Holomorphic bigons and rectangles with constant coordinates are regular

In a Heegaard diagram of genus `g`, a Whitney disc whose domain is an empty embedded bigon or
rectangle moves one or two points of the generator, and keeps the others at intersection points
`q₁, …, qₙ` of the remaining `α`- and `β`-curves. Its holomorphic representative in the symmetric
power is the strip `z ↦ {q₁, …, qₙ} ∪ w z`, where `w` is the strip of the moving points in `Sym¹ ℂ`
or `Sym² ℂ` (Sarkar–Wang, §3). This file shows that such a strip is regular when `w` is, so that the
linearization of the Cauchy–Riemann equation is onto, with the derivative of the strip spanning its
kernel. This is the regularity which makes the disc count once in the Heegaard Floer differential.

The linearization at `w` is `∂s + i ∂t` on sections of `0 ≤ Im z ≤ 1` in elementary symmetric
coordinates, with boundary values tangent to the products of the curves. It splits along a
holomorphic corner frame, one member of which is the derivative of `w`, with a rate in `(-π, 0)` at
`∞`, while all its other rates are in `(0, π)`. We say that `w` has an *index-one frame*
(`TauCeti.StripSobolev.HasIndexOneFrame`).

A constant coordinate `q`, at which an `α`-curve with tangent line `ℝ p₀` meets a `β`-curve with
tangent line `ℝ p₁ ≠ ℝ p₀`, adds one member to the frame. Let `κ ∈ (0, π)` be the angle from the
first line to the second. The holomorphic function `z ↦ exp (κ z) p₀` takes values in `ℝ p₀` on the
line `Im z = 0` and in `ℝ p₁` on the line `Im z = 1`, and it has rate `κ ∈ (0, π)` at both ends, so
it contributes neither to the kernel nor to the cokernel. In elementary symmetric coordinates the
direction in which `q` moves is `-P_z`, where `P_z = ∏_{x ∈ w z} (X - x)`, and the directions in
which `w z` moves are multiplied by `X - q`. These are transverse as `P_z(q) ≠ 0`, uniformly in `z`
because `q` is outside the closure of the set of the points of `w z`; this is the emptiness of the
bigon or rectangle.

## Main definitions

* `TauCeti.StripSobolev.HasIndexOneFrame`: strips in `Sym ℂ m` with an index-one frame.

## Main results

In the namespace `TauCeti.StripSobolev`:

* `HasIndexOneFrame.surjective_movingCauchyRiemann`,
  `HasIndexOneFrame.exists_ker_movingCauchyRiemann_eq_span`,
  `HasIndexOneFrame.finrank_ker_movingCauchyRiemann`: the linearization at a strip with an index-one
  frame is onto, and its kernel is the line spanned by the derivative of the strip.
* `HasIndexOneFrame.append`: constant coordinates preserve index-one frames.
* `hasIndexOneFrame_cons_ofFn`: holomorphic bigons with constant coordinates in `Sym ℂ (n + 1)`.
* `hasIndexOneFrame_tanh_cons_ofFn`: the example of a lens.
* `IsHolomorphicRectangle.hasIndexOneFrame_append`: holomorphic rectangles with constant coordinates
  in `Sym ℂ (n + 2)`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, §3.
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), 1213–1236, §3.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

/-- A map `w` from a neighbourhood of the strip `0 ≤ Im z ≤ 1` to `Sym ℂ m`, holomorphic in the
elementary symmetric coordinates, **has an index-one frame** for the boundary conditions `T₀` and
`T₁`, when there is a holomorphic corner frame which spans `T₀ s` at `s` and `T₁ s` at `s + i`, one
member of which is the derivative of `w`, with rates in `(0, π)` at `-∞` and in `(-π, 0)` at `∞`,
while the other members have rates in `(0, π)` at both ends. -/
structure HasIndexOneFrame {m : ℕ} (w : ℂ → Sym ℂ m) (T₀ T₁ : ℝ → Submodule ℝ (Fin m → ℂ)) :
    Prop where
  /-- The frame. -/
  exists_frame : ∃ (ε : ℝ) (a : Fin m → ℂ → Fin m → ℂ) (α β : Fin m → ℝ) (j : Fin m),
    IsHolomorphicCornerFrame a α β ε ∧
    DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ m (w z)) (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) ∧
    EqOn (a j) (deriv fun z ↦ Sym.coeffEquiv ℂ m (w z)) (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) ∧
    (∀ i, α i ∈ Ioo 0 π) ∧ β j ∈ Ioo (-π) 0 ∧ (∀ i ≠ j, β i ∈ Ioo 0 π) ∧
    (∀ s : ℝ, Submodule.span ℝ (range fun i ↦ a i s) = T₀ s) ∧
    ∀ s : ℝ, Submodule.span ℝ (range fun i ↦ a i (s + Complex.I)) = T₁ s

namespace HasIndexOneFrame

section Regularity

variable {m : ℕ} {w : ℂ → Sym ℂ m} {T₀ T₁ : ℝ → Submodule ℝ (Fin m → ℂ)}
  (h : HasIndexOneFrame w T₀ T₁)
include h

/-- **Regularity.** The linearization `∂s + i ∂t` at a strip with an index-one frame is onto. -/
theorem surjective_movingCauchyRiemann :
    Surjective (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule (Fin m → ℂ))
      T₀ T₁) := by
  obtain ⟨ε, a, α, β, j, ha, -, -, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
  have key := ha.surjective_movingCauchyRiemann hα fun i ↦ by
    rcases eq_or_ne i j with rfl | hi
    exacts [.inl hβj, .inr (hβ i hi)]
  rwa [funext h₀, funext h₁] at key

/-- The kernel of the linearization at a strip with an index-one frame is the line spanned by the
derivative of the strip, the tangent of its translations. -/
theorem exists_ker_movingCauchyRiemann_eq_span :
    ∃ x : jetClosure 2 (movingTestSection T₀ T₁),
      (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule (Fin m → ℂ)) T₀ T₁).ker =
        ℝ ∙ x ∧
      (fun z ↦ ((x : Lp ((Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ)) 2 stripMeasure) z).1)
        =ᵐ[stripMeasure] fun z ↦
          deriv (fun t ↦ Sym.coeffEquiv ℂ m (w t)) (z.1 + z.2 * Complex.I) := by
  obtain ⟨ε, a, α, β, j, ha, -, haj, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
  have key := ha.exists_ker_movingCauchyRiemann_eq_span hα hβj hβ
  rw [funext h₀, funext h₁] at key
  obtain ⟨x, hx, hxa⟩ := key
  refine ⟨x, hx, hxa.trans ?_⟩
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  exact haj (by constructor <;> simp <;> linarith [hz.2.1, hz.2.2, ha.pos])

/-- The kernel of the linearization at a strip with an index-one frame is one-dimensional. Since the
operator is onto, its index is `1`. -/
theorem finrank_ker_movingCauchyRiemann :
    finrank ℝ (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule (Fin m → ℂ))
      T₀ T₁).ker = 1 := by
  obtain ⟨ε, a, α, β, j, ha, -, -, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
  have key := ha.finrank_ker_movingCauchyRiemann hα fun i ↦ by
    rcases eq_or_ne i j with rfl | hi
    exacts [.inl hβj, .inr (hβ i hi)]
  rw [funext h₀, funext h₁] at key
  refine key.trans (Finset.card_eq_one.2 ⟨j, ?_⟩)
  ext i
  rw [Finset.mem_filter_univ, Finset.mem_singleton]
  refine ⟨fun hi ↦ by_contra fun hij ↦ ?_, fun hi ↦ hi ▸ hβj.2⟩
  exact absurd hi (hβ i hij).1.not_gt

end Regularity

/-! ### Adjoining one constant coordinate -/

/-- Two real lines in `ℂ` differ by a rotation by an angle in `(0, π)`. -/
private theorem exists_angle {p₀ p₁ : ℂ} (hp : LinearIndependent ℝ ![p₀, p₁]) :
    ∃ κ ∈ Ioo 0 π, ∃ r : ℝ, r ≠ 0 ∧ Complex.exp (κ * Complex.I) * p₀ = r • p₁ := by
  have h₀ : p₀ ≠ 0 := by simpa using hp.ne_zero 0
  have him : (p₁ / p₀).im ≠ 0 := fun h ↦ by
    have h₁ : p₁ = ((p₁ / p₀).re : ℂ) * p₀ := by
      rw [← Complex.ext (z := (p₁ / p₀)) (w := ((p₁ / p₀).re : ℂ)) (by simp) (by simpa using h),
        div_mul_cancel₀ _ h₀]
    have h₂ := LinearIndependent.pair_iff.1 hp (p₁ / p₀).re (-1) (by
      rw [Complex.real_smul, ← h₁]; simp)
    simpa using h₂.2
  -- the sign makes the argument positive
  obtain ⟨σ, hσ, hσi⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ 0 < ((σ : ℂ) * (p₁ / p₀)).im := by
    rcases him.lt_or_gt with h | h
    · exact ⟨-1, by simp, by simpa using h⟩
    · exact ⟨1, by simp, by simpa using h⟩
  set ζ : ℂ := σ * (p₁ / p₀)
  have hζ : ζ ≠ 0 := fun h ↦ by simp [h] at hσi
  refine ⟨ζ.arg, ⟨(Complex.arg_nonneg_iff.2 hσi.le).lt_of_ne' fun h ↦ ?_,
    (Complex.arg_le_pi ζ).lt_of_ne fun h ↦ ?_⟩, ‖ζ‖⁻¹ * σ, by positivity, ?_⟩
  · exact hσi.ne' (Complex.arg_eq_zero_iff.1 h).2
  · exact hσi.ne' (Complex.arg_eq_pi_iff.1 h).2
  · have hn : (‖ζ‖ : ℂ) ≠ 0 := by simpa using hζ
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rw [Complex.real_smul]
    push_cast
    rw [← mul_right_inj' hn, ← mul_assoc, h, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    simp only [ζ]
    field_simp

/-- The value at `q` of the monic polynomial of a tuple with points at distance at least `c`
from `q`. -/
private theorem pow_le_norm_eval_toMonic {m : ℕ} {s : Sym ℂ m} {q : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ s, c ≤ ‖q - x‖) : c ^ m ≤ ‖(Sym.toMonic s : Polynomial ℂ).eval q‖ := by
  obtain ⟨x, rfl⟩ := Sym.ofFn_surjective s
  rw [Sym.toMonic_ofFn, Polynomial.eval_prod, norm_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hc)
    fun i _ ↦ h (x i) (Sym.mem_ofFn.2 ⟨i, rfl⟩)

/-- `Sym.consDeriv` is Lipschitz in the elementary symmetric coordinates. -/
private theorem norm_consDeriv_sub_le {m : ℕ} (s t : Sym ℂ m) :
    ‖Sym.consDeriv s - Sym.consDeriv t‖ ≤ ‖Sym.coeffEquiv ℂ m s - Sym.coeffEquiv ℂ m t‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
  rw [Sym.consDeriv_def, Sym.consDeriv_def]
  cases k using Fin.lastCases with
  | last => simp
  | cast i =>
    have h := norm_le_pi_norm (Sym.coeffEquiv ℂ m s - Sym.coeffEquiv ℂ m t) i
    rw [Pi.sub_apply, norm_sub_rev] at h
    simpa [-Sym.coeffEquiv_apply, neg_add_eq_sub] using h

/-- If the points of the unordered tuples `w z` stay away from `q` for `0 ≤ Im z ≤ 1`, and `w` is
Lipschitz in elementary symmetric coordinates, the value at `q` of the monic polynomial of `w z` is
bounded away from zero on a wider strip. -/
private theorem exists_strip_le_norm_eval {m : ℕ} {w : ℂ → Sym ℂ m} {q : ℂ} {ε c C : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hq : ∀ z : ℂ, z.im ∈ Icc 0 1 → ∀ x ∈ w z, c ≤ ‖q - x‖)
    (hw : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε), ∀ z' ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      ‖Sym.coeffEquiv ℂ m (w z) - Sym.coeffEquiv ℂ m (w z')‖ ≤ C * ‖z - z'‖) :
    ∃ ε' > 0, ε' ≤ ε ∧ ∃ d > 0, ∀ z ∈ Complex.im ⁻¹' Ioo (-ε') (1 + ε'),
      d ≤ ‖(Sym.toMonic (w z) : Polynomial ℂ).eval q‖ := by
  set A := ∑ k : Fin (m + 1), ‖q‖ ^ (k : ℕ)
  have _hA : 0 ≤ A := by positivity
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hw 0 (by constructor <;> simp <;> linarith) 1
      (by constructor <;> simp <;> linarith))
    simpa using h
  have hev (s t : Sym ℂ m) : ‖(Sym.toMonic s : Polynomial ℂ).eval q -
      (Sym.toMonic t : Polynomial ℂ).eval q‖ ≤
        ‖Sym.coeffEquiv ℂ m s - Sym.coeffEquiv ℂ m t‖ * A := by
    rw [← norm_neg, neg_sub, sub_eq_neg_add, ← sub_neg_eq_add, ← Sym.sum_consDeriv_mul_pow,
      ← Sym.sum_consDeriv_mul_pow, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun k _ ↦ ?_
    rw [← sub_mul, norm_mul, norm_pow]
    gcongr
    exact (norm_le_pi_norm (Sym.consDeriv s - Sym.consDeriv t) k).trans (norm_consDeriv_sub_le s t)
  have hd : 0 < c ^ m / 2 := by positivity
  refine ⟨min ε (c ^ m / 2 / (C * A + 1)), lt_min hε (by positivity), min_le_left _ _,
    c ^ m / 2, hd, fun z hz ↦ ?_⟩
  -- compare with the nearest point of the closed strip
  set z' : ℂ := ⟨z.re, max 0 (min 1 z.im)⟩
  have hz' : z'.im ∈ Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hzz : ‖z - z'‖ ≤ min ε (c ^ m / 2 / (C * A + 1)) := by
    have h : z - z' = ((z.im - max 0 (min 1 z.im) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z']
    rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs, abs_le]
    have h₀ : 0 < min ε (c ^ m / 2 / (C * A + 1)) := lt_min hε (by positivity)
    obtain ⟨h₁, h₂⟩ := hz
    rcases le_total 1 z.im with h | h <;> rcases le_total 0 z.im with h' | h' <;>
      simp only [min_eq_left h, min_eq_right h, max_eq_right h', max_eq_left h',
        max_eq_right zero_le_one] <;> constructor <;> linarith
  have hle : ‖Sym.coeffEquiv ℂ m (w z) - Sym.coeffEquiv ℂ m (w z')‖ * A ≤ c ^ m / 2 := by
    have h₁ := hw z ⟨by linarith [hz.1, min_le_left ε (c ^ m / 2 / (C * A + 1))],
      by linarith [hz.2, min_le_left ε (c ^ m / 2 / (C * A + 1))]⟩ z'
      ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
    have h₂ := hzz.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₂
    calc _ ≤ C * ‖z - z'‖ * A := by gcongr
      _ ≤ ‖z - z'‖ * (C * A + 1) := by linarith [norm_nonneg (z - z')]
      _ ≤ _ := h₂
  have h₁ := pow_le_norm_eval_toMonic hc.le (hq z' hz')
  have h₂ := (hev (w z) (w z')).trans hle
  have h₃ := norm_sub_norm_le ((Sym.toMonic (w z') : Polynomial ℂ).eval q)
    ((Sym.toMonic (w z) : Polynomial ℂ).eval q)
  rw [norm_sub_rev] at h₃
  linarith

/-- A map to `Sym ℂ m` whose derivative in elementary symmetric coordinates decays at both ends of
the strip is bounded and Lipschitz in these coordinates. -/
private theorem exists_bound_and_lipschitz {m : ℕ} {w : ℂ → Sym ℂ m} {ε α β C : ℝ} (hε : 0 < ε)
    (hα : 0 < α) (hβ : β < 0)
    (hw : DifferentiableOn ℂ (fun z ↦ Sym.coeffEquiv ℂ m (w z)) (Complex.im ⁻¹' Ioo (-ε) (1 + ε)))
    (hC : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      ‖deriv (fun z ↦ Sym.coeffEquiv ℂ m (w z)) z‖ ≤ C * rexp (cornerExponent α β z.re)) :
    (∃ B, ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε), ‖Sym.consDeriv (w z)‖ ≤ B) ∧
    ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε), ∀ z' ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      ‖Sym.coeffEquiv ℂ m (w z) - Sym.coeffEquiv ℂ m (w z')‖ ≤ C * ‖z - z'‖ := by
  have h0 : (0 : ℂ) ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε) := by constructor <;> simp <;> linarith
  have hC₀ : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0 h0)) (exp_pos _)
  obtain ⟨B, hB⟩ := exists_norm_le_of_norm_deriv_le_mul_exp_cornerExponent hα hβ hw hC
  refine ⟨⟨‖Sym.consDeriv (w 0)‖ + (B + B), fun z hz ↦ ?_⟩, fun z hz z' hz' ↦ ?_⟩
  · refine (norm_le_norm_add_norm_sub' _ (Sym.consDeriv (w 0))).trans ?_
    gcongr
    exact (norm_consDeriv_sub_le _ _).trans ((norm_sub_le _ _).trans
      (add_le_add (hB z hz) (hB 0 h0)))
  · refine ((convex_Ioo _ _).is_linear_preimage
      Complex.imCLM.toLinearMap.isLinear).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ hw.differentiableAt ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz))
      (fun z hz ↦ (hC z hz).trans (mul_le_of_le_one_right hC₀ (exp_le_one_iff.2
        (cornerExponent_nonpos hα.le hβ.le _)))) hz' hz

/-- Evaluation at `q`, on polynomials of degree at most `m` in coefficients. -/
private def evalCoeff (m : ℕ) (q : ℂ) : (Fin (m + 1) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ k : Fin (m + 1), (q ^ (k : ℕ)) • LinearMap.proj k

private theorem evalCoeff_apply {m : ℕ} (q : ℂ) (v : Fin (m + 1) → ℂ) :
    evalCoeff m q v = ∑ k, v k * q ^ (k : ℕ) := by
  simp [evalCoeff, mul_comm]

/-- The real span of a family with one more member. -/
private theorem span_range_cons {m : ℕ} {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (L : E →ₗ[ℂ] F) (f : ℂ → F) (a : Fin m → ℂ → E) (z : ℂ) :
    Submodule.span ℝ (range fun i ↦
      (Fin.cons f fun i z ↦ L (a i z) : Fin (m + 1) → ℂ → F) i z) =
      Submodule.span ℝ {f z} ⊔
        (Submodule.span ℝ (range fun i ↦ a i z)).map (L.restrictScalars ℝ) := by
  rw [Submodule.map_span, ← Submodule.span_union, Fin.range_fin_succ, ← range_comp,
    singleton_union]
  rfl

/-- **Adjoining a constant coordinate.** Let `w` have an index-one frame, and let `q` be outside the
closure of the set of the points of the `w z` for `0 ≤ Im z ≤ 1`. The strip `z ↦ q ::ₛ w z`, whose
boundary conditions allow `q` to move along two lines with independent real directions `p₀` and
`p₁`, also has an index-one frame. -/
theorem cons {m : ℕ} {w : ℂ → Sym ℂ m} {T₀ T₁ : ℝ → Submodule ℝ (Fin m → ℂ)}
    (h : HasIndexOneFrame w T₀ T₁) {q p₀ p₁ : ℂ}
    (hq : q ∉ closure {x | ∃ z : ℂ, z.im ∈ Icc 0 1 ∧ x ∈ w z})
    (hp : LinearIndependent ℝ ![p₀, p₁]) :
    HasIndexOneFrame (fun z ↦ q ::ₛ w z)
      (fun s ↦ Submodule.span ℝ {p₀ • Sym.consDeriv (w s)} ⊔
        (T₀ s).map ((Sym.consLinear q).restrictScalars ℝ))
      fun s ↦ Submodule.span ℝ {p₁ • Sym.consDeriv (w (s + Complex.I))} ⊔
        (T₁ s).map ((Sym.consLinear q).restrictScalars ℝ) := by
  obtain ⟨ε, a, α, β, j, ha, hw, haj, hα, hβj, hβ, h₀, h₁⟩ := h.exists_frame
  obtain ⟨κ, hκ, r, hr, hκr⟩ := exists_angle hp
  obtain ⟨c, hc, hcq⟩ : ∃ c > 0, ∀ z : ℂ, z.im ∈ Icc 0 1 → ∀ x ∈ w z, c ≤ ‖q - x‖ := by
    simp only [Metric.mem_closure_iff, not_forall, not_exists, not_and, not_lt] at hq
    obtain ⟨c, hc, hq⟩ := hq
    exact ⟨c, hc, fun z hz x hx ↦ (hq x ⟨z, hz, hx⟩).trans_eq (dist_eq_norm _ _)⟩
  have hd (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε)) :
      HasDerivAt (fun z ↦ Sym.coeffEquiv ℂ m (w z)) (a j z) z :=
    haj hz ▸ (hw.differentiableAt
      ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz)).hasDerivAt
  obtain ⟨_, _, C, hC⟩ := ha.exists_bounds
  obtain ⟨⟨B, hB⟩, hlip⟩ := exists_bound_and_lipschitz ha.pos (hα j).1 hβj.2 hw
    fun z hz ↦ haj hz ▸ (hC z hz).2 j
  obtain ⟨ε', hε', hle, d, hd₀, hdq⟩ := exists_strip_le_norm_eval ha.pos hc hcq hlip
  have hsub : Complex.im ⁻¹' Ioo (-ε') (1 + ε') ⊆ Complex.im ⁻¹' Ioo (-ε) (1 + ε) :=
    preimage_mono (Ioo_subset_Ioo (by linarith) (by linarith))
  have hp₀ : p₀ ≠ 0 := by simpa using hp.ne_zero 0
  have key := (ha.mono hε' hle).cons (by simp) (Sym.consLinear_injective q)
    (ℓ := evalCoeff m q) (fun v ↦ (evalCoeff_apply q _).trans (Sym.sum_consLinear_mul_pow q v))
    (n := fun z ↦ p₀ • Sym.consDeriv (w z)) ?_ ?_ ?_ κ
  · refine ⟨ε', _, _, _, j.succ, key, fun z hz ↦ ?_, fun z hz ↦ ?_, Fin.cases hκ hα, hβj,
      Fin.cases (fun _ ↦ hκ) fun i hi ↦ hβ i (by simpa using hi), fun s ↦ ?_, fun s ↦ ?_⟩
    · exact (Sym.hasDerivAt_coeffEquiv_cons_const q
        (hd z (hsub hz))).differentiableAt.differentiableWithinAt
    · exact (Sym.hasDerivAt_coeffEquiv_cons_const q (hd z (hsub hz))).deriv.symm
    · rw [span_range_cons, h₀, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.coe_smul,
        Submodule.span_singleton_smul_eq (exp_pos _).ne'.isUnit]
    · have he : Complex.exp (κ * (s + Complex.I)) * p₀ = (rexp (κ * s) * r) • p₁ := by
        rw [mul_add, Complex.exp_add, mul_assoc, hκr, mul_smul, Complex.real_smul (x := rexp _),
          Complex.ofReal_exp, Complex.ofReal_mul]
      rw [span_range_cons, h₁, smul_smul, he, smul_assoc,
        Submodule.span_singleton_smul_eq (mul_ne_zero (exp_pos _).ne' hr).isUnit]
  · refine (differentiableOn_pi.2 fun k ↦ ?_).const_smul p₀
    simp only [Sym.consDeriv_def]
    cases k using Fin.lastCases with
    | last => simp
    | cast i => simpa [-Sym.coeffEquiv_apply] using (differentiableOn_pi.1 (hw.mono hsub) i).neg
  · refine ⟨‖p₀‖ * B, fun z hz ↦ ?_⟩
    rw [norm_smul]
    gcongr
    exact hB z (hsub hz)
  · refine ⟨‖p₀‖ * d, by positivity, fun z hz ↦ ?_⟩
    rw [map_smul, evalCoeff_apply, Sym.sum_consDeriv_mul_pow, norm_smul, norm_neg]
    gcongr
    exact hdq z hz

/-! ### Adjoining several constant coordinates -/

/-- The number of points may be rewritten. -/
private theorem comp_cast {m m' : ℕ} (hm : m' = m) {w : ℂ → Sym ℂ m} {w' : ℂ → Sym ℂ m'}
    (hw : ∀ z, (w' z : Multiset ℂ) = w z) {x₀ v₀ x₁ v₁ : ℝ → Fin m → ℂ}
    (h : HasIndexOneFrame w (fun s ↦ Sym.torusTangentSpace (x₀ s) (v₀ s))
      fun s ↦ Sym.torusTangentSpace (x₁ s) (v₁ s)) :
    HasIndexOneFrame w' (fun s ↦ Sym.torusTangentSpace (x₀ s ∘ Fin.cast hm) (v₀ s ∘ Fin.cast hm))
      fun s ↦ Sym.torusTangentSpace (x₁ s ∘ Fin.cast hm) (v₁ s ∘ Fin.cast hm) := by
  subst hm
  obtain rfl : w' = w := funext fun z ↦ Sym.coe_injective (hw z)
  exact h

/-- **Adjoining constant coordinates.** Let `w` have an index-one frame for the tangent spaces of
two products of curves, and let `q₁, …, qₙ` be distinct points outside the closure of the set of the
points of the `w z` for `0 ≤ Im z ≤ 1`. If two curves with independent real directions `p₀ i` and
`p₁ i` pass through each `q i`, the strip `z ↦ {q₁, …, qₙ} ∪ w z` has an index-one frame for the
tangent spaces of the products of all the curves. -/
theorem append {n k : ℕ} {w : ℂ → Sym ℂ k} {x₀ v₀ x₁ v₁ : ℝ → Fin k → ℂ}
    (h : HasIndexOneFrame w (fun s ↦ Sym.torusTangentSpace (x₀ s) (v₀ s))
      fun s ↦ Sym.torusTangentSpace (x₁ s) (v₁ s))
    (hx₀ : ∀ s : ℝ, w s = Sym.ofFn (x₀ s)) (hx₁ : ∀ s : ℝ, w (s + Complex.I) = Sym.ofFn (x₁ s))
    {q p₀ p₁ : Fin n → ℂ} (hq : Injective q)
    (hqw : ∀ i, q i ∉ closure {x | ∃ z : ℂ, z.im ∈ Icc 0 1 ∧ x ∈ w z})
    (hp : ∀ i, LinearIndependent ℝ ![p₀ i, p₁ i]) :
    HasIndexOneFrame (fun z ↦ (Sym.ofFn q).append (w z))
      (fun s ↦ Sym.torusTangentSpace (Fin.append q (x₀ s)) (Fin.append p₀ (v₀ s)))
      fun s ↦ Sym.torusTangentSpace (Fin.append q (x₁ s)) (Fin.append p₁ (v₁ s)) := by
  induction n with
  | zero =>
    simp only [Subsingleton.elim q Fin.elim0, Subsingleton.elim p₀ Fin.elim0,
      Subsingleton.elim p₁ Fin.elim0, Fin.elim0_append]
    exact h.comp_cast (Nat.zero_add k) fun z ↦ by simp
  | succ n ih =>
    cases q using Fin.consCases with | cons q₀ q =>
    cases p₀ using Fin.consCases with | cons a₀ p₀ =>
    cases p₁ using Fin.consCases with | cons a₁ p₁ =>
    obtain ⟨hq₀, hq⟩ := Fin.cons_injective_iff.1 hq
    have h' := (ih hq (fun i ↦ hqw i.succ) fun i ↦ hp i.succ).cons (q := q₀) ?_ (hp 0)
    · simp only [hx₀, hx₁, ← Sym.ofFn_fin_append, Fin.cons_zero, ← Sym.torusTangentSpace_cons]
        at h'
      simp only [Fin.append_cons]
      exact h'.comp_cast (Nat.add_right_comm n 1 k) fun z ↦ by
        simp only [Sym.coe_append, Sym.coe_cons, Sym.ofFn_cons, Multiset.cons_add]
    · refine fun hmem ↦ ?_
      have hsub : {x | ∃ z : ℂ, z.im ∈ Icc 0 1 ∧ x ∈ (Sym.ofFn q).append (w z)} ⊆
          range q ∪ {x | ∃ z : ℂ, z.im ∈ Icc 0 1 ∧ x ∈ w z} := by
        rintro x ⟨z, hz, hx⟩
        rcases Sym.mem_append_iff.1 hx with hx | hx
        · exact .inl (Sym.mem_ofFn.1 hx)
        · exact .inr ⟨z, hz, hx⟩
      have h₁ := closure_mono hsub hmem
      rw [closure_union, (finite_range q).isClosed.closure_eq] at h₁
      exact h₁.elim hq₀ (hqw 0)

end HasIndexOneFrame

/-! ### Holomorphic bigons -/

section Bigon

variable {u : ℂ → ℂ} {ε θ₁ θ₂ c C : ℝ} {n : ℕ} {q p₀ p₁ : Fin n → ℂ}

/-- The velocities of a single curve in elementary symmetric coordinates. -/
private theorem rootDeriv_fin_one (x : Fin 1 → ℂ) (i : Fin 1) : Sym.rootDeriv x i = fun _ ↦ -1 := by
  funext k
  rw [Sym.rootDeriv_apply, Subsingleton.elim i 0, Subsingleton.elim k 0]
  simp

/-- **Holomorphic bigons with constant coordinates.** Let `u` be holomorphic on the strip
`-ε < Im z < 1 + ε`, with `|u'|` comparable there to `exp (min (θ₁ Re z) (-θ₂ Re z))`, where
`θ₁, θ₂ ∈ (0, π)`, as for a bigon with corners of these angles. Let `q₁, …, qₙ` be distinct points
outside the closure of the image of `0 ≤ Im z ≤ 1`, on each of which two curves meet with
independent real directions `p₀ i` and `p₁ i`. Then the strip `z ↦ u z ::ₛ {q₁, …, qₙ}` in
`Sym ℂ (n + 1)` has an index-one frame, for the tangent spaces of the products of the curves. -/
theorem hasIndexOneFrame_cons_ofFn (hε : 0 < ε) (hθ₁ : θ₁ ∈ Ioo 0 π) (hθ₂ : θ₂ ∈ Ioo 0 π)
    (hu : DifferentiableOn ℂ u (Complex.im ⁻¹' Ioo (-ε) (1 + ε))) (hc : 0 < c)
    (hlow : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      c * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))) ≤ ‖deriv u z‖)
    (hup : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      ‖deriv u z‖ ≤ C * rexp (min (θ₁ * z.re) (-(θ₂ * z.re))))
    (hq : Injective q) (hqu : ∀ i, q i ∉ closure (u '' {z | z.im ∈ Icc 0 1}))
    (hp : ∀ i, LinearIndependent ℝ ![p₀ i, p₁ i]) :
    HasIndexOneFrame (fun z ↦ u z ::ₛ Sym.ofFn q)
      (fun s ↦ Sym.torusTangentSpace (Fin.cons (u s) q) (Fin.cons (deriv u s) p₀))
      fun s ↦ Sym.torusTangentSpace (Fin.cons (u (s + Complex.I)) q)
        (Fin.cons (deriv u (s + Complex.I)) p₁) := by
  have hcoe (z : ℂ) : Sym.coeffEquiv ℂ 1 (Sym.ofFn fun _ ↦ u z) = fun _ ↦ -u z := by
    funext k
    rw [Sym.coeffEquiv_ofFn_apply, Subsingleton.elim k 0]
    simp
  have hderiv (z : ℂ) (hz : z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε)) :
      HasDerivAt (fun z ↦ Sym.coeffEquiv ℂ 1 (Sym.ofFn fun _ ↦ u z)) (fun _ ↦ -deriv u z) z := by
    simp only [hcoe]
    exact hasDerivAt_pi.2 fun _ ↦ (hu.differentiableAt
      ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz)).hasDerivAt.neg
  have hspan (x v : ℂ) : Submodule.span ℝ (range fun _ : Fin 1 ↦ (fun _ ↦ -v : Fin 1 → ℂ)) =
      Sym.torusTangentSpace (fun _ ↦ x) fun _ ↦ v := by
    rw [Sym.torusTangentSpace_def]
    congr 2
    funext i k
    simp [rootDeriv_fin_one]
  -- the moving point alone
  obtain ⟨c', hc', C', hb⟩ :=
    (isHolomorphicCornerFrame_deriv hε hu hc hlow hup (by linarith [hθ₁.1, hθ₂.1])).exists_bounds
  have h₁ : HasIndexOneFrame (fun z ↦ Sym.ofFn fun _ : Fin 1 ↦ u z)
      (fun s ↦ Sym.torusTangentSpace (fun _ ↦ u s) fun _ ↦ deriv u s)
      fun s ↦ Sym.torusTangentSpace (fun _ ↦ u (s + Complex.I))
        fun _ ↦ deriv u (s + Complex.I) := by
    refine ⟨ε, fun _ z _ ↦ -deriv u z, fun _ ↦ θ₁, fun _ ↦ -θ₂, 0, ⟨hε, fun _ ↦ ?_, by simp, c',
      hc', C', fun z hz ↦ ⟨fun x i ↦ ?_, fun _ ↦ ?_⟩⟩, fun z hz ↦ ?_, fun z hz ↦ ?_, fun _ ↦ hθ₁,
      ⟨neg_lt_neg hθ₂.2, neg_lt_zero.2 hθ₂.1⟩, fun i hi ↦ absurd (Subsingleton.elim i 0) hi,
      fun s ↦ hspan _ _, fun s ↦ hspan _ _⟩
    · exact differentiableOn_pi.2 fun _ ↦
        (hu.deriv (isOpen_Ioo.preimage Complex.continuous_im)).neg
    · have h := (hb z hz).1 (fun _ ↦ x i) ()
      rw [Fintype.sum_unique] at h ⊢
      rw [Subsingleton.elim i default] at h ⊢
      simpa [norm_smul, pi_norm_const] using h
    · simpa [pi_norm_const] using (hb z hz).2 ()
    · exact (hderiv z hz).differentiableAt.differentiableWithinAt
    · exact (hderiv z hz).deriv.symm
  have key := h₁.append (fun _ ↦ rfl) (fun _ ↦ rfl) hq (fun i hi ↦ hqu i ?_) hp
  · simp only [Fin.append_right_eq_snoc, Fin.snoc_eq_cons_rotate] at key
    convert key using 1
    · funext z
      rw [Sym.cons_eq_append_oneEquiv, Sym.ofFn_eq_oneEquiv]
    · funext s
      exact (Sym.torusTangentSpace_comp_perm _ _ (finRotate (n + 1))).symm
    · funext s
      exact (Sym.torusTangentSpace_comp_perm _ _ (finRotate (n + 1))).symm
  · refine closure_mono ?_ hi
    rintro x ⟨z, hz, hx⟩
    obtain ⟨-, rfl⟩ := Sym.mem_ofFn.1 hx
    exact ⟨z, hz, rfl⟩

/-- **The lens with constant coordinates.** The strip `z ↦ tanh (θ z / 2)`, for `θ ∈ (0, π)`, which
parametrizes a lens with two corners of angle `θ`, has an index-one frame after adjoining distinct
constant coordinates outside the closed lens, on each of which two curves meet with independent real
directions. -/
theorem hasIndexOneFrame_tanh_cons_ofFn {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hq : Injective q)
    (hqu : ∀ i, q i ∉ closure ((fun z ↦ Complex.tanh (θ / 2 * z)) '' {z | z.im ∈ Icc 0 1}))
    (hp : ∀ i, LinearIndependent ℝ ![p₀ i, p₁ i]) :
    HasIndexOneFrame (fun z ↦ Complex.tanh (θ / 2 * z) ::ₛ Sym.ofFn q)
      (fun s ↦ Sym.torusTangentSpace (Fin.cons (Complex.tanh (θ / 2 * s)) q)
        (Fin.cons (deriv (fun z ↦ Complex.tanh (θ / 2 * z)) s) p₀))
      fun s ↦ Sym.torusTangentSpace (Fin.cons (Complex.tanh (θ / 2 * (s + Complex.I))) q)
        (Fin.cons (deriv (fun z ↦ Complex.tanh (θ / 2 * z)) (s + Complex.I)) p₁) := by
  obtain ⟨ε, hε, c, hc, C, hu, hb⟩ := exists_bounds_deriv_tanh hθ
  exact hasIndexOneFrame_cons_ofFn hε hθ hθ hu hc (fun z hz ↦ (hb z hz).1)
    (fun z hz ↦ (hb z hz).2) hq hqu hp

end Bigon

/-! ### Holomorphic rectangles -/

/-- **Holomorphic rectangles with constant coordinates.** Let `v` be a holomorphic rectangle in
`Sym² ℂ`, whose boundary runs along the torus of the differentiable curves `a₀`, `b₀` on the line
`Im z = 0` and along the torus of the differentiable curves `a₁`, `b₁` on the line `Im z = 1`. Let
`q₁, …, qₙ` be distinct points outside the closure of the set of the points of the pairs `v z` for
`0 ≤ Im z ≤ 1`, on each of which two curves meet with independent real directions `p₀ i` and `p₁ i`.
Then the strip `z ↦ {q₁, …, qₙ} ∪ v z` in `Sym ℂ (n + 2)` has an index-one frame, for the tangent
spaces of the products of all the curves. -/
theorem IsHolomorphicRectangle.hasIndexOneFrame_append {v : ℂ → Sym ℂ 2} {ε : ℝ} {ζ : ℂ}
    (h : IsHolomorphicRectangle v ε ζ) {a₀ b₀ a₁ b₁ : ℝ → ℂ} (ha₀ : Differentiable ℝ a₀)
    (hb₀ : Differentiable ℝ b₀) (ha₁ : Differentiable ℝ a₁) (hb₁ : Differentiable ℝ b₁)
    (hv₀ : ∀ s : ℝ, v s = a₀ s ::ₛ b₀ s ::ₛ .nil)
    (hv₁ : ∀ s : ℝ, v (s + Complex.I) = a₁ s ::ₛ b₁ s ::ₛ .nil) {n : ℕ} {q p₀ p₁ : Fin n → ℂ}
    (hq : Injective q) (hqv : ∀ i, q i ∉ closure {x | ∃ z : ℂ, z.im ∈ Icc 0 1 ∧ x ∈ v z})
    (hp : ∀ i, LinearIndependent ℝ ![p₀ i, p₁ i]) :
    HasIndexOneFrame (fun z ↦ (Sym.ofFn q).append (v z))
      (fun s ↦ Sym.torusTangentSpace (Fin.append q ![a₀ s, b₀ s])
        (Fin.append p₀ ![deriv a₀ s, deriv b₀ s]))
      fun s ↦ Sym.torusTangentSpace (Fin.append q ![a₁ s, b₁ s])
        (Fin.append p₁ ![deriv a₁ s, deriv b₁ s]) := by
  obtain ⟨ε₁, a, α, β, ha, ha0, hα, hβ₀, hβ₁, h₀, h₁⟩ :=
    h.exists_isHolomorphicCornerFrame ha₀ hb₀ ha₁ hb₁ hv₀ hv₁
  have hofFn (x y : ℂ) : Sym.ofFn ![x, y] = x ::ₛ y ::ₛ .nil :=
    (Sym.ofFn_cons x ![y]).trans (congrArg _ ((Sym.ofFn_cons y ![]).trans
      (congrArg _ (Subsingleton.elim _ _))))
  have key : HasIndexOneFrame v
      (fun s ↦ Sym.torusTangentSpace ![a₀ s, b₀ s] ![deriv a₀ s, deriv b₀ s])
      fun s ↦ Sym.torusTangentSpace ![a₁ s, b₁ s] ![deriv a₁ s, deriv b₁ s] := by
    refine ⟨min ε₁ ε, a, α, β, 0, ha.mono (lt_min ha.pos h.pos) (min_le_left _ _),
      h.differentiableOn.mono (preimage_mono (Ioo_subset_Ioo ?_ ?_)), fun z _ ↦ ha0 z, hα, hβ₀,
      fun i hi ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    · linarith [min_le_right ε₁ ε]
    · linarith [min_le_right ε₁ ε]
    · rwa [Fin.eq_one_of_ne_zero i hi]
    · exact (congrFun h₀ s).trans (Sym.pairTangentSpace_eq_torusTangentSpace (ha₀ s) (hb₀ s))
    · exact (congrFun h₁ s).trans (Sym.pairTangentSpace_eq_torusTangentSpace (ha₁ s) (hb₁ s))
  exact key.append (fun s ↦ (hv₀ s).trans (hofFn _ _).symm)
    (fun s ↦ (hv₁ s).trans (hofFn _ _).symm) hq hqv hp

end TauCeti.StripSobolev
