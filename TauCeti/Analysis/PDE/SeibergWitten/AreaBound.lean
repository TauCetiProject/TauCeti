/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.L2Bounds
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Energy
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.KahlerIdentity
import TauCeti.Analysis.PDE.SeibergWitten.ChernIdentity
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Measure
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# The energy of a large-parameter solution is bounded by the area of its label

On a closed symplectic four-manifold `X` with compatible metric, Taubes perturbs the Seiberg–Witten
equations of the canonical `Spinᶜ` structure twisted by a Hermitian line `E` by a large multiple
`r` of the symplectic form `ω`. A solution has a normalized spinor `χ = α u₀ + β` and a connection
`a` on `E`, with real curvature `F = i F_a`. This file proves that for `r` large the energy of the
solution is controlled by the area `A = ⟨[F], [ω]⟩ = 2π ⟨c₁(E) ∪ [ω], [X]⟩` of the label:

* `∫ |∇_a α|² + (r / 2) ∫ (1 - |α|²)² ≤ 2 A`;
* `∫ |∇β|² + (r / 8) ∫ |β|² ≤ (8 c² / r) A`;
* `r ∫ |1 - |α|² - |β|²| ≤ 4 A + 2 K Vol(X)`.

These are Taubes's coarse `L²` and `L¹` bounds with the dependence on the label made explicit. The
constants `c` and `K` and the size of `r` depend on the geometry only. In particular
`‖∇_a α‖₂` is bounded, and `‖∇β‖₂`, `√r ‖β‖₂`, and so `‖∂bar_a α‖₂`, are `O(r^(-1/2))`. For
`A ≤ 0` the first two bounds say that the solution is the vacuum, which is Taubes's rigidity theorem
(`TauCeti.Analysis.PDE.SeibergWitten.VacuumRigidity`).
The energy bounds of `TauCeti.Analysis.PDE.SeibergWitten.EnergyBound` allow an error term linear in
`|β| |α|`, and so have constants that do not vanish with the area.

The inputs are the following, with `s = |α|²`, `t = |β|²` and all norms of derivatives taken in
the Hilbert–Schmidt sense.

* **The `ω`-component of the curvature equation** without forcing,
  `⟨ω, F⟩ / 2 = (r / 8) (1 - s + t)` (the case `η = 0` of
  `TauCeti.SeibergWitten.inner_div_two_eq_of_add_hodgeStar_eq`). Integrated, `∫ ⟨ω, F⟩ vol` is
  the Poincaré pairing `⟨[F], [ω]⟩`
  (`TauCeti.SmoothForm.integral_inner_eq_poincarePairing`), so
  `(r / 4) ∫ (1 - s + t) = A`.
* **The Kähler identity** for a section of a Hermitian line on an almost Kähler manifold,
  `∫ |∇_a α|² = 2 ∫ |∂bar_a α|² + ∫ ⟨ω, F⟩ |α|²`. It follows from `|∇_a α|² = |∂_a α|² +
  |∂bar_a α|²` and from `|∂_a α|² - |∂bar_a α|² - ⟨ω, F⟩ |α|² = ⟨ω, dλ⟩` with
  `λ = Im ⟨α, ∇_a α⟩`, whose integral vanishes because `ω` is closed and self-dual, hence
  coclosed. Only the inequality `≤` is used.
* **The Dirac equation.** Since `D_{A₀} u₀ = 0`
  (`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`), the Dirac equation
  bounds `∂bar_a α` by `c (|∇β| + |β|)`; integrated, this is
  `TauCeti.integral_norm_sq_le_two_mul_sq_mul_add`.
* **The projected Weitzenböck inequality for `β`**,
  `-Δ|β|² / 2 + |∇β|² + (r / 4) (s + t + 1) t ≤ c |β| (|∇_a α| + |β|)`. With Taubes's
  perturbation the error of the `β` equation has no term in `α` alone, since the canonical pair
  solves the equations; this is the form of
  `TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_mul_integral_norm_sq`.
* **The coarse bound** `s ≤ 1 + K / r` (`TauCeti.SeibergWitten.norm_sq_le_one_add_mul_div`).

**The argument.** Write `T = ∫ |∇_a α|²`, `P = ∫ |∇β|²`, `Q = ∫ t` and `S = ∫ (1 - s)²`. The `β`
inequality gives `P + (r / 8) Q ≤ (4 c² / r) T`, and the Dirac bound `∫ |∂bar_a α|² ≤ 2 c² (P + Q)`.
Pointwise `(1 - s + t) s = (1 - s + t) - (1 - s)² + t (s - 1)`, so with `s - 1 ≤ K / r` the Kähler
identity gives `T + (r / 4) S ≤ 4 c² (P + Q) + (K / 4) Q + A`. Every term but `A` on the right is
quadratic in `β`, and the `β` bound makes their sum at most `T / 2` once `2 c² (16 c² + K) ≤ r`. The
point is that no term linear in `β`, and no constant other than `A`, survives. The `L¹` bound is
the case `η = 0` of `TauCeti.SeibergWitten.mul_integral_abs_one_sub_sub_le`.

## Main results

* `TauCeti.SeibergWitten.integral_norm_sq_add_le_of_integral_one_sub_add_le`: on a finite measure
  space, the inputs above give the two energy bounds, for any `A ≥ (r / 4) ∫ (1 - s + t)`.
* `TauCeti.SeibergWitten.norm_eq_zero_and_norm_eq_one_of_integral_norm_sq_add_nonpos`: if the two
  energies are at most zero, then `|∇_a α| = 0`, `|∇β| = 0`, `|β| = 0` and `|α| = 1` everywhere.
* `TauCeti.SeibergWitten.integral_norm_sq_add_le_of_poincarePairing_le`: the three bounds on a
  closed oriented Riemannian four-manifold, for any `A ≥ ⟨[F], [ω]⟩`.
* `TauCeti.SeibergWitten.`
  `integral_innerCovariantDerivative_add_le_of_poincarePairing_kahlerTwoForm_le`: the three bounds
  for a smooth section `α` of a Hermitian line `(V, J, ∇)` with real curvature `F = i F_∇` over a
  closed almost Kähler four-manifold.
* `TauCeti.SeibergWitten.`
  `cov_eq_zero_and_norm_eq_one_of_integral_innerCovariantDerivative_add_nonpos`: if the two energies
  are at most zero and `α` is a smooth section of a Riemannian bundle, then `α` is parallel of unit
  length.
* `TauCeti.SeibergWitten.eq_zero_and_norm_eq_one_of_integral_innerCovariantDerivative_add_nonpos`: a
  pair `(α, β)` of smooth sections whose energies are at most zero is the vacuum.

The Dirac bound and the Weitzenböck inequality enter as hypotheses. The Weitzenböck inequality is
derived from the projected equation in
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.Label`, where the Dirac bound is still
a hypothesis. For the twists `s_ω ⊗ E`, the Dirac bound is proved in
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Twist`, and all the hypotheses are verified in
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Twist.AreaBound`. Only the pointwise norms of
`β` and `∇β` enter, so these are sections of arbitrary families of seminormed groups.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822, Section 2.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open MeasureTheory
open scoped Manifold

namespace TauCeti.SeibergWitten

variable {c r K 𝒜 : ℝ}

section MeasureSpace

variable {X : Type*} {A B F₁ F₂ F₃ : X → Type*} [MeasurableSpace X] {μ : Measure X}
  [∀ x, SeminormedAddCommGroup (A x)] [∀ x, SeminormedAddCommGroup (B x)]
  [∀ x, SeminormedAddCommGroup (F₁ x)] [∀ x, SeminormedAddCommGroup (F₂ x)]
  [∀ x, SeminormedAddCommGroup (F₃ x)]
  {α : (x : X) → A x} {β : (x : X) → B x} {Dα : (x : X) → F₁ x} {Dβ : (x : X) → F₂ x}
  {Dbar : (x : X) → F₃ x}

/-- If `|α|²` is integrable and essentially bounded above, then `(1 - |α|²)²` is integrable. -/
private theorem integrable_one_sub_norm_sq_sq [IsFiniteMeasure μ] {C : ℝ}
    (hα : Integrable (fun x ↦ ‖α x‖ ^ 2) μ) (hαC : ∀ᵐ x ∂μ, ‖α x‖ ^ 2 ≤ C) :
    Integrable (fun x ↦ (1 - ‖α x‖ ^ 2) ^ 2) μ := by
  have hαα : Integrable (fun x ↦ ‖α x‖ ^ 2 * ‖α x‖ ^ 2) μ :=
    hα.bdd_mul hα.aestronglyMeasurable <| by
      filter_upwards [hαC] with x hx
      rwa [Real.norm_of_nonneg (by positivity)]
  refine (((integrable_const (1 : ℝ)).sub (hα.const_mul 2)).add hαα).congr
    (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- The potential term of the Kähler identity: if `s ≤ 1 + K / r` almost everywhere, then
`∫ (1 - s + t) s ≤ -∫ (1 - s)² + (K / r) ∫ t + ∫ (1 - s + t)` for `s = |α|²` and `t = |β|²`,
since `(1 - s + t) s = (1 - s + t) - (1 - s)² + t (s - 1)`. -/
private theorem integral_one_sub_add_mul_le (hα : Integrable (fun x ↦ ‖α x‖ ^ 2) μ)
    (hβ : Integrable (fun x ↦ ‖β x‖ ^ 2) μ) (hαK : ∀ᵐ x ∂μ, ‖α x‖ ^ 2 ≤ 1 + K / r)
    [IsFiniteMeasure μ] :
    ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) * ‖α x‖ ^ 2 ∂μ ≤
      -∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂μ + K / r * ∫ x, ‖β x‖ ^ 2 ∂μ +
        ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ∂μ := by
  have h1 : Integrable (fun x ↦ 1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) μ :=
    ((integrable_const 1).sub hα).add hβ
  -- `|α|²` is essentially bounded, so its product with `1 - |α|² + |β|²` is integrable.
  have hL : Integrable (fun x ↦ (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) * ‖α x‖ ^ 2) μ :=
    h1.mul_bdd (c := 1 + K / r) hα.aestronglyMeasurable <| by
      filter_upwards [hαK] with x hx
      rwa [Real.norm_of_nonneg (by positivity)]
  have hS' : Integrable (fun x ↦ -(1 - ‖α x‖ ^ 2) ^ 2) μ :=
    (integrable_one_sub_norm_sq_sq hα hαK).neg
  have hβ' : Integrable (fun x ↦ K / r * ‖β x‖ ^ 2) μ := hβ.const_mul _
  have hR : Integrable (fun x ↦ -(1 - ‖α x‖ ^ 2) ^ 2 + K / r * ‖β x‖ ^ 2) μ := hS'.add hβ'
  have h := integral_mono_ae hL (hR.add h1) <| by
    filter_upwards [hαK] with x hx
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left (show ‖α x‖ ^ 2 - 1 ≤ K / r by linarith)
      (sq_nonneg ‖β x‖)]
  rwa [integral_add' hR h1, integral_add hS' hβ', integral_neg, integral_const_mul] at h

/-- **The energy of a large-parameter solution, on a measure space.** Let `μ` be a finite
measure, and let `α`, `β`, `Dα`, `Dβ`, `Dbar` be sections of families of seminormed groups,
standing for the components `α`, `β` of a normalized spinor and for `∇_a α`, `∇β`, `∂bar_a α`, with
`|α|²`, `|β|²`, `|∇_a α|²` and `|∇β|²` integrable. Let `g` be an integrable function of integral
zero, standing for `Δ|β|²`. Suppose that `8 ≤ r`, `16 c ≤ r`, `0 ≤ K` and
`2 c² (16 c² + K) ≤ r`, and that

* `|α|² ≤ 1 + K / r` almost everywhere;
* `-g / 2 + |∇β|² + (r / 4) (|α|² + |β|² + 1) |β|² ≤ c |β| (|∇_a α| + |β|)` almost everywhere;
* `|∂bar_a α| ≤ c (|∇β| + |β|)` almost everywhere;
* `∫ |∇_a α|² ≤ 2 ∫ |∂bar_a α|² + (r / 4) ∫ (1 - |α|² + |β|²) |α|²`;
* `(r / 4) ∫ (1 - |α|² + |β|²) ≤ A`.

Then

* `∫ |∇_a α|² + (r / 2) ∫ (1 - |α|²)² ≤ 2 A`;
* `∫ |∇β|² + (r / 8) ∫ |β|² ≤ (8 c² / r) A`.

With `⟨ω, F⟩ = (r / 4) (1 - |α|² + |β|²)`, the last two hypotheses are the Kähler identity and the
bound `⟨[F], [ω]⟩ ≤ A` on the Poincaré pairing. -/
theorem integral_norm_sq_add_le_of_integral_one_sub_add_le [IsFiniteMeasure μ]
    {g : X → ℝ} (hr8 : 8 ≤ r) (hcr : 16 * c ≤ r) (hK : 0 ≤ K)
    (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K) ≤ r) (hg : Integrable g μ) (hg0 : ∫ x, g x ∂μ = 0)
    (hα : Integrable (fun x ↦ ‖α x‖ ^ 2) μ) (hβ : Integrable (fun x ↦ ‖β x‖ ^ 2) μ)
    (hDα : Integrable (fun x ↦ ‖Dα x‖ ^ 2) μ) (hDβ : Integrable (fun x ↦ ‖Dβ x‖ ^ 2) μ)
    (hαK : ∀ᵐ x ∂μ, ‖α x‖ ^ 2 ≤ 1 + K / r)
    (hW : ∀ᵐ x ∂μ, -g x / 2 + ‖Dβ x‖ ^ 2 + r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤
      c * ‖β x‖ * (‖Dα x‖ + ‖β x‖))
    (hdirac : ∀ᵐ x ∂μ, ‖Dbar x‖ ≤ c * (‖Dβ x‖ + ‖β x‖))
    (hkahler : ∫ x, ‖Dα x‖ ^ 2 ∂μ ≤ 2 * ∫ x, ‖Dbar x‖ ^ 2 ∂μ +
      r / 4 * ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) * ‖α x‖ ^ 2 ∂μ)
    (hchern : r / 4 * ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ∂μ ≤ 𝒜) :
    ∫ x, ‖Dα x‖ ^ 2 ∂μ + r / 2 * ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂μ ≤ 2 * 𝒜 ∧
      ∫ x, ‖Dβ x‖ ^ 2 ∂μ + r / 8 * ∫ x, ‖β x‖ ^ 2 ∂μ ≤ 8 * c ^ 2 / r * 𝒜 := by
  have hr : 0 < r := by linarith
  have hB := integral_norm_sq_add_mul_integral_norm_sq_le_mul_integral_norm_sq hr hcr hg hg0 hDα hW
  have hZ := integral_norm_sq_le_two_mul_sq_mul_add hDβ hβ hdirac
  have hA := integral_one_sub_add_mul_le hα hβ hαK
  set T := ∫ x, ‖Dα x‖ ^ 2 ∂μ
  set P := ∫ x, ‖Dβ x‖ ^ 2 ∂μ
  set Q := ∫ x, ‖β x‖ ^ 2 ∂μ
  set S := ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂μ
  have _ : 0 ≤ T := integral_nonneg fun _ ↦ by positivity
  have hP : 0 ≤ P := integral_nonneg fun _ ↦ by positivity
  have hQ : 0 ≤ Q := integral_nonneg fun _ ↦ by positivity
  have _ : 0 ≤ S := integral_nonneg fun _ ↦ by positivity
  -- The Kähler identity with the potential term:
  -- `T + (r / 4) S ≤ 2 ∫ |∂bar_a α|² + (K / 4) Q + A`.
  have hrA := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ r / 4)
  have hKQ : r / 4 * (K / r * Q) = K / 4 * Q := by field_simp
  have hKPQ : K / 4 * Q ≤ K / 4 * (P + Q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- The `β` bound: `P + Q ≤ (4 c² / r) T`, since `r ≥ 8`.
  have hPQ : P + Q ≤ 4 * c ^ 2 / r * T := by nlinarith
  -- Every other term on the right is quadratic in `β`, so it is absorbed for
  -- `2 c² (16 c² + K) ≤ r`.
  have hκ : (4 * c ^ 2 + K / 4) * (4 * c ^ 2 / r) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hr]
    nlinarith
  have hmain : T + r / 4 * S ≤ 1 / 2 * T + 𝒜 :=
    calc T + r / 4 * S ≤ (4 * c ^ 2 + K / 4) * (P + Q) + 𝒜 := by nlinarith
      _ ≤ (4 * c ^ 2 + K / 4) * (4 * c ^ 2 / r * T) + 𝒜 := by gcongr
      _ = (4 * c ^ 2 + K / 4) * (4 * c ^ 2 / r) * T + 𝒜 := by ring
      _ ≤ 1 / 2 * T + 𝒜 := by gcongr
  have hTS : T + r / 2 * S ≤ 2 * 𝒜 := by linarith
  have hT𝒜 : T ≤ 2 * 𝒜 := le_trans (le_add_of_nonneg_right (by positivity)) hTS
  refine ⟨hTS, hB.trans ?_⟩
  calc 4 * c ^ 2 / r * T ≤ 4 * c ^ 2 / r * (2 * 𝒜) := by gcongr
    _ = 8 * c ^ 2 / r * 𝒜 := by ring

/-- **Zero energy is the vacuum.** Let `μ` be a finite measure which is positive on nonempty open
sets of a compact space, and let `α`, `β`, `Dα`, `Dβ` be sections of families of seminormed groups
with continuous norms. If `0 < r` and the energies `∫ |Dα|² + (r / 2) ∫ (1 - |α|²)²` and
`∫ |Dβ|² + (r / 8) ∫ |β|²` are at most zero, then `|Dα| = 0`, `|Dβ| = 0`, `|β| = 0` and `|α| = 1`
everywhere. -/
theorem norm_eq_zero_and_norm_eq_one_of_integral_norm_sq_add_nonpos [TopologicalSpace X]
    [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hr : 0 < r) (hα : Continuous fun x ↦ ‖α x‖ ^ 2) (hβ : Continuous fun x ↦ ‖β x‖ ^ 2)
    (hDα : Continuous fun x ↦ ‖Dα x‖ ^ 2) (hDβ : Continuous fun x ↦ ‖Dβ x‖ ^ 2)
    (h₁ : ∫ x, ‖Dα x‖ ^ 2 ∂μ + r / 2 * ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂μ ≤ 0)
    (h₂ : ∫ x, ‖Dβ x‖ ^ 2 ∂μ + r / 8 * ∫ x, ‖β x‖ ^ 2 ∂μ ≤ 0) (x : X) :
    ‖Dα x‖ = 0 ∧ ‖Dβ x‖ = 0 ∧ ‖β x‖ = 0 ∧ ‖α x‖ = 1 := by
  -- A continuous nonnegative function with nonpositive integral vanishes.
  have key {f : X → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f) (h : ∫ x, f x ∂μ ≤ 0) : f x = 0 :=
    congrFun ((hf.ae_eq_iff_eq μ continuous_zero).1
      ((integral_eq_zero_iff_of_nonneg hf0 hf.integrable_of_compactSpace).1
        (h.antisymm (integral_nonneg hf0)))) x
  have hT : 0 ≤ ∫ x, ‖Dα x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hP : 0 ≤ ∫ x, ‖Dβ x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hQ : 0 ≤ ∫ x, ‖β x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hS : 0 ≤ ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have e₁ := key hDα (fun _ ↦ by positivity) (by nlinarith)
  have e₂ := key hDβ (fun _ ↦ by positivity) (by nlinarith)
  have e₃ := key hβ (fun _ ↦ by positivity) (by nlinarith)
  have e₄ := key (f := fun x ↦ (1 - ‖α x‖ ^ 2) ^ 2) ((continuous_const.sub hα).pow 2)
    (fun _ ↦ by positivity) (by nlinarith)
  rw [sq_eq_zero_iff, sub_eq_zero, eq_comm, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    at e₄
  exact ⟨sq_eq_zero_iff.1 e₁, sq_eq_zero_iff.1 e₂, sq_eq_zero_iff.1 e₃, e₄⟩

end MeasureSpace

section Manifold

open Bundle TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
  {A B F₁ F₂ F₃ : M → Type*} [∀ x, SeminormedAddCommGroup (A x)]
  [∀ x, SeminormedAddCommGroup (B x)] [∀ x, SeminormedAddCommGroup (F₁ x)]
  [∀ x, SeminormedAddCommGroup (F₂ x)] [∀ x, SeminormedAddCommGroup (F₃ x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **The energy of a large-parameter solution is bounded by the area of its label.** Let `M` be a
compact boundaryless Riemannian four-manifold with orientation `o`, `ω` a closed self-dual two-form
and `F` a closed two-form, standing for the symplectic form and for the real curvature `i F_a` of a
connection on the twisting line. Let `α`, `β`, `Dα`, `Dβ`, `Dbar` be sections of families of
seminormed groups, standing for the components `α`, `β` of the normalized spinor and for `∇_a α`,
`∇β`, `∂bar_a α`, with `|α|²`, `|∇_a α|²`, `|∇β|²` continuous and `|β|²` of class `C²`. Suppose
that `8 ≤ r`, `16 c ≤ r`, `0 ≤ K` and `2 c² (16 c² + K) ≤ r`, that at every point

* `|α|² ≤ 1 + K / r`;
* `-Δ|β|² / 2 + |∇β|² + (r / 4) (|α|² + |β|² + 1) |β|² ≤ c |β| (|∇_a α| + |β|)`;
* `|∂bar_a α| ≤ c (|∇β| + |β|)`;
* `⟨ω, F⟩ / 2 = (r / 8) (1 - |α|² + |β|²)`,

and that the Kähler identity holds in the form `∫ |∇_a α|² ≤ 2 ∫ |∂bar_a α|² + ∫ ⟨ω, F⟩ |α|²`.
If the Poincaré pairing satisfies `⟨[F], [ω]⟩ ≤ A`, then

* `∫ |∇_a α|² + (r / 2) ∫ (1 - |α|²)² ≤ 2 A`;
* `∫ |∇β|² + (r / 8) ∫ |β|² ≤ (8 c² / r) A`;
* `r ∫ |1 - |α|² - |β|²| ≤ 4 A + 2 K Vol(M)`.

For `F` the curvature of a connection on `E`, `⟨[F], [ω]⟩ = 2π ⟨c₁(E) ∪ [ω], [M]⟩`. -/
theorem integral_norm_sq_add_le_of_poincarePairing_le
    (o : Manifold.Orientation I M (Fin (2 + 2))) {ω F : SmoothForm I M ℝ 2}
    {α : (x : M) → A x} {β : (x : M) → B x} {Dα : (x : M) → F₁ x} {Dβ : (x : M) → F₂ x}
    {Dbar : (x : M) → F₃ x} (hr8 : 8 ≤ r) (hcr : 16 * c ≤ r) (hK : 0 ≤ K)
    (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K) ≤ r) (hα : Continuous fun x ↦ ‖α x‖ ^ 2)
    (hβ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖β x‖ ^ 2) (hDα : Continuous fun x ↦ ‖Dα x‖ ^ 2)
    (hDβ : Continuous fun x ↦ ‖Dβ x‖ ^ 2) (hαK : ∀ x, ‖α x‖ ^ 2 ≤ 1 + K / r)
    (hW : ∀ x, -laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) x / 2 + ‖Dβ x‖ ^ 2 +
        r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤ c * ‖β x‖ * (‖Dα x‖ + ‖β x‖))
    (hdirac : ∀ x, ‖Dbar x‖ ≤ c * (‖Dβ x‖ + ‖β x‖))
    (hω : ω ∈ compactlySupportedClosedForms I M 2) (hω' : ω ∈ SmoothForm.selfDualForms o)
    (hF : F ∈ closedForms I M 2)
    (hFω : ∀ x, alternatingFormInner (TangentSpace I x) 2 (ω.val x) (F.val x) / 2 =
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2))
    (hkahler : ∫ x, ‖Dα x‖ ^ 2 ∂riemannianVolume I M ≤
      2 * ∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, alternatingFormInner (TangentSpace I x) 2 (ω.val x) (F.val x) * ‖α x‖ ^ 2
          ∂riemannianVolume I M)
    (hpair : poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) ≤ 𝒜) :
    ∫ x, ‖Dα x‖ ^ 2 ∂riemannianVolume I M +
        r / 2 * ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂riemannianVolume I M ≤ 2 * 𝒜 ∧
      ∫ x, ‖Dβ x‖ ^ 2 ∂riemannianVolume I M +
        r / 8 * ∫ x, ‖β x‖ ^ 2 ∂riemannianVolume I M ≤ 8 * c ^ 2 / r * 𝒜 ∧
      r * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂riemannianVolume I M ≤
        4 * 𝒜 + 2 * K * riemannianTotalVolume I M := by
  have hpt (x : M) : alternatingFormInner (TangentSpace I x) 2 (ω.val x) (F.val x) =
      r / 4 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) := by
    linarith [hFω x]
  -- The `L¹` bound is Taubes's defect bound without forcing.
  have hL := mul_integral_abs_one_sub_sub_le o (η := 0) (by linarith) hK hα hβ.continuous hαK hω hω'
    hF (by simpa using hFω)
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, integral_zero, mul_zero,
    add_zero] at hL
  -- `(r / 4) ∫ (1 - |α|² + |β|²) = ∫ ⟨ω, F⟩` is the Poincaré pairing.
  have hchern := SmoothForm.integral_inner_eq_poincarePairing o hF hω hω'
  simp only [alternatingFormInner_comm (F.val _), hpt, integral_const_mul] at hchern
  simp only [hpt, mul_assoc] at hkahler
  rw [integral_const_mul] at hkahler
  refine and_assoc.1 ⟨?_, hL.trans (by linarith)⟩
  exact integral_norm_sq_add_le_of_integral_one_sub_add_le hr8 hcr hK hrK
    (continuous_laplaceBeltrami hβ).integrable_of_compactSpace
    (integral_laplaceBeltrami_eq_zero hβ (HasCompactSupport.of_compactSpace _))
    hα.integrable_of_compactSpace hβ.continuous.integrable_of_compactSpace
    hDα.integrable_of_compactSpace hDβ.integrable_of_compactSpace (.of_forall hαK)
    (.of_forall hW) (.of_forall hdirac) hkahler (hchern.trans_le hpair)

/-- **The energy of a large-parameter solution on a Hermitian line over an almost Kähler
four-manifold.** Let `M` be a compact boundaryless Riemannian four-manifold with orientation `o` and
a compatible almost complex structure `j` whose Kähler form `ω` is closed. Let `(V, J, ∇)` be a
Hermitian line, the twisting line `E` with its connection, with curvature form `f`, and let `F = -f`
be the real curvature `i F_∇`. Let `α` be a smooth section of `V`, the `E`-component of a normalized
spinor, and measure `∇α` and `∂bar α` in the Hilbert–Schmidt norm. Suppose that `8 ≤ r`,
`16 c ≤ r`, `0 ≤ K` and `2 c² (16 c² + K) ≤ r`, that at every point

* `|α|² ≤ 1 + K / r`;
* `-Δ|β|² / 2 + |∇β|² + (r / 4) (|α|² + |β|² + 1) |β|² ≤ c |β| (|∇α| + |β|)`;
* `|∂bar α| ≤ c (|∇β| + |β|)`;
* `⟨ω, F⟩ / 2 = (r / 8) (1 - |α|² + |β|²)`,

and that `⟨[F], [ω]⟩ ≤ A`. Then

* `∫ |∇α|² + (r / 2) ∫ (1 - |α|²)² ≤ 2 A`;
* `∫ |∇β|² + (r / 8) ∫ |β|² ≤ (8 c² / r) A`;
* `r ∫ |1 - |α|² - |β|²| ≤ 4 A + 2 K Vol(M)`.

Here the Kähler identity, a hypothesis of
`TauCeti.SeibergWitten.integral_norm_sq_add_le_of_poincarePairing_le`, is proved: it holds for every
smooth section of a Hermitian line once `F` is the curvature of `∇` and `ω` is a closed Kähler form
(`CovariantDerivative.IsHermitianLine.`
`integral_innerCovariantDerivative_add_integral_eq_two_mul_integral`). -/
theorem integral_innerCovariantDerivative_add_le_of_poincarePairing_kahlerTwoForm_le
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {V : M → Type*} [TopologicalSpace (TotalSpace G V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle G V] [VectorBundle ℝ G V] [ContMDiffVectorBundle (⊤ : ℕ∞) G V I]
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) G V]
    (o : Manifold.Orientation I M (Fin (2 + 2))) {j : SmoothAlmostComplexStructure I M}
    (hjo : j.IsCompatibleOrientation o) {cov : CovariantDerivative I G V}
    [CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞)]
    {J : Π x : M, V x →L[ℝ] V x} (hL : cov.IsHermitianLine J)
    {F : SmoothForm I M ℝ 2}
    {α : Π x : M, V x} {β : (x : M) → B x} {Dβ : (x : M) → F₂ x}
    (hr8 : 8 ≤ r) (hcr : 16 * c ≤ r) (hK : 0 ≤ K) (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K) ≤ r)
    (hα : CMDiff (⊤ : ℕ∞) (T% α)) (hβ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖β x‖ ^ 2)
    (hDβ : Continuous fun x ↦ ‖Dβ x‖ ^ 2) (hαK : ∀ x, ‖α x‖ ^ 2 ≤ 1 + K / r)
    (hW : ∀ x, -laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) x / 2 + ‖Dβ x‖ ^ 2 +
        r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤
          c * ‖β x‖ * (√(cov.innerCovariantDerivative α α x) + ‖β x‖))
    (hdirac : ∀ x, √((cov.covariantDBar J j α x).hilbertSchmidtInner (cov.covariantDBar J j α x)) ≤
      c * (‖Dβ x‖ + ‖β x‖))
    (hω : j.kahlerTwoForm hjo.inner_apply_apply ∈ compactlySupportedClosedForms I M 2)
    (hFf : F.val = -cov.lineCurvatureForm J)
    (hFω : ∀ x, alternatingFormInner (TangentSpace I x) 2
        ((j.kahlerTwoForm hjo.inner_apply_apply).val x) (F.val x) / 2 =
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2))
    (hpair : poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, (mem_closedForms I F).2 (by
        rw [hFf, mextDeriv_neg, hL.mextDeriv_lineCurvatureForm, neg_zero])⟩)
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨_, hω⟩) ≤ 𝒜) :
    ∫ x, cov.innerCovariantDerivative α α x ∂riemannianVolume I M +
        r / 2 * ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂riemannianVolume I M ≤ 2 * 𝒜 ∧
      ∫ x, ‖Dβ x‖ ^ 2 ∂riemannianVolume I M +
        r / 8 * ∫ x, ‖β x‖ ^ 2 ∂riemannianVolume I M ≤ 8 * c ^ 2 / r * 𝒜 ∧
      r * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂riemannianVolume I M ≤
        4 * 𝒜 + 2 * K * riemannianTotalVolume I M := by
  set ω := j.kahlerTwoForm hjo.inner_apply_apply
  have hω' : ω ∈ SmoothForm.selfDualForms o :=
    SmoothForm.mem_selfDualForms.2 hjo.hodgeStar_kahlerTwoForm
  have hdω : mextDerivₗ I 2 ω = 0 :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero I ω).1
      ((mem_compactlySupportedClosedForms I).1 hω).2
  have hαc : Continuous fun x ↦ ‖α x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using (ContMDiff.inner_bundle hα hα).continuous
  -- The Hilbert–Schmidt norms enter the absorption argument as real numbers.
  have hsq {a : ℝ} (ha : 0 ≤ a) : ‖√a‖ ^ 2 = a := by
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha]
  have hDα : Continuous fun x ↦ ‖√(cov.innerCovariantDerivative α α x)‖ ^ 2 := by
    simpa only [cov.norm_sqrt_innerCovariantDerivative_self_sq] using
      (cov.contMDiff_innerCovariantDerivative hα hα).continuous
  -- The Kähler identity, with `⟨ω, F⟩ = -⟨ω, f⟩`.
  have hkahler := hL.integral_innerCovariantDerivative_add_integral_eq_two_mul_integral o hjo hdω hα
  have hkahler' : ∫ x, ‖√(cov.innerCovariantDerivative α α x)‖ ^ 2 ∂riemannianVolume I M ≤
      2 * ∫ x, ‖√((cov.covariantDBar J j α x).hilbertSchmidtInner
        (cov.covariantDBar J j α x))‖ ^ 2 ∂riemannianVolume I M +
      ∫ x, alternatingFormInner (TangentSpace I x) 2 (ω.val x) (F.val x) * ‖α x‖ ^ 2
        ∂riemannianVolume I M := by
    simp only [cov.norm_sqrt_innerCovariantDerivative_self_sq,
      hsq (ContinuousLinearMap.hilbertSchmidtInner_self_nonneg _), hFf, Pi.neg_apply, map_neg,
      neg_mul, integral_neg]
    linarith
  simpa only [cov.norm_sqrt_innerCovariantDerivative_self_sq] using
    integral_norm_sq_add_le_of_poincarePairing_le o hr8 hcr
      hK hrK hαc hβ hDα hDβ hαK
      (fun x ↦ by simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hW x)
      (fun x ↦ by simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hdirac x)
      hω hω' _ hFω hkahler' hpair

omit [I.Boundaryless] [T2Space M] in
/-- **Zero energy is the vacuum, for a smooth section.** Let `α` be a smooth section of a Riemannian
bundle with connection `∇` over a compact Riemannian manifold, and let `β`, `Dβ` be sections of
families of seminormed groups with `|β|²` and `|Dβ|²` continuous. If `0 < r` and the energies
`∫ |∇α|² + (r / 2) ∫ (1 - |α|²)²`, with the Hilbert–Schmidt norm of `∇α`, and
`∫ |Dβ|² + (r / 8) ∫ |β|²` are at most zero, for a finite measure positive on nonempty open sets,
then `α` is parallel of unit length, and `Dβ` and `β` vanish in norm. This is
`TauCeti.SeibergWitten.norm_eq_zero_and_norm_eq_one_of_integral_norm_sq_add_nonpos` for
`Dα = ∇α`. -/
theorem cov_eq_zero_and_norm_eq_one_of_integral_innerCovariantDerivative_add_nonpos
    {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V : M → Type*} [TopologicalSpace (TotalSpace G V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle G V] [VectorBundle ℝ G V] [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) G V]
    {cov : CovariantDerivative I G V}
    [CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞)]
    {α : Π x : M, V x} {β : (x : M) → B x} {Dβ : (x : M) → F₂ x} (hr : 0 < r)
    (hα : CMDiff (⊤ : ℕ∞) (T% α)) (hβ : Continuous fun x ↦ ‖β x‖ ^ 2)
    (hDβ : Continuous fun x ↦ ‖Dβ x‖ ^ 2)
    (h₁ : ∫ x, cov.innerCovariantDerivative α α x ∂μ +
      r / 2 * ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂μ ≤ 0)
    (h₂ : ∫ x, ‖Dβ x‖ ^ 2 ∂μ + r / 8 * ∫ x, ‖β x‖ ^ 2 ∂μ ≤ 0) (x : M) :
    cov α x = 0 ∧ ‖α x‖ = 1 ∧ ‖Dβ x‖ = 0 ∧ ‖β x‖ = 0 := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := norm_eq_zero_and_norm_eq_one_of_integral_norm_sq_add_nonpos (α := α)
    (Dα := fun x ↦ √(cov.innerCovariantDerivative α α x)) hr
    (by simpa only [real_inner_self_eq_norm_sq] using (ContMDiff.inner_bundle hα hα).continuous)
    hβ (by simpa only [cov.norm_sqrt_innerCovariantDerivative_self_sq] using
      (cov.contMDiff_innerCovariantDerivative hα hα).continuous) hDβ
    (by simpa only [cov.norm_sqrt_innerCovariantDerivative_self_sq] using h₁) h₂ x
  rw [norm_eq_zero, Real.sqrt_eq_zero (cov.innerCovariantDerivative_self_nonneg α x)] at e₁
  exact ⟨(cov.innerCovariantDerivative_self_eq_zero_iff α x).1 e₁, e₄, e₂, e₃⟩

omit [I.Boundaryless] [T2Space M] in
/-- **Zero energy is the vacuum on a line.** Let `α` and `β` be smooth sections of Riemannian
bundles `L` and `V` over a compact Riemannian manifold, with connections `∇^L` and `∇`, and `0 < r`.
If the energies `∫ |∇^L α|² + (r / 2) ∫ (1 - |α|²)²` and `∫ |∇β|² + (r / 8) ∫ |β|²` are at most
zero, for a finite measure positive on nonempty open sets, then `β = 0`, `|α| = 1` and
`∇^L α = 0` everywhere. -/
theorem eq_zero_and_norm_eq_one_of_integral_innerCovariantDerivative_add_nonpos
    {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : M → Type*} [TopologicalSpace (TotalSpace G L)]
    [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
    [FiberBundle G L] [VectorBundle ℝ G L] [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) G L]
    {covL : CovariantDerivative I G L}
    [CovariantDerivative.ContMDiffCovariantDerivative covL (⊤ : ℕ∞)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) F V]
    {cov : CovariantDerivative I F V}
    [CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞)]
    {α : Π x : M, L x} {β : Π x : M, V x} (hr : 0 < r)
    (hα : CMDiff (⊤ : ℕ∞) (T% α)) (hβ : CMDiff (⊤ : ℕ∞) (T% β))
    (h₁ : ∫ x, covL.innerCovariantDerivative α α x ∂μ +
      r / 2 * ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂μ ≤ 0)
    (h₂ : ∫ x, cov.innerCovariantDerivative β β x ∂μ +
      r / 8 * ∫ x, ‖β x‖ ^ 2 ∂μ ≤ 0) (x : M) :
    β x = 0 ∧ ‖α x‖ = 1 ∧ covL α x = 0 := by
  obtain ⟨e₁, e₂, -, e₄⟩ :=
    cov_eq_zero_and_norm_eq_one_of_integral_innerCovariantDerivative_add_nonpos (β := β)
      (Dβ := fun x ↦ √(cov.innerCovariantDerivative β β x)) hr hα
      (by simpa only [real_inner_self_eq_norm_sq] using (ContMDiff.inner_bundle hβ hβ).continuous)
      (by simpa only [cov.norm_sqrt_innerCovariantDerivative_self_sq] using
        (cov.contMDiff_innerCovariantDerivative hβ hβ).continuous) h₁
      (by simpa only [cov.norm_sqrt_innerCovariantDerivative_self_sq] using h₂) x
  exact ⟨norm_eq_zero.1 e₄, e₂, e₁⟩

end Manifold

end TauCeti.SeibergWitten
