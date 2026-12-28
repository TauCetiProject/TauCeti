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
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Parallel
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Rigidity of the vacuum at large parameter: labels of nonpositive area

On a closed symplectic four-manifold `X` with compatible metric, Taubes perturbs the Seiberg–Witten
equations of the canonical `Spinᶜ` structure twisted by a Hermitian line `E` by a large multiple
`r` of the symplectic form `ω`, choosing the perturbation `F_{A₀}⁺ - i r ω / 4` so that the
canonical pair `(A₀, √r u₀)` solves them when `E` is trivial. A solution has normalized spinor
`χ = α u₀ + β` and a connection `a` on `E`, with real curvature `F = i F_a`. Taubes's first
theorem on these equations says that for `r` large every solution with `⟨c₁(E) ∪ [ω], [X]⟩ ≤ 0`
is the canonical one up to gauge: `|α| = 1`, `β = 0` and `∇_a α = 0`, and then the pairing
vanishes. So labels of negative area admit no solutions for large `r`, and a label of area zero
admits a solution only through a unit section `α` that is parallel. This file proves the integral
argument behind this theorem.

Its inputs are the following, with `s = |α|²`, `t = |β|²` and all norms of derivatives taken in
the Hilbert–Schmidt sense.

* **The `ω`-component of the curvature equation** without forcing,
  `⟨ω, F⟩ / 2 = (r / 8) (1 - s + t)` (the case `η = 0` of
  `TauCeti.SeibergWitten.inner_div_two_eq_of_add_hodgeStar_eq`). Integrated, `∫ ⟨ω, F⟩ vol` is
  the Poincaré pairing `⟨[F], [ω]⟩`
  (`TauCeti.SmoothForm.integralTopForm_inner_smul_riemannianVolumeForm_eq_poincarePairing`), so
  `⟨[F], [ω]⟩ ≤ 0` says `∫ (1 - s + t) ≤ 0`.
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
Pointwise `(1 - s + t) s = (1 - s + t) - (1 - s)² + t (s - 1)`, so with `∫ (1 - s + t) ≤ 0` and
`s - 1 ≤ K / r` the Kähler identity gives `T + (r / 4) S ≤ 4 c² (P + Q) + (K / 4) Q`. Every term
on the right is quadratic in `β`, and the `β` bound makes it at most `T / 2` once
`2 c² (16 c² + K) ≤ r`. Hence `T = S = P = Q = 0`. The point is that no term linear in `β`, and no
constant, survives: the coarse bounds alone only give these quantities to order `1 / r`.

**Torsion labels.** Real Chern pairings do not see a torsion class of `H²(M; ℤ)`, so the area
`⟨[F], [ω]⟩` alone cannot tell a nonzero torsion label from the vacuum. The solution does: when
`α` is a continuous section of an oriented Riemannian vector bundle `V`, such as the twisting line,
a solution with `⟨[F], [ω]⟩ ≤ 0` has `|α| = 1` everywhere, so `α` is a nowhere-vanishing section
and the Euler class of `V` vanishes integrally
(`TauCeti.VectorBundleOrientation.eulerClass_eq_zero_of_forall_ne_zero`); for the twisting line
this is its first Chern class. When `V` is a Hermitian line `(V, J, ∇)`, `α` is smooth and `Dα`
bounds its covariant derivative, `α` is moreover parallel, so `∇` is flat
(`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_zero_of_forall_cov_eq_zero`). Hence a
label whose line has nonzero first Chern class, a nonzero torsion class included, has
`⟨[F], [ω]⟩ > 0` at every such solution.

## Main results

* `TauCeti.SeibergWitten.ae_norm_eq_zero_and_norm_eq_one_of_integral_one_sub_add_nonpos`: on a
  finite measure space, the inputs above, with `∫ (1 - s + t) ≤ 0` in place of the pairing, force
  `|∇_a α| = 0`, `|∇β| = 0`, `|β| = 0` and `|α| = 1` almost everywhere.
* `TauCeti.SeibergWitten.`
  `norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos`: on a
  closed oriented Riemannian four-manifold, if `⟨[F], [ω]⟩ ≤ 0` then `|∇_a α| = 0`, `|∇β| = 0`,
  `|β| = 0` and `|α| = 1` everywhere, and `⟨[F], [ω]⟩ = 0`.
* `TauCeti.SeibergWitten.`
  `cov_eq_zero_and_lineCurvatureForm_eq_zero_and_eulerClass_eq_zero_of_poincarePairing_nonpos`:
  when `α` is a smooth section of a Hermitian line `(V, J, ∇)` and `∇_a α = ∇α`, the same
  hypotheses give that `α` is parallel of unit length, that `∇` is flat, and that the integral
  Euler class of `V` for every orientation, in particular the first Chern class of `(V, J)`,
  vanishes. Here `F` is an arbitrary closed form, not assumed to be the curvature of `∇`.
* `TauCeti.SeibergWitten.cov_eq_zero_and_norm_eq_one_of_poincarePairing_kahlerTwoForm_nonpos`:
  `α` is parallel of unit length, and `β` and `∇β` vanish in norm, without the Kähler identity among
  the hypotheses, when `ω` is the closed Kähler form of a compatible almost complex structure, `F`
  is the real curvature `i F_∇` of `∇`, and `∇α` and `∂bar α` are measured in the Hilbert–Schmidt
  norm. The Kähler identity then holds for every smooth section of the Hermitian line
  (`CovariantDerivative.IsHermitianLine.`
  `integral_innerCovariantDerivative_add_integral_eq_two_mul_integral`).
* `TauCeti.SeibergWitten.`
`lineCurvatureForm_eq_zero_and_eulerClass_eq_zero_of_poincarePairing_kahlerTwoForm_nonpos`:
  under the same hypotheses, `∇` is moreover flat and the integral Euler class of `V` vanishes.
* `TauCeti.SeibergWitten.eulerClass_eq_zero_of_poincarePairing_nonpos`: when `α` is a continuous
  section of an oriented Riemannian vector bundle `V`, such a solution makes the Euler class of `V`
  vanish integrally.
* `TauCeti.SeibergWitten.poincarePairing_pos_of_eulerClass_ne_zero`: if the Euler class of `V` is
  nonzero, torsion included, then `⟨[F], [ω]⟩ > 0`.
* `TauCeti.SeibergWitten.lineCurvatureForm_eq_zero_of_poincarePairing_nonpos`: when `α` is a
  smooth section of a Hermitian line `V` and `Dα` bounds its covariant derivative, such a
  solution makes the connection flat.

The Kähler identity, the Dirac bound and the Weitzenböck inequality enter as hypotheses: this file
is the absorption argument that turns them into the vacuum. For a section of a Hermitian line over
an almost Kähler four-manifold, with `F` the curvature of the line, the Kähler identity is proved
rather than assumed. In the first two main results only the
pointwise norms of the sections enter, so `α`, `β` and their derivatives are sections of arbitrary
families of seminormed groups, and the conclusions are that their seminorms vanish. When the
fibres are normed, as for a Hermitian vector bundle, this says that `∇_a α`, `∇β` and `β` vanish.
The torsion-label results instead need `α` to be a continuous section of an oriented Riemannian
vector bundle `V`, and they conclude the topological vanishing `e(V) = 0`; the flatness of `∇`
needs moreover `α` to be a smooth section of a Hermitian line `(V, J, ∇)` with
`‖∇_v α‖ ≤ ‖Dα‖ ‖v‖`, for instance `Dα = ∇α`.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822, Section 2.
* C. H. Taubes, *More constraints on symplectic forms from Seiberg–Witten invariants*, Math. Res.
  Lett. 2 (1995), 9–13.
-/

public section

open MeasureTheory
open scoped Manifold

universe u

namespace TauCeti.SeibergWitten

variable {c r K : ℝ}

section MeasureSpace

variable {X : Type*} {A B F₁ F₂ F₃ : X → Type*} [MeasurableSpace X] {μ : Measure X}
  [∀ x, SeminormedAddCommGroup (A x)] [∀ x, SeminormedAddCommGroup (B x)]
  [∀ x, SeminormedAddCommGroup (F₁ x)] [∀ x, SeminormedAddCommGroup (F₂ x)]
  [∀ x, SeminormedAddCommGroup (F₃ x)]
  {α : (x : X) → A x} {β : (x : X) → B x} {Dα : (x : X) → F₁ x} {Dβ : (x : X) → F₂ x}
  {Dbar : (x : X) → F₃ x}

/-- The potential term of the Kähler identity: if `s ≤ 1 + K / r` almost everywhere, then
`∫ (1 - s + t) s ≤ -∫ (1 - s)² + (K / r) ∫ t + ∫ (1 - s + t)` for `s = |α|²` and `t = |β|²`,
since `(1 - s + t) s = (1 - s + t) - (1 - s)² + t (s - 1)`. -/
private theorem integral_one_sub_add_mul_le (hα : Integrable (fun x ↦ ‖α x‖ ^ 2) μ)
    (hβ : Integrable (fun x ↦ ‖β x‖ ^ 2) μ)
    (hαα : Integrable (fun x ↦ ‖α x‖ ^ 2 * ‖α x‖ ^ 2) μ)
    (hβα : Integrable (fun x ↦ ‖β x‖ ^ 2 * ‖α x‖ ^ 2) μ)
    (hS : Integrable (fun x ↦ (1 - ‖α x‖ ^ 2) ^ 2) μ) (hαK : ∀ᵐ x ∂μ, ‖α x‖ ^ 2 ≤ 1 + K / r)
    [IsFiniteMeasure μ] :
    ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) * ‖α x‖ ^ 2 ∂μ ≤
      -∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂μ + K / r * ∫ x, ‖β x‖ ^ 2 ∂μ +
        ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ∂μ := by
  have h1 : Integrable (fun x ↦ 1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) μ :=
    ((integrable_const 1).sub hα).add hβ
  have hL : Integrable (fun x ↦ (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) * ‖α x‖ ^ 2) μ := by
    refine ((hα.sub hαα).add hβα).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hS' : Integrable (fun x ↦ -(1 - ‖α x‖ ^ 2) ^ 2) μ := hS.neg
  have hβ' : Integrable (fun x ↦ K / r * ‖β x‖ ^ 2) μ := hβ.const_mul _
  have hR : Integrable (fun x ↦ -(1 - ‖α x‖ ^ 2) ^ 2 + K / r * ‖β x‖ ^ 2) μ := hS'.add hβ'
  have hR1 : Integrable (fun x ↦ -(1 - ‖α x‖ ^ 2) ^ 2 + K / r * ‖β x‖ ^ 2 +
      (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2)) μ := hR.add h1
  have h := integral_mono_ae hL hR1 <| by
    filter_upwards [hαK] with x hx
    nlinarith [mul_le_mul_of_nonneg_left (show ‖α x‖ ^ 2 - 1 ≤ K / r by linarith)
      (sq_nonneg ‖β x‖)]
  rwa [integral_add hR h1, integral_add hS' hβ', integral_neg, integral_const_mul] at h

/-- The absorption argument in integrated form: under the hypotheses of
`TauCeti.SeibergWitten.ae_norm_eq_zero_and_norm_eq_one_of_integral_one_sub_add_nonpos`, the
integrals of `|∇_a α|²`, `|∇β|²`, `|β|²` and `(1 - |α|²)²` vanish. -/
private theorem integral_eq_zero_of_integral_one_sub_add_nonpos [IsFiniteMeasure μ]
    {g : X → ℝ} (hr8 : 8 ≤ r) (hcr : 16 * c ≤ r) (hK : 0 ≤ K)
    (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K) ≤ r) (hg : Integrable g μ) (hg0 : ∫ x, g x ∂μ = 0)
    (hα : Integrable (fun x ↦ ‖α x‖ ^ 2) μ) (hβ : Integrable (fun x ↦ ‖β x‖ ^ 2) μ)
    (hDα : Integrable (fun x ↦ ‖Dα x‖ ^ 2) μ) (hDβ : Integrable (fun x ↦ ‖Dβ x‖ ^ 2) μ)
    (hαα : Integrable (fun x ↦ ‖α x‖ ^ 2 * ‖α x‖ ^ 2) μ)
    (hβα : Integrable (fun x ↦ ‖β x‖ ^ 2 * ‖α x‖ ^ 2) μ)
    (hS : Integrable (fun x ↦ (1 - ‖α x‖ ^ 2) ^ 2) μ) (hαK : ∀ᵐ x ∂μ, ‖α x‖ ^ 2 ≤ 1 + K / r)
    (hW : ∀ᵐ x ∂μ, -g x / 2 + ‖Dβ x‖ ^ 2 + r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤
      c * ‖β x‖ * (‖Dα x‖ + ‖β x‖))
    (hdirac : ∀ᵐ x ∂μ, ‖Dbar x‖ ≤ c * (‖Dβ x‖ + ‖β x‖))
    (hkahler : ∫ x, ‖Dα x‖ ^ 2 ∂μ ≤ 2 * ∫ x, ‖Dbar x‖ ^ 2 ∂μ +
      r / 4 * ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) * ‖α x‖ ^ 2 ∂μ)
    (hchern : ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ∂μ ≤ 0) :
    ∫ x, ‖Dα x‖ ^ 2 ∂μ = 0 ∧ ∫ x, ‖Dβ x‖ ^ 2 ∂μ = 0 ∧ ∫ x, ‖β x‖ ^ 2 ∂μ = 0 ∧
      ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂μ = 0 := by
  have hr : 0 < r := by linarith
  have hB := integral_norm_sq_add_mul_integral_norm_sq_le_mul_integral_norm_sq hr hcr hg hg0 hDα hW
  have hZ := integral_norm_sq_le_two_mul_sq_mul_add hDβ hβ hdirac
  have hA := integral_one_sub_add_mul_le hα hβ hαα hβα hS hαK
  set T := ∫ x, ‖Dα x‖ ^ 2 ∂μ
  set P := ∫ x, ‖Dβ x‖ ^ 2 ∂μ
  set Q := ∫ x, ‖β x‖ ^ 2 ∂μ
  set S := ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂μ
  have hT : 0 ≤ T := integral_nonneg fun _ ↦ by positivity
  have hP : 0 ≤ P := integral_nonneg fun _ ↦ by positivity
  have hQ : 0 ≤ Q := integral_nonneg fun _ ↦ by positivity
  have hS₀ : 0 ≤ S := integral_nonneg fun _ ↦ by positivity
  -- The Kähler identity with the potential term: `T + (r / 4) S ≤ 2 ∫ |∂bar_a α|² + (K / 4) Q`.
  have hrA := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ r / 4)
  have hKQ : r / 4 * (K / r * Q) = K / 4 * Q := by field_simp
  have hKPQ : K / 4 * Q ≤ K / 4 * (P + Q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hW0 : r / 4 * ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ∂μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hchern
  -- The `β` bound: `P + Q ≤ (4 c² / r) T`, since `r ≥ 8`.
  have hPQ : P + Q ≤ 4 * c ^ 2 / r * T := by nlinarith
  -- Every term on the right is quadratic in `β`, so it is absorbed for `2 c² (16 c² + K) ≤ r`.
  have hκ : (4 * c ^ 2 + K / 4) * (4 * c ^ 2 / r) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hr]
    nlinarith
  have hmain : T + r / 4 * S ≤ 1 / 2 * T :=
    calc T + r / 4 * S ≤ (4 * c ^ 2 + K / 4) * (P + Q) := by nlinarith
      _ ≤ (4 * c ^ 2 + K / 4) * (4 * c ^ 2 / r * T) :=
        mul_le_mul_of_nonneg_left hPQ (by positivity)
      _ = (4 * c ^ 2 + K / 4) * (4 * c ^ 2 / r) * T := by ring
      _ ≤ 1 / 2 * T := mul_le_mul_of_nonneg_right hκ hT
  have hrS : 0 ≤ r / 4 * S := by positivity
  have hT0 : T = 0 := by linarith
  have hS0 : S = 0 := by nlinarith
  rw [hT0, mul_zero] at hB
  exact ⟨hT0, by nlinarith, by nlinarith, hS0⟩

/-- **Rigidity of the vacuum at large parameter, on a measure space.** Let `μ` be a finite
measure, and let `α`, `β`, `Dα`, `Dβ`, `Dbar` be sections of families of seminormed groups,
standing for the components `α`, `β` of a normalized spinor and for `∇_a α`, `∇β`, `∂bar_a α`, with
`|α|²`, `|β|²`, `|∇_a α|²` and `|∇β|²` integrable. Let `g` be an integrable function of integral
zero, standing for `Δ|β|²`. Suppose that `8 ≤ r`, `16 c ≤ r`, `0 ≤ K` and
`2 c² (16 c² + K) ≤ r`, and that

* `|α|² ≤ 1 + K / r` almost everywhere;
* `-g / 2 + |∇β|² + (r / 4) (|α|² + |β|² + 1) |β|² ≤ c |β| (|∇_a α| + |β|)` almost everywhere;
* `|∂bar_a α| ≤ c (|∇β| + |β|)` almost everywhere;
* `∫ |∇_a α|² ≤ 2 ∫ |∂bar_a α|² + (r / 4) ∫ (1 - |α|² + |β|²) |α|²`;
* `∫ (1 - |α|² + |β|²) ≤ 0`.

Then `|∇_a α| = 0`, `|∇β| = 0`, `|β| = 0` and `|α| = 1` almost everywhere; when the fibres are
normed, `∇_a α`, `∇β` and `β` vanish almost everywhere. With
`⟨ω, F⟩ = (r / 4) (1 - |α|² + |β|²)`, the last two hypotheses are the Kähler identity and the
sign `⟨[F], [ω]⟩ ≤ 0` of the Poincaré pairing. -/
theorem ae_norm_eq_zero_and_norm_eq_one_of_integral_one_sub_add_nonpos [IsFiniteMeasure μ]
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
    (hchern : ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ∂μ ≤ 0) :
    ∀ᵐ x ∂μ, ‖Dα x‖ = 0 ∧ ‖Dβ x‖ = 0 ∧ ‖β x‖ = 0 ∧ ‖α x‖ = 1 := by
  -- `|α|²` is essentially bounded, so its products with `|α|²` and `|β|²` are integrable.
  have hαb : ∀ᵐ x ∂μ, ‖‖α x‖ ^ 2‖ ≤ 1 + K / r := by
    filter_upwards [hαK] with x hx
    rwa [Real.norm_of_nonneg (by positivity)]
  have hαα : Integrable (fun x ↦ ‖α x‖ ^ 2 * ‖α x‖ ^ 2) μ :=
    hα.bdd_mul hα.aestronglyMeasurable hαb
  have hβα : Integrable (fun x ↦ ‖β x‖ ^ 2 * ‖α x‖ ^ 2) μ :=
    hβ.mul_bdd hα.aestronglyMeasurable hαb
  have hS : Integrable (fun x ↦ (1 - ‖α x‖ ^ 2) ^ 2) μ := by
    refine (((integrable_const (1 : ℝ)).sub (hα.const_mul 2)).add hαα).congr
      (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  obtain ⟨hT, hP, hQ, hS0⟩ := integral_eq_zero_of_integral_one_sub_add_nonpos hr8 hcr hK hrK hg
    hg0 hα hβ hDα hDβ hαα hβα hS hαK hW hdirac hkahler hchern
  have h₁ := (integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hDα).1 hT
  have h₂ := (integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hDβ).1 hP
  have h₃ := (integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hβ).1 hQ
  have h₄ := (integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hS).1 hS0
  filter_upwards [h₁, h₂, h₃, h₄] with x h₁ h₂ h₃ h₄
  simp only [Pi.zero_apply] at h₁ h₂ h₃ h₄
  have h₅ : ‖α x‖ ^ 2 = 1 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 h₄]
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h₁, pow_eq_zero_iff two_ne_zero |>.1 h₂,
    pow_eq_zero_iff two_ne_zero |>.1 h₃, (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    two_ne_zero).1 h₅⟩

end MeasureSpace

section Manifold

open Bundle TauCeti.Manifold

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
  {A B F₁ F₂ F₃ : M → Type*} [∀ x, SeminormedAddCommGroup (A x)]
  [∀ x, SeminormedAddCommGroup (B x)] [∀ x, SeminormedAddCommGroup (F₁ x)]
  [∀ x, SeminormedAddCommGroup (F₂ x)] [∀ x, SeminormedAddCommGroup (F₃ x)]

/-- The tangent bundle of a `C^1` Riemannian manifold is a continuous Riemannian bundle. -/
local instance vacuumRigidity_isContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- `C^(⊤ + 1)` charts, needed by `TauCeti.IsSmoothForm.contMDiff_alternatingFormInner` for the
continuity of the pointwise inner product of two smooth forms. -/
local instance vacuumRigidity_isManifold_top_add_one :
    IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := by
  simpa using (inferInstance : IsManifold I (⊤ : ℕ∞) M)

/-- **Rigidity of the vacuum at large parameter.** Let `M` be a compact boundaryless Riemannian
four-manifold with orientation `o`, `ω` a closed self-dual two-form and `F` a closed two-form,
standing for the symplectic form and for the real curvature `i F_a` of a connection on the
twisting line. Let `α`, `β`, `Dα`, `Dβ`, `Dbar` be sections of families of seminormed groups,
standing for the components `α`, `β` of the normalized spinor and for `∇_a α`, `∇β`, `∂bar_a α`,
with `|α|²`, `|∇_a α|²`, `|∇β|²` continuous and `|β|²` of class `C²`. Suppose that `8 ≤ r`,
`16 c ≤ r`, `0 ≤ K` and `2 c² (16 c² + K) ≤ r`, that at every point

* `|α|² ≤ 1 + K / r`;
* `-Δ|β|² / 2 + |∇β|² + (r / 4) (|α|² + |β|² + 1) |β|² ≤ c |β| (|∇_a α| + |β|)`;
* `|∂bar_a α| ≤ c (|∇β| + |β|)`;
* `⟨ω, F⟩ / 2 = (r / 8) (1 - |α|² + |β|²)`,

and that the Kähler identity holds in the form `∫ |∇_a α|² ≤ 2 ∫ |∂bar_a α|² + ∫ ⟨ω, F⟩ |α|²`.
If the Poincaré pairing satisfies `⟨[F], [ω]⟩ ≤ 0`, then `|∇_a α| = 0`, `|∇β| = 0`, `|β| = 0`
and `|α| = 1` everywhere, and `⟨[F], [ω]⟩ = 0`; when the fibres are normed, `∇_a α`, `∇β` and `β`
vanish.

For `F` the curvature of a connection on `E`, `⟨[F], [ω]⟩ = 2π ⟨c₁(E) ∪ [ω], [M]⟩`: a label of
negative area admits no such solution, and on a label of area zero a solution is the vacuum. -/
theorem norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos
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
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) ≤ 0) :
    (∀ x, ‖Dα x‖ = 0 ∧ ‖Dβ x‖ = 0 ∧ ‖β x‖ = 0 ∧ ‖α x‖ = 1) ∧
      poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
        (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) = 0 := by
  have hr : 0 < r := by linarith
  have hpt (x : M) : alternatingFormInner (TangentSpace I x) 2 (ω.val x) (F.val x) =
      r / 4 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) := by
    linarith [hFω x]
  -- `∫ ⟨ω, F⟩ vol` is the Poincaré pairing, so `(r / 4) ∫ (1 - |α|² + |β|²) = ⟨[F], [ω]⟩`.
  have hint : r / 4 * ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ∂riemannianVolume I M =
      poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
        (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) := by
    have hωF : Continuous fun x ↦ alternatingFormInner (TangentSpace I x) 2 (ω.val x) (F.val x) :=
      (ω.isSmoothForm.contMDiff_alternatingFormInner F.isSmoothForm).continuous
    rw [← SmoothForm.integralTopForm_inner_smul_riemannianVolumeForm_eq_poincarePairing o hF hω
      hω']
    simp only [alternatingFormInner_comm (F.val _)]
    rw [integralTopForm_smul_riemannianVolumeForm o hωF (HasCompactSupport.of_compactSpace _),
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ (hpt x).symm)
  have hchern : ∫ x, (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2) ∂riemannianVolume I M ≤ 0 := by
    nlinarith [hr, hint, hpair]
  simp only [hpt, mul_assoc] at hkahler
  rw [integral_const_mul] at hkahler
  have h := ae_norm_eq_zero_and_norm_eq_one_of_integral_one_sub_add_nonpos hr8 hcr hK hrK
    (continuous_laplaceBeltrami hβ).integrable_of_compactSpace
    (integral_laplaceBeltrami_eq_zero hβ (HasCompactSupport.of_compactSpace _))
    hα.integrable_of_compactSpace hβ.continuous.integrable_of_compactSpace
    hDα.integrable_of_compactSpace hDβ.integrable_of_compactSpace (.of_forall hαK)
    (.of_forall hW) (.of_forall hdirac) hkahler hchern
  -- The conclusions hold almost everywhere, and the functions involved are continuous.
  have hev {f : M → ℝ} {a : ℝ} (hf : Continuous f) (hfa : ∀ᵐ x ∂riemannianVolume I M, f x = a)
      (x : M) : f x = a :=
    congrFun (Measure.eq_of_ae_eq hfa hf continuous_const) x
  have h₁ := hev (a := 0) hDα (h.mono fun x hx ↦ by simp [hx.1])
  have h₂ := hev (a := 0) hDβ (h.mono fun x hx ↦ by simp [hx.2.1])
  have h₃ := hev (a := 0) hβ.continuous (h.mono fun x hx ↦ by simp [hx.2.2.1])
  have h₄ := hev (a := 1) hα (h.mono fun x hx ↦ by simp [hx.2.2.2])
  have hvac (x : M) : ‖Dα x‖ = 0 ∧ ‖Dβ x‖ = 0 ∧ ‖β x‖ = 0 ∧ ‖α x‖ = 1 :=
    ⟨pow_eq_zero_iff two_ne_zero |>.1 (h₁ x), pow_eq_zero_iff two_ne_zero |>.1 (h₂ x),
      pow_eq_zero_iff two_ne_zero |>.1 (h₃ x),
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (h₄ x)⟩
  refine ⟨hvac, ?_⟩
  rw [← hint, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
    (.of_forall fun x ↦ by simp [(hvac x).2.2.1, (hvac x).2.2.2]), integral_zero, mul_zero]

/-- **At large parameter, a label of nonpositive area carries only the flat trivial vacuum.** Let
`(V, J, ∇)` be a Hermitian line over a compact boundaryless Riemannian four-manifold `M` with
orientation `o`, playing the role of the twisting line `E` with the connection `a`, and let `α`
be a smooth section of `V`, the `E`-component of a normalized spinor. Suppose that the hypotheses
of `TauCeti.SeibergWitten.`
`norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos` hold with
`∇_a α = ∇α`, in particular `⟨[F], [ω]⟩ ≤ 0`. Here `F` is an arbitrary closed 2-form: the
statement does not assume that `F` is (minus) the curvature form `cov.lineCurvatureForm J`, and
the flatness conclusion concerns `∇` only. Then:

* `α` is parallel of unit length, and `β` and `∇β` vanish in norm;
* the curvature form of `∇` vanishes: the connection is flat;
* the Euler class of `V` for every orientation, in particular the first Chern class of the
  complex line `(V, J)`, vanishes in `H²(M; ℤ)`, torsion included, since `α` vanishes nowhere;
* `⟨[F], [ω]⟩ = 0`.

So a line whose first Chern class is a nonzero torsion class admits no such solution. Informally,
real Chern–Weil pairings do not distinguish such a label from the vacuum: when `F` is the
curvature of a connection on it, `⟨[F], [ω]⟩ = 2π ⟨c₁(E) ∪ [ω], [M]⟩ = 0`. That identity is not
formalized here, so `⟨[F], [ω]⟩ ≤ 0` remains a hypothesis.
In the unitary frame `α`, `∇` acts as `d` on coordinates
(`CovariantDerivative.IsHermitianLine.apply_eq_mvfderiv_inner_smul_add_of_cov_eq_zero`).
Informally, the solution is then gauge equivalent to the canonical pair, with `E`-component `1`;
no gauge equivalence is formalized here. -/
theorem cov_eq_zero_and_lineCurvatureForm_eq_zero_and_eulerClass_eq_zero_of_poincarePairing_nonpos
    {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {V : M → Type _} [TopologicalSpace (TotalSpace G V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle G V] [VectorBundle ℝ G V] [ContMDiffVectorBundle (⊤ : ℕ∞) G V I]
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) G V]
    (o : Manifold.Orientation I M (Fin (2 + 2))) {ω F : SmoothForm I M ℝ 2}
    {cov : CovariantDerivative I G V}
    [CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞)]
    {J : Π x : M, V x →L[ℝ] V x} (hL : cov.IsHermitianLine J)
    (oV : TauCeti.VectorBundleOrientation G V (Fin 2))
    {α : (x : M) → V x} {β : (x : M) → B x} {Dβ : (x : M) → F₂ x}
    {Dbar : (x : M) → F₃ x}
    (hr8 : 8 ≤ r) (hcr : 16 * c ≤ r) (hK : 0 ≤ K) (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K) ≤ r)
    (hα : CMDiff (⊤ : ℕ∞) (T% α)) (hβ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖β x‖ ^ 2)
    (hDα : Continuous fun x ↦ ‖cov α x‖ ^ 2) (hDβ : Continuous fun x ↦ ‖Dβ x‖ ^ 2)
    (hαK : ∀ x, ‖α x‖ ^ 2 ≤ 1 + K / r)
    (hW : ∀ x, -laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) x / 2 + ‖Dβ x‖ ^ 2 +
        r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤ c * ‖β x‖ * (‖cov α x‖ + ‖β x‖))
    (hdirac : ∀ x, ‖Dbar x‖ ≤ c * (‖Dβ x‖ + ‖β x‖))
    (hω : ω ∈ compactlySupportedClosedForms I M 2) (hω' : ω ∈ SmoothForm.selfDualForms o)
    (hF : F ∈ closedForms I M 2)
    (hFω : ∀ x, alternatingFormInner (TangentSpace I x) 2 (ω.val x) (F.val x) / 2 =
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2))
    (hkahler : ∫ x, ‖cov α x‖ ^ 2 ∂riemannianVolume I M ≤
      2 * ∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, alternatingFormInner (TangentSpace I x) 2 (ω.val x) (F.val x) * ‖α x‖ ^ 2
          ∂riemannianVolume I M)
    (hpair : poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) ≤ 0) :
    (∀ x, cov α x = 0 ∧ ‖α x‖ = 1 ∧ ‖Dβ x‖ = 0 ∧ ‖β x‖ = 0) ∧
      cov.lineCurvatureForm J = 0 ∧ oV.eulerClass hL.finrank_eq_two = 0 ∧
      poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
        (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) = 0 := by
  -- `|α|² = ⟪α, α⟫` is continuous, as `α` is smooth.
  have hαc : Continuous fun x ↦ ‖α x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using (ContMDiff.inner_bundle hα hα).continuous
  obtain ⟨hvac, hpair₀⟩ :=
    norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos o
      (Dα := fun x ↦ cov α x) hr8 hcr hK hrK hαc hβ hDα hDβ hαK hW hdirac hω hω' hF hFω hkahler
      hpair
  have hcov (x : M) : cov α x = 0 := ContinuousLinearMap.opNorm_zero_iff _ |>.1 (hvac x).1
  have hα₀ (x : M) : α x ≠ 0 := by
    intro h
    simpa [h] using (hvac x).2.2.2
  exact ⟨fun x ↦ ⟨hcov x, (hvac x).2.2.2, (hvac x).2.1, (hvac x).2.2.1⟩,
    hL.lineCurvatureForm_eq_zero_of_forall_cov_eq_zero hα hcov hα₀,
    oV.eulerClass_eq_zero_of_forall_ne_zero hL.finrank_eq_two hα.continuous hα₀, hpair₀⟩

/-- **Taubes's vacuum on a Hermitian line over an almost Kähler four-manifold.** Let `M` be a
compact boundaryless Riemannian four-manifold with orientation `o` and a compatible almost complex
structure `j` whose Kähler form `ω` is closed. Let `(V, J, ∇)` be a Hermitian line, the twisting
line `E` with its connection, with curvature form `f`, and let `F = -f` be the real curvature
`i F_∇`. Let `α` be a smooth section of `V`, the `E`-component of a normalized spinor, and measure
`∇α` and `∂bar α` in the Hilbert–Schmidt norm. Suppose that `8 ≤ r`, `16 c ≤ r`, `0 ≤ K` and
`2 c² (16 c² + K) ≤ r`, that at every point

* `|α|² ≤ 1 + K / r`;
* `-Δ|β|² / 2 + |∇β|² + (r / 4) (|α|² + |β|² + 1) |β|² ≤ c |β| (|∇α| + |β|)`;
* `|∂bar α| ≤ c (|∇β| + |β|)`;
* `⟨ω, F⟩ / 2 = (r / 8) (1 - |α|² + |β|²)`,

and that `⟨[F], [ω]⟩ ≤ 0`. Then `α` is parallel of unit length, and `β` and `∇β` vanish in norm.

Here the Kähler identity `∫ |∇α|² = 2 ∫ |∂bar α|² + ∫ ⟨ω, F⟩ |α|²`, a hypothesis of
`TauCeti.SeibergWitten.`
`norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos`, is proved: it
holds for every smooth section of a Hermitian line once `F` is the curvature of `∇` and `ω` is a
closed Kähler form
(`CovariantDerivative.IsHermitianLine.`
`integral_innerCovariantDerivative_add_integral_eq_two_mul_integral`). -/
theorem cov_eq_zero_and_norm_eq_one_of_poincarePairing_kahlerTwoForm_nonpos
    {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {V : M → Type _} [TopologicalSpace (TotalSpace G V)]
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
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨_, hω⟩) ≤ 0) :
    ∀ x, cov α x = 0 ∧ ‖α x‖ = 1 ∧ ‖Dβ x‖ = 0 ∧ ‖β x‖ = 0 := by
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
  obtain ⟨hvac, -⟩ :=
    norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos o hr8 hcr
      hK hrK hαc hβ hDα hDβ hαK
      (fun x ↦ by simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hW x)
      (fun x ↦ by simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hdirac x)
      hω hω' _ hFω hkahler' hpair
  intro x
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hvac x
  rw [norm_eq_zero, Real.sqrt_eq_zero (cov.innerCovariantDerivative_self_nonneg α x)] at h₁
  exact ⟨(cov.innerCovariantDerivative_self_eq_zero_iff α x).1 h₁, h₄, h₂, h₃⟩

/-- **Taubes's vacuum trivializes a Hermitian line over an almost Kähler four-manifold.** Under the
hypotheses of
`TauCeti.SeibergWitten.cov_eq_zero_and_norm_eq_one_of_poincarePairing_kahlerTwoForm_nonpos`, in
particular `⟨[F], [ω]⟩ ≤ 0` for the real curvature `F = i F_∇` of the Hermitian line `(V, J, ∇)`,
the section `α` is parallel of unit length and `β` and `∇β` vanish in norm. So `∇` is flat, and the
Euler class of `V` for every orientation, in particular the first Chern class of the complex line
`(V, J)`, vanishes in `H²(M; ℤ)`. -/
theorem lineCurvatureForm_eq_zero_and_eulerClass_eq_zero_of_poincarePairing_kahlerTwoForm_nonpos
    {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {V : M → Type _} [TopologicalSpace (TotalSpace G V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle G V] [VectorBundle ℝ G V] [ContMDiffVectorBundle (⊤ : ℕ∞) G V I]
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) G V]
    (o : Manifold.Orientation I M (Fin (2 + 2))) {j : SmoothAlmostComplexStructure I M}
    (hjo : j.IsCompatibleOrientation o) {cov : CovariantDerivative I G V}
    [CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞)]
    {J : Π x : M, V x →L[ℝ] V x} (hL : cov.IsHermitianLine J)
    (oV : TauCeti.VectorBundleOrientation G V (Fin 2)) {F : SmoothForm I M ℝ 2}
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
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨_, hω⟩) ≤ 0) :
    (∀ x, cov α x = 0 ∧ ‖α x‖ = 1 ∧ ‖Dβ x‖ = 0 ∧ ‖β x‖ = 0) ∧
      cov.lineCurvatureForm J = 0 ∧ oV.eulerClass hL.finrank_eq_two = 0 := by
  have hvac := cov_eq_zero_and_norm_eq_one_of_poincarePairing_kahlerTwoForm_nonpos o hjo hL hr8 hcr
    hK hrK hα hβ hDβ hαK hW hdirac hω hFf hFω hpair
  have hα₀ (x : M) : α x ≠ 0 := by
    rw [← norm_ne_zero_iff, (hvac x).2.1]
    exact one_ne_zero
  exact ⟨hvac, hL.lineCurvatureForm_eq_zero_of_forall_cov_eq_zero hα (fun x ↦ (hvac x).1) hα₀,
    oV.eulerClass_eq_zero_of_forall_ne_zero hL.finrank_eq_two hα.continuous hα₀⟩

section EulerClass

variable {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type u} [TopologicalSpace (TotalSpace G V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle G V] [VectorBundle ℝ G V] [IsContinuousRiemannianBundle G V] {n : ℕ}

/-- **A solution on a label of nonpositive area kills the Euler class.** Under the hypotheses of
`TauCeti.SeibergWitten.`
`norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos`, let `α` be a
continuous section of an oriented Riemannian vector bundle `V`. If `⟨[F], [ω]⟩ ≤ 0`, then `α` has
unit length everywhere, so the Euler class of `V` vanishes in `Hⁿ⁺¹(M; ℤ)`, torsion classes
included. For the twisting line `E`, with the orientation of a complex line, this Euler class is
the first Chern class `c₁(E)`. -/
theorem eulerClass_eq_zero_of_poincarePairing_nonpos
    (o : Manifold.Orientation I M (Fin (2 + 2))) (oV : VectorBundleOrientation G V (Fin (n + 1)))
    (hG : Module.finrank ℝ G = n + 1) {ω F : SmoothForm I M ℝ 2} {α : Π x : M, V x}
    {β : (x : M) → B x} {Dα : (x : M) → F₁ x} {Dβ : (x : M) → F₂ x}
    {Dbar : (x : M) → F₃ x} (hr8 : 8 ≤ r) (hcr : 16 * c ≤ r) (hK : 0 ≤ K)
    (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K) ≤ r) (hαs : Continuous fun x ↦ TotalSpace.mk' G x (α x))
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
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) ≤ 0) :
    oV.eulerClass hG = 0 := by
  have hα : Continuous fun x ↦ ‖α x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hαs.inner_bundle hαs
  obtain ⟨hvac, -⟩ :=
    norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos o hr8 hcr
      hK hrK hα hβ hDα hDβ hαK hW hdirac hω hω' hF hFω hkahler hpair
  refine oV.eulerClass_eq_zero_of_forall_ne_zero hG hαs fun x ↦ ?_
  rw [← norm_ne_zero_iff, (hvac x).2.2.2]
  exact one_ne_zero

/-- **Vanishing for labels with nonzero Euler class.** Under the hypotheses of
`TauCeti.SeibergWitten.eulerClass_eq_zero_of_poincarePairing_nonpos` other than the bound on the
pairing, if the Euler class of `V` is nonzero, then `⟨[F], [ω]⟩ > 0`. The Euler class is read in
`Hⁿ⁺¹(M; ℤ)`, so for the twisting line this applies to a nonzero torsion first Chern class, on
which every real Chern pairing vanishes. -/
theorem poincarePairing_pos_of_eulerClass_ne_zero
    (o : Manifold.Orientation I M (Fin (2 + 2))) (oV : VectorBundleOrientation G V (Fin (n + 1)))
    (hG : Module.finrank ℝ G = n + 1) (he : oV.eulerClass hG ≠ 0) {ω F : SmoothForm I M ℝ 2}
    {α : Π x : M, V x}
    {β : (x : M) → B x} {Dα : (x : M) → F₁ x} {Dβ : (x : M) → F₂ x}
    {Dbar : (x : M) → F₃ x} (hr8 : 8 ≤ r) (hcr : 16 * c ≤ r) (hK : 0 ≤ K)
    (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K) ≤ r) (hαs : Continuous fun x ↦ TotalSpace.mk' G x (α x))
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
          ∂riemannianVolume I M) :
    0 < poincarePairing I M o (deRhamCohomology.mk I 2 ⟨F, hF⟩)
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) :=
  lt_of_not_ge fun hpair ↦ he
    (eulerClass_eq_zero_of_poincarePairing_nonpos o oV hG hr8 hcr hK hrK hαs hβ hDα hDβ hαK hW
      hdirac hω hω' hF hFω hkahler hpair)

end EulerClass

section HermitianLine

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {V : M → Type*} [TopologicalSpace (TotalSpace G V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle G V] [VectorBundle ℝ G V] [ContMDiffVectorBundle (⊤ : ℕ∞) G V I]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) G V]
  {cov : CovariantDerivative I G V}
  [CovariantDerivative.ContMDiffCovariantDerivative cov (⊤ : ℕ∞)]
  {J : Π x : M, V x →L[ℝ] V x}

/-- **A solution on a label of nonpositive area flattens the line.** Under the hypotheses of
`TauCeti.SeibergWitten.`
`norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos`, let `α` be a
smooth section of a Hermitian line `(V, J, ∇)`, the twisting line `E`, with
`|∇_v α| ≤ |Dα| |v|` for every tangent vector `v`. If `⟨[F], [ω]⟩ ≤ 0`, then `α` is parallel of
unit length, so `∇` is flat. The integral vanishing of the Euler class of `V`, which for the
orientation of `V` as a complex line is the first Chern class `c₁(E)`, is
`TauCeti.SeibergWitten.eulerClass_eq_zero_of_poincarePairing_nonpos`. -/
theorem lineCurvatureForm_eq_zero_of_poincarePairing_nonpos
    (o : Manifold.Orientation I M (Fin (2 + 2))) (hL : cov.IsHermitianLine J)
    {ω F : SmoothForm I M ℝ 2} {α : Π x : M, V x}
    {β : (x : M) → B x} {Dα : (x : M) → F₁ x} {Dβ : (x : M) → F₂ x}
    {Dbar : (x : M) → F₃ x} (hr8 : 8 ≤ r) (hcr : 16 * c ≤ r) (hK : 0 ≤ K)
    (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K) ≤ r) (hαs : CMDiff (⊤ : ℕ∞) (T% α))
    (hαD : ∀ x v, ‖cov α x v‖ ≤ ‖Dα x‖ * ‖v‖)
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
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨ω, hω⟩) ≤ 0) :
    cov.lineCurvatureForm J = 0 := by
  have hα : Continuous fun x ↦ ‖α x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using (hαs.inner_bundle hαs).continuous
  obtain ⟨hvac, -⟩ :=
    norm_eq_zero_and_norm_eq_one_and_poincarePairing_eq_zero_of_poincarePairing_nonpos o hr8 hcr
      hK hrK hα hβ hDα hDβ hαK hW hdirac hω hω' hF hFω hkahler hpair
  have hα₀ (x : M) : α x ≠ 0 := by
    rw [← norm_ne_zero_iff, (hvac x).2.2.2]
    exact one_ne_zero
  have hpar (x : M) : cov α x = 0 := by
    ext v
    simpa [(hvac x).1] using hαD x v
  exact hL.lineCurvatureForm_eq_zero_of_forall_cov_eq_zero hαs hpar hα₀

end HermitianLine

end Manifold

end TauCeti.SeibergWitten
