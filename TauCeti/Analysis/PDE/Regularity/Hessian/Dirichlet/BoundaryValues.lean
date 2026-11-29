/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Existence

import TauCeti.Analysis.Sobolev.Wkp.Chain

/-!
# The `W^{2,p}` Dirichlet problem with boundary values

Let `Ω ⊆ ℝ × E` be a bounded open set with `C²` boundary, let `1 < p < ∞`, and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

with `A` continuous up to the boundary and elliptic there, and `b`, `c` bounded and measurable.
The Dirichlet problem with boundary values given by a function `φ ∈ W^{2,p}(Ω)` asks for
`u ∈ W^{2,p}(Ω)` with

`L u = f` almost everywhere in `Ω`, `u - φ ∈ W^{1,p}_0(Ω)`.

The boundary condition says that `u` and `φ` have the same trace on `∂Ω`. This file proves
Gilbarg–Trudinger's Theorem 9.15 in this form, together with the estimate and the regularity that
go with it.

In the `TauCeti` namespace:

* **Solvability**
  (`existsUnique_firstOrder_sub_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq`).
  If `c ≤ 0`, then for every `f ∈ Lᵖ(Ω)` and every `φ ∈ W^{2,p}(Ω)` the problem has exactly one
  solution.
* **The estimate**
  (`exists_norm_le_of_firstOrder_sub_mem_w1p0Submodule_of_traceCLM_comp_add_inner_add_mul_eq`).
  If `c ≤ 0`, there is `C` such that every solution satisfies
  `‖u‖_{W^{2,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖φ‖_{W^{2,p}(Ω)})`.
* **Regularity**
  (`exists_firstOrder_sub_mem_w1p0Submodule_and_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq`).
  For `p ≤ q < ∞`, if `f ∈ L^q(Ω)` and the boundary values `φ` lie in `W^{2,q}(Ω)`, then every
  solution lies in `W^{2,q}(Ω)`, with `u - φ ∈ W^{1,q}_0(Ω)`. No sign condition on `c` is needed.

All three reduce to the case of zero boundary values, Gilbarg–Trudinger's Theorem 9.15 and
Lemmas 9.16 and 9.17 as stated for `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`
(`existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq`,
`exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq` and
`exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq`):
`w = u - φ` lies in `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` and solves `L w = f - L φ`, where `L φ ∈ Lᵖ(Ω)`
because `L` is a bounded operator `W^{2,p}(Ω) → Lᵖ(Ω)`
(`exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul_of_continuousWithinAt`).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 9.15 and Lemmas 9.16 and 9.17.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal

namespace TauCeti

open Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {Omega : Opens (WithLp 2 (ℝ × E))}
  {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
  {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ} {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}

/-- If a bounded operator `T : W^{2,p}(Ω) → Lᵖ(Ω)` agrees almost everywhere with
`u ↦ tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`, then the equation `L u = f` almost everywhere is the equation
`T u = f` in `Lᵖ(Ω)`. -/
private theorem eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq
    {T : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)}
    (hT : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      T u x = traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)) :
    T u = f ↔ ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x := by
  refine ⟨fun h => ?_, fun h => Lp.ext ?_⟩
  · filter_upwards [hT u] with x hx
    rw [← hx, h]
  · filter_upwards [hT u, h] with x h₁ h₂
    rw [h₁, h₂]

/-- **The Dirichlet problem in `W^{2,p}` with boundary values** (Gilbarg–Trudinger,
Theorem 9.15). Let `Ω ⊆ ℝ × E` be a bounded open set with `C²` boundary, and let `1 < p < ∞`. Let
`A` be continuous within `Ω` and elliptic at every point of `closure Ω`, let `b` be measurable and
bounded, and let `c` be measurable, bounded and `c ≤ 0` almost everywhere. Then for every
`f ∈ Lᵖ(Ω)` and every `φ ∈ W^{2,p}(Ω)` there is exactly one `u ∈ W^{2,p}(Ω)` with
`u - φ ∈ W^{1,p}_0(Ω)` and `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω`. -/
theorem existsUnique_firstOrder_sub_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ ContDiff ℝ 2 φ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), c x ≤ 0)
    (φ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)) :
    ∃! u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2,
      firstOrder 1 (u - φ) ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
        traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x := by
  obtain ⟨T, hT⟩ :=
    exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul_of_continuousWithinAt (p := p) hΩ
      hcont hb hbβ hc hcγ
  -- The solution `w` with zero boundary values of `L w = f - L φ`; then `u = w + φ`.
  obtain ⟨w, ⟨hw0, hw⟩, hwu⟩ :=
    existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq hp hp_top hΩ
      hbdry hcont hell hb hbβ hc hcγ hc0 (f - T φ)
  rw [← eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT] at hw
  refine ⟨w + φ, ⟨by simpa using hw0, (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT _ _).1
    (by rw [map_add, hw, sub_add_cancel])⟩, fun v ⟨hv0, hv⟩ => ?_⟩
  -- Uniqueness: `v - φ` is the solution with zero boundary values of `L (v - φ) = f - L φ`.
  rw [← eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT] at hv
  rw [← hwu (v - φ) ⟨hv0, (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT _ _).1
    (by rw [map_sub, hv])⟩, sub_add_cancel]

/-- **The a priori estimate for the Dirichlet problem with boundary values** (Gilbarg–Trudinger,
Lemma 9.17, for boundary values in `W^{2,p}`). Let `Ω ⊆ ℝ × E` be a bounded open set with `C²`
boundary, and let `1 < p < ∞`. Let `A` be continuous within `Ω` and elliptic at every point of
`closure Ω`, let `b` be measurable and bounded, and let `c` be measurable, bounded and `c ≤ 0`
almost everywhere. Then there is `C` such that for all `u, φ ∈ W^{2,p}(Ω)` with
`u - φ ∈ W^{1,p}_0(Ω)` and `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere,
`‖u‖_{W^{2,p}(Ω)} ≤ C (‖f‖_{Lᵖ(Ω)} + ‖φ‖_{W^{2,p}(Ω)})`. -/
theorem exists_norm_le_of_firstOrder_sub_mem_w1p0Submodule_of_traceCLM_comp_add_inner_add_mul_eq
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ ContDiff ℝ 2 φ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), c x ≤ 0) :
    ∃ C : ℝ, ∀ (u φ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
      (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)),
      firstOrder 1 (u - φ) ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
        traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x) →
      ‖u‖ ≤ C * (‖f‖ + ‖φ‖) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq hp
    hp_top hΩ hbdry hcont hell hb hbβ hc hcγ hc0
  obtain ⟨T, hT⟩ :=
    exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul_of_continuousWithinAt (p := p) hΩ
      hcont hb hbβ hc hcγ
  set m := max C₀ 0
  refine ⟨m * (1 + ‖T‖) + 1, fun u φ f hu0 heq => ?_⟩
  rw [← eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT] at heq
  -- The zero-boundary estimate for `u - φ`, which solves `L (u - φ) = f - L φ`.
  have hw : ‖u - φ‖ ≤ m * (‖f‖ + ‖T‖ * ‖φ‖) := by
    refine (hC₀ (u - φ) (f - T φ) hu0
      ((eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT _ _).1 (by rw [map_sub, heq]))).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _)).trans ?_
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add_right (T.le_opNorm φ) _)
  have hm : 0 ≤ m := le_max_right C₀ 0
  calc ‖u‖ = ‖(u - φ) + φ‖ := by rw [sub_add_cancel]
    _ ≤ m * (‖f‖ + ‖T‖ * ‖φ‖) + ‖φ‖ := (norm_add_le _ _).trans (add_le_add_left hw _)
    _ ≤ (m * (1 + ‖T‖) + 1) * (‖f‖ + ‖φ‖) := by
      nlinarith [mul_nonneg (mul_nonneg hm (norm_nonneg T)) (norm_nonneg f),
        mul_nonneg hm (norm_nonneg φ), norm_nonneg f]

/-- **`W^{2,q}` regularity for the Dirichlet problem with boundary values** (Gilbarg–Trudinger,
Lemma 9.16, for boundary values in `W^{2,q}`). Let `1 < p ≤ q < ∞` and let `Ω ⊆ ℝ × E` be a bounded
open set with `C²` boundary. Let `A` be continuous within `Ω` and elliptic at every point of
`closure Ω`, and let `b`, `c` be measurable and bounded. Let `u, φ ∈ W^{2,p}(Ω)` with
`u - φ ∈ W^{1,p}_0(Ω)` and `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω`. If
`f ∈ L^q(Ω)` and the boundary values `φ` lie in `W^{2,q}(Ω)`, that is `ψ ∈ W^{2,q}(Ω)` has the value
of `φ`, then `u ∈ W^{2,q}(Ω)` with `u - ψ ∈ W^{1,q}_0(Ω)`: some `v ∈ W^{2,q}(Ω)` with
`v - ψ ∈ W^{1,q}_0(Ω)` has the value and the weak Hessian of `u`. -/
theorem
    exists_firstOrder_sub_mem_w1p0Submodule_and_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ ContDiff ℝ 2 φ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    {u φ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2}
    (hu0 : firstOrder 1 (u - φ) ∈ w1p0Submodule volume Omega p) {f : WithLp 2 (ℝ × E) → ℝ}
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x)
    (hpq : p ≤ q) (hq_top : q ≠ ⊤)
    (hf : MemLp f q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    {ψ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega q 2}
    (hψ : (value 2 ψ : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
      value 2 φ) :
    ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega q 2,
      firstOrder 1 (v - ψ) ∈ w1p0Submodule volume Omega q ∧
      (value 2 v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
        value 2 u ∧
      (iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
        =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))] iteratedGradient 1 u := by
  obtain ⟨Tp, hTp⟩ :=
    exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul_of_continuousWithinAt (p := p) hΩ
      hcont hb hbβ hc hcγ
  obtain ⟨Tq, hTq⟩ :=
    exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul_of_continuousWithinAt (p := q) hΩ
      hcont hb hbβ hc hcγ
  -- `φ` and `ψ` have the same value, gradient and Hessian, so `L φ = L ψ ∈ L^q(Ω)`.
  have hD2 := iteratedGradient_ae_eq_of_value_ae_eq 1 hψ
  have hD1 := iteratedGradient_ae_eq_of_value_ae_eq 0 (z₁ := lowerOrder 1 ψ)
    (z₂ := lowerOrder 1 φ) (by simpa only [value_succ] using hψ)
  -- `w = u - φ` has zero boundary values and solves `L w = f - L ψ`.
  have heqw : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 (u - φ) x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 (u - φ)) x⟫_ℝ + c x * value 2 (u - φ) x =
          f x - Tq ψ x := by
    filter_upwards [hTp (u - φ), Lp.coeFn_sub (Tp u) (Tp φ), hTp u, hTp φ, hTq ψ, heq, hψ, hD1,
      hD2] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    rw [← h₁, map_sub, h₂, Pi.sub_apply, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
  obtain ⟨v, hv0, hv, -⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq hp
      hp_top hΩ hbdry hcont hell hb hbβ hc hcγ hu0 heqw hpq hq_top
      (hf.sub (Lp.memLp (Tq ψ)))
  have hval : (value 2 (v + ψ) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))] value 2 u := by
    filter_upwards [value_add_ae 2 v ψ, hv, value_sub_ae 2 u φ, hψ] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, h₃, h₄, Pi.sub_apply, sub_add_cancel]
  exact ⟨v + ψ, by simpa using hv0, hval, iteratedGradient_ae_eq_of_value_ae_eq 1 hval⟩

end TauCeti

end
