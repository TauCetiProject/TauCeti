/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.UniformlyContinuousData
public import TauCeti.Analysis.PDE.Parabolic.Holder.UniformlyContinuousData.TerminalRegularity
import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.Inclusion

/-!
# The solution with uniformly continuous data at a fixed time

On `ℝⁿ = EuclideanSpace ℝ ι` and a time slab `Q = ℝⁿ × [0, T]`, let

`P u = ∂ₜu - aⁱʲ ∂ᵢ∂ⱼu - bⁱ ∂ᵢu - c u`

have coefficients in `C_b^{α,α/2}(Q)`, `0 < α < 1`, with `a` uniformly elliptic. For a forcing
`f ∈ C_b^{α,α/2}(Q)` and an initial datum `g` that is only bounded and uniformly continuous, the
solution `u` of the Cauchy problem `P u = f`, `u(·, 0) = g` is
`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC`. This file proves that at every fixed
time `0 < t ≤ T` the slice `u(·, t)` lies in `C_b^{2,α}(ℝⁿ)`, and that the solution map

`(f, g) ↦ u(·, t)`, `C_b^{α,α/2}(Q) × BUC(ℝⁿ) →L[ℝ] C_b^{2,α}(ℝⁿ)`,

is a bounded linear operator, `euclideanCauchySolutionBUCSpatialTraceL`, with

`t^(1 + α/2) ‖u(·, t)‖_{C_b^{2,α}} ≤ C max (‖f‖_{α,par}, sup |g|)`

for a constant `C` independent of `t`, depending only on `n`, `α`, the ellipticity constant, a bound
on the Hölder norms of the coefficients and a bound on the horizon
(`exists_rpow_mul_norm_euclideanCauchySolutionBUCSpatialTraceL_le`). The exponent `1 + α/2` is the
parabolic order of `C^{2+α,1+α/2}`, and only the supremum of the initial datum enters: the
smoothing of the equation turns a datum that is merely uniformly continuous into a `C^{2,α}`
function at every positive time. On `C_b^{2,α}` initial data the operator is the fixed-time slice of
the classical solution (`euclideanCauchySolutionBUCSpatialTraceL_toBUC`).

The same holds before the terminal time for the terminal-value problem
`∂ₜu + aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u = f`, `u(·, T) = g`, whose solution with bounded uniformly
continuous terminal datum is `TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC`: for
`0 ≤ t < T` the slice is given by `euclideanTerminalSolutionBUCSpatialTraceL`, with the weight
`(T - t)^(1 + α/2)` in the estimate
(`exists_rpow_mul_norm_euclideanTerminalSolutionBUCSpatialTraceL_le`).

With coefficients and forcing in the parabolic Hölder space `C_{par,b}^{k+α}` of order `k`, the
slices are as regular as these allow: `(f, g) ↦ u(·, t)` is a bounded linear operator into
`C_b^{k+2,α}(ℝⁿ)` (`TauCeti.ParabolicCkHolderSpace.euclideanCauchySolutionBUCSpatialTraceL` and
`TauCeti.ParabolicCkHolderSpace.euclideanTerminalSolutionBUCSpatialTraceL`), with a norm bounded
uniformly in the times at least `s` away from the time of the datum, for every `s > 0`
(`TauCeti.ParabolicCkHolderSpace.exists_norm_euclideanCauchySolutionBUCSpatialTraceL_le` and
`TauCeti.ParabolicCkHolderSpace.exists_norm_euclideanTerminalSolutionBUCSpatialTraceL_le`).

## The argument

At a time `t > 0` the solution is the slice at `t` of its restriction to `ℝⁿ × [δ, T]` for any
`0 < δ ≤ t`, which lies in `C_b^{2+α,1+α/2}(ℝⁿ × [δ, T])`
(`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUCRestrictL`), and the slice of a map in
that space at a fixed time is in `C_b^{2,α}(ℝⁿ)`, of no larger norm
(`TauCeti.ParabolicC2HolderSpace.spatialTraceL`). The operator is defined with `δ = t/2`, and its
values do not depend on this choice (`spatialTraceL_euclideanCauchySolutionBUCRestrictL`). The
Schauder estimate at positive times bounds the restriction by `C δ^(-(1 + α/2)) ‖(f, g)‖`, and
`δ = t/2` turns this into the weight `t^(1 + α/2)`, with the constant multiplied by
`2^(1 + α/2)`. The terminal-value problem and the higher orders are treated in the same way, with
the restrictions `TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUCRestrictL`,
`TauCeti.ParabolicCkHolderSpace.euclideanCauchySolutionBUCRestrictL` and
`TauCeti.ParabolicCkHolderSpace.euclideanTerminalSolutionBUCRestrictL`.

## Main declarations

* `TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUCSpatialTraceL`: the solution of the
  Cauchy problem at a time `0 < t ≤ T`, as a map into `C_b^{2,α}(ℝⁿ)`, with `_apply`, `_toBUC` and
  the weighted estimate `exists_rpow_mul_norm_euclideanCauchySolutionBUCSpatialTraceL_le`.
* `TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUCSpatialTraceL`: the solution of the
  terminal-value problem at a time `0 ≤ t < T`, with the same API.
* `TauCeti.ParabolicCkHolderSpace.euclideanCauchySolutionBUCSpatialTraceL` and
  `TauCeti.ParabolicCkHolderSpace.euclideanTerminalSolutionBUCSpatialTraceL`: the same at every
  order, as maps into `C_b^{k+2,α}(ℝⁿ)`.

## References

* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004, Chapter 4
  (solutions with continuous initial data as limits of solutions with smooth data).
* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Chapter 3
  (Schauder estimates away from the initial time).
-/

public section
noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Set ParabolicSpaceTime BoundedContinuousFunction
open CkHolderSpace (toBUC)
open scoped NNReal

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
  (hT : (0 : ℝ) < T) (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
  (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
  (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
  (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)

/-! ### The Cauchy problem at a positive time -/

section Cauchy

/-- **The solution with uniformly continuous initial datum at a fixed positive time.** For
`0 < t ≤ T`, the map `(f, g) ↦ u(·, t)` sending a forcing `f ∈ C_b^{α,α/2}(ℝⁿ × [0, T])` and a
bounded uniformly continuous initial datum `g` to the slice at time `t` of the solution of
`P u = f`, `u(·, 0) = g`, as a continuous linear map into `C_b^{2,α}(ℝⁿ)`. Its values are those of
`euclideanCauchySolutionBUC` (`euclideanCauchySolutionBUCSpatialTraceL_apply`), and its norm is at
most `C t^(-(1 + α/2))` (`exists_rpow_mul_norm_euclideanCauchySolutionBUCSpatialTraceL_le`). -/
def euclideanCauchySolutionBUCSpatialTraceL (t : Ioc (0 : ℝ) T) :
    HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ →L[ℝ]
        CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ :=
  (spatialTraceL ⟨t, half_le_self t.property.1.le, t.property.2⟩).comp
    (euclideanCauchySolutionBUCRestrictL hα₀ hα₁ hT a b c ha (half_pos t.property.1)
      ((half_lt_self t.property.1).trans_le t.property.2))

variable {a b c}

/-- The values of the solution at time `t` are those of the extended solution
`euclideanCauchySolutionBUC` on the slice `ℝⁿ × {t}`. -/
@[simp]
theorem euclideanCauchySolutionBUCSpatialTraceL_apply (t : Ioc (0 : ℝ) T)
    (d : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ)
    (x : EuclideanSpace ℝ ι) :
    euclideanCauchySolutionBUCSpatialTraceL hα₀ hα₁ hT a b c ha t d x =
      euclideanCauchySolutionBUC hα₀ hα₁ hT a b c ha d
        (slabMk x ⟨t, Ioc_subset_Icc_self t.property⟩) := by
  rw [euclideanCauchySolutionBUCSpatialTraceL, ContinuousLinearMap.comp_apply, spatialTraceL_apply,
    euclideanCauchySolutionBUCRestrictL_apply, inclusion_slabMk]

/-- **The slice does not depend on the restriction.** For every `0 < δ < T`, the slice at a time
`t ∈ [δ, T]` of the solution on `ℝⁿ × [δ, T]` is the solution at time `t`. -/
@[simp]
theorem spatialTraceL_euclideanCauchySolutionBUCRestrictL {δ : ℝ} (hδ : 0 < δ) (hδT : δ < T)
    (t : Icc δ T)
    (d : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) :
    spatialTraceL t (euclideanCauchySolutionBUCRestrictL hα₀ hα₁ hT a b c ha hδ hδT d) =
      euclideanCauchySolutionBUCSpatialTraceL hα₀ hα₁ hT a b c ha
        ⟨t, hδ.trans_le t.property.1, t.property.2⟩ d := by
  ext x
  rw [spatialTraceL_apply, euclideanCauchySolutionBUCRestrictL_apply, inclusion_slabMk,
    euclideanCauchySolutionBUCSpatialTraceL_apply]

/-- **Agreement with the classical solution.** On a bounded `C^{2,α}` initial datum `g`, the
solution at time `t` is the slice at `t` of the solution in `C_b^{2+α,1+α/2}(ℝⁿ × [0, T])` of
`P u = f`, `u(·, 0) = g`. -/
@[simp]
theorem euclideanCauchySolutionBUCSpatialTraceL_toBUC (t : Ioc (0 : ℝ) T)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    euclideanCauchySolutionBUCSpatialTraceL hα₀ hα₁ hT a b c ha t (f, toBUC g) =
      spatialTraceL ⟨t, Ioc_subset_Icc_self t.property⟩
        ((euclideanInitialDataCLE hα₀ hα₁ hT a b c ha).symm (f, g)) := by
  ext x
  rw [euclideanCauchySolutionBUCSpatialTraceL_apply, euclideanCauchySolutionBUC_toBUC,
    valueL_apply, spatialTraceL_apply]

/-- **The solution map at a fixed time is bounded from `BUC` to `C_b^{2,α}`.** For `0 < α < 1`,
an ellipticity constant `λ > 0`, a bound `K` on the Hölder norms of the coefficients and a bound
`T₀` on the horizon, there is a constant `C` such that the solution `u` of `P u = f`,
`u(·, 0) = g` on `ℝⁿ × [0, T]`, `T ≤ T₀`, satisfies at every time `0 < t ≤ T`

`t^(1 + α/2) ‖u(·, t)‖_{C_b^{2,α}} ≤ C max (‖f‖_{α,par}, ‖g‖_∞)`. -/
theorem exists_rpow_mul_norm_euclideanCauchySolutionBUCSpatialTraceL_le {lam : ℝ}
    (hlam : 0 < lam) (K T₀ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T), T ≤ T₀ →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ),
        (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
        ∀ (t : Ioc (0 : ℝ) T)
          (d : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
            uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ),
          (t : ℝ) ^ (1 + (α : ℝ) / 2) *
              ‖euclideanCauchySolutionBUCSpatialTraceL hα₀ hα₁ hT a b c ⟨lam, hlam, ha⟩ t d‖ ≤
            C * ‖d‖ := by
  obtain ⟨C, hC, hest⟩ :=
    exists_rpow_mul_norm_euclideanCauchySolutionBUCRestrictL_le (ι := ι) hα₀ hα₁ hlam K T₀
  refine ⟨2 ^ (1 + (α : ℝ) / 2) * C, by positivity, fun T hT hTT₀ a b c ha hak hbk hck t d ↦ ?_⟩
  have ht := t.property.1
  have hδT : (t : ℝ) / 2 < T := (half_lt_self ht).trans_le t.property.2
  -- The estimate on `ℝⁿ × [t/2, T]`, and the slice at `t` does not increase the norm. The
  -- restriction lemma names the time `t` by its value and membership proof, which is `t` by eta.
  have h := hest T hT hTT₀ a b c ha hak hbk hck (half_pos ht) hδT d
  have htr : ‖euclideanCauchySolutionBUCSpatialTraceL hα₀ hα₁ hT a b c ⟨lam, hlam, ha⟩ t d‖ ≤
      ‖euclideanCauchySolutionBUCRestrictL hα₀ hα₁ hT a b c ⟨lam, hlam, ha⟩ (half_pos ht) hδT d‖ :=
    (congrArg norm (spatialTraceL_euclideanCauchySolutionBUCRestrictL hα₀ hα₁ hT
      ⟨lam, hlam, ha⟩ (half_pos ht) hδT ⟨t, half_le_self ht.le, t.property.2⟩ d)).symm.trans_le
        (norm_spatialTraceL_le _ _)
  have hpow :
      (t : ℝ) ^ (1 + (α : ℝ) / 2) = 2 ^ (1 + (α : ℝ) / 2) * (t / 2) ^ (1 + (α : ℝ) / 2) := by
    rw [← Real.mul_rpow zero_le_two (half_pos ht).le, mul_div_cancel₀ _ two_ne_zero]
  rw [hpow, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left htr (by positivity)).trans h)
    (by positivity)

end Cauchy

/-! ### The terminal-value problem before the terminal time -/

section Terminal

/-- **The terminal-value solution with uniformly continuous terminal datum at a fixed time.** For
`0 ≤ t < T`, the map `(f, g) ↦ u(·, t)` sending a forcing `f ∈ C_b^{α,α/2}(ℝⁿ × [0, T])` and a
bounded uniformly continuous terminal datum `g` to the slice at time `t` of the solution of
`∂ₜu + aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u = f`, `u(·, T) = g`, as a continuous linear map into
`C_b^{2,α}(ℝⁿ)`. Its values are those of `euclideanTerminalSolutionBUC`
(`euclideanTerminalSolutionBUCSpatialTraceL_apply`), and its norm is at most
`C (T - t)^(-(1 + α/2))` (`exists_rpow_mul_norm_euclideanTerminalSolutionBUCSpatialTraceL_le`). -/
def euclideanTerminalSolutionBUCSpatialTraceL (t : Ico (0 : ℝ) T) :
    HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ →L[ℝ]
        CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ :=
  (spatialTraceL ⟨t, t.property.1, by linarith [t.property.2]⟩).comp
    (euclideanTerminalSolutionBUCRestrictL hα₀ hα₁ hT a b c ha (δ := (T - t) / 2)
      (half_pos (sub_pos.2 t.property.2)) (by linarith [t.property.1, t.property.2]))

variable {a b c}

/-- The values of the terminal-value solution at time `t` are those of the extended solution
`euclideanTerminalSolutionBUC` on the slice `ℝⁿ × {t}`. -/
@[simp]
theorem euclideanTerminalSolutionBUCSpatialTraceL_apply (t : Ico (0 : ℝ) T)
    (d : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ)
    (x : EuclideanSpace ℝ ι) :
    euclideanTerminalSolutionBUCSpatialTraceL hα₀ hα₁ hT a b c ha t d x =
      euclideanTerminalSolutionBUC hα₀ hα₁ hT a b c ha d
        (slabMk x ⟨t, Ico_subset_Icc_self t.property⟩) := by
  rw [euclideanTerminalSolutionBUCSpatialTraceL, ContinuousLinearMap.comp_apply,
    spatialTraceL_apply, euclideanTerminalSolutionBUCRestrictL_apply, inclusion_slabMk]

/-- **The slice does not depend on the restriction.** For every `0 < δ < T`, the slice at a time
`t ∈ [0, T - δ]` of the terminal-value solution on `ℝⁿ × [0, T - δ]` is the solution at time
`t`. -/
@[simp]
theorem spatialTraceL_euclideanTerminalSolutionBUCRestrictL {δ : ℝ} (hδ : 0 < δ) (hδT : δ < T)
    (t : Icc (0 : ℝ) (T - δ))
    (d : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) :
    spatialTraceL t (euclideanTerminalSolutionBUCRestrictL hα₀ hα₁ hT a b c ha hδ hδT d) =
      euclideanTerminalSolutionBUCSpatialTraceL hα₀ hα₁ hT a b c ha
        ⟨t, t.property.1, t.property.2.trans_lt (sub_lt_self _ hδ)⟩ d := by
  ext x
  rw [spatialTraceL_apply, euclideanTerminalSolutionBUCRestrictL_apply, inclusion_slabMk,
    euclideanTerminalSolutionBUCSpatialTraceL_apply]

/-- **Agreement with the classical solution.** On a bounded `C^{2,α}` terminal datum `g`, the
solution at time `t` is the slice at `t` of the solution in `C_b^{2+α,1+α/2}(ℝⁿ × [0, T])` of
`∂ₜu + aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u = f`, `u(·, T) = g`. -/
@[simp]
theorem euclideanTerminalSolutionBUCSpatialTraceL_toBUC (t : Ico (0 : ℝ) T)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ) :
    euclideanTerminalSolutionBUCSpatialTraceL hα₀ hα₁ hT a b c ha t (f, toBUC g) =
      spatialTraceL ⟨t, Ico_subset_Icc_self t.property⟩
        ((euclideanTerminalDataCLE hα₀ hα₁ hT a b c ha).symm (f, g)) := by
  ext x
  rw [euclideanTerminalSolutionBUCSpatialTraceL_apply, euclideanTerminalSolutionBUC_toBUC,
    valueL_apply, spatialTraceL_apply]

/-- **The terminal-value solution map at a fixed time is bounded from `BUC` to `C_b^{2,α}`.** For
`0 < α < 1`, an ellipticity constant `λ > 0`, a bound `K` on the Hölder norms of the coefficients
and a bound `T₀` on the horizon, there is a constant `C` such that the solution `u` of
`∂ₜu + aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u = f`, `u(·, T) = g` on `ℝⁿ × [0, T]`, `T ≤ T₀`, satisfies at every
time `0 ≤ t < T`

`(T - t)^(1 + α/2) ‖u(·, t)‖_{C_b^{2,α}} ≤ C max (‖f‖_{α,par}, ‖g‖_∞)`. -/
theorem exists_rpow_mul_norm_euclideanTerminalSolutionBUCSpatialTraceL_le {lam : ℝ}
    (hlam : 0 < lam) (K T₀ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T), T ≤ T₀ →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
        (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ),
        (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
        ∀ (t : Ico (0 : ℝ) T)
          (d : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ ×
            uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ),
          (T - t : ℝ) ^ (1 + (α : ℝ) / 2) *
              ‖euclideanTerminalSolutionBUCSpatialTraceL hα₀ hα₁ hT a b c ⟨lam, hlam, ha⟩ t d‖ ≤
            C * ‖d‖ := by
  obtain ⟨C, hC, hest⟩ :=
    exists_rpow_mul_norm_euclideanTerminalSolutionBUCRestrictL_le (ι := ι) hα₀ hα₁ hlam K T₀
  refine ⟨2 ^ (1 + (α : ℝ) / 2) * C, by positivity, fun T hT hTT₀ a b c ha hak hbk hck t d ↦ ?_⟩
  have ht := sub_pos.2 t.property.2
  have hδT : (T - t : ℝ) / 2 < T := by linarith [t.property.1]
  -- The estimate on `ℝⁿ × [0, T - (T - t)/2]`, and the slice at `t` does not increase the norm.
  -- The restriction lemma names the time `t` by its value and membership proof, which is `t` by
  -- eta.
  have h := hest T hT hTT₀ a b c ha hak hbk hck (half_pos ht) hδT d
  have htr : ‖euclideanTerminalSolutionBUCSpatialTraceL hα₀ hα₁ hT a b c ⟨lam, hlam, ha⟩ t d‖ ≤
      ‖euclideanTerminalSolutionBUCRestrictL hα₀ hα₁ hT a b c ⟨lam, hlam, ha⟩ (half_pos ht) hδT
        d‖ :=
    (congrArg norm (spatialTraceL_euclideanTerminalSolutionBUCRestrictL hα₀ hα₁ hT
      ⟨lam, hlam, ha⟩ (half_pos ht) hδT ⟨t, t.property.1, by linarith [t.property.2]⟩
        d)).symm.trans_le (norm_spatialTraceL_le _ _)
  have hpow : (T - t : ℝ) ^ (1 + (α : ℝ) / 2) =
      2 ^ (1 + (α : ℝ) / 2) * ((T - t) / 2) ^ (1 + (α : ℝ) / 2) := by
    rw [← Real.mul_rpow zero_le_two (half_pos ht).le, mul_div_cancel₀ _ two_ne_zero]
  rw [hpow, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left htr (by positivity)).trans h)
    (by positivity)

end Terminal

end TauCeti.ParabolicC2HolderSpace

namespace TauCeti.ParabolicCkHolderSpace

open Set ParabolicSpaceTime BoundedContinuousFunction
open CkHolderSpace (toBUC)
open scoped NNReal

attribute [local instance] instNormedAddCommGroupContinuousLinearMapRealId
  instNormedSpaceRealContinuousLinearMapId instNormedAddCommGroupEuclideanCovector
  instNormedSpaceEuclideanCovector instNormedAddCommGroupEuclideanHessian
  instNormedSpaceEuclideanHessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {α T : ℝ≥0} {hT : (0 : ℝ) < T}
  (hα₀ : 0 < α) (hα₁ : α < 1)
  (a : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
  (b : ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
  (c : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
  (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)

include hα₁ ha in
/-- The coefficients and the forcing of order `k`, read in `C_b^{α,α/2}`: the order-two solution
operators `TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC` and
`TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC` apply to them. -/
private theorem exists_holderSpace_coeff
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT) :
    ∃ (a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
      (b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
      (c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
      (f' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ),
      (∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
        lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ) ∧
      (∀ i j, ⇑(a' i j) = ⇑(a i j)) ∧ (∀ i, ⇑(b' i) = ⇑(b i)) ∧ ⇑c' = ⇑c ∧ ⇑f' = ⇑f := by
  choose a' haa' using fun i j ↦ exists_holderSpace_coe_eq hα₁.le (a i j)
  choose b' hbb' using fun i ↦ exists_holderSpace_coe_eq hα₁.le (b i)
  obtain ⟨c', hcc'⟩ := exists_holderSpace_coe_eq hα₁.le c
  obtain ⟨f', hff'⟩ := exists_holderSpace_coe_eq hα₁.le f
  obtain ⟨lam, hlam, h⟩ := ha
  exact ⟨a', b', c', f', ⟨lam, hlam, fun p ξ ↦ by simpa only [haa'] using h p ξ⟩, haa', hbb', hcc',
    hff'⟩

/-! ### The Cauchy problem at a positive time, at every order -/

section Cauchy

/-- **The solution with uniformly continuous initial datum at a fixed positive time, at every
order.** For coefficients `aⁱʲ`, `bⁱ`, `c` in `C_{par,b}^{k+α}(ℝⁿ × [0, T])` with `a` uniformly
elliptic and `0 < t ≤ T`, the map `(f, g) ↦ u(·, t)` sending a forcing `f ∈ C_{par,b}^{k+α}` and a
bounded uniformly continuous initial datum `g` to the slice at time `t` of the solution of
`P u = f`, `u(·, 0) = g`, as a continuous linear map into `C_b^{k+2,α}(ℝⁿ)`. Its values are those
of `TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC`
(`euclideanCauchySolutionBUCSpatialTraceL_apply`). -/
def euclideanCauchySolutionBUCSpatialTraceL (t : Ioc (0 : ℝ) T) :
    ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ →L[ℝ]
        CkHolderSpace (k + 2) α (EuclideanSpace ℝ ι) ℝ :=
  (spatialTraceL ⟨t, half_le_self t.property.1.le, t.property.2⟩).comp
    (euclideanCauchySolutionBUCRestrictL hα₀ hα₁ a b c ha (half_pos t.property.1)
      ((half_lt_self t.property.1).trans_le t.property.2))

variable {a b c}

/-- The values of the solution at time `t` are those of the solution
`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC` on the slice `ℝⁿ × {t}`, for
coefficients `a'`, `b'`, `c'` and a forcing `f'` in `C_b^{α,α/2}` with the values of `a`, `b`, `c`
and `f`. -/
theorem euclideanCauchySolutionBUCSpatialTraceL_apply
    {a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (ha' : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ)
    (haa' : ∀ i j, ⇑(a' i j) = ⇑(a i j)) (hbb' : ∀ i, ⇑(b' i) = ⇑(b i)) (hcc' : ⇑c' = ⇑c)
    {f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    {f' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ} (hff' : ⇑f' = ⇑f)
    (w : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) (t : Ioc (0 : ℝ) T)
    (x : EuclideanSpace ℝ ι) :
    euclideanCauchySolutionBUCSpatialTraceL hα₀ hα₁ a b c ha t (f, w) x =
      ParabolicC2HolderSpace.euclideanCauchySolutionBUC hα₀ hα₁ hT a' b' c' ha' (f', w)
        (slabMk x ⟨t, Ioc_subset_Icc_self t.property⟩) := by
  rw [euclideanCauchySolutionBUCSpatialTraceL, ContinuousLinearMap.comp_apply, spatialTraceL_apply,
    euclideanCauchySolutionBUCRestrictL_apply hα₀ hα₁ ha _ _ ha' haa' hbb' hcc' hff',
    inclusion_slabMk]

/-- **The slice does not depend on the restriction.** For every `0 < δ < T`, the slice at a time
`t ∈ [δ, T]` of the solution on `ℝⁿ × [δ, T]` is the solution at time `t`. -/
@[simp]
theorem spatialTraceL_euclideanCauchySolutionBUCRestrictL {δ : ℝ} (hδ : 0 < δ) (hδT : δ < T)
    (t : Icc δ T)
    (d : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) :
    spatialTraceL t (euclideanCauchySolutionBUCRestrictL hα₀ hα₁ a b c ha hδ hδT d) =
      euclideanCauchySolutionBUCSpatialTraceL hα₀ hα₁ a b c ha
        ⟨t, hδ.trans_le t.property.1, t.property.2⟩ d := by
  obtain ⟨f, w⟩ := d
  obtain ⟨a', b', c', f', ha', haa', hbb', hcc', hff'⟩ := exists_holderSpace_coeff hα₁ a b c ha f
  ext x
  rw [spatialTraceL_apply, euclideanCauchySolutionBUCRestrictL_apply hα₀ hα₁ ha hδ hδT ha' haa'
    hbb' hcc' hff', inclusion_slabMk,
    euclideanCauchySolutionBUCSpatialTraceL_apply hα₀ hα₁ ha ha' haa' hbb' hcc' hff']

/-- **Agreement with the classical solution.** On an initial datum `g ∈ C_b^{k+2,α}`, the solution
at time `t` is the slice at `t` of the solution in `C_{par,b}^{k+2+α}(ℝⁿ × [0, T])` of `P u = f`,
`u(·, 0) = g`. -/
@[simp]
theorem euclideanCauchySolutionBUCSpatialTraceL_toBUC (t : Ioc (0 : ℝ) T)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
    (g : CkHolderSpace (k + 2) α (EuclideanSpace ℝ ι) ℝ) :
    euclideanCauchySolutionBUCSpatialTraceL hα₀ hα₁ a b c ha t (f, toBUC g) =
      spatialTraceL ⟨t, Ioc_subset_Icc_self t.property⟩
        ((euclideanInitialDataCLE hα₀ hα₁ a b c ha).symm (f, g)) := by
  ext x
  rw [euclideanCauchySolutionBUCSpatialTraceL, ContinuousLinearMap.comp_apply,
    euclideanCauchySolutionBUCRestrictL_toBUC, spatialTraceL_apply, restrictL_apply,
    inclusion_slabMk, spatialTraceL_apply]

/-- **The solution map at a fixed time is bounded from `BUC` to `C_b^{k+2,α}`, at every order.**
For `0 < α < 1`, an ellipticity constant `λ > 0`, `k : ℕ`, a bound `K` on the norms of the
coefficients in `C_{par,b}^{k+α}`, a bound `T₀` on the horizon and a time `s > 0`, there is a
constant `C` such that the solution `u` of `P u = f`, `u(·, 0) = g` on `ℝⁿ × [0, T]`, `T ≤ T₀`,
satisfies at every time `s ≤ t ≤ T`

`‖u(·, t)‖_{C_b^{k+2,α}} ≤ C max (‖f‖_{k+α}, ‖g‖_∞)`. -/
theorem exists_norm_euclideanCauchySolutionBUCSpatialTraceL_le {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    (K T₀ : ℝ≥0) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T), T ≤ T₀ →
      ∀ (a : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
        (b : ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
        (c : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
        (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ),
        (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
        ∀ t : Ioc (0 : ℝ) T, s ≤ t →
          ∀ d : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT ×
              uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ,
            ‖euclideanCauchySolutionBUCSpatialTraceL hα₀ hα₁ a b c ⟨lam, hlam, ha⟩ t d‖ ≤
              C * ‖d‖ := by
  obtain ⟨C, hC, hest⟩ :=
    exists_norm_euclideanCauchySolutionBUCRestrictL_le (ι := ι) hα₀ hα₁ hlam k K T₀ (half_pos hs)
  refine ⟨C, hC, fun T hT hTT₀ a b c ha hak hbk hck t hst d ↦ ?_⟩
  -- The slice at `t` of the solution on `ℝⁿ × [s/2, T]`, which does not increase the norm.
  have hδT : s / 2 < T := (half_lt_self hs).trans_le (hst.trans t.property.2)
  have h := spatialTraceL_euclideanCauchySolutionBUCRestrictL hα₀ hα₁ (b := b) (c := c)
    ⟨lam, hlam, ha⟩
    (half_pos hs) hδT ⟨t, (half_le_self hs.le).trans hst, t.property.2⟩ d
  -- `h` names the time `t` by its value and membership proof, which is `t` by eta.
  exact ((congrArg norm h).symm.trans_le (norm_spatialTraceL_le _ _)).trans
    (hest T hT hTT₀ hδT a b c ha hak hbk hck d)

end Cauchy

/-! ### The terminal-value problem before the terminal time, at every order -/

section Terminal

/-- **The terminal-value solution with uniformly continuous terminal datum at a fixed time, at every
order.** For coefficients `aⁱʲ`, `bⁱ`, `c` in `C_{par,b}^{k+α}(ℝⁿ × [0, T])` with `a` uniformly
elliptic and `0 ≤ t < T`, the map `(f, g) ↦ u(·, t)` sending a forcing `f ∈ C_{par,b}^{k+α}` and a
bounded uniformly continuous terminal datum `g` to the slice at time `t` of the solution of
`∂ₜu + aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u = f`, `u(·, T) = g`, as a continuous linear map into
`C_b^{k+2,α}(ℝⁿ)`. Its values are those of
`TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC`
(`euclideanTerminalSolutionBUCSpatialTraceL_apply`). -/
def euclideanTerminalSolutionBUCSpatialTraceL (t : Ico (0 : ℝ) T) :
    ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ →L[ℝ]
        CkHolderSpace (k + 2) α (EuclideanSpace ℝ ι) ℝ :=
  (spatialTraceL ⟨t, t.property.1, by linarith [t.property.2]⟩).comp
    (euclideanTerminalSolutionBUCRestrictL hα₀ hα₁ a b c ha (δ := (T - t) / 2)
      (half_pos (sub_pos.2 t.property.2)) (by linarith [t.property.1, t.property.2]))

variable {a b c}

/-- The values of the terminal-value solution at time `t` are those of the solution
`TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC` on the slice `ℝⁿ × {t}`, for
coefficients `a'`, `b'`, `c'` and a forcing `f'` in `C_b^{α,α/2}` with the values of `a`, `b`, `c`
and `f`. -/
theorem euclideanTerminalSolutionBUCSpatialTraceL_apply
    {a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (ha' : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ)
    (haa' : ∀ i j, ⇑(a' i j) = ⇑(a i j)) (hbb' : ∀ i, ⇑(b' i) = ⇑(b i)) (hcc' : ⇑c' = ⇑c)
    {f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    {f' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ} (hff' : ⇑f' = ⇑f)
    (w : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) (t : Ico (0 : ℝ) T)
    (x : EuclideanSpace ℝ ι) :
    euclideanTerminalSolutionBUCSpatialTraceL hα₀ hα₁ a b c ha t (f, w) x =
      ParabolicC2HolderSpace.euclideanTerminalSolutionBUC hα₀ hα₁ hT a' b' c' ha' (f', w)
        (slabMk x ⟨t, Ico_subset_Icc_self t.property⟩) := by
  rw [euclideanTerminalSolutionBUCSpatialTraceL, ContinuousLinearMap.comp_apply,
    spatialTraceL_apply,
    euclideanTerminalSolutionBUCRestrictL_apply hα₀ hα₁ ha _ _ ha' haa' hbb' hcc' hff',
    inclusion_slabMk]

/-- **The slice does not depend on the restriction.** For every `0 < δ < T`, the slice at a time
`t ∈ [0, T - δ]` of the terminal-value solution on `ℝⁿ × [0, T - δ]` is the solution at time
`t`. -/
@[simp]
theorem spatialTraceL_euclideanTerminalSolutionBUCRestrictL {δ : ℝ} (hδ : 0 < δ) (hδT : δ < T)
    (t : Icc (0 : ℝ) (T - δ))
    (d : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT ×
      uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) :
    spatialTraceL t (euclideanTerminalSolutionBUCRestrictL hα₀ hα₁ a b c ha hδ hδT d) =
      euclideanTerminalSolutionBUCSpatialTraceL hα₀ hα₁ a b c ha
        ⟨t, t.property.1, t.property.2.trans_lt (sub_lt_self _ hδ)⟩ d := by
  obtain ⟨f, w⟩ := d
  obtain ⟨a', b', c', f', ha', haa', hbb', hcc', hff'⟩ := exists_holderSpace_coeff hα₁ a b c ha f
  ext x
  rw [spatialTraceL_apply, euclideanTerminalSolutionBUCRestrictL_apply hα₀ hα₁ ha hδ hδT ha' haa'
    hbb' hcc' hff', inclusion_slabMk,
    euclideanTerminalSolutionBUCSpatialTraceL_apply hα₀ hα₁ ha ha' haa' hbb' hcc' hff']

/-- **Agreement with the classical solution.** On a terminal datum `g ∈ C_b^{k+2,α}`, the solution
at time `t` is the slice at `t` of the solution in `C_{par,b}^{k+2+α}(ℝⁿ × [0, T])` of
`∂ₜu + aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u = f`, `u(·, T) = g`. -/
@[simp]
theorem euclideanTerminalSolutionBUCSpatialTraceL_toBUC (t : Ico (0 : ℝ) T)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
    (g : CkHolderSpace (k + 2) α (EuclideanSpace ℝ ι) ℝ) :
    euclideanTerminalSolutionBUCSpatialTraceL hα₀ hα₁ a b c ha t (f, toBUC g) =
      spatialTraceL ⟨t, Ico_subset_Icc_self t.property⟩
        ((euclideanTerminalDataCLE hα₀ hα₁ a b c ha).symm (f, g)) := by
  ext x
  rw [euclideanTerminalSolutionBUCSpatialTraceL, ContinuousLinearMap.comp_apply,
    euclideanTerminalSolutionBUCRestrictL_toBUC, spatialTraceL_apply, restrictL_apply,
    inclusion_slabMk, spatialTraceL_apply]

/-- **The terminal-value solution map at a fixed time is bounded from `BUC` to `C_b^{k+2,α}`, at
every order.** For `0 < α < 1`, an ellipticity constant `λ > 0`, `k : ℕ`, a bound `K` on the norms
of the coefficients in `C_{par,b}^{k+α}`, a bound `T₀` on the horizon and a time `s > 0`, there is a
constant `C` such that the solution `u` of `∂ₜu + aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u = f`, `u(·, T) = g` on
`ℝⁿ × [0, T]`, `T ≤ T₀`, satisfies at every time `0 ≤ t ≤ T - s`

`‖u(·, t)‖_{C_b^{k+2,α}} ≤ C max (‖f‖_{k+α}, ‖g‖_∞)`. -/
theorem exists_norm_euclideanTerminalSolutionBUCSpatialTraceL_le {lam : ℝ} (hlam : 0 < lam)
    (k : ℕ) (K T₀ : ℝ≥0) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T), T ≤ T₀ →
      ∀ (a : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
        (b : ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
        (c : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
        (ha : ∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ),
        (∀ i j, ‖a i j‖ ≤ K) → (∀ i, ‖b i‖ ≤ K) → ‖c‖ ≤ K →
        ∀ t : Ico (0 : ℝ) T, s ≤ T - t →
          ∀ d : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT ×
              uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ,
            ‖euclideanTerminalSolutionBUCSpatialTraceL hα₀ hα₁ a b c ⟨lam, hlam, ha⟩ t d‖ ≤
              C * ‖d‖ := by
  obtain ⟨C, hC, hest⟩ :=
    exists_norm_euclideanTerminalSolutionBUCRestrictL_le (ι := ι) hα₀ hα₁ hlam k K T₀
      (half_pos hs)
  refine ⟨C, hC, fun T hT hTT₀ a b c ha hak hbk hck t hst d ↦ ?_⟩
  -- The slice at `t` of the solution on `ℝⁿ × [0, T - s/2]`, which does not increase the norm.
  have hδT : s / 2 < T := by linarith [t.property.1]
  have h := spatialTraceL_euclideanTerminalSolutionBUCRestrictL hα₀ hα₁ (b := b) (c := c)
    ⟨lam, hlam, ha⟩
    (half_pos hs) hδT ⟨t, t.property.1, by linarith⟩ d
  -- `h` names the time `t` by its value and membership proof, which is `t` by eta.
  exact ((congrArg norm h).symm.trans_le (norm_spatialTraceL_le _ _)).trans
    (hest T hT hTT₀ hδT a b c ha hak hbk hck d)

end Terminal

end TauCeti.ParabolicCkHolderSpace
