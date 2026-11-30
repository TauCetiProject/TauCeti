/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Dynamics.Ergodic.Action.Factor
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# The `Lᵖ` pullback representation of a measure-preserving monoid action

Let a monoid `M` act on a measurable space `X`, preserving a measure `μ`:
`hμ : ∀ m, MeasurePreserving (m • ·) μ μ`. The Koopman operator of `m` on `Lp E p μ` is the
pullback `C_m f = f ∘ (m • ·)`, Mathlib's `Lp.compMeasurePreservingₗᵢ`. Pullbacks compose in the
reverse order, `C_(m * n) = C_n ∘ C_m`, so `op m ↦ C_m` is a representation of the opposite
monoid `Mᵐᵒᵖ` by isometries, `TauCeti.lpPullback 𝕜 E p μ hμ`. Its invariant vectors are the
classes `f` with `f (m • x) = f x` almost everywhere for every `m`. For a group, the usual
representation `TauCeti.lpKoopman`, `π(g) f = f ∘ (g⁻¹ • ·)`, is defined as the restriction of
this one along `g ↦ op g⁻¹`, so that `π(g) = C_(g⁻¹)` (`TauCeti.lpKoopman_apply_eq_lpPullback`).

## Main definitions

* `TauCeti.lpPullback 𝕜 E p μ hμ`: the representation `op m ↦ (f ↦ f ∘ (m • ·))` of `Mᵐᵒᵖ` on
  `Lp E p μ`.

## Main results

* `TauCeti.lpPullback_op_mul`: `C_(m * n) = C_n ∘ C_m`.
* `TauCeti.norm_lpPullback_apply`: each `C_m` is an isometry.
* `TauCeti.mem_invariants_lpPullback_iff`: the invariant vectors.
* `TauCeti.IsFactorMapSMul.lpPullback_compMeasurePreserving`,
  `TauCeti.IsFactorMapSMul.compMeasurePreserving_mem_invariants`: pulling back along a factor map
  intertwines the pullback representations, so it sends invariant vectors to invariant vectors.
-/

public section

namespace TauCeti

open MeasureTheory MulOpposite Filter
open scoped ENNReal

variable {M X 𝕜 E : Type*} [Monoid M] [MulAction M X] [MeasurableSpace X] [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) (hμ : ∀ m : M, MeasurePreserving (m • ·) μ μ)

variable (𝕜 E) in
/-- The `Lᵖ` pullback representation of a measure-preserving monoid action: the opposite monoid
acts by the Koopman operators `C_m f = f ∘ (m • ·)`. -/
noncomputable def lpPullback : ContRepresentation 𝕜 Mᵐᵒᵖ (Lp E p μ) :=
  .ofMonoidHom
    { toFun m := (Lp.compMeasurePreservingₗᵢ 𝕜 (m.unop • ·) (hμ m.unop)).toContinuousLinearMap
      map_one' := by
        ext f : 1
        simp only [unop_one, one_smul, LinearIsometry.coe_toContinuousLinearMap,
          Lp.compMeasurePreservingₗᵢ_apply, one_apply_eq_self]
        exact Lp.compMeasurePreserving_id_apply f
      map_mul' m n := by
        ext f : 1
        have : (fun x : X ↦ (m * n).unop • x) = (n.unop • ·) ∘ (m.unop • ·) := by
          ext x
          simp [mul_smul]
        simp only [LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply,
          mul_apply_eq_comp, this]
        exact Lp.compMeasurePreserving_comp_apply f (hμ n.unop) (hμ m.unop) }

variable {p μ hμ}

/-- `C_m` is the pullback along `x ↦ m • x`. -/
theorem lpPullback_apply (m : Mᵐᵒᵖ) (f : Lp E p μ) :
    lpPullback 𝕜 E p μ hμ m f = Lp.compMeasurePreserving (m.unop • ·) (hμ m.unop) f :=
  (rfl)

/-- `(C_m f)(x) = f (m • x)` for almost every `x`. -/
theorem coeFn_lpPullback (m : Mᵐᵒᵖ) (f : Lp E p μ) :
    lpPullback 𝕜 E p μ hμ m f =ᵐ[μ] fun x ↦ f (m.unop • x) :=
  Lp.coeFn_compMeasurePreserving f (hμ m.unop)

/-- **Pullbacks compose in the reverse order.** `C_(m * n) = C_n ∘ C_m`. -/
theorem lpPullback_op_mul (m n : M) (f : Lp E p μ) :
    lpPullback 𝕜 E p μ hμ (op (m * n)) f =
      lpPullback 𝕜 E p μ hμ (op n) (lpPullback 𝕜 E p μ hμ (op m) f) := by
  rw [op_mul, map_mul, mul_apply_eq_comp]

/-- Each `C_m` is an isometry. -/
@[simp]
theorem norm_lpPullback_apply (m : Mᵐᵒᵖ) (f : Lp E p μ) : ‖lpPullback 𝕜 E p μ hμ m f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (hμ m.unop)

/-- `C_m` sends the indicator of a measurable set `A` to the indicator of `(m • ·)⁻¹' A`. -/
theorem lpPullback_indicatorConstLp {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (c : E)
    (m : Mᵐᵒᵖ) :
    lpPullback 𝕜 E p μ hμ m (indicatorConstLp p hA hμA c) =
      indicatorConstLp p (hA.preimage (hμ m.unop).measurable)
        (by rwa [(hμ m.unop).measure_preimage hA.nullMeasurableSet]) c :=
  Lp.indicatorConstLp_compMeasurePreserving hA hμA c (hμ m.unop)

/-- **The invariants of the pullback representation.** A class `f ∈ Lᵖ` is fixed by every `C_m`
exactly when `f (m • x) = f x` for almost every `x`, for every `m`. -/
theorem mem_invariants_lpPullback_iff {f : Lp E p μ} :
    f ∈ (lpPullback 𝕜 E p μ hμ).invariants ↔ ∀ m : M, (fun x ↦ f (m • x)) =ᵐ[μ] f := by
  rw [ContRepresentation.mem_invariants, opEquiv.symm.forall_congr_left]
  refine forall_congr' fun m ↦ ?_
  rw [Lp.ext_iff]
  exact (coeFn_lpPullback (𝕜 := 𝕜) (hμ := hμ) (op m) f).congr_left

namespace IsFactorMapSMul

variable {Y : Type*} [MulAction M Y] [MeasurableSpace Y] {ν : Measure Y} {π : X → Y}

/-- **Factor compatibility.** Pulling back along a factor map `π` of the actions intertwines the
pullback representations: `C_m (f ∘ π) = (C_m f) ∘ π`. -/
theorem lpPullback_compMeasurePreserving (h : IsFactorMapSMul M π μ ν)
    (hν : ∀ m : M, MeasurePreserving (m • ·) ν ν) (m : Mᵐᵒᵖ) (f : Lp E p ν) :
    lpPullback 𝕜 E p μ hμ m (Lp.compMeasurePreserving π h.measurePreserving f) =
      Lp.compMeasurePreserving π h.measurePreserving (lpPullback 𝕜 E p ν hν m f) := by
  have hπ := h.measurePreserving
  refine Lp.ext ?_
  have hL := (coeFn_lpPullback (𝕜 := 𝕜) (hμ := hμ) m (Lp.compMeasurePreserving π hπ f)).trans
    ((hμ m.unop).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hπ))
  have hR := (Lp.coeFn_compMeasurePreserving (lpPullback 𝕜 E p ν hν m f) hπ).trans
    (hπ.quasiMeasurePreserving.ae_eq_comp (coeFn_lpPullback (hμ := hν) m f))
  refine hL.trans (EventuallyEq.trans ?_ hR.symm)
  filter_upwards [h.comp_smul_ae_eq m.unop] with x hx
  exact congrArg f hx

/-- Pulling back an invariant vector along a factor map of the actions gives an invariant
vector. -/
theorem compMeasurePreserving_mem_invariants (h : IsFactorMapSMul M π μ ν)
    {hν : ∀ m : M, MeasurePreserving (m • ·) ν ν} {f : Lp E p ν}
    (hf : f ∈ (lpPullback 𝕜 E p ν hν).invariants) :
    Lp.compMeasurePreserving π h.measurePreserving f ∈ (lpPullback 𝕜 E p μ hμ).invariants :=
  (ContRepresentation.mem_invariants _).2 fun m ↦ by
    rw [h.lpPullback_compMeasurePreserving hν, (ContRepresentation.mem_invariants _).1 hf m]

end IsFactorMapSMul

end TauCeti
