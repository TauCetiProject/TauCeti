/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.ContinuousMap.ExtendZero

/-!
# Cycles of absolutely continuous curves

A contour cycle is a finite formal `ℤ`-linear combination of closed absolutely continuous curves.
This file packages that definition as the free abelian group on parametrized closed curves and
extends the contour integral and winding number additively from curves to cycles.

Individual curves remain functions on real intervals, as elsewhere in the contour library. The
small `AbsolutelyContinuousClosedCurve` bundle exists only because `FreeAddCommGroup` needs a type
of generators; it records exactly an interval-restricted function, its oriented parameter interval,
its regularity, and its closedness. Its canonical extension to `ℝ` lets existing raw-function
contour results apply directly. In particular, it does not introduce a second notion of contour
integral.

Absolute continuity is the regularity under which the contour integrand `t ↦ γ' t • f (γ t)` of a
continuous `f` is interval-integrable: the derivative exists almost everywhere and is
interval-integrable. For `f` with values in a complete space, its integral is the contour integral
`∫ t in a..b, γ' t • f (γ t)`; for an incomplete codomain the Bochner integral is the junk value
`0`. Every piecewise-`C¹` curve is absolutely continuous
(`TauCeti.IsPiecewiseC1On.absolutelyContinuousOnInterval`), so the closed piecewise-`C¹` curves —
circles, polygons, sector boundaries — are generators. Statements that need more of a generator,
such as the principal-value theorems for immersed curves, ask for it as a hypothesis on the
support of the cycle.

The geometric trace of a cycle is the union of the images of the generators with nonzero
coefficient. Thus cancellation removes a curve from the trace, just as it removes that curve's
contribution to every additive invariant.

## Main definitions

* `TauCeti.Contour.AbsolutelyContinuousClosedCurve` — a closed absolutely continuous parametrized
  curve.
* `TauCeti.Contour.Cycle` — the free abelian group on such curves.
* `TauCeti.Contour.Cycle.trace` — the geometric trace of a cycle.
* `TauCeti.Contour.Cycle.integral` — the additive extension of the contour integral.
* `TauCeti.Contour.Cycle.integral_of_not_completeSpace`: in an incomplete codomain every integral
  over a cycle is `0`.
* `TauCeti.Contour.Cycle.integral_comp_comm_of_continuousOn`: continuous linear maps between
  complex Banach spaces commute with cycle integration for functions continuous on the trace.
* `TauCeti.Contour.Cycle.integral_comp_comm`: the same maps commute with the integral
  of a vector-valued function over a cycle, when its contour integrand is integrable.
* `TauCeti.Contour.Cycle.integral_zero`, `TauCeti.Contour.Cycle.integral_congr`,
  `TauCeti.Contour.Cycle.integral_add`,
  `TauCeti.Contour.Cycle.integral_sub`, `TauCeti.Contour.Cycle.integral_finsetSum`,
  `TauCeti.Contour.Cycle.integral_smul`: the integral depends only on the integrand on the trace,
  and is linear in integrands continuous there.
* `TauCeti.Contour.Cycle.integral_add_of_intervalIntegrable`: additivity holds whenever both
  contour integrands are interval-integrable on each supporting curve.
* `TauCeti.Contour.Cycle.integral_smul_const`: the integral of a scalar function times a constant
  vector.
* `TauCeti.Contour.Cycle.norm_integral_le_of_norm_le_const`: a bound for the integrand on the
  trace, times the length of the cycle, bounds the integral.
* `TauCeti.Contour.Cycle.exists_continuousLinearMap_eq_integral_smul`: integration against `f`
  is bounded on continuous functions on the trace if `t ↦ γ' t • f (γ t)` is interval-integrable
  on each supporting curve.
* `TauCeti.Contour.Cycle.windingNumber` — the additive extension of the winding number.
* `TauCeti.Contour.Cycle.IsIn` and `TauCeti.Contour.Cycle.IsNullHomologous` — the cycle-level
  domain and null-homology predicates.

## References

* N. Hungerbühler and M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, Definition 2.1 and Theorem 3.3.
* L. Ahlfors, *Complex Analysis*, Chapter 4.
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral

open scoped Interval

namespace TauCeti.Contour

/-- A parametrized closed absolutely continuous curve on an oriented real interval. The
parametrization is stored only on its interval, so curves cannot differ merely in irrelevant values
outside it. -/
structure AbsolutelyContinuousClosedCurve where
  /-- The initial parameter. -/
  a : ℝ
  /-- The terminal parameter. -/
  b : ℝ
  /-- The interval-restricted parametrization of the curve. -/
  toFun : uIcc a b → ℂ
  /-- Absolute continuity on the parameter interval. -/
  absolutelyContinuousOnInterval :
    AbsolutelyContinuousOnInterval (Function.extend Subtype.val toFun 0) a b
  /-- The parametrization has equal endpoints. -/
  source_eq_target :
    Function.extend Subtype.val toFun 0 a = Function.extend Subtype.val toFun 0 b

namespace AbsolutelyContinuousClosedCurve

/-- A closed curve coerces to the canonical extension of its parametrization to `ℝ`. -/
instance : CoeFun AbsolutelyContinuousClosedCurve fun _ ↦ ℝ → ℂ :=
  ⟨fun γ ↦ Function.extend Subtype.val γ.toFun 0⟩

/-- On its parameter interval, a closed curve's coercion agrees with its stored function. -/
theorem coe_apply (γ : AbsolutelyContinuousClosedCurve) (t : uIcc γ.a γ.b) : γ t = γ.toFun t :=
  Subtype.val_injective.extend_apply γ.toFun 0 t

/-- Outside its parameter interval `uIcc γ.a γ.b`, the canonical extension of a bundled closed curve
to `ℝ` vanishes. -/
theorem coe_apply_of_notMem (γ : AbsolutelyContinuousClosedCurve) {t : ℝ}
    (ht : t ∉ uIcc γ.a γ.b) : γ t = 0 :=
  Function.extend_apply' _ _ _ fun ⟨s, hs⟩ ↦ ht (hs ▸ s.property)

/-- **Extensionality.** Two bundled curves are equal when they have the same endpoints and agree on
the parameter interval. -/
@[ext (iff := false)]
theorem ext {γ δ : AbsolutelyContinuousClosedCurve} (ha : γ.a = δ.a) (hb : γ.b = δ.b)
    (h : EqOn γ δ (uIcc γ.a γ.b)) : γ = δ := by
  obtain ⟨a, b, f, hf, hfc⟩ := γ
  obtain ⟨a', b', g, hg, hgc⟩ := δ
  dsimp only at ha hb
  subst ha hb
  congr
  funext t
  simpa only [Subtype.val_injective.extend_apply] using h t.property

/-- Bundle a raw closed absolutely continuous curve by restricting it to its parameter interval. -/
def of {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    AbsolutelyContinuousClosedCurve where
  a := a
  b := b
  toFun t := γ t
  absolutelyContinuousOnInterval := hγ.congr fun t ht ↦
    (Subtype.val_injective.extend_apply (fun t : uIcc a b ↦ γ t) 0 ⟨t, ht⟩).symm
  source_eq_target := by
    calc
      Function.extend Subtype.val (fun t : uIcc a b ↦ γ t) 0 a =
          γ (⟨a, left_mem_uIcc⟩ : uIcc a b) :=
        Subtype.val_injective.extend_apply (fun t : uIcc a b ↦ γ t) 0
          ⟨a, left_mem_uIcc⟩
      _ = γ (⟨b, right_mem_uIcc⟩ : uIcc a b) := hclosed
      _ = Function.extend Subtype.val (fun t : uIcc a b ↦ γ t) 0 b :=
        (Subtype.val_injective.extend_apply (fun t : uIcc a b ↦ γ t) 0
          ⟨b, right_mem_uIcc⟩).symm

/-- Bundling a raw curve preserves its initial parameter. -/
@[simp]
theorem of_a {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) :
    (of γ hγ hclosed).a = a := (rfl)

/-- Bundling a raw curve preserves its terminal parameter. -/
@[simp]
theorem of_b {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) :
    (of γ hγ hclosed).b = b := (rfl)

/-- Bundling a raw curve preserves its values on the parameter interval. -/
@[simp]
theorem of_apply {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) {t : ℝ} (ht : t ∈ uIcc a b) :
    of γ hγ hclosed t = γ t := by
  exact coe_apply (of γ hγ hclosed) ⟨t, ht⟩

/-- Bundling a raw curve agrees with it on the parameter interval, as functions. The congruence
lemmas for contour integrals, winding numbers and principal values take this on `uIoo a b`. -/
theorem eqOn_of {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) : EqOn (of γ hγ hclosed) γ (uIcc a b) :=
  fun _ ht ↦ of_apply γ hγ hclosed ht

/-- Bundling a raw curve preserves its interval image. -/
@[simp]
theorem image_of {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) :
    of γ hγ hclosed '' uIcc a b = γ '' uIcc a b := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (of_apply γ hγ hclosed ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, of_apply γ hγ hclosed ht⟩

/-- Bundling a raw curve preserves the set into which it maps its parameter interval. -/
@[simp]
theorem mapsTo_of_iff {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (Ω : Set ℂ) :
    MapsTo (of γ hγ hclosed) (uIcc a b) Ω ↔ MapsTo γ (uIcc a b) Ω := by
  rw [Set.mapsTo_iff_image_subset, Set.mapsTo_iff_image_subset, image_of]

/-- Bundling a raw curve preserves its contour integral. -/
@[simp]
theorem integral_of {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) :
    (∫ t in a..b, deriv (of γ hγ hclosed) t • f (of γ hγ hclosed t)) =
      ∫ t in a..b, deriv γ t • f (γ t) := by
  have heq := (eqOn_of γ hγ hclosed).mono uIoo_subset_uIcc_self
  exact intervalIntegral.integral_congr_uIoo fun t ht ↦ by
    rw [heq ht, heq.deriv isOpen_Ioo ht]

/-- Bundling a raw curve preserves its winding number. -/
@[simp]
theorem windingNumber_of {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (z₀ : ℂ) :
    TauCeti.Contour.windingNumber (of γ hγ hclosed) a b z₀ =
      TauCeti.Contour.windingNumber γ a b z₀ := by
  exact TauCeti.Contour.windingNumber_congr_curve
    ((eqOn_of γ hγ hclosed).mono uIoo_subset_uIcc_self)

/-- Bundling a raw curve preserves null-homology. -/
@[simp]
theorem isNullHomologous_of_iff {a b : ℝ} (γ : ℝ → ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) (Ω : Set ℂ) :
    TauCeti.Contour.IsNullHomologous (of γ hγ hclosed) a b Ω ↔
      TauCeti.Contour.IsNullHomologous γ a b Ω := by
  simp only [TauCeti.Contour.isNullHomologous_iff, windingNumber_of]

/-- The underlying parametrization is continuous on its parameter interval. -/
theorem continuousOn (γ : AbsolutelyContinuousClosedCurve) : ContinuousOn γ (uIcc γ.a γ.b) :=
  γ.absolutelyContinuousOnInterval.continuousOn

/-- The derivative of a closed absolutely continuous curve is interval-integrable. -/
theorem intervalIntegrable_deriv (γ : AbsolutelyContinuousClosedCurve) :
    IntervalIntegrable (fun t ↦ deriv γ t) volume γ.a γ.b :=
  γ.absolutelyContinuousOnInterval.intervalIntegrable_deriv_of_finiteDimensional

end AbsolutelyContinuousClosedCurve

/-- A contour cycle is a finite formal `ℤ`-linear combination of closed absolutely continuous
curves. -/
abbrev Cycle : Type := FreeAddCommGroup AbsolutelyContinuousClosedCurve

namespace Cycle

/-- The geometric trace of a cycle: the union of the images of the curves occurring with nonzero
coefficient. -/
def trace (C : Cycle) : Set ℂ :=
  ⋃ γ ∈ FreeAddCommGroup.support C, γ '' uIcc γ.a γ.b

/-- Membership in the trace means membership in the image of a generator with nonzero
coefficient. -/
@[simp]
theorem mem_trace_iff {C : Cycle} {z : ℂ} :
    z ∈ trace C ↔ ∃ γ ∈ FreeAddCommGroup.support C, z ∈ γ '' uIcc γ.a γ.b := by
  simp only [trace, mem_iUnion, exists_prop]

/-- A point outside the trace of a cycle is avoided by every curve in its canonical support. -/
theorem avoids_of_mem_support {C : Cycle} {z : ℂ} (hz : z ∉ trace C)
    {γ : AbsolutelyContinuousClosedCurve} (hγ : γ ∈ FreeAddCommGroup.support C) :
    ∀ t ∈ uIcc γ.a γ.b, γ t ≠ z := by
  intro t ht htz
  exact hz (mem_trace_iff.mpr ⟨γ, hγ, t, ht, htz⟩)

/-- The trace of a contour cycle is compact. -/
theorem isCompact_trace (C : Cycle) : IsCompact (trace C) := by
  rw [trace]
  exact (FreeAddCommGroup.support C).isCompact_biUnion fun γ _ ↦
    isCompact_uIcc.image_of_continuousOn γ.continuousOn

/-- The zero cycle has empty trace. -/
@[simp]
theorem trace_zero : trace (0 : Cycle) = ∅ := by
  simp [trace]

/-- The trace of a single generator is its image on its parameter interval. -/
@[simp]
theorem trace_of (γ : AbsolutelyContinuousClosedCurve) :
    trace (FreeAddCommGroup.of γ) = γ '' uIcc γ.a γ.b := by
  simp [trace]

/-- The trace of a raw curve bundled as a one-generator cycle is its raw interval image. -/
theorem trace_of_raw {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) :
    trace (FreeAddCommGroup.of (AbsolutelyContinuousClosedCurve.of γ hγ hclosed)) =
      γ '' uIcc a b := by
  rw [trace_of]
  simpa only [AbsolutelyContinuousClosedCurve.of_a, AbsolutelyContinuousClosedCurve.of_b] using
    AbsolutelyContinuousClosedCurve.image_of γ hγ hclosed

/-- Negating every coefficient does not change the trace. -/
@[simp]
theorem trace_neg (C : Cycle) : trace (-C) = trace C := by
  simp [trace]

/-- The trace of a sum is contained in the union of the traces. Equality can fail when a generator
occurs with opposite coefficients and cancels. -/
theorem trace_add_subset (C D : Cycle) : trace (C + D) ⊆ trace C ∪ trace D := by
  classical
  intro z hz
  rw [mem_trace_iff] at hz
  obtain ⟨γ, hγ, hz⟩ := hz
  rcases Finset.mem_union.mp (FreeAddCommGroup.support_add C D hγ) with hγC | hγD
  · exact Set.mem_union_left _ (mem_trace_iff.mpr ⟨γ, hγC, hz⟩)
  · exact Set.mem_union_right _ (mem_trace_iff.mpr ⟨γ, hγD, hz⟩)

/-- The trace of a difference is contained in the union of the traces. -/
theorem trace_sub_subset (C D : Cycle) : trace (C - D) ⊆ trace C ∪ trace D := by
  rw [sub_eq_add_neg, ← trace_neg D]
  exact trace_add_subset C (-D)

/-- The trace of a finite sum of cycles is contained in the union of the traces. -/
theorem trace_sum_subset {ι : Type*} (s : Finset ι) (C : ι → Cycle) :
    trace (∑ i ∈ s, C i) ⊆ ⋃ i ∈ s, trace (C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (trace_add_subset _ _).trans (union_subset_union_right _ ih)

/-- A nonzero integer multiple has the same trace as the original cycle. -/
theorem trace_zsmul (C : Cycle) {n : ℤ} (hn : n ≠ 0) : trace (n • C) = trace C := by
  simp [trace, hn]

/-- A cycle lies in `Ω` when its geometric trace is contained in `Ω`. -/
def IsIn (C : Cycle) (Ω : Set ℂ) : Prop :=
  trace C ⊆ Ω

/-- Restatement of cycle containment in terms of its trace. -/
theorem isIn_iff {C : Cycle} {Ω : Set ℂ} : IsIn C Ω ↔ trace C ⊆ Ω :=
  Iff.rfl

/-- A raw curve bundled as a one-generator cycle lies in `Ω` exactly when it maps its interval
into `Ω`. -/
theorem isIn_of_raw_iff {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (Ω : Set ℂ) :
    IsIn (FreeAddCommGroup.of (AbsolutelyContinuousClosedCurve.of γ hγ hclosed)) Ω ↔
      MapsTo γ (uIcc a b) Ω := by
  rw [isIn_iff, trace_of, ← Set.mapsTo_iff_image_subset]
  simpa only [AbsolutelyContinuousClosedCurve.of_a, AbsolutelyContinuousClosedCurve.of_b] using
    AbsolutelyContinuousClosedCurve.mapsTo_of_iff γ hγ hclosed Ω

/-- A one-generator cycle lies in `Ω` exactly when its parametrization maps its interval into
`Ω`. -/
@[simp]
theorem isIn_of_iff {γ : AbsolutelyContinuousClosedCurve} {Ω : Set ℂ} :
    IsIn (FreeAddCommGroup.of γ) Ω ↔ MapsTo γ (uIcc γ.a γ.b) Ω := by
  simpa [isIn_iff] using
    (Set.mapsTo_iff_image_subset (f := γ) (s := uIcc γ.a γ.b) (t := Ω)).symm

/-- The zero cycle lies in every set. -/
@[simp]
theorem IsIn.zero (Ω : Set ℂ) : IsIn (0 : Cycle) Ω := by
  simp [isIn_iff]

/-- A sum of two cycles in `Ω` is in `Ω`. -/
theorem IsIn.add {C D : Cycle} {Ω : Set ℂ} (hC : IsIn C Ω) (hD : IsIn D Ω) :
    IsIn (C + D) Ω := by
  rw [isIn_iff] at hC hD ⊢
  exact (trace_add_subset C D).trans (union_subset hC hD)

/-- Each curve of the canonical support of a cycle in `Ω` maps its parameter interval into `Ω`. -/
theorem IsIn.mapsTo_of_mem_support {C : Cycle} {Ω : Set ℂ} (hC : IsIn C Ω)
    {γ : AbsolutelyContinuousClosedCurve} (hγ : γ ∈ FreeAddCommGroup.support C) :
    MapsTo γ (uIcc γ.a γ.b) Ω := fun t ht ↦ isIn_iff.mp hC (mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩)

/-- A cycle in `Ω` lies in every larger set. -/
theorem IsIn.mono {C : Cycle} {Ω Ω' : Set ℂ} (hC : IsIn C Ω) (hΩ : Ω ⊆ Ω') : IsIn C Ω' :=
  hC.trans hΩ

/-- Negation preserves containment in a set. -/
@[simp]
theorem isIn_neg_iff {C : Cycle} {Ω : Set ℂ} : IsIn (-C) Ω ↔ IsIn C Ω := by
  simp [isIn_iff]

/-- A difference of two cycles in `Ω` is in `Ω`. -/
theorem IsIn.sub {C D : Cycle} {Ω : Set ℂ} (hC : IsIn C Ω) (hD : IsIn D Ω) :
    IsIn (C - D) Ω := by
  rw [sub_eq_add_neg]
  exact hC.add (isIn_neg_iff.mpr hD)

/-- Every integer multiple of a cycle in `Ω` is in `Ω`. -/
theorem IsIn.zsmul {C : Cycle} {Ω : Set ℂ} (hC : IsIn C Ω) (n : ℤ) : IsIn (n • C) Ω := by
  rw [isIn_iff] at hC
  by_cases hn : n = 0
  · subst n
    simpa only [zero_zsmul] using IsIn.zero Ω
  · rw [isIn_iff, trace_zsmul C hn]
    exact hC

/-- The integral of `f` over a cycle, obtained by additively extending the raw contour integral
`∫ t in γ.a..γ.b, deriv γ t • f (γ t)` from generators. -/
def integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) : Cycle →+ E :=
  FreeAddCommGroup.lift
    fun γ : AbsolutelyContinuousClosedCurve ↦ ∫ t in γ.a..γ.b, deriv γ t • f (γ t)

/-- Integrating over a raw curve bundled as a one-generator cycle gives its raw contour integral. -/
theorem integral_of_raw {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) :
    integral f (FreeAddCommGroup.of (AbsolutelyContinuousClosedCurve.of γ hγ hclosed)) =
      ∫ t in a..b, deriv γ t • f (γ t) := by
  rw [integral, FreeAddCommGroup.lift_apply_of]
  simpa only [AbsolutelyContinuousClosedCurve.of_a, AbsolutelyContinuousClosedCurve.of_b] using
    AbsolutelyContinuousClosedCurve.integral_of γ hγ hclosed f

/-- Integrating over a one-generator cycle gives the raw contour integral over that curve. -/
@[simp]
theorem integral_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (γ : AbsolutelyContinuousClosedCurve) (f : ℂ → E) :
    integral f (FreeAddCommGroup.of γ) =
      ∫ t in γ.a..γ.b, deriv γ t • f (γ t) := by
  rw [integral, FreeAddCommGroup.lift_apply_of]

/-- The integral over a cycle is the coefficient-weighted sum of the integrals over the curves in
its canonical support. -/
theorem integral_eq_sum_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (C : Cycle) :
    integral f C = ∑ γ ∈ FreeAddCommGroup.support C,
      FreeAddCommGroup.coeff γ C • (∫ t in γ.a..γ.b, deriv γ t • f (γ t)) := by
  conv_lhs => rw [FreeAddCommGroup.eq_sum_support_coeff_smul_of C]
  simp only [map_sum, map_zsmul, integral_of]

/-- In an incomplete codomain every integral over a cycle is `0`. -/
theorem integral_of_not_completeSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hE : ¬CompleteSpace E) (f : ℂ → E) (C : Cycle) : integral f C = 0 := by
  simp only [integral_eq_sum_support, _root_.intervalIntegral.integral_of_not_completeSpace hE,
    smul_zero, Finset.sum_const_zero]

/-- Along every curve in the support of a cycle, the contour integrand of a function continuous on
the trace of the cycle is interval-integrable. -/
theorem intervalIntegrable_of_mem_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {C : Cycle} (hf : ContinuousOn f (trace C)) {γ : AbsolutelyContinuousClosedCurve}
    (hγ : γ ∈ FreeAddCommGroup.support C) :
    IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume γ.a γ.b :=
  γ.absolutelyContinuousOnInterval.intervalIntegrable_deriv_smul_comp_of_mapsTo hf
    fun t ht ↦ mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩

/-- A continuous linear map between complex Banach spaces commutes with the integral over a cycle
of a function whose contour integrand is interval-integrable along every curve in the support of
the cycle. For `f` continuous on the trace, this integrability is
`TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support`. -/
theorem integral_comp_comm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : ℂ → E}
    {C : Cycle}
    (hf : ∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume γ.a γ.b)
    (L : E →L[ℂ] F) :
    integral (fun z ↦ L (f z)) C = L (integral f C) := by
  rw [integral_eq_sum_support, integral_eq_sum_support, map_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [map_zsmul, ← L.intervalIntegral_comp_comm (hf γ hγ)]
  simp only [map_smul]

/-- A continuous linear map between complex Banach spaces commutes with the integral over a cycle
of a function continuous on its trace. -/
theorem integral_comp_comm_of_continuousOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → E} {Γ : Cycle} (hf : ContinuousOn f (trace Γ))
    (L : E →L[ℂ] F) :
    integral (fun z ↦ L (f z)) Γ = L (integral f Γ) :=
  integral_comp_comm (fun _ h ↦ intervalIntegrable_of_mem_support hf h) L

/-- The integral over a cycle only depends on the integrand on the trace of the cycle. -/
theorem integral_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E}
    {C : Cycle} (h : EqOn f g (trace C)) : integral f C = integral g C := by
  rw [integral_eq_sum_support, integral_eq_sum_support]
  refine Finset.sum_congr rfl fun γ hγ ↦ congrArg _ (intervalIntegral.integral_congr fun t ht ↦ ?_)
  simp only [h (mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩)]

/-- The integral of the zero function over any cycle vanishes. -/
@[simp]
theorem integral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Γ : Cycle) :
    integral (fun _ ↦ (0 : E)) Γ = 0 := by
  simp [integral_eq_sum_support]

/-- The cycle integral is additive when both contour integrands are interval-integrable
along each supporting curve. -/
theorem integral_add_of_intervalIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {C : Cycle}
    (hf : ∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume γ.a γ.b)
    (hg : ∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (fun t ↦ deriv γ t • g (γ t)) volume γ.a γ.b) :
    integral (fun z ↦ f z + g z) C = integral f C + integral g C := by
  simp only [integral_eq_sum_support, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [← smul_add, ← intervalIntegral.integral_add (hf γ hγ) (hg γ hγ)]
  simp only [smul_add]

/-- The integral over a cycle is additive in integrands continuous on its trace. -/
@[simp]
theorem integral_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E}
    {C : Cycle} (hf : ContinuousOn f (trace C)) (hg : ContinuousOn g (trace C)) :
    integral (fun z ↦ f z + g z) C = integral f C + integral g C :=
  integral_add_of_intervalIntegrable (fun _ h ↦ intervalIntegrable_of_mem_support hf h)
    (fun _ h ↦ intervalIntegrable_of_mem_support hg h)

/-- The integral over a cycle commutes with differences of integrands continuous on its trace. -/
@[simp]
theorem integral_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E}
    {C : Cycle} (hf : ContinuousOn f (trace C)) (hg : ContinuousOn g (trace C)) :
    integral (fun z ↦ f z - g z) C = integral f C - integral g C := by
  simp only [integral_eq_sum_support, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [← smul_sub, ← intervalIntegral.integral_sub (intervalIntegrable_of_mem_support hf hγ)
    (intervalIntegrable_of_mem_support hg hγ)]
  simp only [smul_sub]

/-- The integral over a cycle commutes with finite sums of integrands continuous on its trace. -/
@[simp]
theorem integral_finsetSum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Finset ι} {f : ι → ℂ → E} {C : Cycle} (hf : ∀ i ∈ s, ContinuousOn (f i) (trace C)) :
    integral (fun z ↦ ∑ i ∈ s, f i z) C = ∑ i ∈ s, integral (f i) C := by
  simp only [integral_eq_sum_support]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [← Finset.smul_sum, ← intervalIntegral.integral_finsetSum fun i hi ↦
    intervalIntegrable_of_mem_support (hf i hi) hγ]
  simp only [Finset.smul_sum]

/-- Scalar multiples can be taken out of the integral over a cycle. -/
@[simp]
theorem integral_smul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace 𝕜 E] [SMulCommClass 𝕜 ℂ E] (c : 𝕜) (f : ℂ → E) (C : Cycle) :
    integral (fun z ↦ c • f z) C = c • integral f C := by
  simp only [integral_eq_sum_support, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [smul_comm c, ← intervalIntegral.integral_smul]
  exact congrArg _ (intervalIntegral.integral_congr fun t _ ↦ (smul_comm c _ _).symm)

/-- The integral over a cycle of a scalar function times a constant vector is the integral of the
scalar function times that vector. -/
@[simp]
theorem integral_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → ℂ) (v : E) (C : Cycle) :
    integral (fun z ↦ f z • v) C = integral f C • v := by
  simp only [integral_eq_sum_support, Finset.sum_smul, smul_assoc]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← intervalIntegral.integral_smul_const]
  simp only [smul_assoc]

/-- **Norm bound for a cycle integral.** If `‖f‖ ≤ M` on the trace of `C`, then the integral of
`f` over `C` is at most `M` times the length of `C`: the sum of the lengths
`∫ t in Ι γ.a γ.b, ‖γ' t‖` of the curves in its support, each weighted by the absolute value of
its coefficient. -/
theorem norm_integral_le_of_norm_le_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {C : Cycle} {M : ℝ} (hM : ∀ z ∈ trace C, ‖f z‖ ≤ M) :
    ‖integral f C‖ ≤ (∑ γ ∈ FreeAddCommGroup.support C,
      |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖) * M := by
  rw [integral_eq_sum_support, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ ↦ ?_)
  rw [norm_zsmul ℝ, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (γ.intervalIntegrable_deriv.norm_intervalIntegral_deriv_smul_le
      fun z ⟨t, ht, htz⟩ ↦ hM z (mem_trace_iff.mpr ⟨γ, hγ, t, ht, htz⟩)) (abs_nonneg _)

/-- If `t ↦ γ' t • f (γ t)` is interval-integrable along each supporting curve, integration
against `f` defines a bounded linear map on continuous functions on the trace. -/
theorem exists_continuousLinearMap_eq_integral_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Γ : Cycle} {f : ℂ → ℂ}
    (hf : ∀ γ ∈ FreeAddCommGroup.support Γ,
      IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume γ.a γ.b) :
    ∃ T : C(Cycle.trace Γ, E) →L[ℂ] E, ∀ (g : ℂ → E) (G : C(Cycle.trace Γ, E)),
      (∀ z : Cycle.trace Γ, G z = g z) → T G = Cycle.integral (fun z => f z • g z) Γ := by
  let := isCompact_iff_compactSpace.mp (Cycle.isCompact_trace Γ)
  have hi (G : C(Cycle.trace Γ, E)) (γ) (hγ : γ ∈ FreeAddCommGroup.support Γ) :
      IntervalIntegrable (fun t ↦ deriv γ t • (f (γ t) • G.extendZero (γ t))) volume γ.a γ.b := by
    have hc : ContinuousOn (fun t ↦ G.extendZero (γ t)) (uIcc γ.a γ.b) :=
      G.continuousOn_extendZero.comp γ.continuousOn fun t ht ↦
        mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩
    simpa only [smul_assoc] using (hf γ hγ).smul_continuousOn hc
  let T : C(Cycle.trace Γ, E) →ₗ[ℂ] E :=
    { toFun := fun G => Cycle.integral (fun z => f z • G.extendZero z) Γ
      map_add' := by
        intro G H
        rw [← integral_add_of_intervalIntegrable (hi G) (hi H)]
        simp only [ContinuousMap.extendZero_add, Pi.add_apply, smul_add]
      map_smul' := by
        intro c G
        rw [RingHom.id_apply, ← Cycle.integral_smul]
        exact Cycle.integral_congr fun z _ => by
          simp only [ContinuousMap.extendZero_smul, Pi.smul_apply, smul_comm (f z) c] }
  have hT (G) : T G = Cycle.integral (fun z => f z • G.extendZero z) Γ := rfl
  let B : ℝ := ∑ γ ∈ FreeAddCommGroup.support Γ,
    |(FreeAddCommGroup.coeff γ Γ : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t • f (γ t)‖
  have hb (G : C(Cycle.trace Γ, E)) : ‖T G‖ ≤ B * ‖G‖ := by
    rw [hT]
    unfold B
    rw [integral_eq_sum_support, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ ↦ ?_)
    rw [norm_zsmul ℝ, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [norm_integral_eq_norm_integral_uIoc]
    simpa only [smul_assoc] using MeasureTheory.norm_integral_smul_le (hf γ hγ).def'
      (Filter.Eventually.of_forall fun t ↦ G.norm_extendZero_le (γ t))
  refine ⟨T.mkContinuous _ hb, fun g G hg => ?_⟩
  rw [LinearMap.mkContinuous_apply, hT]
  exact Cycle.integral_congr fun z hz =>
    congrArg (f z • ·) ((G.extendZero_of_mem hz).trans (hg ⟨z, hz⟩))

/-- The winding number of a cycle, obtained by additively extending the generalized winding number
of its generators. Off the trace of the cycle each generator's principal value is an ordinary
integral; on the trace it need not exist, even for a Lipschitz generator, and the value is then a
junk value. -/
def windingNumber (z₀ : ℂ) : Cycle →+ ℂ :=
  FreeAddCommGroup.lift
    fun γ : AbsolutelyContinuousClosedCurve ↦ TauCeti.Contour.windingNumber γ γ.a γ.b z₀

/-- The winding number of a raw curve bundled as a one-generator cycle is its raw winding number. -/
theorem windingNumber_of_raw {a b : ℝ} (γ : ℝ → ℂ) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (z₀ : ℂ) :
    windingNumber z₀ (FreeAddCommGroup.of (AbsolutelyContinuousClosedCurve.of γ hγ hclosed)) =
      TauCeti.Contour.windingNumber γ a b z₀ := by
  rw [windingNumber, FreeAddCommGroup.lift_apply_of]
  simpa only [AbsolutelyContinuousClosedCurve.of_a, AbsolutelyContinuousClosedCurve.of_b] using
    AbsolutelyContinuousClosedCurve.windingNumber_of γ hγ hclosed z₀

/-- The winding number of a one-generator cycle is the winding number of that curve. -/
@[simp]
theorem windingNumber_of (γ : AbsolutelyContinuousClosedCurve) (z₀ : ℂ) :
    windingNumber z₀ (FreeAddCommGroup.of γ) =
      TauCeti.Contour.windingNumber γ γ.a γ.b z₀ := by
  rw [windingNumber, FreeAddCommGroup.lift_apply_of]

/-- A cycle is null-homologous in `Ω` when its winding number vanishes at every point outside
`Ω`. -/
def IsNullHomologous (C : Cycle) (Ω : Set ℂ) : Prop :=
  ∀ z ∉ Ω, windingNumber z C = 0

/-- Restatement of null-homology as vanishing of the cycle winding number outside the domain. -/
theorem isNullHomologous_iff {C : Cycle} {Ω : Set ℂ} :
    IsNullHomologous C Ω ↔ ∀ z ∉ Ω, windingNumber z C = 0 :=
  Iff.rfl

/-- Enlarging the domain preserves null-homology of a cycle. -/
theorem IsNullHomologous.mono {C : Cycle} {Ω Ω' : Set ℂ} (hC : IsNullHomologous C Ω)
    (hΩ : Ω ⊆ Ω') : IsNullHomologous C Ω' :=
  fun z hz ↦ hC z (fun hzΩ ↦ hz (hΩ hzΩ))

/-- Null-homology of a raw curve bundled as a one-generator cycle is the raw-curve predicate. -/
theorem isNullHomologous_of_raw_iff {a b : ℝ} (γ : ℝ → ℂ)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) (Ω : Set ℂ) :
    IsNullHomologous (FreeAddCommGroup.of (AbsolutelyContinuousClosedCurve.of γ hγ hclosed)) Ω ↔
      TauCeti.Contour.IsNullHomologous γ a b Ω := by
  simp only [isNullHomologous_iff, windingNumber_of_raw,
    TauCeti.Contour.isNullHomologous_iff]

/-- Cycle null-homology specializes on a generator to the raw-curve predicate. -/
@[simp]
theorem isNullHomologous_of_iff {γ : AbsolutelyContinuousClosedCurve} {Ω : Set ℂ} :
    IsNullHomologous (FreeAddCommGroup.of γ) Ω ↔
      TauCeti.Contour.IsNullHomologous γ γ.a γ.b Ω := by
  simp only [isNullHomologous_iff, windingNumber_of,
    TauCeti.Contour.isNullHomologous_iff]

/-- The zero cycle is null-homologous in every set. -/
@[simp]
theorem IsNullHomologous.zero (Ω : Set ℂ) : IsNullHomologous (0 : Cycle) Ω := by
  rw [isNullHomologous_iff]
  intro z _
  simp

/-- Every cycle is null-homologous in the whole plane, since there are no exterior points. -/
@[simp]
theorem isNullHomologous_univ (C : Cycle) : IsNullHomologous C univ :=
  fun _ hz ↦ (hz trivial).elim

/-- A sum of null-homologous cycles is null-homologous. -/
theorem IsNullHomologous.add {C D : Cycle} {Ω : Set ℂ} (hC : IsNullHomologous C Ω)
    (hD : IsNullHomologous D Ω) : IsNullHomologous (C + D) Ω := by
  rw [isNullHomologous_iff] at hC hD ⊢
  intro z hz
  rw [map_add, hC z hz, hD z hz, add_zero]

/-- Negation preserves null-homology. -/
@[simp]
theorem isNullHomologous_neg_iff {C : Cycle} {Ω : Set ℂ} :
    IsNullHomologous (-C) Ω ↔ IsNullHomologous C Ω := by
  rw [isNullHomologous_iff, isNullHomologous_iff]
  constructor <;> intro h z hz
  · simpa only [map_neg, neg_eq_zero] using h z hz
  · simpa only [map_neg, neg_eq_zero] using h z hz

/-- Every integer multiple of a null-homologous cycle is null-homologous. -/
theorem IsNullHomologous.zsmul {C : Cycle} {Ω : Set ℂ} (hC : IsNullHomologous C Ω) (n : ℤ) :
    IsNullHomologous (n • C) Ω := by
  rw [isNullHomologous_iff] at hC ⊢
  intro z hz
  rw [map_zsmul, hC z hz, smul_zero]

end Cycle

end TauCeti.Contour

end
