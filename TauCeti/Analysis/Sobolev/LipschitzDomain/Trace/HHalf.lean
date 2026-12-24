/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Convex.Uniform.Basic

/-!
# The trace space `H^{1/2}(∂Ω)` and its dual

Let `Ω` be a bounded Lipschitz domain of a finite-dimensional real inner product space `F`, and let
`T : H¹(Ω) → L²(∂Ω)` be its trace (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`). The trace space
`H^{1/2}(∂Ω)` is the space of traces with the norm `‖g‖ = inf {‖u‖ : T u = g}`, that is, the
quotient of `H¹(Ω)` by `ker T = H¹₀(Ω)`. This file realizes it as the orthogonal complement of
`H¹₀(Ω)` in `H¹(Ω)`, so that it is a Hilbert space whose elements are the liftings of minimal norm
of their traces. By the formula for the inner product of `H¹(Ω)` they are the weak solutions of
`-Δu + u = 0` (`TauCeti.mem_traceSpace_iff`).

The complement is defined for every open set `Ω`, without reference to a trace; the regularity of
`Ω` enters only through the trace operator `TauCeti.HHalf.traceL : H^{1/2}(∂Ω) → L²(∂Ω)`, which is
injective with dense range. Its transpose embeds the square-integrable densities `φ` in the dual
space `H^{-1/2}(∂Ω)` as the functionals `v ↦ ∫ φ T v dσ`, where `σ` is surface measure. This
embedding is injective with dense range as well, so that

`H^{1/2}(∂Ω) ↪ L²(∂Ω) ↪ H^{-1/2}(∂Ω)`

is a Gelfand triple of dense embeddings. It is the setting of the boundary integral operators of
potential theory; for example, the single-layer operator maps `H^{-1/2}(∂Ω)` to `H^{1/2}(∂Ω)`.

## Main declarations

* `TauCeti.traceSpace`, `TauCeti.HHalf`: the orthogonal complement of `H¹₀(Ω)` in `H¹(Ω)`, as a
  submodule and as a Hilbert space, with `TauCeti.mem_traceSpace_iff`.
* `TauCeti.HHalf.subtypeₗᵢ` and `TauCeti.HHalf.ofW1p`: the inclusion of the trace space in `H¹(Ω)`
  and the orthogonal projection of `H¹(Ω)` onto it, with `TauCeti.HHalf.subtypeₗᵢ_ofW1p`.
* `TauCeti.HHalf.traceL`: the trace on the trace space, with `TauCeti.HHalf.traceL_injective`,
  `TauCeti.HHalf.range_traceL` and `TauCeti.HHalf.denseRange_traceL`.
* `TauCeti.HHalf.ofW1p_eq_iff` and `TauCeti.HHalf.isLeast_norm`: an element of the trace space is
  the only lifting of its trace in the trace space, and its norm is the least norm of a lifting.
* `TauCeti.HMinusHalf`: the dual of the trace space.
* `TauCeti.HMinusHalf.ofL2`: the embedding of `L²(∂Ω)` in the dual, with
  `TauCeti.HMinusHalf.ofL2_def`, `TauCeti.HMinusHalf.ofL2_apply`,
  `TauCeti.HMinusHalf.ofL2_injective` and `TauCeti.HMinusHalf.denseRange_ofL2`.

## References

* S. A. Sauter and C. Schwab, *Boundary Element Methods*, Springer, 2011, §§2.4–2.6, in particular
  Proposition 2.5.2.
-/

public section

noncomputable section

open Bornology MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

section Definitions

variable (mu : Measure F) [mu.IsAddHaarMeasure] (Ω : Opens F)

/-- The orthogonal complement of `H¹₀(Ω)` in `H¹(Ω)`. On a bounded Lipschitz domain `H¹₀(Ω)` is the
kernel of the trace, and this is the space of the liftings of minimal norm of the traces. -/
def traceSpace : Submodule ℝ (W1p mu Ω 2) :=
  (w1p0Submodule mu Ω 2).toSubmoduleᗮ

/-- The trace space is the orthogonal complement of `H¹₀(Ω)`. -/
theorem traceSpace_def : traceSpace mu Ω = (w1p0Submodule mu Ω 2).toSubmoduleᗮ :=
  (rfl)

/-- The orthogonal complement of the trace space is `H¹₀(Ω)`. -/
@[simp]
theorem orthogonal_traceSpace : (traceSpace mu Ω)ᗮ = (w1p0Submodule mu Ω 2).toSubmodule := by
  rw [traceSpace_def, Submodule.orthogonal_orthogonal]

/-- The trace space is complete, so `H¹(Ω)` has an orthogonal projection onto it. -/
instance : CompleteSpace (traceSpace mu Ω) :=
  inferInstanceAs (CompleteSpace (w1p0Submodule mu Ω 2).toSubmoduleᗮ)

/-- **The trace space `H^{1/2}(∂Ω)`**: the orthogonal complement of `H¹₀(Ω)` in `H¹(Ω)`, with the
norm of `H¹(Ω)`. Its inclusion in `H¹(Ω)`, the lifting of minimal norm, is
`TauCeti.HHalf.subtypeₗᵢ`, and its embedding in `L²(∂Ω)` is `TauCeti.HHalf.traceL`. -/
def HHalf : Type _ := traceSpace mu Ω

instance : NormedAddCommGroup (HHalf mu Ω) :=
  inferInstanceAs (NormedAddCommGroup (traceSpace mu Ω))

instance : InnerProductSpace ℝ (HHalf mu Ω) :=
  inferInstanceAs (InnerProductSpace ℝ (traceSpace mu Ω))

instance : CompleteSpace (HHalf mu Ω) :=
  inferInstanceAs (CompleteSpace (traceSpace mu Ω))

/-- **The space `H^{-1/2}(∂Ω)`**: the dual of the trace space. -/
abbrev HMinusHalf : Type _ := StrongDual ℝ (HHalf mu Ω)

end Definitions

variable {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}

/-- A function `u ∈ H¹(Ω)` lies in the trace space exactly when
`∫_Ω u v + ∫_Ω ⟪∇u, ∇v⟫ = 0` for all `v ∈ H¹₀(Ω)`, that is, when it is a weak solution of
`-Δu + u = 0`. -/
theorem mem_traceSpace_iff {u : W1p mu Ω 2} :
    u ∈ traceSpace mu Ω ↔ ∀ v ∈ w1p0Submodule mu Ω 2,
      ⟪W1p.value u, W1p.value v⟫_ℝ + ⟪W1p.gradient u, W1p.gradient v⟫_ℝ = 0 := by
  simp only [traceSpace_def, Submodule.mem_orthogonal', ClosedSubmodule.mem_toSubmodule_iff,
    W1p.inner_eq_inner_value_add_inner_gradient]

namespace HHalf

/-- The isometric inclusion of the trace space in `H¹(Ω)`: the lifting of minimal norm. -/
def subtypeₗᵢ : HHalf mu Ω →ₗᵢ[ℝ] W1p mu Ω 2 :=
  (traceSpace mu Ω).subtypeₗᵢ

/-- The image of the trace space in `H¹(Ω)` is the orthogonal complement of `H¹₀(Ω)`. -/
@[simp]
theorem range_subtypeₗᵢ : range (subtypeₗᵢ (mu := mu) (Ω := Ω)) = traceSpace mu Ω :=
  Subtype.range_coe

/-- The orthogonal projection of `H¹(Ω)` onto the trace space. It replaces a function by the
lifting of minimal norm of its trace, see `TauCeti.HHalf.ofW1p_eq_iff`. -/
def ofW1p : W1p mu Ω 2 →L[ℝ] HHalf mu Ω :=
  (traceSpace mu Ω).orthogonalProjectionOnto

/-- In `H¹(Ω)`, the projection onto the trace space is Mathlib's orthogonal projection
`Submodule.starProjection` onto `TauCeti.traceSpace`. -/
theorem subtypeₗᵢ_ofW1p (u : W1p mu Ω 2) :
    subtypeₗᵢ (ofW1p u) = (traceSpace mu Ω).starProjection u :=
  (rfl)

/-- The projection onto the trace space is the identity on the trace space. -/
@[simp]
theorem ofW1p_subtypeₗᵢ (v : HHalf mu Ω) : ofW1p (subtypeₗᵢ v) = v :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := traceSpace mu Ω) v

/-- The projection onto the trace space does not increase the norm. -/
theorem norm_ofW1p_le (u : W1p mu Ω 2) : ‖ofW1p u‖ ≤ ‖u‖ :=
  Submodule.norm_orthogonalProjectionOnto_apply_le (traceSpace mu Ω) u

/-- The kernel of the projection onto the trace space is `H¹₀(Ω)`. -/
@[simp]
theorem ofW1p_eq_zero_iff {u : W1p mu Ω 2} : ofW1p u = 0 ↔ u ∈ w1p0Submodule mu Ω 2 := by
  rw [← ClosedSubmodule.mem_toSubmodule_iff, ← orthogonal_traceSpace]
  exact Submodule.orthogonalProjectionOnto_eq_zero_iff (K := traceSpace mu Ω)

variable [Nontrivial F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))

/-- The trace of an element of the trace space, a square-integrable function on the frontier. -/
def traceL : HHalf mu Ω →L[ℝ]
    Lp ℝ 2 ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) :=
  (W1p.frontierTraceOfIsLipschitzDomain (p := 2) ENNReal.ofNat_ne_top hΩ hb).comp
    subtypeₗᵢ.toContinuousLinearMap

/-- The trace on the trace space is the trace of `H¹(Ω)`. -/
theorem traceL_apply (v : HHalf mu Ω) :
    traceL hΩ hb v =
      W1p.frontierTraceOfIsLipschitzDomain (p := 2) ENNReal.ofNat_ne_top hΩ hb (subtypeₗᵢ v) :=
  (rfl)

/-- The projection of `u ∈ H¹(Ω)` to the trace space is `v` exactly when `v` has the trace of `u`.
So every trace has exactly one lifting in the trace space, the projection of any other lifting. -/
theorem ofW1p_eq_iff {u : W1p mu Ω 2} {v : HHalf mu Ω} :
    ofW1p u = v ↔ traceL hΩ hb v =
      W1p.frontierTraceOfIsLipschitzDomain (p := 2) ENNReal.ofNat_ne_top hΩ hb u := by
  rw [traceL_apply, eq_comm (b := W1p.frontierTraceOfIsLipschitzDomain _ hΩ hb u),
    ← W1p.sub_mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq, ← ofW1p_eq_zero_iff,
    map_sub, ofW1p_subtypeₗᵢ, sub_eq_zero]

/-- The projection onto the trace space preserves the trace. -/
@[simp]
theorem traceL_ofW1p (u : W1p mu Ω 2) :
    traceL hΩ hb (ofW1p u) =
      W1p.frontierTraceOfIsLipschitzDomain (p := 2) ENNReal.ofNat_ne_top hΩ hb u :=
  (ofW1p_eq_iff hΩ hb).1 rfl

/-- The trace is injective on the trace space. -/
theorem traceL_injective : Function.Injective (traceL (mu := mu) hΩ hb) := fun v w h ↦ by
  rw [← ofW1p_subtypeₗᵢ w, eq_comm, ofW1p_eq_iff hΩ hb, h, traceL_apply]

/-- Every trace of a function of `H¹(Ω)` is the trace of an element of the trace space. -/
theorem range_traceL : range (traceL (mu := mu) hΩ hb) =
    range (W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2)
      ENNReal.ofNat_ne_top hΩ hb) :=
  Subset.antisymm (range_subset_iff.2 fun v ↦ ⟨subtypeₗᵢ v, (traceL_apply hΩ hb v).symm⟩)
    (range_subset_iff.2 fun u ↦ ⟨ofW1p u, traceL_ofW1p hΩ hb u⟩)

/-- The traces of the elements of the trace space are dense in `L²` of the frontier. -/
theorem denseRange_traceL : DenseRange (traceL (mu := mu) hΩ hb) := by
  rw [DenseRange, range_traceL]
  exact W1p.denseRange_frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΩ hb

/-- **The norm of the trace space is the least norm of a lifting**: among the functions of `H¹(Ω)`
with the trace of `v`, the least norm is `‖v‖`. -/
theorem isLeast_norm (v : HHalf mu Ω) :
    IsLeast (norm '' {u : W1p mu Ω 2 |
      W1p.frontierTraceOfIsLipschitzDomain (p := 2) ENNReal.ofNat_ne_top hΩ hb u =
        traceL hΩ hb v}) ‖v‖ := by
  refine ⟨⟨subtypeₗᵢ v, (traceL_apply hΩ hb v).symm, subtypeₗᵢ.norm_map v⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [← (ofW1p_eq_iff hΩ hb).2 (Eq.symm hu)]
  exact norm_ofW1p_le u

end HHalf

namespace HMinusHalf

variable [Nontrivial F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))

/-- **Square-integrable densities as elements of `H^{-1/2}(∂Ω)`**: the density `φ` acts on the
trace space by `v ↦ ∫ φ T v dσ`, where `T` is the trace and `σ` is surface measure. -/
def ofL2 : Lp ℝ 2 ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) →L[ℝ]
    HMinusHalf mu Ω :=
  (HHalf.traceL hΩ hb).gelfandDual

/-- The embedding of `L²(∂Ω)` in `H^{-1/2}(∂Ω)` is the map `H → V*` of the Gelfand triple of the
trace `TauCeti.HHalf.traceL`. -/
theorem ofL2_def : ofL2 (mu := mu) hΩ hb = (HHalf.traceL hΩ hb).gelfandDual :=
  (rfl)

/-- The action of a square-integrable density on the trace space. -/
@[simp]
theorem ofL2_apply
    (φ : Lp ℝ 2 ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))))
    (v : HHalf mu Ω) :
    ofL2 hΩ hb φ v =
      ∫ x in frontier (Ω : Set F), φ x * HHalf.traceL hΩ hb v x ∂μHE[finrank ℝ F - 1] := by
  simp [ofL2, L2.inner_def, mul_comm]

/-- **The embedding of `L²(∂Ω)` in `H^{-1/2}(∂Ω)` is injective**: a density is determined by its
integrals against traces. -/
theorem ofL2_injective : Function.Injective (ofL2 (mu := mu) hΩ hb) :=
  (HHalf.traceL hΩ hb).gelfandDual_injective (HHalf.denseRange_traceL hΩ hb)

/-- **`L²(∂Ω)` is dense in `H^{-1/2}(∂Ω)`.** With `TauCeti.HHalf.traceL_injective`,
`TauCeti.HHalf.denseRange_traceL` and `TauCeti.HMinusHalf.ofL2_injective`, this is the Gelfand
triple `H^{1/2}(∂Ω) ↪ L²(∂Ω) ↪ H^{-1/2}(∂Ω)`. -/
theorem denseRange_ofL2 : DenseRange (ofL2 (mu := mu) hΩ hb) :=
  (ContinuousLinearMap.denseRange_gelfandDual_iff
    surjective_inclusionInDoubleDual_of_innerProductSpace _).2 (HHalf.traceL_injective hΩ hb)

end HMinusHalf

end TauCeti
