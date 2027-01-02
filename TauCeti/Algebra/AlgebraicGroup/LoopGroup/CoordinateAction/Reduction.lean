/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.CoordinateAction.Loop
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Preimage
public import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# Reduction at zero under formal coordinate changes

Inverse substitution on loops commutes with the inclusion of arcs and fixes their reduction
at zero. Consequently it acts on the quotient by positive loops and preserves every subgroup
of arcs defined by a reduction condition.
-/

public section

open WithConv
open scoped LaurentSeries PowerSeries

universe u v w

noncomputable section

-- Use the coefficientwise algebra structure of the loop functor.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

variable {k : Type u} [CommRing k]

section Loop

variable (H : Type v) [Semiring H] [_root_.HopfAlgebra k H] (R : CommAlgCat.{w} k)

/-- The inverse substitution action on the bundled loop group. -/
instance instMulDistribMulActionLoopGroup :
    MulDistribMulAction (FormalCoordinate R) ((loopGroup k H).obj R) :=
  inferInstanceAs (MulDistribMulAction (FormalCoordinate R) (WithConv (H →ₐ[k] R⸨X⸩)))

/-- Reparametrization commutes with the inclusion of arcs. -/
@[simp]
theorem smul_positiveLoopToLoop (φ : FormalCoordinate R) (a : WithConv (H →ₐ[k] R⟦X⟧)) :
    dsimp% φ • ((positiveLoopToLoop k H).app R).hom a =
      ((positiveLoopToLoop k H).app R).hom (φ • a) :=
  (congrArg (fun g : (loopGroup k H).obj R ↦ φ • g)
    (positiveLoopToLoop_app_apply k H R a)).trans <|
      (LaurentSeries.mapValue_ofPowerSeriesAlg_smul φ a).symm.trans
        (positiveLoopToLoop_app_apply k H R (φ • a)).symm

/-- Reparametrization acts on the literal quotient by the positive loops. -/
instance instQuotientActionPositiveLoopRange :
    MulAction.QuotientAction (FormalCoordinate R) ((positiveLoopToLoop k H).app R).hom.range :=
  MonoidHom.quotientAction_range (A := WithConv (H →ₐ[k] R⟦X⟧))
    _ fun φ a ↦ (smul_positiveLoopToLoop H R φ a).symm

end Loop

variable {R : Type w} [CommRing R] [Algebra k R]

/-- Reduction at the origin is invariant under reparametrization of an arc. -/
@[simp]
theorem positiveLoopEvalZero_smul {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
    (φ : FormalCoordinate R) (a : WithConv (H →ₐ[k] R⟦X⟧)) :
    positiveLoopEvalZero k H R (φ • a) = positiveLoopEvalZero k H R a := by
  refine ofConv_injective <| AlgHom.ext fun x ↦ ?_
  rw [ofConv_positiveLoopEvalZero_apply, ofConv_positiveLoopEvalZero_apply,
    FormalCoordinate.ofConv_smul_apply, ← FormalCoordinate.substAlgEquiv_apply,
    FormalCoordinate.constantCoeff_substAlgEquiv]

/-- Coordinate changes preserve every level defined by reduction at zero. -/
theorem smul_mem_positiveLoopPreimage_iff {H : _root_.CommHopfAlgCat.{v} k}
    {J : HopfIdeal k H} (φ : FormalCoordinate R)
    {a : WithConv (H →ₐ[k] R⟦X⟧)} :
    φ • a ∈ positiveLoopPreimage H J R ↔ a ∈ positiveLoopPreimage H J R := by
  rw [mem_positiveLoopPreimage, positiveLoopEvalZero_smul, mem_positiveLoopPreimage]

end TauCeti.HopfAlgebra
