/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

/-!
# Finite generation of balanced tensor products

A right generating set for the first factor and a generating set for the outer action on
the second factor give a generating set of pure tensors for the balanced tensor product.
Adapted from the unpublished KoszulStrandFinite by The Tau Ceti contributors.
-/

public section

namespace TauCeti.BalancedTensorProduct

open MulOpposite

variable {k S T W N : Type*} [CommRing k] [Semiring S] [Semiring T]
  [AddCommGroup W] [Module k W] [Module Sᵐᵒᵖ W]
  [AddCommGroup N] [Module k N] [Module S N] [Module T N]
  [SMulCommClass T k N] [SMulCommClass S T N]

attribute [local instance 100] rightModule

/-- The outer action makes the balanced tensor product finitely generated when the first
factor is finite over the balancing ring and the second is finite over the outer ring. -/
theorem finite_right [Module.Finite Sᵐᵒᵖ W] [Module.Finite T N] :
    Module.Finite T (BalancedTensorProduct k S W N) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Sᵐᵒᵖ) (M := W)
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := T) (M := N)
  let X := (s ×ˢ t).image fun z => tmul k S z.1 z.2
  let L := Submodule.span T (X : Set (BalancedTensorProduct k S W N))
  refine ⟨⟨X, Submodule.eq_top_iff'.2 fun z => ?_⟩⟩
  have gen (w : W) (hw : w ∈ s) (v : N) : tmul k S w v ∈ L := by
    have hv : v ∈ Submodule.span T (t : Set N) := ht.symm ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem y hy =>
      exact Submodule.subset_span
        (Finset.mem_image.2 ⟨(w, y), Finset.mem_product.2 ⟨hw, hy⟩, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [tmul_add]; exact L.add_mem hx hy
    | smul b x _ hx =>
      rw [← smul_tmul_right T b w x]
      exact L.smul_mem b hx
  have pure (w : W) (v : N) : tmul k S w v ∈ L := by
    have hw : w ∈ Submodule.span Sᵐᵒᵖ (s : Set W) := hs.symm ▸ Submodule.mem_top
    induction hw using Submodule.span_induction generalizing v with
    | mem y hy => exact gen y hy v
    | zero => simp
    | add x y _ _ hx hy => rw [add_tmul]; exact L.add_mem (hx _) (hy _)
    | smul b x _ hx =>
      rw [← op_unop b, balance]
      exact hx _
  induction z using BalancedTensorProduct.induction_on with
  | ht w v => exact pure w v
  | ha x y hx hy => exact L.add_mem hx hy

end TauCeti.BalancedTensorProduct
