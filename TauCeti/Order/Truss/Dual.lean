/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.Map
public import Mathlib.Order.OrderDual
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Defs

/-!
# Duality of 1-trusses

The *dual* `T†` of a 1-truss `T` has the same carrier, the opposite face order, dimension
`1 − dim`, and the same frame order. Duality is an involution: it exchanges singular and
regular elements, open and closed 1-trusses, and singular and regular maps.

The carrier of `T†` is the type synonym `Tᵒᵈ`, whose `PartialOrder` instance is the opposite
face order. The frame order is transported from `T` along `OrderDual.ofDual`, so it remains
the original left-to-right order. The dual dimension is `Fin.rev` on `Fin 2`.

* `OneTruss.dual`: the dual 1-truss `T†`.
* `OneTruss.dualDualIso`: `T††` is isomorphic to `T`.
* `OneTruss.dual_isOpen_iff_isClosed` and `OneTruss.dual_isClosed_iff_isOpen`.
* `OneTruss.Hom.dual`: duality of maps, exchanging singular and regular maps.
* Duality exchanges the trivial closed and open 1-trusses.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Construction 2.26 and Observations 2.28–2.29.
-/

public section

open OrderDual

namespace TauCeti

namespace OneTruss

universe u v

variable {T : Type u} {S : Type v} [PartialOrder T] [PartialOrder S]

/-- The frame order of the dual 1-truss: the original left-to-right order, transported to
`Tᵒᵈ`. -/
@[expose, instance_reducible]
noncomputable def dualFrame (t : OneTruss T) : LinearOrder Tᵒᵈ :=
  letI := t.frame
  LinearOrder.lift' (ofDual : Tᵒᵈ → T) ofDual.injective

lemma dualFrame_le_iff (t : OneTruss T) {a b : Tᵒᵈ} :
    @LE.le Tᵒᵈ t.dualFrame.toLE a b ↔ @LE.le T t.frame.toLE (ofDual a) (ofDual b) :=
  Iff.rfl

lemma dualFrame_lt_iff (t : OneTruss T) {a b : Tᵒᵈ} :
    @LT.lt Tᵒᵈ t.dualFrame.toLT a b ↔ @LT.lt T t.frame.toLT (ofDual a) (ofDual b) :=
  Iff.rfl

lemma dualFrame_covBy_iff (t : OneTruss T) {a b : Tᵒᵈ} :
    @CovBy Tᵒᵈ t.dualFrame.toLT a b ↔ @CovBy T t.frame.toLT (ofDual a) (ofDual b) := by
  constructor
  · intro h
    refine ⟨t.dualFrame_lt_iff.1 h.1, fun c hc => ?_⟩
    exact h.2 (c := toDual c) (t.dualFrame_lt_iff.2 hc)
  · intro h
    refine ⟨t.dualFrame_lt_iff.2 h.1, fun c hc => ?_⟩
    exact h.2 (c := ofDual c) (t.dualFrame_lt_iff.1 hc)

/-- The **dual** `T†` of a 1-truss: opposite face order, dimension `1 − dim`, and the same
frame order. -/
@[expose]
noncomputable def dual (t : OneTruss T) : OneTruss Tᵒᵈ where
  frame := t.dualFrame
  dim := fun a => (t.dim (ofDual a)).rev
  dim_of_lt := fun {a b} hab => by
    have hdim := t.dim_of_lt (ofDual_lt_ofDual.2 hab)
    constructor
    · rw [hdim.2]
      decide
    · rw [hdim.1]
      decide
  lt_or_lt_iff := fun a b => by
    have hface : (a < b ∨ b < a) ↔ (ofDual a < ofDual b ∨ ofDual b < ofDual a) := by
      simp [ofDual_lt_ofDual, or_comm]
    have hcov :
        (@CovBy Tᵒᵈ t.dualFrame.toLT a b ∨ @CovBy Tᵒᵈ t.dualFrame.toLT b a) ↔
          (@CovBy T t.frame.toLT (ofDual a) (ofDual b) ∨
            @CovBy T t.frame.toLT (ofDual b) (ofDual a)) := by
      rw [dualFrame_covBy_iff, dualFrame_covBy_iff]
    rw [hface, hcov]
    exact t.lt_or_lt_iff (ofDual a) (ofDual b)

@[simp]
lemma dual_dim (t : OneTruss T) (a : Tᵒᵈ) : t.dual.dim a = (t.dim (ofDual a)).rev :=
  (rfl)

/-- The dual dimension is `1` minus the original dimension, on the type synonym `Tᵒᵈ`. -/
lemma val_dual_dim (t : OneTruss T) (a : Tᵒᵈ) :
    (t.dual.dim a : ℕ) = 1 - t.dim (ofDual a) := by
  rw [dual_dim, Fin.val_rev]
  have := (t.dim (ofDual a)).isLt
  omega

lemma dual_toFrame_le_iff (t : OneTruss T) {a b : Tᵒᵈ} :
    t.dual.toFrame a ≤ t.dual.toFrame b ↔ t.toFrame (ofDual a) ≤ t.toFrame (ofDual b) := by
  rw [toFrame_le_toFrame_iff, toFrame_le_toFrame_iff]
  exact t.dualFrame_le_iff

lemma dual_toFrame_covBy_iff (t : OneTruss T) {a b : Tᵒᵈ} :
    t.dual.toFrame a ⋖ t.dual.toFrame b ↔ t.toFrame (ofDual a) ⋖ t.toFrame (ofDual b) := by
  rw [toFrame_covBy_toFrame_iff, toFrame_covBy_toFrame_iff]
  exact t.dualFrame_covBy_iff

/-- Duality exchanges singular and regular elements. -/
@[simp]
lemma ofDual_mem_dual_sing_iff (t : OneTruss T) {a : Tᵒᵈ} :
    a ∈ t.dual.sing ↔ ofDual a ∈ t.reg := by
  have h0 : ∀ d : Fin 2, d.rev = 0 ↔ d = 1 := by decide
  simpa [mem_sing_iff, mem_reg_iff, dual_dim] using h0 (t.dim (ofDual a))

/-- Duality exchanges regular and singular elements. -/
@[simp]
lemma ofDual_mem_dual_reg_iff (t : OneTruss T) {a : Tᵒᵈ} :
    a ∈ t.dual.reg ↔ ofDual a ∈ t.sing := by
  have h1 : ∀ d : Fin 2, d.rev = 1 ↔ d = 0 := by decide
  simpa [mem_reg_iff, mem_sing_iff, dual_dim] using h1 (t.dim (ofDual a))

/-! ### Duality is an involution -/

/-- The frame order of the double dual agrees with the original frame order. -/
lemma dual_dual_toFrame_le_iff (t : OneTruss T) {a b : Tᵒᵈᵒᵈ} :
    t.dual.dual.toFrame a ≤ t.dual.dual.toFrame b ↔
      t.toFrame (ofDual (ofDual a)) ≤ t.toFrame (ofDual (ofDual b)) := by
  rw [dual_toFrame_le_iff, dual_toFrame_le_iff]

/-- The dimension of the double dual is the original dimension. -/
lemma dual_dual_dim (t : OneTruss T) (a : Tᵒᵈᵒᵈ) :
    t.dual.dual.dim a = t.dim (ofDual (ofDual a)) := by
  simp [dual_dim]

/-- **Duality is an involution.** The double dual of a 1-truss is isomorphic to the original
1-truss. -/
noncomputable def dualDualIso (t : OneTruss T) : t.dual.dual.Iso t :=
  Iso.ofFrame (ofDual.trans ofDual)
    (fun _ _ => t.dual_dual_toFrame_le_iff)
    (fun a => by simp)

@[simp]
lemma dualDualIso_apply (t : OneTruss T) (a : Tᵒᵈᵒᵈ) :
    t.dualDualIso a = ofDual (ofDual a) :=
  Iso.ofFrame_apply _ _ _ _

/-! ### Duality of maps -/

/-- The dual of a map of 1-trusses, acting as the same function on the dual carriers. -/
@[expose]
def Hom.dual {t : OneTruss T} {s : OneTruss S} (f : t.Hom s) : t.dual.Hom s.dual where
  toFun := fun a => toDual (f (ofDual a))
  monotone_face' := fun {a b} h => by
    have hle : ofDual b ≤ ofDual a := ofDual_le_ofDual.2 h
    exact ofDual_le_ofDual.1 (f.monotone_face hle)
  toFrame_mono' := fun {a b} h => by
    have h' : t.toFrame (ofDual a) ≤ t.toFrame (ofDual b) := (t.dual_toFrame_le_iff).1 h
    exact (s.dual_toFrame_le_iff).2 (by simpa using f.toFrame_mono h')

@[simp]
lemma Hom.dual_apply {t : OneTruss T} {s : OneTruss S} (f : t.Hom s) (a : Tᵒᵈ) :
    f.dual a = toDual (f (ofDual a)) :=
  (rfl)

@[simp]
lemma Hom.dual_id (t : OneTruss T) : (Hom.id t).dual = Hom.id t.dual :=
  Hom.ext fun _ => rfl

@[simp]
lemma Hom.dual_comp {U : Type*} [PartialOrder U] {t : OneTruss T} {s : OneTruss S}
    {r : OneTruss U} (g : s.Hom r) (f : t.Hom s) : (g.comp f).dual = g.dual.comp f.dual :=
  Hom.ext fun _ => rfl

/-- Duality exchanges singular and regular maps. -/
lemma Hom.isSingular_dual_iff {t : OneTruss T} {s : OneTruss S} (f : t.Hom s) :
    f.dual.IsSingular ↔ f.IsRegular := by
  rw [isSingular_iff, isRegular_iff]
  constructor
  · intro h a
    have := h (toDual a)
    simp only [dual_apply, ofDual_toDual, dual_dim] at this
    exact Fin.rev_le_rev.1 this
  · intro h a
    have := h (ofDual a)
    simp only [dual_apply, dual_dim]
    exact Fin.rev_le_rev.2 this

/-- Duality exchanges regular and singular maps. -/
lemma Hom.isRegular_dual_iff {t : OneTruss T} {s : OneTruss S} (f : t.Hom s) :
    f.dual.IsRegular ↔ f.IsSingular := by
  rw [isRegular_iff, isSingular_iff]
  constructor
  · intro h a
    have := h (toDual a)
    simp only [dual_apply, ofDual_toDual, dual_dim] at this
    exact Fin.rev_le_rev.1 this
  · intro h a
    have := h (ofDual a)
    simp only [dual_apply, dual_dim]
    exact Fin.rev_le_rev.2 this

/-- Duality preserves balanced maps. -/
lemma Hom.isBalanced_dual_iff {t : OneTruss T} {s : OneTruss S} (f : t.Hom s) :
    f.dual.IsBalanced ↔ f.IsBalanced := by
  rw [isBalanced_iff, isBalanced_iff]
  constructor
  · intro h a
    have := congrArg Fin.rev (h (toDual a))
    simpa [dual_apply, ofDual_toDual, dual_dim] using this
  · intro h a
    simp [dual_apply, dual_dim, h]

/-! ### Duality of endpoint types -/

section Endpoints

variable [Fintype T] [Nonempty T]

/-- Duality preserves the frame-minimum. -/
@[simp]
lemma ofDual_dual_endMin (t : OneTruss T) : ofDual t.dual.endMin = t.endMin :=
  t.eq_endMin_of_forall_ge fun b => by
    have := t.dual.toFrame_endMin_le (toDual b)
    rwa [dual_toFrame_le_iff, ofDual_toDual] at this

/-- Duality preserves the frame-maximum. -/
@[simp]
lemma ofDual_dual_endMax (t : OneTruss T) : ofDual t.dual.endMax = t.endMax :=
  t.eq_endMax_of_forall_le fun b => by
    have := t.dual.le_toFrame_endMax (toDual b)
    rwa [dual_toFrame_le_iff, ofDual_toDual] at this

/-- Duality exchanges open and closed 1-trusses. -/
lemma dual_isOpen_iff_isClosed (t : OneTruss T) : t.dual.IsOpen ↔ t.IsClosed := by
  simp [isOpen_iff, isClosed_iff, dual_dim, ofDual_dual_endMin, ofDual_dual_endMax,
    Fin.rev_eq_iff]

/-- Duality exchanges closed and open 1-trusses. -/
lemma dual_isClosed_iff_isOpen (t : OneTruss T) : t.dual.IsClosed ↔ t.IsOpen := by
  simp [isClosed_iff, isOpen_iff, dual_dim, ofDual_dual_endMin, ofDual_dual_endMax,
    Fin.rev_eq_iff]

/-- Duality preserves half-open 1-trusses. -/
lemma dual_isHalfOpen_iff (t : OneTruss T) : t.dual.IsHalfOpen ↔ t.IsHalfOpen := by
  simp [isHalfOpen_iff_even_card, Fintype.card_congr (ofDual : Tᵒᵈ ≃ T)]

end Endpoints

/-! ### Checks -/

/-- Duality sends the trivial closed 1-truss to a 1-truss isomorphic to the trivial open
1-truss. -/
@[expose]
noncomputable def dualCoordOneZeroIsoCoordOneOne :
    (coord 1 0).dual.Iso (coord 1 1) :=
  Iso.ofFrame ((ofDual.trans Coord.toFin).trans Coord.toFin.symm)
    (fun a b => by
      rw [dual_toFrame_le_iff, coord_toFrame_le_iff, coord_toFrame_le_iff]
      simp)
    (fun a => by
      have ha : (coord 1 0).dim (ofDual a) = 0 := coord_one_dim _
      have hb : (coord 1 1).dim (Coord.toFin.symm (Coord.toFin (ofDual a))) = 1 :=
        coord_one_dim _
      simp [dual_dim, ha, hb])

/-- Duality sends the trivial open 1-truss to a 1-truss isomorphic to the trivial closed
1-truss. -/
@[expose]
noncomputable def dualCoordOneOneIsoCoordOneZero :
    (coord 1 1).dual.Iso (coord 1 0) :=
  Iso.ofFrame ((ofDual.trans Coord.toFin).trans Coord.toFin.symm)
    (fun a b => by
      rw [dual_toFrame_le_iff, coord_toFrame_le_iff, coord_toFrame_le_iff]
      simp)
    (fun a => by
      have ha : (coord 1 1).dim (ofDual a) = 1 := coord_one_dim _
      have hb : (coord 1 0).dim (Coord.toFin.symm (Coord.toFin (ofDual a))) = 0 :=
        coord_one_dim _
      simp [dual_dim, ha, hb])

end OneTruss

end TauCeti
