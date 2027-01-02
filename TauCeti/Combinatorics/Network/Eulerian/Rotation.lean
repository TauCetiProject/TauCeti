/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Network.Eulerian.Basic
public import TauCeti.Data.List.Rotate.Basic

/-!
# Changing the first arrow of an Eulerian circuit

Each arrow occurs once in an Eulerian circuit, so choosing a first arrow fixes a unique
rotation of the circuit. This identifies the sets counted by the BEST theorem for any two
prescribed first arrows, even at different vertices. The bijection needs no assumptions
on degrees, connectivity or finiteness.

For the counting consequence see R. P. Stanley, *Topics in Algebraic Combinatorics*,
draft of 1 February 2013, Corollary 10.3, p. 193.
-/

public section

namespace TauCeti.ArrowWalk

variable {V : Type*} {Q : V → V → Type*} {s t x y : V}

/-- There is a unique rotation of an Eulerian circuit beginning with a prescribed arrow. -/
theorem IsEulerianCircuit.existsUnique_isRotated_head {c : ArrowWalk Q s s}
    (hc : c.IsEulerianCircuit) (e : Q x y) :
    ∃! d : {d : ArrowWalk Q x x // d.IsEulerianCircuit ∧ d.arrows.head? = some ⟨x, y, e⟩},
      List.IsRotated c.arrows d.val.arrows := by
  obtain ⟨p, q, rfl⟩ := exists_eq_comp_cons_comp_of_mem_arrows (hc.mem_arrows ⟨x, y, e⟩)
  let r := ((nil x).cons e).comp q
  have hr : (r.comp p).IsEulerianCircuit := (isEulerianCircuit_comp_comm p r).mp hc
  have hh : (r.comp p).arrows.head? = some ⟨x, y, e⟩ := by simp [r]
  have hrot : List.IsRotated (p.comp r).arrows (r.comp p).arrows := by
    rw [arrows_comp p r, arrows_comp r p]
    exact List.isRotated_append
  refine ⟨⟨_, hr, hh⟩, hrot, fun d hd ↦ Subtype.ext (arrows_injective ?_)⟩
  exact (hd.symm.trans hrot).eq_of_head?_eq d.property.1.nodup_arrows (d.property.2.trans hh.symm)

private theorem rotate_head_back (e : Q s t) (f : Q x y)
    (c : {c : ArrowWalk Q s s // c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩}) :
    let d := (c.property.1.existsUnique_isRotated_head f).exists.choose
    (d.property.1.existsUnique_isRotated_head e).exists.choose = c := by
  intro d
  have h := d.property.1.existsUnique_isRotated_head e
  exact h.unique h.exists.choose_spec
    (c.property.1.existsUnique_isRotated_head f).exists.choose_spec.symm

/-- Rotation from a prescribed first arrow to another, preserving the cyclic order of all
arrows, including loops and parallel arrows. -/
noncomputable def eulerianCircuitHeadEquiv (e : Q s t) (f : Q x y) :
    {c : ArrowWalk Q s s // c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩} ≃
      {d : ArrowWalk Q x x // d.IsEulerianCircuit ∧ d.arrows.head? = some ⟨x, y, f⟩} where
  toFun c := (c.property.1.existsUnique_isRotated_head f).exists.choose
  invFun d := (d.property.1.existsUnique_isRotated_head e).exists.choose
  left_inv := rotate_head_back e f
  right_inv := rotate_head_back f e

/-- Changing the first arrow rotates the arrow list. -/
theorem isRotated_arrows_eulerianCircuitHeadEquiv (e : Q s t) (f : Q x y)
    (c : {c : ArrowWalk Q s s // c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩}) :
    List.IsRotated c.val.arrows (eulerianCircuitHeadEquiv e f c).val.arrows :=
  (c.property.1.existsUnique_isRotated_head f).exists.choose_spec

/-- A circuit starting with `f` is the image of `c` exactly when their arrow lists
agree up to cyclic rotation. -/
theorem eulerianCircuitHeadEquiv_apply_eq_iff (e : Q s t) (f : Q x y)
    (c : {c : ArrowWalk Q s s // c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩})
    (d : {d : ArrowWalk Q x x // d.IsEulerianCircuit ∧ d.arrows.head? = some ⟨x, y, f⟩}) :
    eulerianCircuitHeadEquiv e f c = d ↔ List.IsRotated c.val.arrows d.val.arrows := by
  have h := isRotated_arrows_eulerianCircuitHeadEquiv e f c
  exact ⟨fun hcd ↦ hcd ▸ h, (c.property.1.existsUnique_isRotated_head f).unique h⟩

/-- The inverse rotation exchanges the prescribed arrows. -/
@[simp]
theorem eulerianCircuitHeadEquiv_symm (e : Q s t) (f : Q x y) :
    (eulerianCircuitHeadEquiv e f).symm = eulerianCircuitHeadEquiv f e := by
  rfl

/-- The number of Eulerian circuits beginning with a prescribed arrow is independent of
that arrow, even when its source changes. -/
theorem card_isEulerianCircuit_head_eq_card (e : Q s t) (f : Q x y) :
    Nat.card {c : ArrowWalk Q s s // c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩} =
      Nat.card {d : ArrowWalk Q x x // d.IsEulerianCircuit ∧ d.arrows.head? = some ⟨x, y, f⟩} :=
  Nat.card_congr (eulerianCircuitHeadEquiv e f)

end TauCeti.ArrowWalk
