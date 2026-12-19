/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Order.Fin.InsertNth

/-!
# Monotone tuples with fixed endpoints

This file studies the monotone maps `f : Fin (m + 1) → P` with `f 0 = a` and
`f (Fin.last m) = b`.

## Main definitions

* `TauCeti.monotoneInitEquiv`: a monotone map `Fin (m + 2) → P` from `a` to `b` is the same as an
  element `x ∈ [a, b]` and a monotone map `Fin (m + 1) → P` from `a` to `x`, by `Fin.snoc` and
  `Fin.init`.
* `TauCeti.monotoneIccEquiv`: a monotone map `Fin (m + 1) → P` from `a` to `b` takes its values in
  `[a, b]`, so it is the same as a monotone map into `[a, b]` with the same endpoints.

## Main results

* `TauCeti.instFiniteMonotoneEndpoints`: in a locally finite order there are finitely many monotone
  maps `Fin (m + 1) → P` from `a` to `b`.
-/

public section

namespace TauCeti

variable {P : Type*} [Preorder P]

/-- `Fin.init` sends a monotone map `f : Fin (m + 2) → P` from `a` to `b` to the value
`x ∈ [a, b]` of `f` before the last place and the monotone map `Fin.init f` from `a` to `x`. The
inverse map appends `b` with `Fin.snoc`. -/
def monotoneInitEquiv (m : ℕ) (a b : P) :
    {f : Fin (m + 1 + 1) → P // Monotone f ∧ f 0 = a ∧ f (Fin.last (m + 1)) = b} ≃
      Σ x : Set.Icc a b, {g : Fin (m + 1) → P // Monotone g ∧ g 0 = a ∧ g (Fin.last m) = x} where
  toFun
    | ⟨f, hf, h0, hl⟩ => ⟨⟨f (Fin.last m).castSucc,
        ⟨h0.ge.trans (hf (Fin.zero_le _)), (hf (Fin.le_last _)).trans hl.le⟩⟩,
      ⟨Fin.init f, fun _ _ h ↦ hf (Fin.castSucc_le_castSucc_iff.2 h),
        by rw [Fin.init, Fin.castSucc_zero, h0], rfl⟩⟩
  invFun
    | ⟨⟨x, hx⟩, ⟨g, hg, h0, hl⟩⟩ => ⟨Fin.snoc g b, by
        rw [← Fin.insertNth_last']
        exact Fin.insertNth_last_monotone hg b (hl.le.trans hx.2),
      by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0], Fin.snoc_last _ _⟩
  left_inv
    | ⟨f, hf, h0, hl⟩ => Subtype.ext <| (congrArg _ hl.symm).trans (Fin.snoc_init_self f)
  right_inv
    | ⟨⟨x, hx⟩, ⟨g, hg, h0, hl⟩⟩ => Sigma.subtype_ext
      (Subtype.ext ((Fin.snoc_castSucc (α := fun _ ↦ P) _ _ _).trans hl))
      (Fin.init_snoc (α := fun _ ↦ P) _ _)

@[simp]
theorem monotoneInitEquiv_apply_fst_coe (m : ℕ) (a b : P)
    (f : {f : Fin (m + 1 + 1) → P // Monotone f ∧ f 0 = a ∧ f (Fin.last (m + 1)) = b}) :
    ((monotoneInitEquiv m a b f).fst : P) = f.val (Fin.last m).castSucc :=
  (rfl)

@[simp]
theorem monotoneInitEquiv_apply_snd_coe (m : ℕ) (a b : P)
    (f : {f : Fin (m + 1 + 1) → P // Monotone f ∧ f 0 = a ∧ f (Fin.last (m + 1)) = b}) :
    ((monotoneInitEquiv m a b f).snd : Fin (m + 1) → P) = Fin.init f.val :=
  (rfl)

@[simp]
theorem monotoneInitEquiv_symm_apply_coe (m : ℕ) (a b : P)
    (g : Σ x : Set.Icc a b, {g : Fin (m + 1) → P // Monotone g ∧ g 0 = a ∧ g (Fin.last m) = x}) :
    ((monotoneInitEquiv m a b).symm g : Fin (m + 1 + 1) → P) =
      Fin.snoc (α := fun _ ↦ P) g.snd.val b :=
  (rfl)

/-- A monotone map `Fin (m + 1) → P` from `a` to `b` takes its values in `[a, b]`, so it is the
same as a monotone map `Fin (m + 1) → [a, b]` from `a` to `b`. -/
def monotoneIccEquiv (m : ℕ) (a b : P) :
    {f : Fin (m + 1) → Set.Icc a b // Monotone f ∧ (f 0 : P) = a ∧ (f (Fin.last m) : P) = b} ≃
      {f : Fin (m + 1) → P // Monotone f ∧ f 0 = a ∧ f (Fin.last m) = b} where
  toFun f := ⟨fun i ↦ f.val i, fun _ _ h ↦ f.property.1 h, f.property.2⟩
  invFun f := ⟨fun i ↦ ⟨f.val i,
      ⟨f.property.2.1.ge.trans (f.property.1 (Fin.zero_le i)),
        (f.property.1 (Fin.le_last i)).trans f.property.2.2.le⟩⟩,
    fun _ _ h ↦ f.property.1 h, f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem monotoneIccEquiv_apply_coe (m : ℕ) (a b : P)
    (f : {f : Fin (m + 1) → Set.Icc a b // Monotone f ∧ (f 0 : P) = a ∧ (f (Fin.last m) : P) = b}) :
    (monotoneIccEquiv m a b f : Fin (m + 1) → P) = fun i ↦ (f.val i : P) :=
  (rfl)

@[simp]
theorem monotoneIccEquiv_symm_apply_coe (m : ℕ) (a b : P)
    (f : {f : Fin (m + 1) → P // Monotone f ∧ f 0 = a ∧ f (Fin.last m) = b}) (i : Fin (m + 1)) :
    (((monotoneIccEquiv m a b).symm f).val i : P) = f.val i :=
  (rfl)

/-- In a locally finite order there are finitely many monotone maps `Fin (m + 1) → P` from `a`
to `b`. -/
instance instFiniteMonotoneEndpoints [LocallyFiniteOrder P] {m : ℕ} {a b : P} :
    Finite {f : Fin (m + 1) → P // Monotone f ∧ f 0 = a ∧ f (Fin.last m) = b} :=
  Finite.of_equiv _ (monotoneIccEquiv m a b)

end TauCeti
