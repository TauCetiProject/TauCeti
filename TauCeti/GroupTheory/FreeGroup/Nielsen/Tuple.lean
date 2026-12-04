/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Nielsen.Basic
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import Mathlib.Algebra.Group.Action.Pi

/-!
# Classes of representations of a free group as tuples up to simultaneous conjugation

A homomorphism `ρ : F(α) →* K` is determined by the tuple `(ρ x_a)_a` of images of the basis
(`FreeGroup.lift`), and conjugating `ρ` by `k ∈ K` conjugates every entry of the tuple by `k`. So
conjugacy classes of homomorphisms `F(α) → K` are the tuples `α → K` modulo simultaneous
conjugation (`TauCeti.FreeGroup.conjugacyClassEquivTuple`).

Under this dictionary the elementary Nielsen automorphisms act on classes of tuples by the
Nielsen operations: a permutation of the basis reindexes the tuple, an inversion inverts one entry,
and a transvection `x_a ↦ x_a x_b ^ n` replaces `t a` by `t a * t b ^ (-n)` (the action of an
automorphism `φ` on classes is precomposition with `φ⁻¹`). Inner automorphisms act trivially on
classes (`MonoidHom.ConjugacyClass.conj_smul`).

## Main definitions

* `TauCeti.FreeGroup.conjugacyClassEquivTuple`: `Rep(F(α), K)` is the set of tuples `α → K`
  modulo simultaneous conjugation.

## Main results

* `TauCeti.FreeGroup.permAut_smul_lift_conjugacyClass`,
  `TauCeti.FreeGroup.invertAut_smul_lift_conjugacyClass` and
  `TauCeti.FreeGroup.nielsenMul_smul_lift_conjugacyClass`: the elementary Nielsen automorphisms act
  on classes of tuples by reindexing, inverting one entry, and multiplying one entry by a power of
  another.
-/

public section

namespace TauCeti.FreeGroup

open _root_.FreeGroup MonoidHom

variable {α K : Type*} [Group K]

/-- Reading off the tuple of a homomorphism commutes with conjugation in the target. -/
theorem lift_symm_smul (k : ConjAct K) (ρ : FreeGroup α →* K) :
    FreeGroup.lift.symm (k • ρ) = k • FreeGroup.lift.symm ρ := by
  funext a
  simp [conjAct_smul_def, ConjAct.smul_def]

variable (α K) in
/-- **Classes of representations of a free group are tuples up to simultaneous conjugation.** The
class of `ρ : F(α) →* K` goes to the class of the tuple `(ρ x_a)_a`. -/
def conjugacyClassEquivTuple :
    ConjugacyClass (FreeGroup α) K ≃ MulAction.orbitRel.Quotient (ConjAct K) (α → K) :=
  Quotient.congr FreeGroup.lift.symm fun ρ σ ↦ by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, ← lift_symm_smul,
      FreeGroup.lift.symm.apply_eq_iff_eq]

/-- The class of a homomorphism goes to the class of its tuple of values on the basis. -/
@[simp]
theorem conjugacyClassEquivTuple_conjugacyClass (ρ : FreeGroup α →* K) :
    conjugacyClassEquivTuple α K ρ.conjugacyClass =
      Quotient.mk (MulAction.orbitRel (ConjAct K) (α → K)) fun a ↦ ρ (of a) := by
  rw [← quotient_mk_eq_conjugacyClass, conjugacyClassEquivTuple, Quotient.congr_mk]
  exact congrArg _ (funext (FreeGroup.lift_symm_apply ρ))

/-- The class of a tuple comes from the homomorphism it defines. -/
@[simp]
theorem conjugacyClassEquivTuple_symm_mk (t : α → K) :
    (conjugacyClassEquivTuple α K).symm (Quotient.mk (MulAction.orbitRel (ConjAct K) (α → K)) t) =
      (FreeGroup.lift t).conjugacyClass := by
  rw [Equiv.symm_apply_eq, conjugacyClassEquivTuple_conjugacyClass]
  congr 1
  funext a
  simp

/-- Two tuples define conjugate homomorphisms exactly when they are simultaneously conjugate. -/
theorem lift_conjugacyClass_eq_iff {t u : α → K} :
    (FreeGroup.lift t).conjugacyClass = (FreeGroup.lift u).conjugacyClass ↔
      ∃ k : K, t = fun a ↦ k * u a * k⁻¹ := by
  rw [← conjugacyClassEquivTuple_symm_mk, ← conjugacyClassEquivTuple_symm_mk,
    Equiv.apply_eq_iff_eq, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨ConjAct.ofConjAct k, funext fun a ↦ by simp [ConjAct.smul_def]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨ConjAct.toConjAct k, funext fun a ↦ by simp [ConjAct.smul_def]⟩

/-! ### The Nielsen operations on classes of tuples -/

/-- A permutation of the basis acts on classes of tuples by reindexing along its inverse. -/
theorem permAut_smul_lift_conjugacyClass (σ : Equiv.Perm α) (t : α → K) :
    permAut σ • (FreeGroup.lift t).conjugacyClass =
      (FreeGroup.lift (t ∘ σ.symm)).conjugacyClass := by
  rw [ConjugacyClass.smul_conjugacyClass, MonoidHom.mulAut_smul_def, ← MulAut.inv_def,
    ← _root_.map_inv, lift_comp_permAut, Equiv.Perm.inv_def]

variable [DecidableEq α]

/-- The inversion of a basis element acts on classes of tuples by inverting that entry. -/
theorem invertAut_smul_lift_conjugacyClass (a : α) (t : α → K) :
    invertAut a • (FreeGroup.lift t).conjugacyClass =
      (FreeGroup.lift (Function.update t a (t a)⁻¹)).conjugacyClass := by
  rw [ConjugacyClass.smul_conjugacyClass, MonoidHom.mulAut_smul_def, invertAut_symm,
    lift_comp_invertAut]

/-- The transvection `x_a ↦ x_a x_b ^ n` acts on classes of tuples by replacing `t a` with
`t a * t b ^ (-n)`. -/
theorem nielsenMul_smul_lift_conjugacyClass {a b : α} (hab : a ≠ b) (n : ℤ) (t : α → K) :
    nielsenMul a b hab n • (FreeGroup.lift t).conjugacyClass =
      (FreeGroup.lift (Function.update t a (t a * t b ^ (-n)))).conjugacyClass := by
  rw [ConjugacyClass.smul_conjugacyClass, MonoidHom.mulAut_smul_def, nielsenMul_symm,
    lift_comp_nielsenMul]

end TauCeti.FreeGroup
