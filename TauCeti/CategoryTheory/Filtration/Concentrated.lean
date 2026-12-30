/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.Decreasing
import Mathlib.Data.Set.Finite.Lattice

/-!
# Decreasing filtrations with concentrated graded pieces

Let `F` be a decreasingly filtered object of an abelian category. If the graded piece `gr^p`
vanishes, the steps `F^{p+1}` and `F^p` coincide
(`CategoryTheory.FilteredObject.step_add_one_eq_of_isZero_gr`). Hence, if `F` is exhaustive and
every `gr^p` with `p < a` vanishes, `F^a` is the whole object, and if `F` is separated and every
`gr^p` with `p ≥ b` vanishes, `F^b` is zero; in particular an exhaustive and separated filtration
whose graded pieces vanish outside `[a, b)` is finite. If the graded pieces vanish outside a finite
set, such an interval exists
(`CategoryTheory.FilteredObject.exists_step_eq_top_and_step_eq_bot`).

At the ends of the filtration the graded pieces are steps and quotients: if `F^{p+1} = 0` then
`gr^p ≅ F^p` (`CategoryTheory.FilteredObject.grIsoOfStepEqBot`), and if `F^p` is the whole object
then `gr^p` is the cokernel of `F^{p+1} ⟶ X` (`CategoryTheory.FilteredObject.grIsoOfStepEqTop`).
For a filtration with `F^a = X` and `F^{a+2} = 0` this gives the short exact sequence
`0 ⟶ gr^{a+1} ⟶ X ⟶ gr^a ⟶ 0`, the abutment side of the two-column and two-row consequences of
convergence of a spectral sequence.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.FilteredObject

variable {C : Type*} [Category* C] [Abelian C] (F : FilteredObject C ℤᵒᵖ)

/-- If the graded piece `gr^p` vanishes, the steps `F^{p+1}` and `F^p` coincide. -/
lemma step_add_one_eq_of_isZero_gr (p : ℤ) (h : IsZero ((gr p).obj F)) :
    F.step (op (p + 1)) = F.step (op p) := by
  have : IsIso (F.stepMap (homOfLE (Int.le_add_one le_rfl)).op) :=
    ((F.shortExact_grShortComplex p).isIso_f_iff).2 h
  rw [← mk_stepι, ← mk_stepι]
  exact Subobject.mk_eq_mk_of_comm _ _
    (asIso (F.stepMap (homOfLE (Int.le_add_one le_rfl)).op)) (F.stepMap_stepι _)

/-- If the graded pieces `gr^r` vanish for `p ≤ r < q`, the steps `F^p` and `F^q` coincide. -/
lemma step_eq_of_forall_isZero_gr {p q : ℤ} (hpq : p ≤ q)
    (h : ∀ r, p ≤ r → r < q → IsZero ((gr r).obj F)) : F.step (op p) = F.step (op q) := by
  induction q, hpq using Int.leInduction with
  | base => rfl
  | succ q hpq ih =>
    rw [ih fun r hpr hrq ↦ h r hpr (by lia),
      F.step_add_one_eq_of_isZero_gr q (h q hpq (by lia))]

variable {F}

/-- In an exhaustive filtration whose graded pieces `gr^p` vanish for `p < a`, the step `F^a` is the
whole object. -/
lemma IsExhaustive.step_eq_top_of_forall_isZero_gr (hF : F.IsExhaustive) {a : ℤ}
    (h : ∀ p, p < a → IsZero ((gr p).obj F)) : F.step (op a) = ⊤ := by
  refine (isExhaustive_iff F).1 hF _ fun i ↦ ?_
  obtain hia | hai := le_total i.unop a
  · exact (F.step_eq_of_forall_isZero_gr hia fun r _ hra ↦ h r hra).le
  · exact F.step_antitone hai

/-- In a separated filtration whose graded pieces `gr^p` vanish for `p ≥ b`, the step `F^b` is
zero. -/
lemma IsSeparated.step_eq_bot_of_forall_isZero_gr (hF : F.IsSeparated) {b : ℤ}
    (h : ∀ p, b ≤ p → IsZero ((gr p).obj F)) : F.step (op b) = ⊥ := by
  refine (isSeparated_iff F).1 hF _ fun i ↦ ?_
  obtain hib | hbi := le_total i.unop b
  · exact F.step_antitone hib
  · exact (F.step_eq_of_forall_isZero_gr hbi fun r hbr _ ↦ h r hbr).le

/-- An exhaustive and separated filtration whose graded pieces vanish outside `[a, b)` is
finite. -/
lemma isFinite_of_forall_isZero_gr (hE : F.IsExhaustive) (hS : F.IsSeparated) {a b : ℤ}
    (h : ∀ p, p < a ∨ b ≤ p → IsZero ((gr p).obj F)) : F.IsFinite :=
  IsFinite.mk (hE.step_eq_top_of_forall_isZero_gr fun p hp ↦ h p (Or.inl hp))
    (hS.step_eq_bot_of_forall_isZero_gr fun p hp ↦ h p (Or.inr hp))

variable (F)

/-- An exhaustive separated filtration whose graded pieces vanish outside a finite set `s` is the
whole object at some step `a` and zero at some step `b`, with `s` contained in `[a, b)`. -/
theorem exists_step_eq_top_and_step_eq_bot (s : Finset ℤ)
    (hzero : ∀ p ∉ s, IsZero ((gr p).obj F)) (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    ∃ a b, a ≤ b ∧ (∀ q ∈ s, a ≤ q ∧ q < b) ∧ F.step (op a) = ⊤ ∧ F.step (op b) = ⊥ := by
  obtain ⟨a₀, ha₀⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  have ha (q : ℤ) (hq : q ∈ s) : min a₀ (b + 1) ≤ q := (min_le_left _ _).trans (ha₀ hq)
  refine ⟨min a₀ (b + 1), b + 1, min_le_right _ _,
    fun q hq ↦ ⟨ha q hq, Int.lt_add_one_of_le (hb hq)⟩,
    hE.step_eq_top_of_forall_isZero_gr fun p hp ↦ hzero p fun hps ↦ ?_,
    hS.step_eq_bot_of_forall_isZero_gr fun p hp ↦ hzero p fun hps ↦ ?_⟩
  · have := ha p hps
    lia
  · have := hb hps
    lia

/-- If the step `F^{p+1}` is zero, the graded piece `gr^p` is the step `F^p`. -/
noncomputable def grIsoOfStepEqBot (p : ℤ) (h : F.step (op (p + 1)) = ⊥) :
    (gr p).obj F ≅ F.filtration.obj (op p) :=
  have : IsIso ((grShortComplex p).obj F).g :=
    ((F.shortExact_grShortComplex p).isIso_g_iff).2 ((F.step_eq_bot_iff _).1 h)
  (asIso ((grShortComplex p).obj F).g).symm

-- The `_assoc` form is not a simp lemma: its middle object `(gr p).obj F` is not in simp normal
-- form, so the simpNF linter rejects it. The same holds for `π_grIsoOfStepEqTop_hom` below.
@[simp, reassoc]
lemma grIsoOfStepEqBot_inv (p : ℤ) (h : F.step (op (p + 1)) = ⊥) :
    (F.grIsoOfStepEqBot p h).inv = cokernel.π _ :=
  (rfl)

/-- If the step `F^p` is the whole object, the graded piece `gr^p` is the cokernel of the inclusion
`F^{p+1} ⟶ X`. -/
noncomputable def grIsoOfStepEqTop (p : ℤ) (h : F.step (op p) = ⊤) :
    (gr p).obj F ≅ cokernel (F.stepι (op (p + 1))) :=
  have : IsIso (F.stepι (op p)) := (F.step_eq_top_iff _).1 h
  cokernel.mapIso _ _ (Iso.refl _) (asIso (F.stepι (op p))) (by simp [stepMap_stepι])

@[simp, reassoc]
lemma π_grIsoOfStepEqTop_hom (p : ℤ) (h : F.step (op p) = ⊤) :
    cokernel.π _ ≫ (F.grIsoOfStepEqTop p h).hom = F.stepι (op p) ≫ cokernel.π _ := by
  simp [grIsoOfStepEqTop]

end CategoryTheory.FilteredObject
