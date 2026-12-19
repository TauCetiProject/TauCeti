/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.HighestWeightTwo.NegativeHom.Action
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.Tactic

/-! # Complete submodule lattice and semisimplicity of actual opposite-source negative Hom

Every complex subspace is stable under the actual opposite source-End action.
This identifies the full submodule lattice, classifies all nonzero proper lines,
and supplies the standard semisimplicity instance for direct use of Mathlib's
complement, lifting and extension APIs.
No semisimplicity assumption on the source ring is made.
-/

public noncomputable section
namespace TauCeti.UqSl2.LadderModule.HighestWeightTwo.NegativeHom

section Lattice
variable (q : ℂ) [Fact (q ≠ 0)]

/-- Local actual opposite-source module on negative Hom. -/
local instance nativeNegativeHomLatticeModule :
    Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeModule q

/-- Local scalar tower for the standard submodule restriction API. -/
local instance nativeNegativeHomLatticeTower :
    IsScalarTower ℂ (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeScalarTower q

variable [Fact (q ^ 2 ≠ 1)]

/-- Every complex subspace of actual Hom is stable under arbitrary actual source action. -/
@[expose] def liftSubspace
    (N : Submodule ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) :
    Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) where
  carrier := N
  zero_mem' := N.zero_mem
  add_mem' := N.add_mem
  smul_mem' x h hh := by
    change oppositeAction q x h ∈ N
    rw [oppositeAction_scalar q Fact.out]
    exact N.smul_mem (sourceScalarEquiv q Fact.out x.unop) hh

omit [Fact (q ^ 2 ≠ 1)] in
/-- Restriction of scalars identifies the actual submodule lattice with complex subspaces. -/
@[expose] def submoduleOrderIso (hr : q ^ 2 = -1) :
    Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) ≃o
    Submodule ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) := by
  letI : Fact (q ^ 2 ≠ 1) := ⟨by rw [hr]; norm_num⟩
  exact
    { toFun N := N.restrictScalars ℂ
      invFun := liftSubspace q
      left_inv N := by ext h; rfl
      right_inv N := by ext h; rfl
      map_rel_iff' := Iff.rfl }

omit [Fact (q ^ 2 ≠ 1)] in
/-- An arbitrary full two-coordinate vector determines an actual opposite-source Hom line. -/
@[expose] def rootLine (hr : q ^ 2 = -1) (z : Fin 2 → ℂ) :
    Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  (submoduleOrderIso q hr).symm
    (Submodule.span ℂ {(coordinateEquiv q hr).symm z})

omit [Fact (q ^ 2 ≠ 1)] in
/-- The actual full negative Hom space is two-dimensional in its accepted complex coordinates. -/
theorem finrank_two (hr : q ^ 2 = -1) :
    Module.finrank ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) = 2 := by
  simpa using (coordinateEquiv q hr).finrank_eq

omit [Fact (q ^ 2 ≠ 1)] in
/-- Every nonzero coordinate vector gives a nonzero proper actual opposite-source submodule. -/
theorem rootLine_nontrivial (hr : q ^ 2 = -1)
    (z : Fin 2 → ℂ) (hz : z ≠ 0) :
    rootLine q hr z ≠ ⊥ ∧ rootLine q hr z ≠ ⊤ := by
  let E := coordinateEquiv q hr
  have hw : E.symm z ≠ 0 := by
    intro h
    exact hz (by simpa using congrArg E h)
  constructor
  · intro h
    have hm : E.symm z ∈ rootLine q hr z :=
      Submodule.mem_span_singleton_self _
    rw [h, Submodule.mem_bot] at hm
    exact hw hm
  · intro h
    have H := congrArg (fun N => N.restrictScalars ℂ) h
    change Submodule.span ℂ {E.symm z} = ⊤ at H
    have Hf := congrArg (fun N : Submodule ℂ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) => Module.finrank ℂ N) H
    rw [finrank_span_singleton hw, finrank_top,
      finrank_two q hr] at Hf
    norm_num at Hf

omit [Fact (q ^ 2 ≠ 1)] in
/-- All nonzero proper actual Hom submodules are precisely
the arbitrary nonzero coordinate lines. -/
theorem submodule_line_iff (hr : q ^ 2 = -1)
    (N : Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) :
    (N ≠ ⊥ ∧ N ≠ ⊤) ↔ ∃ z : Fin 2 → ℂ, z ≠ 0 ∧ N = rootLine q hr z := by
  constructor
  · rintro ⟨hbot, htop⟩
    let V := (submoduleOrderIso q hr) N
    let E := coordinateEquiv q hr
    let instFinite : FiniteDimensional ℂ
        (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
      FiniteDimensional.of_injective E.toLinearMap E.injective
    have vb : V ≠ ⊥ := by
      intro h
      apply hbot
      apply Submodule.ext
      intro v
      change v ∈ V ↔ v = 0
      rw [h, Submodule.mem_bot]
    have vt : V ≠ ⊤ := by
      intro h
      apply htop
      apply Submodule.ext
      intro v
      change v ∈ V ↔ v ∈ (⊤ : Submodule _ _)
      rw [h]; simp
    have hle : Module.finrank ℂ V ≤ 2 := by
      simpa only [finrank_two q hr] using V.finrank_le
    have hnz : Module.finrank ℂ V ≠ 0 := by
      intro h
      exact vb (Submodule.finrank_eq_zero.mp h)
    have hn2 : Module.finrank ℂ V ≠ 2 := by
      intro h
      exact vt (Submodule.eq_top_of_finrank_eq (h.trans
        (finrank_two q hr).symm))
    have hone : Module.finrank ℂ V = 1 := by omega
    obtain ⟨w, hw, hwne⟩ := V.ne_bot_iff.mp vb
    have hs := eq_span_singleton_of_mem_of_finrank_eq_one hone hw hwne
    refine ⟨E w, ?_, ?_⟩
    · intro h
      exact hwne (E.injective (by simpa using h))
    · apply (submoduleOrderIso q hr).injective
      change V = Submodule.span ℂ {E.symm (E w)}
      rw [E.symm_apply_apply]
      exact hs
  · rintro ⟨z, hz, rfl⟩
    exact rootLine_nontrivial q hr z hz

variable (q : ℂ) [Fact (q ≠ 0)]

/-- Local actual opposite-source module for the lattice consumers. -/
local instance nativeNegativeHomLatticeConsumerModule :
    Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeModule q

/-- Local scalar tower used by complex restriction of submodules. -/
local instance nativeNegativeHomLatticeConsumerTower :
    IsScalarTower ℂ (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeScalarTower q

variable [Fact (q ^ 2 ≠ 1)]

omit [Fact (q ^ 2 ≠ 1)] in
/-- Membership in an arbitrary actual Hom line is exactly its full coordinate scalar equation. -/
theorem lattice_line_membership (hr : q ^ 2 = -1)
    (z : Fin 2 → ℂ) (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    h ∈ rootLine q hr z ↔
      ∃ c : ℂ, c • z = coordinateEquiv q hr h := by
  let E := coordinateEquiv q hr
  change h ∈ Submodule.span ℂ {E.symm z} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have H := congrArg E hc
    rwa [E.map_smul, E.apply_symm_apply] at H
  · rintro ⟨c, hc⟩
    refine ⟨c, E.injective ?_⟩
    rwa [E.map_smul, E.apply_symm_apply]

omit [Fact (q ^ 2 ≠ 1)] in
/-- Every actual submodule is bottom, top, or an arbitrary nonzero coordinate line. -/
theorem lattice_exhaustive (hr : q ^ 2 = -1)
    (N : Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) :
    N = ⊥ ∨ N = ⊤ ∨ ∃ z : Fin 2 → ℂ, z ≠ 0 ∧ N = rootLine q hr z := by
  by_cases hb : N = ⊥
  · exact Or.inl hb
  by_cases ht : N = ⊤
  · exact Or.inr (Or.inl ht)
  exact Or.inr (Or.inr ((submodule_line_iff q hr N).mp ⟨hb, ht⟩))

end Lattice

section Semisimplicity
variable (q : ℂ) [Fact (q ≠ 0)]

/-- Local actual opposite-source module used by its standard module predicates. -/
local instance nativeNegativeHomSemisimpleModuleStructure :
    Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeModule q

/-- The actual Hom is semisimple by its complete complex-subspace lattice isomorphism. -/
theorem isSemisimpleModule (hr : q ^ 2 = -1) :
    IsSemisimpleModule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) := by
  let instComplex : IsSemisimpleModule ℂ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) := inferInstance
  exact { toComplementedLattice :=
    (submoduleOrderIso q hr).symm.complementedLattice }

/-- Every arbitrary nonzero proper actual Hom submodule is a standard simple module. -/
theorem nonzero_proper_isSimpleModule (hr : q ^ 2 = -1)
    (N : Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))
    (hb : N ≠ ⊥) (ht : N ≠ ⊤) :
    IsSimpleModule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ N := by
  obtain ⟨z, hz, hN⟩ := (submodule_line_iff q hr N).mp ⟨hb, ht⟩
  let E := coordinateEquiv q hr
  have hw : E.symm z ≠ 0 := by
    intro h
    exact hz (by simpa using congrArg E h)
  have ha : IsAtom (submoduleOrderIso q hr N) := by
    rw [hN]
    change IsAtom (Submodule.span ℂ {E.symm z})
    exact Submodule.isAtom_iff_finrank_eq_one.mpr (finrank_span_singleton hw)
  exact isSimpleModule_iff_isAtom.mpr
    (((submoduleOrderIso q hr).isAtom_iff N).mp ha)

/-- The whole actual Hom module is not simple, despite its semisimplicity. -/
theorem not_isSimpleModule (hr : q ^ 2 = -1) :
    ¬IsSimpleModule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) := by
  intro hs
  let instSimple := hs
  have hn := rootLine_nontrivial q hr ![1, 0] (by
    intro h; have H := congrFun h 0; norm_num at H)
  obtain hb | ht := eq_bot_or_eq_top (rootLine q hr ![1, 0])
  · exact hn.1 hb
  · exact hn.2 ht

/-- Each nonzero coordinate line is simple for the actual opposite-source action. -/
theorem rootLine_isSimpleModule (hr : q ^ 2 = -1)
    (z : Fin 2 → ℂ) (hz : z ≠ 0) :
    IsSimpleModule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (rootLine q hr z) :=
  nonzero_proper_isSimpleModule q hr _
    (rootLine_nontrivial q hr z hz).1
    (rootLine_nontrivial q hr z hz).2

variable (q : ℂ) [Fact (q ≠ 0)]

end Semisimplicity

section LineEquivalences
variable (q : ℂ) [Fact (q ≠ 0)] (hr : q ^ 2 = -1)

/-- The actual opposite-source action on the full native negative Hom carrier. -/
local instance nativeNegativeHomLineModule :
    Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeModule q

/-- Each nonzero full coordinate vector gives a genuine opposite-linear character equivalence. -/
@[expose] def rootLineCharacterEquiv
    (z : Fin 2 → ℂ) (hz : z ≠ 0) :
    letI := (characterModule q (by rw [hr]; norm_num))
    ℂ ≃ₗ[(Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ]
      rootLine q hr z := by
  letI := (characterModule q (by rw [hr]; norm_num))
  let w := (coordinateEquiv q hr).symm z
  have hw : w ≠ 0 := by
    intro h
    exact hz (by simpa [w] using congrArg (coordinateEquiv q hr) h)
  let E := LinearEquiv.toSpanNonzeroSingleton ℂ _ w hw
  refine { toEquiv := E.toEquiv, map_add' := E.map_add, map_smul' := ?_ }
  intro x c
  apply Subtype.ext
  change ((sourceScalarEquiv q (by rw [hr]; norm_num) x.unop) * c) • w =
    oppositeAction q x (c • w)
  rw [oppositeAction_scalar q (by rw [hr]; norm_num)]
  simp only [LinearMap.smul_apply, one_apply_eq_self, smul_smul]

/-- Character coordinates send every coefficient to its actual Hom generator multiple. -/
theorem rootLine_character_apply
    (z : Fin 2 → ℂ) (hz : z ≠ 0) (c : ℂ) :
    (rootLineCharacterEquiv q hr z hz c).val =
      c • (coordinateEquiv q hr).symm z := by
  let w := (coordinateEquiv q hr).symm z
  have hw : w ≠ 0 := by
    intro h
    exact hz (by simpa [w] using congrArg (coordinateEquiv q hr) h)
  change ↑(LinearEquiv.toSpanNonzeroSingleton ℂ
    (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) w hw c) = c • w
  rw [LinearEquiv.toSpanNonzeroSingleton_apply]

/-- The distinguished generator has the original full arbitrary two-coordinate vector. -/
theorem rootLine_character_generator
    (z : Fin 2 → ℂ) (hz : z ≠ 0) :
    coordinateEquiv q hr
      (rootLineCharacterEquiv q hr z hz 1).val = z := by
  rw [rootLine_character_apply, one_smul,
    LinearEquiv.apply_symm_apply]

/-- All actual lines have standard opposite-linear equivalences
preserving generator coefficients. -/
@[expose] def rootLineEquiv
    (z w : Fin 2 → ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    rootLine q hr z ≃ₗ[
      (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ]
      rootLine q hr w :=
  (rootLineCharacterEquiv q hr z hz).symm.trans
    (rootLineCharacterEquiv q hr w hw)

/-- Every actual source End acts on a line through its accepted scalar character coefficient. -/
theorem rootLine_source_action
    (z : Fin 2 → ℂ) (hz : z ≠ 0)
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ) (c : ℂ) :
    (x • rootLineCharacterEquiv q hr z hz c).val =
      (sourceScalarEquiv q (by rw [hr]; norm_num) x.unop * c) •
        (coordinateEquiv q hr).symm z := by
  let := (characterModule q (by rw [hr]; norm_num))
  rw [← LinearEquiv.map_smul, rootLine_character_apply]
  rfl

include hr in
/-- Any two nonzero proper actual submodules admit an opposite-linear equivalence. -/
theorem simple_submodule_equivalence
    (N P : Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))
    (hn : N ≠ ⊥ ∧ N ≠ ⊤) (hp : P ≠ ⊥ ∧ P ≠ ⊤) :
    Nonempty (N ≃ₗ[(Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ] P) := by
  obtain ⟨z, hz, rfl⟩ := (submodule_line_iff q hr N).mp hn
  obtain ⟨w, hw, rfl⟩ := (submodule_line_iff q hr P).mp hp
  exact ⟨rootLineEquiv q hr z w hz hw⟩

end LineEquivalences

end TauCeti.UqSl2.LadderModule.HighestWeightTwo.NegativeHom
