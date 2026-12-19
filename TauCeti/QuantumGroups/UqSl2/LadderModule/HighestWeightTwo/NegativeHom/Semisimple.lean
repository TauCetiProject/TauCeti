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
and supplies standard semisimplicity, complements, lifting and extension maps.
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

/-- Restriction of scalars is a membership-preserving isomorphism of complete submodule lattices. -/
@[expose] def submoduleOrderIso :
    Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) ≃o
    Submodule ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) where
  toFun N := N.restrictScalars ℂ
  invFun := liftSubspace q
  left_inv N := by ext h; rfl
  right_inv N := by ext h; rfl
  map_rel_iff' := Iff.rfl

/-- Both directions preserve membership of every actual native Hom vector. -/
theorem submodule_membership
    (N : Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))
    (V : Submodule ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    (h ∈ submoduleOrderIso q N ↔ h ∈ N) ∧
    (h ∈ (submoduleOrderIso q).symm V ↔ h ∈ V) := ⟨Iff.rfl, Iff.rfl⟩

omit [Fact (q ^ 2 ≠ 1)] in
/-- The root condition alone supplies the complete actual submodule/complex-subspace lattice. -/
@[expose] def rootSubmoduleOrderIso (hr : q ^ 2 = -1) :
    Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) ≃o
    Submodule ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) := by
  let instRoot : Fact (q ^ 2 ≠ 1) := ⟨by rw [hr]; norm_num⟩
  exact submoduleOrderIso q

omit [Fact (q ^ 2 ≠ 1)] in
/-- An arbitrary full two-coordinate vector determines an actual opposite-source Hom line. -/
@[expose] def rootLine (hr : q ^ 2 = -1) (z : Fin 2 → ℂ) :
    Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  (rootSubmoduleOrderIso q hr).symm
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
    let V := (rootSubmoduleOrderIso q hr) N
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
    · apply (rootSubmoduleOrderIso q hr).injective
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

/-- Arbitrary complex subspaces are stable under both arbitrary source and complex scalars. -/
theorem lattice_stability
    (V : Submodule ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ) (c : ℂ)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) (hh : h ∈ V) :
    h.comp x.unop ∈ liftSubspace q V ∧
      c • h ∈ liftSubspace q V :=
  ⟨(liftSubspace q V).smul_mem x hh, V.smul_mem c hh⟩

/-- Restriction and inverse preserve arbitrary submodules and both binary lattice operations. -/
theorem lattice_inverse_and_operations
    (N M : Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))
    (V : Submodule ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) :
    (submoduleOrderIso q).symm (N.restrictScalars ℂ) = N ∧
    ((submoduleOrderIso q).symm V).restrictScalars ℂ = V ∧
    submoduleOrderIso q (N ⊓ M) =
      submoduleOrderIso q N ⊓ submoduleOrderIso q M ∧
    submoduleOrderIso q (N ⊔ M) =
      submoduleOrderIso q N ⊔ submoduleOrderIso q M :=
  ⟨(submoduleOrderIso q).symm_apply_apply N,
    (submoduleOrderIso q).apply_symm_apply V,
    (submoduleOrderIso q).map_inf N M,
    (submoduleOrderIso q).map_sup N M⟩

/-- The complete lattice isomorphism preserves arbitrary suprema and infima of actual submodules. -/
theorem lattice_complete_operations {ι : Type*}
    (N : ι → Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) :
    submoduleOrderIso q (⨆ i, N i) =
      ⨆ i, submoduleOrderIso q (N i) ∧
    submoduleOrderIso q (⨅ i, N i) =
      ⨅ i, submoduleOrderIso q (N i) :=
  ⟨(submoduleOrderIso q).map_iSup N,
    (submoduleOrderIso q).map_iInf N⟩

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

omit [Fact (q ^ 2 ≠ 1)] in
/-- Any actual coordinate line is stable under arbitrary source precomposition and scalars. -/
theorem lattice_line_action (hr : q ^ 2 = -1)
    (z : Fin 2 → ℂ) (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ) (c : ℂ)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))
    (hh : h ∈ rootLine q hr z) :
    h.comp x.unop ∈ rootLine q hr z ∧
      c • h ∈ rootLine q hr z :=
  ⟨(rootLine q hr z).smul_mem x hh,
    ((rootLine q hr z).restrictScalars ℂ).smul_mem c hh⟩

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
    (rootSubmoduleOrderIso q hr).symm.complementedLattice }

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
  have ha : IsAtom (rootSubmoduleOrderIso q hr N) := by
    rw [hN]
    change IsAtom (Submodule.span ℂ {E.symm z})
    exact Submodule.isAtom_iff_finrank_eq_one.mpr (finrank_span_singleton hw)
  exact isSimpleModule_iff_isAtom.mpr
    (((rootSubmoduleOrderIso q hr).isAtom_iff N).mp ha)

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

/-- Every actual Hom submodule, not only coordinate axes, has an actual source-linear complement. -/
theorem exists_complement (hr : q ^ 2 = -1)
    (N : Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) :
    ∃ P : Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)), IsCompl N P := by
  let instSemisimple := isSemisimpleModule q hr
  exact exists_isCompl N

/-- Each nonzero coordinate line is simple for the actual opposite-source action. -/
theorem rootLine_isSimpleModule (hr : q ^ 2 = -1)
    (z : Fin 2 → ℂ) (hz : z ≠ 0) :
    IsSimpleModule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (rootLine q hr z) :=
  nonzero_proper_isSimpleModule q hr _
    (rootLine_nontrivial q hr z hz).1
    (rootLine_nontrivial q hr z hz).2

variable (q : ℂ) [Fact (q ≠ 0)]

/-- Local actual opposite-source module for arbitrary module-map consumers. -/
local instance nativeNegativeHomSemisimpleConsumerModule :
    Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeModule q

/-- The standard predicate package applies to every actual nonzero proper submodule. -/
theorem semisimple_predicates (hr : q ^ 2 = -1)
    (N : Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) (hb : N ≠ ⊥) (ht : N ≠ ⊤) :
    IsSemisimpleModule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) ∧
    IsSimpleModule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ N ∧
    ¬IsSimpleModule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  ⟨isSemisimpleModule q hr,
    nonzero_proper_isSimpleModule q hr N hb ht,
    not_isSimpleModule q hr⟩

/-- Every actual vector splits over some actual complement of any chosen submodule. -/
theorem semisimple_complement (hr : q ^ 2 = -1)
    (N : Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) :
    ∃ P : Submodule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)), IsCompl N P ∧
      ∀ h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1),
        ∃ n ∈ N, ∃ p ∈ P, n + p = h := by
  obtain ⟨P, hc⟩ := exists_complement q hr N
  refine ⟨P, hc, ?_⟩
  intro h
  have H : h ∈ N ⊔ P := by rw [hc.sup_eq_top]; trivial
  exact Submodule.mem_sup.mp H

/-- Any map on an arbitrary module injected into actual Hom extends to actual Hom. -/
theorem semisimple_extension (hr : q ^ 2 = -1)
    {N P : Type*} [AddCommGroup N] [AddCommGroup P]
    [Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ N]
    [Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ P]
    (f : N →ₗ[(Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ]
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) (hf : Function.Injective f)
    (g : N →ₗ[(Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ] P) :
    ∃ h : (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) →ₗ[
      (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ] P, h.comp f = g ∧
      ∀ (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ)
        (v : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)),
        h (v.comp x.unop) = x • h v := by
  let instSemisimple := isSemisimpleModule q hr
  obtain ⟨h, hh⟩ := IsSemisimpleModule.extension_property f hf g
  exact ⟨h, hh, fun x v => h.map_smul x v⟩

/-- Any map into an arbitrary quotient of actual Hom lifts through that actual surjection. -/
theorem semisimple_lifting (hr : q ^ 2 = -1)
    {N P : Type*} [AddCommGroup N] [AddCommGroup P]
    [Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ N]
    [Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ P]
    (f : (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) →ₗ[
      (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ] N) (hf : Function.Surjective f)
    (g : P →ₗ[(Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ] N) :
    ∃ h : P →ₗ[(Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ]
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)), f.comp h = g ∧
      ∀ (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ) (v : P),
        h (x • v) = (h v).comp x.unop := by
  let instSemisimple := isSemisimpleModule q hr
  obtain ⟨h, hh⟩ := IsSemisimpleModule.lifting_property f hf g
  exact ⟨h, hh, fun x v => h.map_smul x v⟩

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

/-- Every coefficient, rather than just the chosen generator, is preserved by a line equivalence. -/
theorem rootLine_equiv_apply
    (z w : Fin 2 → ℂ) (hz : z ≠ 0) (hw : w ≠ 0) (c : ℂ) :
    rootLineEquiv q hr z w hz hw
      (rootLineCharacterEquiv q hr z hz c) =
      rootLineCharacterEquiv q hr w hw c := by
  exact congrArg (rootLineCharacterEquiv q hr w hw)
    ((rootLineCharacterEquiv q hr z hz).symm_apply_apply c)

/-- Every actual source End acts on a line through its accepted scalar character coefficient. -/
theorem rootLine_source_action
    (z : Fin 2 → ℂ) (hz : z ≠ 0)
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ) (c : ℂ) :
    (x • rootLineCharacterEquiv q hr z hz c).val =
      (sourceScalarEquiv q (by rw [hr]; norm_num) x.unop * c) •
        (coordinateEquiv q hr).symm z := by
  let instCharacter := (characterModule q (by rw [hr]; norm_num))
  rw [← LinearEquiv.map_smul, rootLine_character_apply]
  rfl

/-- Arbitrary line equivalences compose in the coefficient-preserving order. -/
theorem rootLine_equiv_trans
    (z w u : Fin 2 → ℂ) (hz : z ≠ 0) (hw : w ≠ 0) (hu : u ≠ 0) :
    (rootLineEquiv q hr z w hz hw).trans
      (rootLineEquiv q hr w u hw hu) =
      rootLineEquiv q hr z u hz hu := by
  ext v
  simp [rootLineEquiv]

/-- The consumer uses the genuine opposite precomposition module on native Hom. -/
local instance nativeNegativeHomLineConsumerModule :
    Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeModule q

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

/-- Every arbitrary line map respects actual source precomposition on its native Hom vector. -/
theorem line_map_source
    (z w : Fin 2 → ℂ)
    (f : rootLine q hr z →ₗ[
      (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ]
      rootLine q hr w)
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ)
    (v : rootLine q hr z) :
    (f (x • v)).val = (f v).val.comp x.unop := by
  rw [f.map_smul]
  rfl

/-- The standard line equivalence transports an arbitrary endomorphism, with its full action. -/
theorem line_end_transport
    (z w : Fin 2 → ℂ) (hz : z ≠ 0) (hw : w ≠ 0)
    (T : Module.End (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (rootLine q hr z))
    (v : rootLine q hr z) :
    let E := rootLineEquiv q hr z w hz hw
    (E.toLinearMap.comp (T.comp E.symm.toLinearMap)) (E v) = E (T v) := by
  dsimp
  change rootLineEquiv q hr z w hz hw
    (T ((rootLineEquiv q hr z w hz hw).symm
      (rootLineEquiv q hr z w hz hw v))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Every arbitrary coordinate line is simple and has
the actual scalar-character generator action. -/
theorem line_character_action
    (z : Fin 2 → ℂ) (hz : z ≠ 0)
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ) (c : ℂ) :
    IsSimpleModule (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (rootLine q hr z) ∧
    (x • rootLineCharacterEquiv q hr z hz c).val =
      (sourceScalarEquiv q (by rw [hr]; norm_num) x.unop * c) •
        (coordinateEquiv q hr).symm z :=
  ⟨rootLine_isSimpleModule q hr z hz,
    rootLine_source_action q hr z hz x c⟩

end LineEquivalences

end TauCeti.UqSl2.LadderModule.HighestWeightTwo.NegativeHom
