/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.AdicCompletion.InitialTopology

/-!
# The p-adic completion of an abelian group as a topological module

The quotient tower of an abelian group gives the completion used in Rubin,
*Euler Systems* (1999 draft), Chapter I, Example 2.1. Even for groups of infinite rank
one can use the actual adic completion, with no tensor-product or duality hypothesis.

Open the scope `TauCeti.PadicCompletion` to use the adic module topology and the action
of the p-adic integers via `PadicInt.adicCompletionRingEquiv`. The continuity criterion
`TauCeti.PadicCompletion.continuous_iff` uses discrete targets regardless of any topology
already present on the original group.
-/

public section

noncomputable section

namespace TauCeti

/-- The completion of an abelian group along the powers of `p`, with Mathlib's
`AdicCompletion.of` and `AdicCompletion.map` as canonical map and functorial action. -/
abbrev PadicCompletion (p : ℕ) (A : Type*) [AddCommGroup A] :=
  AdicCompletion (Ideal.span {(p : ℤ)}) A

namespace PadicCompletion

open AdicCompletion

variable (p : ℕ) (A : Type*) [AddCommGroup A]

/-- The adic topology of the completed group. -/
scoped instance : TopologicalSpace (PadicCompletion p A) :=
  (Ideal.span {(p : ℤ)}).adicModuleTopology _

scoped instance : IsTopologicalAddGroup (PadicCompletion p A) := by
  let := (Ideal.span {(p : ℤ)}).adicTopology
  infer_instance

/-- A map into the completion is continuous exactly when all its reductions are continuous
with discrete target. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → PadicCompletion p A) :
    Continuous f ↔ ∀ n : ℕ, @Continuous X _ _ ⊥ (fun x ↦ eval _ A n (f x)) := by
  unfold instTopologicalSpace
  rw [adicModuleTopology_eq_iInf_induced_eval A (Ideal.fg_of_isNoetherianRing _)]
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]

/-- The discrete reductions separate points of the completion. -/
scoped instance : T2Space (PadicCompletion p A) := by
  let : ∀ n : ℕ, TopologicalSpace (A ⧸ (Ideal.span {(p : ℤ)}) ^ n •
    (⊤ : Submodule ℤ A)) := fun _ ↦ ⊥
  have : ∀ n : ℕ, DiscreteTopology (A ⧸ (Ideal.span {(p : ℤ)}) ^ n •
    (⊤ : Submodule ℤ A)) := fun _ ↦ discreteTopology_bot _
  exact T2Space.of_injective_continuous
    (f := fun x : PadicCompletion p A ↦ fun n ↦ eval _ A n x)
    (fun _ _ h ↦ AdicCompletion.ext (congrFun h))
    (continuous_pi ((continuous_iff p A id).mp continuous_id))

variable [Fact p.Prime]

/-- Restrict scalars from the completion of the integers. -/
scoped instance : Module ℤ_[p] (PadicCompletion p A) :=
  Module.compHom _ (PadicInt.adicCompletionRingEquiv p).toRingHom

/-- The action of a p-adic integer is the action of its compatible system of residues. -/
theorem smul_def (a : ℤ_[p]) (x : PadicCompletion p A) :
    a • x = PadicInt.adicCompletionRingEquiv p a • x := (rfl)

/-- Scalar multiplication at level `n` only needs the residue of the scalar modulo `p ^ n`. -/
@[simp]
theorem eval_smul (n : ℕ) (a : ℤ_[p]) (x : PadicCompletion p A) :
    eval _ A n (a • x) =
      (Int.quotientSpanNatPowEquivZMod p n).symm (PadicInt.toZModPow n a) • eval _ A n x := by
  simp only [smul_def, eval_apply, smul_eval, val_smul_eq_evalₐ_smul,
    PadicInt.evalₐ_adicCompletionRingEquiv]

/-- The action of the p-adic integers on the completion is jointly continuous. -/
scoped instance : ContinuousSMul ℤ_[p] (PadicCompletion p A) where
  continuous_smul := by
    refine (continuous_iff p A _).mpr fun n ↦ ?_
    let : TopologicalSpace (A ⧸ (Ideal.span {(p : ℤ)}) ^ n • (⊤ : Submodule ℤ A)) := ⊥
    have := discreteTopology_bot (A ⧸ (Ideal.span {(p : ℤ)}) ^ n • (⊤ : Submodule ℤ A))
    have h := ((PadicInt.continuous_toZModPow (p := p) n).comp
      (continuous_fst (Y := PadicCompletion p A))).prodMk
        ((continuous_iff p A _).mp continuous_snd n)
    simp only [eval_smul]
    exact (continuous_of_discreteTopology (f := fun z : ZMod (p ^ n) ×
      (A ⧸ (Ideal.span {(p : ℤ)}) ^ n • (⊤ : Submodule ℤ A)) ↦
        (Int.quotientSpanNatPowEquivZMod p n).symm z.1 • z.2)).comp h

end PadicCompletion

open scoped PadicCompletion

/-- The ring comparison preserves the usual topology on the p-adic integers and the
inverse-limit topology on the completion of the integers. -/
theorem isHomeomorph_adicCompletionRingEquiv (p : ℕ) [Fact p.Prime] :
    IsHomeomorph (PadicInt.adicCompletionRingEquiv p) := by
  refine isHomeomorph_iff_continuous_bijective.mpr
    ⟨?_, (PadicInt.adicCompletionRingEquiv p).bijective⟩
  exact (continuous_id.smul (continuous_const (y := (1 : PadicCompletion p ℤ)))).congr
    fun a ↦ by
      simp only [Pi.smul_apply', id_eq, PadicCompletion.smul_def]
      -- The completed scalar action on the base ring is coordinatewise multiplication.
      exact mul_one _

end TauCeti
