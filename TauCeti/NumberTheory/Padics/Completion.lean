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
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Ideal.Operations

/-!
# The p-adic completion of an abelian group as a topological module

The quotient tower of an abelian group gives the completion used in Rubin,
*Euler Systems* (1999 draft), Chapter I, Example 2.1. Even for groups of infinite rank
one can use the actual adic completion, with no tensor-product or duality hypothesis.

Open the scope `TauCeti.PadicCompletion` to use the adic module topology and the action
of the p-adic integers via `PadicInt.adicCompletionRingEquiv`. The continuity criterion
`TauCeti.PadicCompletion.continuous_iff` tests local constancy of each reduction, independently
of any topology on the original group.

The completion vanishes exactly when multiplication by `p` is surjective
(`subsingleton_iff_surjective_nsmul`).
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

section

variable {p : ℕ} {A : Type*} [AddCommGroup A]

/-- The quotient tower vanishes exactly for groups divisible by `p`. -/
theorem subsingleton_iff_surjective_nsmul :
    Subsingleton (PadicCompletion p A) ↔ Function.Surjective (fun x : A ↦ p • x) := by
  simp only [AdicCompletion.subsingleton_iff, Submodule.eq_top_iff',
    Submodule.mem_span_singleton_smul_top_iff, Nat.cast_smul_eq_nsmul ℤ, Function.Surjective]

/-- Every reduction of a group divisible by `p` is trivial. -/
theorem subsingleton_quotient_span_pow_smul_top_of_surjective_nsmul
    (h : Function.Surjective (fun x : A ↦ p • x)) (n : ℕ) :
    Subsingleton (A ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ A)) := by
  have := subsingleton_iff_surjective_nsmul.mpr h
  exact (eval_surjective (Ideal.span {(p : ℤ)}) A n).subsingleton

/-- In particular the completion kills groups of finite order prime to `p`. -/
theorem subsingleton_of_coprime (h : (Nat.card A).Coprime p) :
    Subsingleton (PadicCompletion p A) :=
  subsingleton_iff_surjective_nsmul.mpr h.nsmul_right_bijective.surjective

end

variable (p : ℕ) (A : Type*) [AddCommGroup A]

/-- The adic topology of the completed group. -/
scoped instance instTopologicalSpace : TopologicalSpace (PadicCompletion p A) :=
  (Ideal.span {(p : ℤ)}).adicModuleTopology _

scoped instance : IsTopologicalAddGroup (PadicCompletion p A) := by
  let := (Ideal.span {(p : ℤ)}).adicTopology
  infer_instance

/-- A map into the completion is continuous exactly when each reduction is
locally constant. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → PadicCompletion p A) :
    Continuous f ↔ ∀ n : ℕ, IsLocallyConstant (fun x ↦ eval _ A n (f x)) :=
  continuous_adicModuleTopology_iff_forall_isLocallyConstant (Ideal.fg_of_isNoetherianRing _)

/-- The discrete reductions separate points of the completion. -/
scoped instance : T2Space (PadicCompletion p A) :=
  (Ideal.span {(p : ℤ)}).t2Space_adicModuleTopology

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
    simp only [eval_smul]
    have h := (IsLocallyConstant.iff_continuous _).mpr
      ((PadicInt.continuous_toZModPow (p := p) n).comp (continuous_fst (Y := PadicCompletion p A)))
    exact h.comp₂ ((continuous_iff p A _).mp continuous_snd n)
      fun a x ↦ (Int.quotientSpanNatPowEquivZMod p n).symm a • x

end PadicCompletion

end TauCeti

namespace PadicInt

open scoped TauCeti.PadicCompletion

/-- The ring comparison preserves the usual topology on the p-adic integers and the
inverse-limit topology on the completion of the integers. -/
theorem isHomeomorph_adicCompletionRingEquiv (p : ℕ) [Fact p.Prime] :
    IsHomeomorph (PadicInt.adicCompletionRingEquiv p) := by
  refine isHomeomorph_iff_continuous_bijective.mpr
    ⟨?_, (PadicInt.adicCompletionRingEquiv p).bijective⟩
  refine (TauCeti.PadicCompletion.continuous_iff p ℤ _).mpr fun n ↦ ?_
  simp only [← AdicCompletion.factor_evalₐ_eq_eval _ (n := n) _ (le_of_eq (Ideal.mul_top _).symm),
    PadicInt.evalₐ_adicCompletionRingEquiv]
  have h := (IsLocallyConstant.iff_continuous _).mpr (PadicInt.continuous_toZModPow (p := p) n)
  exact h.comp fun a ↦ Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _).symm)
    ((Int.quotientSpanNatPowEquivZMod p n).symm a)

end PadicInt
