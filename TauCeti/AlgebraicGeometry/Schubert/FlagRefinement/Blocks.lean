/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Basic
public import TauCeti.RingTheory.Grassmannian.Interval.Basic
import TauCeti.Logic.Equiv.Basic

/-!
# Flags between two kernels

Suppose `U ≤ V` are Grassmannian kernels in an `A`-module `M` with quotient ranks
`e + d` and `d`. A flag of quotient ranks `q` in `V / U` specifies intermediate kernels
of coranks `q i + d` in `M`. For instance, when `V / U` has rank three and `d = 1`, a line
in a plane in the quotient gives nested kernels of coranks three and two in `M`.

Given `h : U.toSubmodule ≤ V.toSubmodule` and any test algebra `B`,
`U.flagIntervalFlagEquiv V h q B` identifies flags in `B ⊗[A] (V / U)`
with such flags in `B ⊗[A] M` bounded by the extensions of `U` and `V` (`FlagBetween`).
For a tower `R → A → B` and kernels in `A ⊗[R] M`, `flagIntervalMapFlagEquiv` gives
the intermediate flag directly in `B ⊗[R] M`. At each step these are `flagIntervalEquiv`
and `flagIntervalMapEquiv`, respectively. Two steps agree after a change of test algebra
if and only if their corresponding intermediate steps agree after that change.

Adapted from Richard Eager's `Grassmannians.Refinement.Steps` and
`Grassmannians.Refinement.Blocks`. Compare Qingyuan Jiang, *Derived Grassmannians
and derived Schur functors*, Corollary 4.34(3) (arXiv:2212.10488v3), in the classical
case. Here the kernels grow along the list, reversing Jiang's order of quotient ranks.
-/

public section

open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Module.Grassmannian

noncomputable section

universe u v w

/-- Flags bounded by `U` and `V`, with quotient ranks `q i + d` in the ambient module. -/
abbrev FlagBetween {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {d e n : ℕ} (U : G(e, M; A)) (V : G(d, M; A)) (q : Fin n → ℕ) :=
  {W : GrassmannianFlag A M (fun i ↦ q i + d) // ∀ i,
    (W.val i).toSubmodule ≤ V.toSubmodule ∧ U.toSubmodule ≤ (W.val i).toSubmodule}

/-- A correspondence at each step lifts to flags if it preserves and reflects inclusion
for each ordered pair of steps. -/
private def flagBetweenEquivOfLeIff {A M P : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup P] [Module A P]
    {d e n : ℕ} {U : G(e, M; A)} {V : G(d, M; A)} (q : Fin n → ℕ)
    (E : ∀ i, G(q i, P; A) ≃ {W : G(q i + d, M; A) //
      W.toSubmodule ≤ V.toSubmodule ∧ U.toSubmodule ≤ W.toSubmodule})
    (hE : ∀ ⦃i j⦄, i < j → ∀ (S : G(q i, P; A)) (T : G(q j, P; A)),
      (E i S).val.toSubmodule ≤ (E j T).val.toSubmodule ↔ S.toSubmodule ≤ T.toSubmodule) :
    GrassmannianFlag A P q ≃ FlagBetween U V q := by
  let steps := (Equiv.piCongrRight E).trans Equiv.subtypePiEquivPi.symm
  -- Collect the bounds on each step, then swap the bounds and nesting conditions.
  refine (Equiv.subtypeEquiv steps ?_).trans
    (Equiv.subtypeSubtypeComm
      (q' := fun W ↦ ∀ ⦃i j⦄, i < j → (W.val i).toSubmodule ≤ (W.val j).toSubmodule)
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl))
  intro S
  simp only [steps, Equiv.trans_apply, Equiv.subtypePiEquivPi, Equiv.coe_fn_symm_mk,
    Equiv.piCongrRight_apply, Pi.map_apply]
  exact ⟨fun h _ _ hij ↦ (hE hij _ _).mpr (h hij),
    fun h _ _ hij ↦ (hE hij _ _).mp (h hij)⟩

section Interval

variable {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
  {d e n : ℕ} (U : G(e + d, M; A)) (V : G(d, M; A))
  (h : U.toSubmodule ≤ V.toSubmodule) (q : Fin n → ℕ)
  (B : Type w) [CommRing B] [Algebra A B]

/-- Flags in the interval quotient classify intermediate flags between the extended kernels. -/
def flagIntervalFlagEquiv :
    GrassmannianFlag B (B ⊗[A] flagIntervalModule U V h) q ≃
      FlagBetween (U.baseChange B) (V.baseChange B) q :=
  flagBetweenEquivOfLeIff q (fun i ↦ flagIntervalEquiv U V h (q i) B)
    (fun _ _ _ ↦ toSubmodule_flagIntervalEquiv_le_iff U V h)

variable {B}

/-- Each intermediate step is the image of the corresponding quotient step. -/
@[simp]
theorem flagIntervalFlagEquiv_apply_val
    (S : GrassmannianFlag B (B ⊗[A] flagIntervalModule U V h) q) (i : Fin n) :
    (flagIntervalFlagEquiv U V h q B S).val.val i =
      (flagIntervalEquiv U V h (q i) B (S.val i)).val := by
  simp [flagIntervalFlagEquiv, flagBetweenEquivOfLeIff, Equiv.subtypePiEquivPi]

/-- The inverse recovers each quotient step by the inverse interval correspondence. -/
@[simp]
theorem flagIntervalFlagEquiv_symm_apply_val
    (W : FlagBetween (U.baseChange B) (V.baseChange B) q) (i : Fin n) :
    ((flagIntervalFlagEquiv U V h q B).symm W).val i =
      (flagIntervalEquiv U V h (q i) B).symm ⟨W.val.val i, W.property i⟩ := by
  simp [flagIntervalFlagEquiv, flagBetweenEquivOfLeIff, Equiv.subtypePiEquivPi]

/-- An intermediate step agrees after change of test algebra exactly when the
corresponding step in the interval quotient does. -/
theorem flagIntervalFlagEquiv_apply_val_eq_map_iff {C : Type w} [CommRing C] [Algebra A C]
    (f : B →ₐ[A] C) (S : GrassmannianFlag B (B ⊗[A] flagIntervalModule U V h) q)
    (S' : GrassmannianFlag C (C ⊗[A] flagIntervalModule U V h) q) (i : Fin n) :
    (flagIntervalFlagEquiv U V h q C S').val.val i =
      map f ((flagIntervalFlagEquiv U V h q B S).val.val i) ↔
        S'.val i = map f (S.val i) := by
  simp [Subtype.val_inj]

end Interval

section Tower

variable {R : Type u} {A : Type w} {M : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]
  (B : Type w) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  {d e n : ℕ} (U : G(e + d, A ⊗[R] M; A)) (V : G(d, A ⊗[R] M; A))
  (h : U.toSubmodule ≤ V.toSubmodule) (q : Fin n → ℕ)

/-- For kernels in `A ⊗[R] M`, a flag in the extended interval quotient classifies
intermediate kernels in `B ⊗[R] M`. -/
def flagIntervalMapFlagEquiv :
    GrassmannianFlag B (B ⊗[A] flagIntervalModule U V h) q ≃
      FlagBetween (map (IsScalarTower.toAlgHom R A B) U) (map (IsScalarTower.toAlgHom R A B) V) q :=
  flagBetweenEquivOfLeIff q (fun i ↦ flagIntervalMapEquiv B U V h (q i))
    (fun _ _ _ ↦ toSubmodule_flagIntervalMapEquiv_le_iff U V h)

variable {B}

/-- Projecting to one intermediate step gives the tower correspondence at that rank. -/
@[simp]
theorem flagIntervalMapFlagEquiv_apply_val
    (S : GrassmannianFlag B (B ⊗[A] flagIntervalModule U V h) q) (i : Fin n) :
    (flagIntervalMapFlagEquiv B U V h q S).val.val i =
      (flagIntervalMapEquiv B U V h (q i) (S.val i)).val := by
  simp [flagIntervalMapFlagEquiv, flagBetweenEquivOfLeIff, Equiv.subtypePiEquivPi]

/-- The inverse recovers each quotient step by the inverse tower correspondence. -/
@[simp]
theorem flagIntervalMapFlagEquiv_symm_apply_val
    (W : FlagBetween (map (IsScalarTower.toAlgHom R A B) U)
      (map (IsScalarTower.toAlgHom R A B) V) q) (i : Fin n) :
    ((flagIntervalMapFlagEquiv B U V h q).symm W).val i =
      (flagIntervalMapEquiv B U V h (q i)).symm ⟨W.val.val i, W.property i⟩ := by
  simp [flagIntervalMapFlagEquiv, flagBetweenEquivOfLeIff, Equiv.subtypePiEquivPi]

/-- For a family over `A`, an intermediate step agrees after mapping over `R` exactly
when the corresponding step in the interval quotient agrees after mapping over `A`. -/
theorem flagIntervalMapFlagEquiv_apply_val_eq_map_iff {C : Type w} [CommRing C]
    [Algebra R C] [Algebra A C] [IsScalarTower R A C] (f : B →ₐ[A] C)
    (S : GrassmannianFlag B (B ⊗[A] flagIntervalModule U V h) q)
    (S' : GrassmannianFlag C (C ⊗[A] flagIntervalModule U V h) q) (i : Fin n) :
    (flagIntervalMapFlagEquiv C U V h q S').val.val i =
      map (f.restrictScalars R) ((flagIntervalMapFlagEquiv B U V h q S).val.val i) ↔
        S'.val i = map f (S.val i) := by
  simp [Subtype.val_inj]

end Tower

end

end Module.Grassmannian
