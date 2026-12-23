/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
public import TauCeti.NumberTheory.SecondMoment.LabelStructure

/-!
# Scaled labels of a descent pair

Let `O` be a descent pair over a CM field `E`, `w` one of its chosen places with residue field
`k_w`, and `T` a character of a `k_w`-algebra `K` that is `1` at no unit of `k_w` other than `1`.
Through `T`, each character of `k_wˣ` is named by a unit of `k_w`
(`MulChar.thetaCharMulEquiv`); the *naming unit* `a_w` of `O` at `w`
(`TauCeti.ThetaLift.DescentPair.namingUnit`) names the tame part of `O` at `w`. The *scaled label*
of a label `c` at `w` (`TauCeti.ThetaLift.DescentPair.scaledLabel`) is `c` with its roots
multiplied by `a_w⁻¹`; it has the root `1` exactly when `c` has the root `a_w`
(`TauCeti.ThetaLift.DescentPair.isRoot_one_scaledLabel_iff`).

## Main definitions

* `TauCeti.ThetaLift.DescentPair.namingUnit`: the unit naming the tame part at a chosen place.
* `TauCeti.ThetaLift.DescentPair.scaledLabel`: a label with its roots multiplied by the inverse
  of the naming unit.

## Main results

* `TauCeti.ThetaLift.DescentPair.thetaCharHom_namingUnit`: the naming unit names the tame part.
* `TauCeti.ThetaLift.DescentPair.namingUnit_pow_eq_one_iff`: a power of the naming unit is `1`
  exactly when the same power of the tame part is.
* `TauCeti.ThetaLift.DescentPair.isRoot_one_scaledLabel_iff`: the scaled label has the root `1`
  iff the label has the root `a_w`.
* `TauCeti.ThetaLift.DescentPair.scaledLabel_def`: the scaled label is `c.scaleRoots a_w⁻¹`.
* `TauCeti.ThetaLift.DescentPair.isLabel_scaledLabel_iff`,
  `TauCeti.ThetaLift.DescentPair.natDegree_scaledLabel`: scaling keeps labels and the degree.

## Attribution

Adapted from `New.Selmer.scaledTypePoly`
(`src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean`) and
`not_isRoot_one_scaleRoots_inv`
(`src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean`) of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
label is scaled by the name of the inverse tame part, which is the inverse of the naming unit.
-/

public section

open IsDedekindDomain NumberField Polynomial

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {r : Type*}
  [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n) (w : O.chosen) {K : Type*}
  [CommRing K] [Nontrivial K]
  [Algebra (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) K]
  (T : MulChar K ℂ)
  (hT : ∀ x : (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ,
    T (algebraMap (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) K x) = 1 → x = 1)

/-- The unit `a_w` of the residue field at the chosen place `w` that names, through `T`, the tame
part of `O` at `w`. -/
noncomputable def namingUnit : (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ :=
  T.thetaCharMulEquiv hT
    (MulChar.ofUnitHom (Circle.toUnits.comp (O.chosenTamePart w)))

/-- The naming unit names the tame part of `O` at `w`. -/
@[simp]
theorem thetaCharHom_namingUnit :
    T.thetaCharHom (O.namingUnit w T hT) =
      MulChar.ofUnitHom (Circle.toUnits.comp (O.chosenTamePart w)) :=
  T.thetaCharHom_thetaCharMulEquiv _ _

/-- A power of the naming unit `a_w` is `1` exactly when the same power of the tame part of `O` at
`w` is: `T` names characters injectively. -/
theorem namingUnit_pow_eq_one_iff (x : ℕ) :
    O.namingUnit w T hT ^ x = 1 ↔ O.chosenTamePart w ^ x = 1 := by
  have hinj := T.thetaCharHom_injective hT
  have hχ : ∀ χ : (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* ℂˣ,
      MulChar.ofUnitHom χ = MulChar.mulEquivToUnitHom.symm χ := fun _ ↦ rfl
  rw [← hinj.eq_iff, map_pow, map_one, thetaCharHom_namingUnit, hχ, ← map_pow,
    MulEquiv.map_eq_one_iff]
  simp only [MonoidHom.ext_iff, pow_apply, MonoidHom.comp_apply, one_apply]
  refine forall_congr' fun g ↦ ?_
  rw [← map_pow, map_eq_one_iff _ fun a b h ↦ Circle.ext (by simpa using congrArg Units.val h)]

/-- The scaled label at `w` of a polynomial `c`: `c` with its roots multiplied by the inverse of
the naming unit `a_w`. -/
noncomputable def scaledLabel
    (c : (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X]) :
    (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X] :=
  c.scaleRoots ((O.namingUnit w T hT)⁻¹ : (IsLocalRing.ResidueField
    (w.val.adicCompletionIntegers E))ˣ)

/-- The scaled label is the label with its roots scaled by the inverse of the naming unit. -/
theorem scaledLabel_def (c : (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X]) :
    O.scaledLabel w T hT c = c.scaleRoots ((O.namingUnit w T hT)⁻¹ : (IsLocalRing.ResidueField
      (w.val.adicCompletionIntegers E))ˣ) :=
  (rfl)

/-- The scaled label is a label exactly when the label is. -/
@[simp]
theorem isLabel_scaledLabel_iff
    {c : (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X]} :
    SecondMoment.IsLabel (O.scaledLabel w T hT c) ↔ SecondMoment.IsLabel c :=
  SecondMoment.isLabel_scaleRoots_iff (Units.isUnit _)

/-- The scaled label has the root `1` exactly when the label has the root `a_w`. -/
theorem isRoot_one_scaledLabel_iff
    {c : (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X]} :
    (O.scaledLabel w T hT c).IsRoot 1 ↔ c.IsRoot (O.namingUnit w T hT) := by
  rw [scaledLabel, IsRoot.def, IsRoot.def, ← Units.inv_mul (O.namingUnit w T hT),
    scaleRoots_eval_mul, mul_eq_zero, or_iff_right (pow_ne_zero _ (Units.ne_zero _))]

/-- Scaling the roots keeps the degree. -/
@[simp]
theorem natDegree_scaledLabel
    (c : (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X]) :
    (O.scaledLabel w T hT c).natDegree = c.natDegree :=
  natDegree_scaleRoots _ _

end TauCeti.ThetaLift.DescentPair
