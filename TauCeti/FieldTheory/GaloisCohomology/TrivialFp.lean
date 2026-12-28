/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Data.ZMod.TrivialAction
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Explicit

/-!
# Explicit degree-two `𝔽_n`-cohomology of the absolute Galois group

For an arbitrary field `K` and any `n : ℕ`, this file identifies the continuous cohomology group
`TauCeti.ContCohomology.cohomFp n (Field.absoluteGaloisGroup K) 2` with the explicit
inhomogeneous group `TauCeti.ContCohomology.H2 (AbsoluteGaloisGroup K) (ZMod n)` (with trivial
action) along `TauCeti.absoluteGaloisGroupRestrictEquiv K`.

## Main definitions

* `TauCeti.cohomFpTwoAbsoluteGaloisGroupAddEquivH2`: the additive equivalence
  `cohomFp n (Field.absoluteGaloisGroup K) 2 ≃+ H2 (AbsoluteGaloisGroup K) (ZMod n)`.

## Main statements

* `TauCeti.cohomFpTwoAbsoluteGaloisGroupAddEquivH2_apply`: its action on a class, expressed
  through `cohomFpAddEquivH2` and `cohomFpLinearEquiv` along `absoluteGaloisGroupRestrictEquiv`.
-/

public section

namespace TauCeti

open ContCohomology

/-- Identification between `cohomFp n (Field.absoluteGaloisGroup K) 2` and
`H2 (AbsoluteGaloisGroup K) (ZMod n)` with the trivial action, for an arbitrary field `K` and
natural number `n`. -/
noncomputable def cohomFpTwoAbsoluteGaloisGroupAddEquivH2 (n : ℕ) (K : Type*) [Field K] :
    letI : DistribMulAction (AbsoluteGaloisGroup K) (ZMod n) := trivialZModAction n _
    letI : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod n) := ⟨continuous_snd⟩
    cohomFp n (Field.absoluteGaloisGroup K) 2 ≃+ H2 (AbsoluteGaloisGroup K) (ZMod n) :=
  letI : DistribMulAction (AbsoluteGaloisGroup K) (ZMod n) := trivialZModAction n _
  letI : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod n) := ⟨continuous_snd⟩
  (cohomFpLinearEquiv n (absoluteGaloisGroupRestrictEquiv K) 2).toAddEquiv.trans
    (cohomFpAddEquivH2 n _ fun _ _ ↦ rfl)

/-- Action equation for `cohomFpTwoAbsoluteGaloisGroupAddEquivH2` in terms of
`cohomFpAddEquivH2` and `cohomFpLinearEquiv` along `absoluteGaloisGroupRestrictEquiv`. -/
theorem cohomFpTwoAbsoluteGaloisGroupAddEquivH2_apply (n : ℕ) (K : Type*) [Field K]
    (x : cohomFp n (Field.absoluteGaloisGroup K) 2) :
    letI : DistribMulAction (AbsoluteGaloisGroup K) (ZMod n) := trivialZModAction n _
    letI : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod n) := ⟨continuous_snd⟩
    cohomFpTwoAbsoluteGaloisGroupAddEquivH2 n K x =
      cohomFpAddEquivH2 n (AbsoluteGaloisGroup K) (fun _ _ ↦ rfl)
        (cohomFpLinearEquiv n (absoluteGaloisGroupRestrictEquiv K) 2 x) := by
  rw [cohomFpTwoAbsoluteGaloisGroupAddEquivH2, AddEquiv.trans_apply]
  rfl

end TauCeti
