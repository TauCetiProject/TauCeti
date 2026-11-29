/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import Mathlib.Topology.Instances.TrivSqZeroExt
public import TauCeti.RingTheory.Huber.Padic.Field
public import TauCeti.RingTheory.Huber.Uniform

/-!
# Nonuniformity of the dual numbers over the p-adic field

`not_isUniform_dualNumber` is the nonuniformity check in `AdicEtaleGeometry/README.md` §A1.2a.
It uses `isPseudoUniformizer_p` and `IsUniform.isReduced_of_isPseudoUniformizer`.
-/

public section

namespace TauCeti.Huber.Padic

/-- For prime `p`, the dual numbers over `ℚ_[p]` with the product topology are not uniform.
This is the nonuniformity check from `AdicEtaleGeometry/README.md` §A1.2a with p-adic base. -/
theorem not_isUniform_dualNumber (p : ℕ) [Fact p.Prime] : ¬ IsUniform (DualNumber ℚ_[p]) := by
  intro huniform
  have hϖ : IsPseudoUniformizer (TrivSqZeroExt.inlHom ℚ_[p] ℚ_[p] (p : ℚ_[p])) :=
    (isPseudoUniformizer_p (p := p)).map
      (φ := TrivSqZeroExt.inlHom ℚ_[p] ℚ_[p]) TrivSqZeroExt.continuous_inl
  let _ : IsReduced (DualNumber ℚ_[p]) := IsUniform.isReduced_of_isPseudoUniformizer hϖ
  have hnil : IsNilpotent (TrivSqZeroExt.inr (1 : ℚ_[p]) : DualNumber ℚ_[p]) :=
    TrivSqZeroExt.isNilpotent_inr 1
  have hone : (1 : ℚ_[p]) = 0 := by
    simpa only [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] using
      congrArg TrivSqZeroExt.snd hnil.eq_zero
  exact one_ne_zero hone

end TauCeti.Huber.Padic
