/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Operator norms for nested continuous linear maps

The Gram operator involves several layers of continuous linear maps. Instance search for
the topology and norm of these types may fail when each layer must independently recover
its operator norm and scalar action. The `TauCeti.OperatorNorm` scope gives direct
instances whose definitions reduce to the canonical Mathlib constructions, including when
used with lemmas about Fréchet derivatives in another module.
-/

public noncomputable section

namespace TauCeti.OperatorNorm

/-- The canonical normed group of continuous linear maps. -/
scoped instance operatorGroup {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    NormedAddCommGroup (X →L[𝕜] Y) := ContinuousLinearMap.toNormedAddCommGroup

/-- The canonical normed space of continuous linear maps. -/
scoped instance operatorSpace {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    NormedSpace 𝕜 (X →L[𝕜] Y) := ContinuousLinearMap.toNormedSpace

/-- The canonical normed group on the real continuous dual. -/
scoped instance dualGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := operatorGroup

/-- The canonical normed space on the real continuous dual. -/
scoped instance dualSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := operatorSpace

/-- The canonical normed group of continuous real bilinear forms. -/
scoped instance bilinearGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := operatorGroup

/-- The canonical normed space of continuous real bilinear forms. -/
scoped instance bilinearSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := operatorSpace

/-- The canonical normed group for operators from linear maps to bilinear forms on their source. -/
scoped instance gramGroup {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup ((W →L[ℝ] X) →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ) := operatorGroup

/-- The canonical normed space for operators from linear maps to bilinear forms on their source. -/
scoped instance gramSpace {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ ((W →L[ℝ] X) →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ) := operatorSpace

end TauCeti.OperatorNorm
