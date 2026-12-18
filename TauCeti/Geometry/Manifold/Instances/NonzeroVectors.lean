/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The nonzero vectors of a normed space as a manifold

The nonzero vectors `{v : E // v ≠ 0}` of a normed space `E` over a nontrivially normed field `𝕜`
form an open subset of `E`. Their inclusion into `E` is the single chart of an analytic manifold
modelled on `E`. Mathlib lets the units `𝕜ˣ` act on the nonzero vectors by scalar multiplication
(`Units.nonZeroSubMul`), and this action is by analytic maps. For `𝕜 = ℂ` the nonzero vectors are
the complex manifolds `ℂⁿ ∖ {0}`, `n ≥ 1`, connected by `TauCeti.instConnectedSpaceNonZero` in
`TauCeti.Analysis.Normed.Module.Connected`, whose quotients by free, properly discontinuous groups
of dilations are the Hopf manifolds.

## Main results

* `TauCeti.instChartedSpaceNonZero`, `TauCeti.instIsManifoldNonZero`: the nonzero vectors of `E`
  are an analytic manifold modelled on `E`, charted by the inclusion.
* `TauCeti.contMDiff_val_nonZero`, `TauCeti.contMDiff_nonZero_iff`: the inclusion is analytic, and
  a map into the nonzero vectors is `C^n` exactly when its composite with the inclusion is.
* `TauCeti.instContMDiffConstSMulNonZero`: the units of `𝕜` act by analytic maps, and so does
  every subgroup of them, through `SetLike.contMDiffConstSMul`. This holds for the model
  `𝓘(𝕜', E)` of every normed field `𝕜'` whose scalars commute with those of `𝕜`, such as the
  real model `𝓘(ℝ, E)` of a complex space, on which de Rham cohomology is defined.
* `TauCeti.nonZeroDiffeomorphPuncturedSpace`: the nonzero vectors are diffeomorphic, by the
  identity, to the punctured space `TauCeti.puncturedSpace E`, the same set as an open subset of
  `E`, so the computations made on that open subset apply to them.
-/

public noncomputable section

open Topology
open scoped Manifold ContDiff

namespace TauCeti

section Topology

variable {E : Type*} [TopologicalSpace E] [Zero E]

/-- A nontrivial type has a nonzero element. -/
instance instNonemptyNonZero [Nontrivial E] : Nonempty {v : E // v ≠ 0} :=
  nonempty_subtype.mpr (exists_ne 0)

variable [T1Space E]

/-- The nonzero vectors are an open subset. -/
theorem isOpenEmbedding_val_nonZero : IsOpenEmbedding (Subtype.val : {v : E // v ≠ 0} → E) :=
  isOpen_ne.isOpenEmbedding_subtypeVal

/-- The nonzero vectors of `E` are charted by their inclusion into `E`. -/
instance instChartedSpaceNonZero [Nontrivial E] : ChartedSpace E {v : E // v ≠ 0} :=
  isOpenEmbedding_val_nonZero.singletonChartedSpace

end Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Nontrivial E] {n : ℕ∞ω}

/-- The nonzero vectors of `E` are an analytic manifold modelled on `E`. -/
instance instIsManifoldNonZero : IsManifold 𝓘(𝕜, E) n {v : E // v ≠ 0} :=
  isOpenEmbedding_val_nonZero.isManifold_singleton

/-- The inclusion of the nonzero vectors into `E` is analytic. -/
theorem contMDiff_val_nonZero :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) n (Subtype.val : {v : E // v ≠ 0} → E) :=
  contMDiff_isOpenEmbedding isOpenEmbedding_val_nonZero

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map into the nonzero vectors is `C^n` exactly when it is `C^n` as a map into `E`. -/
theorem contMDiff_nonZero_iff {f : M → {v : E // v ≠ 0}} :
    ContMDiff I 𝓘(𝕜, E) n f ↔ ContMDiff I 𝓘(𝕜, E) n (fun x ↦ (f x : E)) :=
  ⟨contMDiff_val_nonZero.comp, ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_val_nonZero⟩

/-- The units of `𝕜` act on the nonzero vectors of `E` by analytic maps, also for the model
`𝓘(𝕜', E)` of a normed field `𝕜'` whose scalars commute with those of `𝕜`, such as `ℝ` when
`𝕜 = ℂ`. -/
instance instContMDiffConstSMulNonZero {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedSpace 𝕜' E] [SMulCommClass 𝕜' 𝕜 E] :
    ContMDiffConstSMul 𝓘(𝕜', E) n 𝕜ˣ {v : E // v ≠ 0} where
  contMDiff_const_smul a := contMDiff_nonZero_iff.mpr
    ((contDiff_const_smul (a : 𝕜)).contMDiff.comp contMDiff_val_nonZero)

variable (𝕜 E n) in
/-- The nonzero vectors `{v : E // v ≠ 0}`, charted by their inclusion into `E`, and the punctured
space `TauCeti.puncturedSpace E`, the same set as an open subset of `E`, are the same manifold: the
identity is a diffeomorphism between them. -/
def nonZeroDiffeomorphPuncturedSpace :
    {v : E // v ≠ 0} ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ puncturedSpace E where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ mem_puncturedSpace.symm
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_val_nonZero
  contMDiff_invFun := contMDiff_nonZero_iff.mpr contMDiff_subtypeVal

/-- The diffeomorphism `TauCeti.nonZeroDiffeomorphPuncturedSpace` does not move vectors. -/
@[simp]
theorem coe_nonZeroDiffeomorphPuncturedSpace_apply (v : {v : E // v ≠ 0}) :
    (nonZeroDiffeomorphPuncturedSpace 𝕜 E n v : E) = v := (rfl)

/-- The inverse of `TauCeti.nonZeroDiffeomorphPuncturedSpace` does not move vectors. -/
@[simp]
theorem coe_nonZeroDiffeomorphPuncturedSpace_symm_apply (v : puncturedSpace E) :
    ((nonZeroDiffeomorphPuncturedSpace 𝕜 E n).symm v : E) = v := (rfl)

end TauCeti
