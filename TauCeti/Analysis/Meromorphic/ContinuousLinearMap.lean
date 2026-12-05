/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic

import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Meromorphic functions and continuous linear or bilinear maps

Composing a meromorphic function with a fixed continuous linear map, or pairing two meromorphic
functions through a continuous bilinear map, preserves meromorphy at a point, on a set, and
globally, with no completeness assumptions on the source or target normed spaces.

## Main results

* `ContinuousLinearMap.comp_meromorphicAt`, `ContinuousLinearMap.comp_meromorphicOn`,
  `ContinuousLinearMap.comp_meromorphic`: postcomposition with a continuous linear map preserves
  meromorphy.
* `ContinuousLinearMap.meromorphicAt_bilinear`, `ContinuousLinearMap.meromorphicOn_bilinear`,
  `ContinuousLinearMap.meromorphic_bilinear`: evaluating a continuous bilinear map on a pair of
  meromorphic functions preserves meromorphy.
* `MeromorphicAt.clm_apply`, `MeromorphicAt.clm_comp`, `MeromorphicAt.smulRight` (and their
  `MeromorphicOn` and `Meromorphic` variants): meromorphy is preserved under pointwise evaluation,
  operator composition, and the pointwise `smulRight` operator `z ↦ (f z).smulRight (g z)` (which
  has rank at most one when `S = 𝕜`).
-/

public section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

namespace ContinuousLinearMap

/-- Postcomposing a meromorphic function with a continuous linear map preserves meromorphy at a
point. No completeness assumption is needed. -/
@[to_fun (attr := fun_prop)]
theorem comp_meromorphicAt (L : E →L[𝕜] F) {f : 𝕜 → E} {x : 𝕜} (hf : MeromorphicAt f x) :
    MeromorphicAt (L ∘ f) x := by
  rcases hf with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  convert (L.analyticAt _).comp hn with z
  exact (map_smul L _ _).symm

/-- Postcomposing a meromorphic function with a continuous linear map preserves meromorphy on a
set. No completeness assumption is needed. -/
@[to_fun (attr := fun_prop)]
theorem comp_meromorphicOn (L : E →L[𝕜] F) {f : 𝕜 → E} {U : Set 𝕜} (hf : MeromorphicOn f U) :
    MeromorphicOn (L ∘ f) U :=
  fun x hx ↦ L.comp_meromorphicAt (hf x hx)

/-- Postcomposing a globally meromorphic function with a continuous linear map preserves global
meromorphy. No completeness assumption is needed. -/
@[to_fun (attr := fun_prop)]
theorem comp_meromorphic (L : E →L[𝕜] F) {f : 𝕜 → E} (hf : Meromorphic f) :
    Meromorphic (L ∘ f) :=
  fun x ↦ L.comp_meromorphicAt (hf x)

/-- Pairing two functions meromorphic at `x` through a continuous bilinear map yields a function
meromorphic at `x`. No completeness assumption is needed. -/
@[fun_prop]
theorem meromorphicAt_bilinear (B : E →L[𝕜] F →L[𝕜] G) {f : 𝕜 → E} {g : 𝕜 → F} {x : 𝕜}
    (hf : MeromorphicAt f x) (hg : MeromorphicAt g x) :
    MeromorphicAt (fun z ↦ B (f z) (g z)) x := by
  rcases hf with ⟨m, hm⟩
  rcases hg with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  convert (B.analyticAt_bilinear _).comp₂ hm hn with z
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul, pow_add, mul_comm]

/-- Pairing two functions meromorphic on `U` through a continuous bilinear map yields a function
meromorphic on `U`. No completeness assumption is needed. -/
@[fun_prop]
theorem meromorphicOn_bilinear (B : E →L[𝕜] F →L[𝕜] G) {f : 𝕜 → E} {g : 𝕜 → F} {U : Set 𝕜}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) :
    MeromorphicOn (fun z ↦ B (f z) (g z)) U :=
  fun x hx ↦ B.meromorphicAt_bilinear (hf x hx) (hg x hx)

/-- Pairing two globally meromorphic functions through a continuous bilinear map yields a globally
meromorphic function. No completeness assumption is needed. -/
@[fun_prop]
theorem meromorphic_bilinear (B : E →L[𝕜] F →L[𝕜] G) {f : 𝕜 → E} {g : 𝕜 → F}
    (hf : Meromorphic f) (hg : Meromorphic g) :
    Meromorphic (fun z ↦ B (f z) (g z)) :=
  fun x ↦ B.meromorphicAt_bilinear (hf x) (hg x)

end ContinuousLinearMap

namespace MeromorphicAt

/-- Pointwise evaluation of a meromorphic operator family on a meromorphic vector family is
meromorphic at the point. -/
@[fun_prop]
theorem clm_apply {f : 𝕜 → E →L[𝕜] F} {g : 𝕜 → E} {x : 𝕜}
    (hf : MeromorphicAt f x) (hg : MeromorphicAt g x) :
    MeromorphicAt (fun z ↦ f z (g z)) x :=
  (ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)).meromorphicAt_bilinear hf hg

/-- Pointwise composition of two meromorphic operator families is meromorphic at the point. -/
@[fun_prop]
theorem clm_comp {f : 𝕜 → F →L[𝕜] G} {g : 𝕜 → E →L[𝕜] F} {x : 𝕜}
    (hf : MeromorphicAt f x) (hg : MeromorphicAt g x) :
    MeromorphicAt (fun z ↦ (f z).comp (g z)) x :=
  (ContinuousLinearMap.compL 𝕜 E F G).meromorphicAt_bilinear hf hg

/-- The pointwise `smulRight` operator `z ↦ (f z).smulRight (g z)` of two meromorphic families
(rank at most one when `S = 𝕜`) is meromorphic at the point. -/
@[fun_prop]
theorem smulRight {S : Type*} [NormedRing S] [NormedAlgebra 𝕜 S] [Module S F]
    [IsBoundedSMul S F] [IsScalarTower 𝕜 S F] [SMulCommClass S 𝕜 F]
    {f : 𝕜 → E →L[𝕜] S} {g : 𝕜 → F} {x : 𝕜}
    (hf : MeromorphicAt f x) (hg : MeromorphicAt g x) :
    MeromorphicAt (fun z ↦ (f z).smulRight (g z)) x :=
  (ContinuousLinearMap.smulRightL 𝕜 𝕜 S E F).meromorphicAt_bilinear hf hg

end MeromorphicAt

namespace MeromorphicOn

/-- Pointwise evaluation of a meromorphic operator family on a meromorphic vector family is
meromorphic on the set. -/
@[fun_prop]
theorem clm_apply {f : 𝕜 → E →L[𝕜] F} {g : 𝕜 → E} {U : Set 𝕜}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) :
    MeromorphicOn (fun z ↦ f z (g z)) U :=
  fun x hx ↦ (hf x hx).clm_apply (hg x hx)

/-- Pointwise composition of two meromorphic operator families is meromorphic on the set. -/
@[fun_prop]
theorem clm_comp {f : 𝕜 → F →L[𝕜] G} {g : 𝕜 → E →L[𝕜] F} {U : Set 𝕜}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) :
    MeromorphicOn (fun z ↦ (f z).comp (g z)) U :=
  fun x hx ↦ (hf x hx).clm_comp (hg x hx)

/-- The pointwise `smulRight` operator `z ↦ (f z).smulRight (g z)` of two meromorphic families
(rank at most one when `S = 𝕜`) is meromorphic on the set. -/
@[fun_prop]
theorem smulRight {S : Type*} [NormedRing S] [NormedAlgebra 𝕜 S] [Module S F]
    [IsBoundedSMul S F] [IsScalarTower 𝕜 S F] [SMulCommClass S 𝕜 F]
    {f : 𝕜 → E →L[𝕜] S} {g : 𝕜 → F} {U : Set 𝕜}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) :
    MeromorphicOn (fun z ↦ (f z).smulRight (g z)) U :=
  fun x hx ↦ (hf x hx).smulRight (hg x hx)

end MeromorphicOn

namespace Meromorphic

/-- Pointwise evaluation of a globally meromorphic operator family on a globally meromorphic vector
family is globally meromorphic. -/
@[fun_prop]
theorem clm_apply {f : 𝕜 → E →L[𝕜] F} {g : 𝕜 → E}
    (hf : Meromorphic f) (hg : Meromorphic g) :
    Meromorphic (fun z ↦ f z (g z)) :=
  fun x ↦ (hf x).clm_apply (hg x)

/-- Pointwise composition of two globally meromorphic operator families is globally meromorphic. -/
@[fun_prop]
theorem clm_comp {f : 𝕜 → F →L[𝕜] G} {g : 𝕜 → E →L[𝕜] F}
    (hf : Meromorphic f) (hg : Meromorphic g) :
    Meromorphic (fun z ↦ (f z).comp (g z)) :=
  fun x ↦ (hf x).clm_comp (hg x)

/-- The pointwise `smulRight` operator `z ↦ (f z).smulRight (g z)` of two globally meromorphic
families (rank at most one when `S = 𝕜`) is globally meromorphic. -/
@[fun_prop]
theorem smulRight {S : Type*} [NormedRing S] [NormedAlgebra 𝕜 S] [Module S F]
    [IsBoundedSMul S F] [IsScalarTower 𝕜 S F] [SMulCommClass S 𝕜 F]
    {f : 𝕜 → E →L[𝕜] S} {g : 𝕜 → F}
    (hf : Meromorphic f) (hg : Meromorphic g) :
    Meromorphic (fun z ↦ (f z).smulRight (g z)) :=
  fun x ↦ (hf x).smulRight (hg x)

end Meromorphic
