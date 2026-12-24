/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Extending a partial diffeomorphism along a complement

Let `W` and `Z` be topological complements in a normed space `E`, with projections `pr_W` onto `W`
along `Z` and `pr_Z` onto `Z` along `W`. A partial diffeomorphism `ρ` of `W` and a vector `c ∈ Z`
give the partial diffeomorphism `v ↦ ρ (pr_W v) + (pr_Z v - c)` of `E = W ⊕ Z`
(`PartialDiffeomorph.extendAlongCompl`). It is `ρ` times the translation by `-c` of `Z`, read
through the splitting `E ≃L W × Z`. Its component in `W` is `ρ ∘ pr_W`
(`PartialDiffeomorph.projectionOntoL_extendAlongCompl`), so it maps `v` into `Z` exactly when
`ρ (pr_W v) = 0`.
-/

public noncomputable section

open Set Submodule
open scoped Manifold

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {W Z : Submodule 𝕜 E} (h : W.IsTopCompl Z) {n : WithTop ℕ∞}
  (ρ : PartialDiffeomorph 𝓘(𝕜, W) 𝓘(𝕜, W) W W n) (c : Z)

/-- A partial diffeomorphism `ρ` of `W`, extended to the partial diffeomorphism
`v ↦ ρ (pr_W v) + (pr_Z v - c)` of `E = W ⊕ Z`, for `c ∈ Z`: the product of `ρ` with the
translation by `-c` of `Z`, read through the splitting `E ≃L W × Z`. -/
def extendAlongCompl : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) E E n :=
  (((prodEquivOfIsTopCompl W Z h).symm.toPartialDiffeomorphProd (n := n)).trans
    (ρ.prod (Diffeomorph.smulAdd n (1 : 𝕜) (-c) one_ne_zero).toPartialDiffeomorph)).trans
    ((prodEquivOfIsTopCompl W Z h).symm.toPartialDiffeomorphProd (n := n)).symm

/-- `PartialDiffeomorph.extendAlongCompl` sends `v` to `ρ (pr_W v) + (pr_Z v - c)`. -/
@[simp]
theorem extendAlongCompl_apply (v : E) :
    ρ.extendAlongCompl h c v =
      (ρ (W.projectionOntoL Z h v) : E) + (Z.projectionOntoL W h.symm v - c : Z) := by
  rw [extendAlongCompl, coe_trans, coe_trans, Function.comp_apply, Function.comp_apply,
    ContinuousLinearEquiv.coe_toPartialDiffeomorphProd_symm, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.coe_toPartialDiffeomorphProd, prodEquivOfIsTopCompl_symm_apply,
    prod_apply, Diffeomorph.coe_toPartialDiffeomorph, Diffeomorph.smulAdd_apply, one_smul,
    ← sub_eq_add_neg, prodEquivOfIsTopCompl_apply]

/-- The inverse of `PartialDiffeomorph.extendAlongCompl` sends `u` to
`ρ⁻¹ (pr_W u) + (pr_Z u + c)`. -/
@[simp]
theorem extendAlongCompl_symm_apply (u : E) :
    (ρ.extendAlongCompl h c).toPartialEquiv.symm u =
      (ρ.symm (W.projectionOntoL Z h u) : E) + (Z.projectionOntoL W h.symm u + c : Z) := by
  rw [coe_toPartialEquiv_symm, extendAlongCompl, coe_trans_symm, coe_trans_symm,
    Function.comp_apply, Function.comp_apply, symm_symm,
    ContinuousLinearEquiv.coe_toPartialDiffeomorphProd,
    ContinuousLinearEquiv.coe_toPartialDiffeomorphProd_symm, ContinuousLinearEquiv.symm_symm,
    prodEquivOfIsTopCompl_symm_apply, prod_symm, prod_apply,
    Diffeomorph.coe_toPartialDiffeomorph_symm, Diffeomorph.smulAdd_symm_apply, inv_one, one_smul,
    sub_neg_eq_add, prodEquivOfIsTopCompl_apply]

/-- The source of `PartialDiffeomorph.extendAlongCompl` is the preimage of that of `ρ` under
`pr_W`. -/
@[simp]
theorem extendAlongCompl_source :
    (ρ.extendAlongCompl h c).source = W.projectionOntoL Z h ⁻¹' ρ.source := by
  ext v
  simp [extendAlongCompl]

/-- The target of `PartialDiffeomorph.extendAlongCompl` is the preimage of that of `ρ` under
`pr_W`. -/
@[simp]
theorem extendAlongCompl_target :
    (ρ.extendAlongCompl h c).target = W.projectionOntoL Z h ⁻¹' ρ.target := by
  ext v
  simp [extendAlongCompl]

/-- The component in `W` of `PartialDiffeomorph.extendAlongCompl` is `ρ ∘ pr_W`. Not `@[simp]`:
`PartialDiffeomorph.extendAlongCompl_apply` rewrites its left-hand side. -/
theorem projectionOntoL_extendAlongCompl (v : E) :
    W.projectionOntoL Z h (ρ.extendAlongCompl h c v) = ρ (W.projectionOntoL Z h v) := by
  rw [extendAlongCompl_apply, map_add, projectionOntoL_apply_left, projectionOntoL_apply_right,
    add_zero]

end PartialDiffeomorph
