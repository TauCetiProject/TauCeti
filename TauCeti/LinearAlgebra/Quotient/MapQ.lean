/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quotienting a surjection by matching relations

When a linear map carries the source relations onto the target relations, the
induced map kills exactly the classes represented by its original kernel.
This lets one use a concrete description of that kernel in a second quotient.
-/

public section

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {p K : Submodule R M} {q : Submodule R N} {f : M →ₗ[R] N}

/-- If all target relations lift, passing to quotients adds no new kernel classes. -/
theorem ker_mapQ_of_map_eq (h : p.map f = q) :
    LinearMap.ker (p.mapQ q f (map_le_iff_le_comap.mp h.le)) = (LinearMap.ker f).map p.mkQ := by
  subst q
  rw [ker_mapQ, comap_map_eq, map_sup, mkQ_map_self, bot_sup_eq]

variable (h : p.map f = q) (hf : Function.Surjective f) (hk : LinearMap.ker f = K)

/-- For a surjection taking p onto q with kernel K, killing the image of K in
the quotient by p gives the quotient by q. -/
noncomputable def mapQEquivOfSurjective (h : p.map f = q) (hf : Function.Surjective f)
    (hk : LinearMap.ker f = K) : ((M ⧸ p) ⧸ K.map p.mkQ) ≃ₗ[R] N ⧸ q :=
  (quotEquivOfEq _ _ ((ker_mapQ_of_map_eq h).trans (congrArg (map p.mkQ) hk)).symm).trans
    ((p.mapQ q f (map_le_iff_le_comap.mp h.le)).quotKerEquivOfSurjective
      (p.mapQ_surjective q f _ hf))

@[simp]
theorem mapQEquivOfSurjective_mk (t : M ⧸ p) :
    mapQEquivOfSurjective h hf hk (Quotient.mk t) =
      p.mapQ q f (map_le_iff_le_comap.mp h.le) t := by
  rw [mapQEquivOfSurjective, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- Any lift of a target representative computes the inverse. -/
theorem mapQEquivOfSurjective_symm_mk {x : M} {y : N} (hy : f x = y) :
    (mapQEquivOfSurjective h hf hk).symm (Quotient.mk y) =
      Quotient.mk (Quotient.mk x) := by
  rw [LinearEquiv.symm_apply_eq, mapQEquivOfSurjective_mk, mapQ_apply, hy]

end Submodule
