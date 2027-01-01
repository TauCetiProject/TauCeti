/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# The coordinate of a one-dimensional piece of a graded module

Let `M` be a graded torsion-free module over a domain `k` whose piece of degree `p` is the line
`k a` of a vector `a ≠ 0`. This file defines the linear functional on `M` that maps a vector to the
coefficient of `a` in its component of degree `p`.

## Main definitions

* `TauCeti.InternalGrading.lineCoord`: the coefficient of `a` in the component of degree `p`.

## Main results

* `TauCeti.InternalGrading.lineCoord_apply_smul_eq_homogeneousComponent`: the component of degree
  `p` of `m` is `lineCoord m • a`.
* `TauCeti.InternalGrading.lineCoord_of_mem_ne`: the functional vanishes on the pieces of degree
  different from `p`.
-/

public section

namespace TauCeti.InternalGrading

variable {k M ι : Type*} [Ring k] [IsDomain k] [AddCommGroup M] [Module k M]
  [Module.IsTorsionFree k M] [DecidableEq ι] (G : InternalGrading k M ι) {p i : ι} {a m : M}

/-- If the piece of degree `p` is the line `k a`, the linear functional that maps a vector to the
coefficient of `a` in its component of degree `p`. -/
noncomputable def lineCoord (hline : G.piece p = Submodule.span k {a}) (ha : a ≠ 0) : M →ₗ[k] k :=
  (LinearEquiv.coord k M a ha).toLinearMap ∘ₗ
    (LinearEquiv.ofEq _ _ hline).toLinearMap ∘ₗ homogeneousProj G.piece p

/-- The coordinate of a vector `m` times `a` is the component of degree `p` of `m`. -/
theorem lineCoord_apply_smul_eq_homogeneousComponent (hline : G.piece p = Submodule.span k {a})
    (ha : a ≠ 0) (m : M) : G.lineCoord hline ha m • a = homogeneousComponent G.piece p m := by
  rw [lineCoord, LinearMap.comp_apply, LinearMap.comp_apply, homogeneousComponent_apply,
    ← homogeneousProj_apply]
  exact (LinearEquiv.coord_apply_smul k M a ha _).trans (LinearEquiv.coe_ofEq_apply hline _)

/-- A vector of degree `p` is its coordinate times `a`. -/
theorem lineCoord_apply_smul (hline : G.piece p = Submodule.span k {a}) (ha : a ≠ 0)
    (hm : m ∈ G.piece p) : G.lineCoord hline ha m • a = m := by
  rw [lineCoord_apply_smul_eq_homogeneousComponent, homogeneousComponent_apply_of_mem _ hm]

/-- The coordinate of `a` is `1`. -/
@[simp]
theorem lineCoord_self (hline : G.piece p = Submodule.span k {a}) (ha : a ≠ 0) :
    G.lineCoord hline ha a = 1 := by
  have h := G.lineCoord_apply_smul hline ha (hline ▸ Submodule.mem_span_singleton_self a)
  exact smul_left_injective k ha (h.trans (one_smul k a).symm)

/-- The coordinate vanishes on the pieces of degree different from `p`. -/
theorem lineCoord_of_mem_ne (hline : G.piece p = Submodule.span k {a}) (ha : a ≠ 0) (hi : i ≠ p)
    (hm : m ∈ G.piece i) : G.lineCoord hline ha m = 0 := by
  rw [lineCoord, LinearMap.comp_apply, LinearMap.comp_apply,
    homogeneousProj_apply_of_mem_ne _ hm hi, map_zero, map_zero]

end TauCeti.InternalGrading
