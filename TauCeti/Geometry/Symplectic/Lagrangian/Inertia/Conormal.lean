/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Leray
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# Inertia index at a conormal

Split the cotangent space into tangent and normal coordinate blocks. In the tangent block
a positive quadratic test gives a negative definite Leray form for the convention dξ ∧ dx.
In the normal block the fibre and the conormal coincide. Their intersection accounts for
the entire dimension correction in the microstalk shift.

## References

* S. Guillermou, *Sheaves and symplectic geometry of cotangent bundles*, arXiv:1905.07341,
  Example 1.4.5 (the conormal test).
* M. Kashiwara, P. Schapira, *Sheaves on manifolds*, Section A.3 (the inertia index).
-/

public section

open Module

namespace TauCeti.SymplecticForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {σ : SymplecticForm V} {F H T : Submodule ℝ V}

/-- The numerator of the microstalk shift vanishes for a split conormal with a positive
tangential test. The normal test subspace is arbitrary since the first two normal entries
are equal. The dimension of the conormal models the base dimension. -/
theorem inertiaIndex_prod_add_finrank_sub_finrank_inf_eq_zero (hF : σ.IsIsotropic F)
    (hT : σ.IsIsotropic T) (h : IsCompl F T)
    (hp : ∀ y : H, y ≠ 0 → 0 < σ (lerayGraphMap h H y) y)
    (ω : SymplecticForm W) (N U : Submodule ℝ W) :
    (σ.prod ω).inertiaIndex (F.prod N) (H.prod N) (T.prod U) +
      finrank ℝ (H.prod N) - finrank ℝ (F.prod N ⊓ H.prod N : Submodule ℝ (V × W)) = 0 := by
  have hd : Disjoint F H := by
    refine Submodule.disjoint_def.mpr fun y hy hy' ↦ ?_
    by_contra hn
    have hpos := hp ⟨y, hy'⟩ (fun e ↦ hn (congrArg Subtype.val e))
    exact hpos.ne' (mem_orthogonal_iff.mp (isIsotropic_iff_le.mp hF hy) _
      (lerayGraphMap h H ⟨y, hy'⟩).property)
  rw [inertiaIndex_prod, inertiaIndex_self_left,
    inertiaIndex_eq_neg_finrank_of_lerayGraphMap_pos hF hT h hp,
    Submodule.prod_inf_prod, hd.eq_bot, inf_idem,
    Submodule.finrank_prod, Submodule.finrank_prod, finrank_bot]
  omega

end TauCeti.SymplecticForm
