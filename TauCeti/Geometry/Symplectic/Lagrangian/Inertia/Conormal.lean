/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Leray
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Inertia index at a conormal

Split the cotangent space into tangent and normal coordinate blocks. In the tangent block
a positive quadratic test gives a negative definite Leray form for the convention dξ ∧ dx.
In the normal block the fibre and the conormal coincide. Their intersection accounts for
the entire dimension correction in the microstalk shift.
-/

public section

open Module

namespace TauCeti.SymplecticForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {σ : SymplecticForm V} {F H T : Submodule ℝ V}

/-- A positive vertical displacement from the horizontal space to the test graph gives
the minimum inertia index. Positivity is measured by pairing the displacement first. -/
theorem inertiaIndex_eq_neg_finrank_of_positive_graph (hF : σ.IsIsotropic F)
    (hT : σ.IsIsotropic T) (h : IsCompl F T)
    (hp : ∀ y : H, y ≠ 0 → 0 < σ (lerayGraphMap h H y) y) :
    σ.inertiaIndex F H T = -(finrank ℝ H : ℤ) := by
  let Q := σ.toBilinForm.lerayGraphForm h H
  have hQ : (-Q).PosDef := by
    intro y hy
    change 0 < -(σ.toBilinForm.lerayGraphForm h H y)
    rw [LinearMap.BilinForm.lerayGraphForm_apply]
    change 0 < -(⅟(2 : ℝ) * σ y (lerayGraphMap h H y))
    rw [← σ.neg_eq _ y, mul_neg, neg_neg]
    exact mul_pos (by norm_num) (hp y hy)
  have he := (QuadraticForm.posDef_iff_sigPos_sub_sigNeg_eq_finrank (-Q)).mp hQ
  rw [sigPos_neg, sigNeg_neg] at he
  rw [σ.inertiaIndex_eq_signature_lerayGraphForm hF hT h, ← he, neg_sub]

/-- The numerator of the microstalk shift vanishes for a split conormal with a positive
tangential test. The normal test subspace is arbitrary since the first two normal entries
are equal. The dimension of the conormal models the base dimension. -/
theorem inertiaIndex_conormal_add_finrank_sub_finrank_inf (hF : σ.IsIsotropic F)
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
    inertiaIndex_eq_neg_finrank_of_positive_graph hF hT h hp,
    Submodule.prod_inf_prod, hd.eq_bot, inf_idem,
    (H.prodEquiv N).finrank_eq, ((⊥ : Submodule ℝ V).prodEquiv N).finrank_eq,
    finrank_prod, finrank_prod, finrank_bot]
  omega

end TauCeti.SymplecticForm
