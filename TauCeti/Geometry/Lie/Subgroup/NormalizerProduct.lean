/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Geometry.Lie.Exponential.Units.Trotter
import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.LinearAlgebra.Submodule.InfSup

/-!
# A local product with a normal subgroup

If two closed subgroups supply all Lie directions and the first one is
normal, their product covers a neighborhood. The Trotter product formula
keeps the first factor in the normal subgroup after the second factor has
been removed.
-/

public section

open Set Filter Topology NormedSpace TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H N C : Subgroup Aˣ} {x y : A}

/-- If the second exponential line normalizes the subgroup, its contribution can be
removed from the exponential of the sum modulo that subgroup. -/
theorem expUnit_add_mul_inv_mem_of_normalizer (N : Subgroup Aˣ) (hN : IsClosed (N : Set Aˣ))
    (hx : x ∈ N.linearLieSubalgebra)
    (hy : ∀ t : ℝ, TauCeti.expUnit (t • y) ∈ normalizer (N : Set Aˣ)) :
    TauCeti.expUnit (x + y) * (TauCeti.expUnit y)⁻¹ ∈ N := by
  have := FiniteDimensional.completeSpace ℝ A
  apply hN.mem_of_tendsto ((TauCeti.tendsto_expUnit_smul_mul_pow x y).mul_const _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hm := N.mul_pow_mul_inv_mem_of_normalizer
    (N.expUnit_smul_mem_of_mem_linearLieSubalgebra hN hx (1 / n)) (hy (1 / n)) n
  rwa [TauCeti.expUnit_one_div_smul_pow y hn] at hm

/-- A choice of the second factor that is continuous at the identity in a product
of two closed subgroups with the first one normal. -/
theorem exists_local_factor_of_normalizer (H : Subgroup Aˣ) (hH : IsClosed (H : Set Aˣ))
    (hN : IsClosed (N : Set Aˣ)) (hC : IsClosed (C : Set Aˣ))
    (hn : C ≤ Subgroup.normalizer (N : Set Aˣ))
    (hle : H.linearLieSubalgebra.toSubmodule ≤
      N.linearLieSubalgebra.toSubmodule ⊔ C.linearLieSubalgebra.toSubmodule) :
    ∃ f : Aˣ → Aˣ, ContinuousAt f 1 ∧ f 1 = 1 ∧ (∀ g, f g ∈ C) ∧
      ∀ᶠ g in 𝓝[(H : Set Aˣ)] 1, g * (f g)⁻¹ ∈ N := by
  have := FiniteDimensional.completeSpace ℝ A
  obtain ⟨p, hp, hd⟩ := Submodule.exists_linearMap_sub_mem_of_mem_sup
    N.linearLieSubalgebra.toSubmodule
    C.linearLieSubalgebra.toSubmodule
  let f := fun g : Aˣ ↦ TauCeti.expUnit (p (log g.val))
  refine ⟨f, ?_, by simp [f], ?_, ?_⟩
  · have h : ContinuousAt (fun g : Aˣ ↦ log g.val) 1 :=
      (analyticAt_log_one ℝ A).continuousAt.comp_of_eq Units.continuous_val.continuousAt rfl
    exact TauCeti.continuous_expUnit.continuousAt.comp
      (p.continuous_of_finiteDimensional.continuousAt.comp h)
  · intro g
    have h := Subgroup.mem_linearLieAlgebra_iff.mp
      ((Subgroup.mem_linearLieSubalgebra_iff hC).mp (hp (log g.val))) 1
    rwa [one_smul] at h
  rw [nhdsWithin_eq_map_subtypeVal H.one_mem, eventually_map]
  have ht : Tendsto (fun g : H ↦ g.val.val) (𝓝 1) (𝓝 1) :=
    (Units.continuous_val.comp continuous_subtypeVal).continuousAt
  filter_upwards [eventually_log_mem_linearLieAlgebra_of_isClosed hH,
    ht.eventually (eventually_exp_log A)] with g hg he
  have hm := expUnit_add_mul_inv_mem_of_normalizer N hN (y := p (log g.val.val))
    (hd _ (hle ((Subgroup.mem_linearLieSubalgebra_iff hH).mpr hg)))
    (fun t ↦ hn (C.expUnit_smul_mem_of_mem_linearLieSubalgebra hC (hp _) t))
  have he' : TauCeti.expUnit (log g.val.val) = g.val := by
    apply Units.ext
    rw [TauCeti.expUnit_coe, he]
  rwa [sub_add_cancel, he'] at hm

end Subgroup
