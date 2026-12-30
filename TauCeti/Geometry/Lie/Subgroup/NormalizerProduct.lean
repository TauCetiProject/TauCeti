/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.AdjointPeriods
import TauCeti.LinearAlgebra.Submodule.InfSup

/-!
# A local factor for a normalizing subgroup

Let `H` and `N` be closed subgroups. Suppose `C` normalizes `N` and the Lie algebra of
`H` lies in the sum of the Lie algebras of `N` and `C`. Near the identity, each element of
`H` is the product of an element of `N` and an element of `C`. The second factor can be
chosen continuously at the identity. The subgroup `C` need not be closed.
-/

public section

open Set Filter Topology NormedSpace TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H N C : Subgroup Aˣ}

/-- Let `H` and `N` be closed subgroups. Suppose `C` normalizes `N` and the Lie algebra of
`H` lies in the sum of the Lie algebras of `N` and `C`. There is a map `f` into `C` that is
continuous at the identity and fixes it. For `g ∈ H` near the identity, `g * (f g)⁻¹ ∈ N`. -/
theorem exists_local_factor_of_normalizer (H : Subgroup Aˣ) (hH : IsClosed (H : Set Aˣ))
    (hN : IsClosed (N : Set Aˣ))
    (hn : C ≤ Subgroup.normalizer (N : Set Aˣ))
    (hle : H.linearLieSubalgebra.toSubmodule ≤
      N.linearLieSubalgebra.toSubmodule ⊔ C.linearLieSubalgebra.toSubmodule) :
    ∃ f : Aˣ → Aˣ, ContinuousAt f 1 ∧ f 1 = 1 ∧ (∀ g, f g ∈ C) ∧
      ∀ᶠ g in 𝓝[(H : Set Aˣ)] 1, g * (f g)⁻¹ ∈ N := by
  have := FiniteDimensional.completeSpace ℝ A
  obtain ⟨p, hp, hd⟩ := Submodule.exists_linearMap_mem_and_sub_mem
    N.linearLieSubalgebra.toSubmodule
    C.linearLieSubalgebra.toSubmodule
  let f := fun g : Aˣ ↦ TauCeti.expUnit (p (log g.val))
  refine ⟨f, ?_, by simp [f], ?_, ?_⟩
  · have h : ContinuousAt (fun g : Aˣ ↦ log g.val) 1 :=
      (analyticAt_log_one ℝ A).continuousAt.comp_of_eq Units.continuous_val.continuousAt
        Units.val_one
    exact TauCeti.continuous_expUnit.continuousAt.comp
      (p.continuous_of_finiteDimensional.continuousAt.comp h)
  · intro g
    simpa only [one_smul] using
      Subgroup.mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.mp (hp (log g.val)) 1
  rw [nhdsWithin_eq_map_subtypeVal H.one_mem, eventually_map]
  have ht : Tendsto (fun g : H ↦ g.val.val) (𝓝 1) (𝓝 1) :=
    (Units.continuous_val.comp continuous_subtypeVal).tendsto' 1 1 (by simp)
  filter_upwards [eventually_log_mem_linearLieAlgebra_of_isClosed hH,
    ht.eventually (eventually_exp_log A)] with g hg he
  have hm := expUnit_add_mul_inv_mem_of_normalizer N hN (y := p (log g.val.val))
    (mem_linearLieSubalgebra_iff.mp (hd _ (hle (mem_linearLieSubalgebra_iff.mpr hg))))
    (fun t ↦ hn (Subgroup.mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem.mp (hp _) t))
  have he' : TauCeti.expUnit (log g.val.val) = g.val := by
    apply Units.ext
    rw [TauCeti.expUnit_coe, he]
  rwa [sub_add_cancel, he'] at hm

end Subgroup
