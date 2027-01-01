/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.ZPow
public import TauCeti.Topology.Algebra.PointwiseTopology.LocallyRigid

/-!
# Example: no homomorphism `ℤ → ℝ` is locally rigid

The real line is commutative, so conjugation acts trivially on the homomorphisms `ℤ → ℝ`, and a
homomorphism is locally rigid only if it is an isolated point of `Hom(ℤ, ℝ)`
(`MonoidHom.isLocallyRigid_iff_isOpen_singleton`). None is: the homomorphisms
`n ↦ n (ρ(1) + t)` form a continuous injective path through `ρ` parametrized by `t ∈ ℝ`. This is
consistent with Weil's criterion, since `H¹(ℤ, ℝ) = ℝ` does not vanish.

## Main results

* `TauCeti.not_isLocallyRigid_int_real`: no homomorphism `ℤ → ℝ` is locally rigid.
-/

public section

open Set Multiplicative
open scoped TauCeti.PointwiseTopology

namespace TauCeti

/-- **No homomorphism `ℤ → ℝ` is locally rigid**, the groups being written multiplicatively. -/
theorem not_isLocallyRigid_int_real (ρ : Multiplicative ℤ →* Multiplicative ℝ) :
    ¬ ρ.IsLocallyRigid := by
  rw [MonoidHom.isLocallyRigid_iff_isOpen_singleton]
  intro h
  -- The homomorphisms `n ↦ n (ρ(1) + t)` form a continuous path `f` through `ρ = f 0`.
  let f : ℝ → Multiplicative ℤ →* Multiplicative ℝ := fun t ↦
    zpowersHom _ (ofAdd t * ρ (ofAdd 1))
  have hf : Continuous f := PointwiseTopology.continuous_iff.2 fun n ↦ by
    simp only [f, zpowersHom_apply]
    exact (continuous_ofAdd.mul continuous_const).zpow _
  have hpre : f ⁻¹' {ρ} = {0} := by
    ext t
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun ht ↦ ?_, fun ht ↦ MonoidHom.ext_mint (by simp [f, ht])⟩
    simpa [f] using DFunLike.congr_fun ht (ofAdd 1)
  exact not_isOpen_singleton (0 : ℝ) (hpre ▸ h.preimage hf)

end TauCeti
