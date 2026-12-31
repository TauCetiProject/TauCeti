/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.RankOne.Basic
public import TauCeti.QuantumGroups.QuantumPlane.CartanDatum
public import TauCeti.QuantumGroups.QuantumPlane.ModuleAlgebra

/-!
# The two actions on the complex quantum plane agree

Let `D` be a Cartan datum with one simple root `αᵢ`, let `ω` be a weight with `⟨ω, hᵢ⟩ = 1`, let
`q ≠ 0` be a complex number and `t = q^(dᵢ)`, so that `t ≠ 0`. The complex quantum plane with
parameter `t` is a module over `U_t(sl₂)` (`TauCeti.UqSl2 t`) and a module algebra over
`QuantizedEnvelopingAlgebra D q`. The first action is the restriction of the second along the
rank-one map `U_t(sl₂) → QuantizedEnvelopingAlgebra D q`; the second action has in addition the
toral elements `K_μ` for all `μ ∈ Y`.
-/

public section

namespace TauCeti.QuantumPlane

open QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Subsingleton ι]
  {D : CartanDatum ι X Y} {q : ℂ} {i : ι} {ω : X}

/-- The action of `U_(qᵢ)(sl₂)` on the quantum plane is the restriction of the action of the
quantized enveloping algebra along the rank-one map. -/
@[simp]
theorem datumModuleAlgebra_action_rankOneAlgHom [h₀ : Fact (q ^ D.symmetrizer i ≠ 0)]
    (hω : D.coweight ω i = 1) (u : UqSl2 (q ^ D.symmetrizer i))
    (a : QuantumPlane (q ^ D.symmetrizer i)) :
    (datumModuleAlgebra ((pow_ne_zero_iff (D.symmetrizer_pos i).ne').mp h₀.out) hω).action
      (rankOneAlgHom D q i u) a = u • a := by
  have hq : q ≠ 0 := (pow_ne_zero_iff (D.symmetrizer_pos i).ne').mp h₀.out
  suffices h : (datumModuleAlgebra hq hω).action.comp (rankOneAlgHom D q i) = rep _ from
    (LinearMap.congr_fun (DFunLike.congr_fun h u) a).trans (smul_def u a).symm
  ext : 1 <;> refine (basis _).ext fun ⟨j, k⟩ => ?_ <;> simp [← smul_def]

end TauCeti.QuantumPlane
