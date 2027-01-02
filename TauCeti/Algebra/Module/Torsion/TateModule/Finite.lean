/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Algebra.Module.Torsion.TateModule
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Finiteness of the Tate module

If the `p`-torsion `A[p]` of an abelian group `A` is finite, then the Tate module `T_p A` is a
finitely generated `ℤ_p`-module: the kernel of `T_p A → A[p]` is `p T_p A`, and `T_p A` is
`p`-adically separated, so Nakayama's lemma over the complete ring `ℤ_p` applies. Since `T_p A` is
torsion-free, it is then free, which instance search finds from
`Module.free_of_finite_type_torsion_free'`. No condition is put on the order of the higher torsion,
in contrast to `TauCeti.TateModule.finite_of_natCard`.
-/

public section

namespace TauCeti.TateModule

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]

/-- **The Tate module of a group with finite `p`-torsion is finitely generated** over `ℤ_p`. -/
instance finite_of_finite_torsionBy [Finite (TateModuleLevel p A 1)] :
    Module.Finite ℤ_[p] (TateModule p A) := by
  let 𝔪 := IsLocalRing.maximalIdeal ℤ_[p]
  have hker : (𝔪 • ⊤ : Submodule ℤ_[p] (TateModule p A)).toAddSubgroup = (proj 1).ker := by
    ext x
    rw [Submodule.mem_toAddSubgroup, AddMonoidHom.mem_ker, ← mem_maximalIdeal_pow_smul_top_iff,
      pow_one]
  have : (𝔪 • ⊤ : Submodule ℤ_[p] (TateModule p A)).toAddSubgroup.FiniteIndex :=
    hker ▸ inferInstance
  have : Finite (TateModule p A ⧸ (𝔪 • ⊤ : Submodule ℤ_[p] (TateModule p A))) :=
    AddSubgroup.finite_quotient_of_finiteIndex
  exact .of_finite_quotient_smul_top 𝔪 _

end TauCeti.TateModule
