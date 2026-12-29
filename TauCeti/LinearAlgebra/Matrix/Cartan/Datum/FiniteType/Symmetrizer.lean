/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Root lengths of a Cartan datum of finite type

The symmetrizer `dᵢ` of a Cartan datum of finite type is given on the simple roots only. This file
extends it to all roots: there are positive integers `d_β`, one for each root `β`, with
`d_β ⟨γ, β^∨⟩ = d_γ ⟨β, γ^∨⟩` and `d_{αᵢ} = dᵢ`. The datum may be decomposable, and its symmetrizer
need not be the smallest one. This is `RootPairing.Base.exists_isSymmetrizer` for the root pairing
of the datum.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.exists_isSymmetrizer`: the symmetrizer of a datum of finite type
  extends to a symmetrizer of its root pairing.
-/

public section

namespace TauCeti

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

namespace IsFiniteType

variable [Fintype ι] [DecidableEq ι] (hD : D.IsFiniteType)

/-- **The symmetrizer of a datum of finite type extends to its roots**: there are positive integers
`d_β`, one for each root, with `d_β ⟨γ, β^∨⟩ = d_γ ⟨β, γ^∨⟩`, whose values at the simple roots `αᵢ`
are the `dᵢ` of the datum. -/
theorem exists_isSymmetrizer :
    ∃ d : hD.toRealisation.idx → ℕ, hD.toRootPairing.IsSymmetrizer d ∧
      ∀ i, d (hD.baseIdx i) = D.symmetrizer i := by
  have hd (i : ι) : Function.extend hD.baseIdx D.symmetrizer 0 (hD.baseIdx i) = D.symmetrizer i :=
    hD.toRealisation.baseIdx.injective.extend_apply _ _ i
  have hp (i j : ι) : hD.toRootPairing.pairingIn ℤ (hD.baseIdx j) (hD.baseIdx i) =
      D.cartan i j := by
    rw [RootPairing.pairingIn_eq_pairing, ← RootPairing.root_coroot_eq_pairing,
      CartanMatrix.Realisation.toRootPairing_toLinearMap, hD.toRealisation_pairing]
    simp
  obtain ⟨e, he, h⟩ := hD.base.exists_isSymmetrizer
    (d := Function.extend hD.baseIdx D.symmetrizer 0)
    (fun j hj => by
      obtain ⟨i, rfl⟩ := hD.mem_support_base_iff.mp hj
      rw [hd]
      exact D.symmetrizer_pos i)
    (fun j hj k hk => by
      obtain ⟨i, rfl⟩ := hD.mem_support_base_iff.mp hj
      obtain ⟨l, rfl⟩ := hD.mem_support_base_iff.mp hk
      rw [hd, hd, hp, hp, D.symmetrizer_mul_cartan])
  exact ⟨e, he, fun i => (h _ (hD.baseIdx_mem_support i)).trans (hd i)⟩

variable {d : hD.toRealisation.idx → ℕ}

/-- A root `β` and its weighted coroot `d_β β^∨` have the same coefficients on the simple
roots and the simple toral directions, respectively. -/
theorem exists_linearCombination_root_simpleTorus (hd : hD.toRootPairing.IsSymmetrizer d)
    (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i) (j : hD.toRealisation.idx) :
    ∃ c : ι →₀ ℤ, Finsupp.linearCombination ℤ D.root c = hD.toRootPairing.root j ∧
      Finsupp.linearCombination ℤ D.simpleTorus c = d j • hD.toRootPairing.coroot j := by
  induction j using hD.base.induction_simple_reflect with
  | h₁ j hj =>
    obtain ⟨i, rfl⟩ := hD.mem_support_base_iff.mp hj
    refine ⟨Finsupp.single i 1, ?_, ?_⟩
    · simp
    · rw [hs]
      simp [simpleTorus_def]
  | h₂ j k ih hk =>
    obtain ⟨i, rfl⟩ := hD.mem_support_base_iff.mp hk
    obtain ⟨c, hc, hc'⟩ := ih
    refine ⟨D.rootLatticeReflection i c, ?_, ?_⟩
    · rw [RootPairing.root_reflectionPerm, toRootPairing_reflection_baseIdx, ← hc,
        D.reflection_linearCombination_root, rootLatticeReflection_apply]
    · rw [hd.apply_reflectionPerm, RootPairing.coroot_reflectionPerm,
        toRootPairing_coreflection_baseIdx, ← map_nsmul, ← hc']
      rw [coreflection_apply, pairing_root_linearCombination_eq_symmetrizer_mul,
        pairing_linearCombination_root_coroot, mul_smul, smul_comm]
      simp [rootLatticeReflection_apply, simpleTorus_def]

end IsFiniteType

end CartanDatum

end TauCeti
