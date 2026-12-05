/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Regular
public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.WeakHomotopyEquivalence

/-!
# The loop chains along a weak homotopy equivalence of Moore loop spaces

A map `φ : B → B'` with `φ b = b'` induces the morphism `C_*(Ωφ)` of chain algebras of Moore loops
(`TauCeti.loopChainMap`), and so a morphism of right DG modules over `C_*(Ω_b B)`, from the loop
chains at `b` acting on themselves to the loop chains at `b'` restricted along `C_*(Ωφ)`
(`TauCeti.DGAlgHom.toRestrictScalars`). When the Moore loop map `Ωφ : Ω_b B → Ω_{b'} B'` is a weak
homotopy equivalence, it induces a quasi-isomorphism of cubical chains (in the namespace
`ContinuousMap.IsWeakHomotopyEquivalence`,
`exists_cubicalChainDifferential_eq_and_cubicalChainSumMap_add_eq`), so this morphism of right DG
modules is a quasi-isomorphism.

## Main results

* `TauCeti.isQuasiIso_toRestrictScalars_loopChainMap`: `C_*(Ωφ)` is a quasi-isomorphism of right
  modules over the loop chains at `b` when `Ωφ` is a weak homotopy equivalence.
-/

public section

universe u

namespace TauCeti

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {b' : B'} (R : Type u)
  [CommRing R]

/-- **`C_*(Ωφ)` is a quasi-isomorphism of right modules over the loop chains at `b`** when the Moore
loop map `Ωφ : Ω_b B → Ω_{b'} B'` is a weak homotopy equivalence: from the loop chains at `b`
acting on themselves to the loop chains at `b'` restricted along `C_*(Ωφ)`. -/
theorem isQuasiIso_toRestrictScalars_loopChainMap (φ : C(B, B')) (hb : φ b = b')
    (hφ : (MooreLoopSpace.map φ hb).toContinuousMap.IsWeakHomotopyEquivalence) :
    (loopChainMap R φ hb).toRestrictScalars.IsQuasiIso := by
  refine (DGRightModuleHom.isQuasiIso_iff_forall_exists _).2 fun c v hc hcv ↦ ?_
  have hcv := congrArg DGRightModule.RestrictScalars.val hcv
  rw [DGAlgHom.val_toRestrictScalars, IsDGRightModule.val_restrictScalarsDifferential,
    loopChainMap_apply] at hcv
  obtain ⟨c', v', hc', hv'⟩ :=
    hφ.exists_cubicalChainDifferential_eq_and_cubicalChainSumMap_add_eq hc hcv
  refine ⟨c', DGRightModule.RestrictScalars.mk v', hc', DGRightModule.RestrictScalars.ext ?_⟩
  rw [DGRightModule.RestrictScalars.val_add, DGAlgHom.val_toRestrictScalars,
    IsDGRightModule.val_restrictScalarsDifferential, loopChainMap_apply]
  exact hv'

end TauCeti
