/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.ToralForm

/-!
# Root lengths of a Cartan datum of finite type

The symmetrizer `dᵢ` of a Cartan datum of finite type is given on the simple roots only. This file
extends it to all roots: there are positive integers `d_β`, one for each root `β`, with
`d_β ⟨γ, β^∨⟩ = d_γ ⟨β, γ^∨⟩` and `d_{αᵢ} = dᵢ`. The datum may be decomposable, and its symmetrizer
need not be the smallest one.

Let `B` be a toral form of the datum, so that `dᵢ B(hᵢ, y) = N ⟨αᵢ, y⟩` with `N > 0`. The simple
coreflections are self-adjoint for `B`, so by induction along simple reflections every root `β` has
a positive integer `d_β` with `d_β B(β^∨, y) = N ⟨β, y⟩` for all `y`. The symmetry of `B` then gives
the symmetry condition.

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

/-- Every coroot is, up to a positive integer factor, dual to its root under a toral form. -/
private theorem exists_pos_forall_mul_form_coroot (T : D.ToralForm) (β : hD.toRealisation.idx) :
    ∃ d : ℕ, 0 < d ∧ ∀ y, (d : ℤ) * T.form (hD.toRootPairing.coroot β) y =
      T.scale * D.pairing (hD.toRootPairing.root β) y := by
  induction β using hD.base.induction_reflect with
  | h₀ β ih =>
    obtain ⟨d, hd, h⟩ := ih
    refine ⟨d, hd, fun y => ?_⟩
    rw [RootPairing.root_reflectionPerm, RootPairing.coroot_reflectionPerm,
      RootPairing.reflection_apply_self, RootPairing.coreflection_apply_self]
    simpa using h y
  | h₁ β hβ =>
    obtain ⟨i, rfl⟩ := hD.mem_support_base_iff.mp hβ
    exact ⟨D.symmetrizer i, D.symmetrizer_pos i, fun y => by
      simpa using T.symmetrizer_mul_form_coroot i y⟩
  | h₂ β γ ih hγ =>
    obtain ⟨d, hd, h⟩ := ih
    obtain ⟨i, rfl⟩ := hD.mem_support_base_iff.mp hγ
    refine ⟨d, hd, fun y => ?_⟩
    have hco : hD.toRootPairing.coroot (hD.toRootPairing.reflectionPerm (hD.baseIdx i) β) =
        D.coreflection i (hD.toRootPairing.coroot β) := by
      rw [RootPairing.coroot_reflectionPerm]
      simp [RootPairing.coreflection_apply, RootPairing.root', coreflection_apply]
    rw [hco, T.form_coreflection_left, h, RootPairing.root_reflectionPerm]
    simp [RootPairing.reflection_apply, RootPairing.coroot', coreflection_apply, mul_comm]

/-- **The symmetrizer of a datum of finite type extends to its roots**: there are positive integers
`d_β`, one for each root, with `d_β ⟨γ, β^∨⟩ = d_γ ⟨β, γ^∨⟩`, whose values at the simple roots `αᵢ`
are the `dᵢ` of the datum. -/
theorem exists_isSymmetrizer :
    ∃ d : hD.toRealisation.idx → ℕ, hD.toRootPairing.IsSymmetrizer d ∧
      ∀ i, d (hD.baseIdx i) = D.symmetrizer i := by
  obtain ⟨T⟩ : Nonempty D.ToralForm := inferInstance
  choose d hd h using hD.exists_pos_forall_mul_form_coroot T
  have hN : (T.scale : ℤ) ≠ 0 := by exact_mod_cast T.scale_pos.ne'
  refine ⟨d, ⟨hd, fun β γ => mul_left_cancel₀ hN ?_⟩, fun i => ?_⟩
  · have hp (β γ : hD.toRealisation.idx) : hD.toRootPairing.pairingIn ℤ β γ =
        D.pairing (hD.toRootPairing.root β) (hD.toRootPairing.coroot γ) := by
      rw [← hD.toRealisation_pairing, ← CartanMatrix.Realisation.toRootPairing_toLinearMap,
        RootPairing.root_coroot_eq_pairing]
      exact hD.toRootPairing.algebraMap_pairingIn ℤ β γ
    have hs : T.form (hD.toRootPairing.coroot γ) (hD.toRootPairing.coroot β) =
        T.form (hD.toRootPairing.coroot β) (hD.toRootPairing.coroot γ) := T.isSymm.eq _ _
    rw [hp, hp]
    linear_combination (d γ : ℤ) * h β (hD.toRootPairing.coroot γ) -
      (d β : ℤ) * h γ (hD.toRootPairing.coroot β) + (d β : ℤ) * d γ * hs
  · have h₁ := T.symmetrizer_mul_form_coroot i (D.coroot i)
    have h₂ : (d (hD.baseIdx i) : ℤ) * T.form (D.coroot i) (D.coroot i) =
        T.scale * D.pairing (D.root i) (D.coroot i) := by
      simpa using h (hD.baseIdx i) (D.coroot i)
    have h₀ : T.form (D.coroot i) (D.coroot i) ≠ 0 := by
      intro h₀
      rw [h₀, mul_zero, D.pairing_root_coroot_self] at h₁
      exact mul_ne_zero hN two_ne_zero h₁.symm
    exact_mod_cast mul_right_cancel₀ h₀ (h₂.trans h₁.symm)

end IsFiniteType

end CartanDatum

end TauCeti
