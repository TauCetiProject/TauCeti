/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic
public import TauCeti.RepresentationTheory.Continuous.Determinant.Basic
public import TauCeti.RepresentationTheory.Induction.Determinant.Basic

import TauCeti.GroupTheory.Transfer.Basic
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Coinduced

/-!
# The determinant of a continuously induced representation

Let `H` be an open subgroup of finite index `m` of a locally compact group `Γ` and `σ` a continuous
representation of `H` on a finite free module `U` of rank `r` over a commutative topological ring
`A`. The determinant character of the induced continuous representation `ind H σ` is

`det (ind H σ) = sgn_{Γ/H} ^ r · (det σ ∘ Ver)`,

with `sgn_{Γ/H}` the sign of the permutation action of `Γ` on `Γ ⧸ H` and `Ver` the transfer. In
particular `det (ind H 1) = sgn_{Γ/H}`.

Since `H` is open, every `H`-equivariant function `Γ → U` is continuous, so forgetting continuity
identifies the induced module with Mathlib's coinduced module of functions
(`TauCeti.ContinuousRep.indVLinearEquivCoindV`, in `Induced/Coinduced.lean`), compatibly with the
actions of `Γ`; the formula is then `Representation.det_coind_apply`.

## Main results

* `TauCeti.ContinuousRep.linearMap_det_ind_apply`: the linear determinant of `ind H σ g` is
  `sgn_{Γ/H}(g) ^ r · det σ (Ver g)`.
* `TauCeti.ContinuousRep.det_ind`: the same identity of determinant characters `Γ →* Aˣ`.
* `TauCeti.ContinuousRep.det_ind_trivial`: the determinant of `ind H 1` is `sgn_{Γ/H}`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §1, Prop. 1.2, p. 508.
-/

public section

open Module

namespace TauCeti.ContinuousRep

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing A] [TopologicalSpace A] [AddCommGroup U] [Module A U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] [ContinuousSMul A U] [LocallyCompactSpace Γ] {H : Subgroup Γ}

/-- **The determinant of an induced continuous representation.** For `H` open of finite index and
`U` free of rank `r`, the linear determinant of `ind H σ g` is
`sgn_{Γ/H}(g) ^ r · det σ (Ver g)`. -/
theorem linearMap_det_ind_apply (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ))
    [H.FiniteIndex] [Module.Free A U] [Module.Finite A U] (g : Γ) :
    LinearMap.det (ind H σ g : indV H σ →ₗ[A] indV H σ) =
      ((H.quotientSign g : ℤ) : A) ^ finrank A U * (MonoidHom.transfer σ.det g : A) := by
  rw [← LinearMap.det_conj' _ (indVLinearEquivCoindV σ hH),
    indVLinearEquivCoindV_conj_ind, Representation.det_coind_apply, det_eq_detChar]

/-- **The determinant character of an induced continuous representation**,
`det (ind H σ) = sgn_{Γ/H} ^ r · (det σ ∘ Ver)`. -/
theorem det_ind (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ)) [H.FiniteIndex]
    [Module.Free A U] [Module.Finite A U] [Module.Finite A (indV H σ)]
    [Module.Projective A (indV H σ)] :
    (ind H σ).det =
      (Units.map (Int.castRingHom A).toMonoidHom).comp H.quotientSign ^ finrank A U *
        MonoidHom.transfer σ.det := by
  have := free_indV σ hH
  ext g
  rw [coe_det_apply_eq_linearMap_det, linearMap_det_ind_apply σ hH]
  simp

/-- **The determinant of `ind H 1` is the sign character of `Γ ⧸ H`.** -/
theorem det_ind_trivial [IsTopologicalRing A] (hH : IsOpen (H : Set Γ)) [H.FiniteIndex]
    [Module.Finite A (indV H (trivial H A A))] [Module.Projective A (indV H (trivial H A A))] :
    (ind H (trivial H A A)).det =
      (Units.map (Int.castRingHom A).toMonoidHom).comp H.quotientSign := by
  rw [det_ind _ hH, det_trivial, MonoidHom.transfer_one, CommSemiring.finrank_self]
  ext g
  simp

end TauCeti.ContinuousRep
