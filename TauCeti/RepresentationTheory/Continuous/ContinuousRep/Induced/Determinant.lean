/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic
public import TauCeti.RepresentationTheory.Continuous.Determinant.Basic
public import TauCeti.RepresentationTheory.Induction.Determinant

import TauCeti.GroupTheory.Transfer.Basic
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.RepresentationTheory.Coinduced
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.LeftCoset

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
(`TauCeti.ContinuousRep.indVLinearEquivCoindV`), compatibly with the actions of `Γ`; the formula is
then `Representation.det_coind_apply`.

## Main definitions

* `TauCeti.ContinuousRep.indVLinearEquivCoindV`: the induced module of continuous functions is the
  module of all equivariant functions.

## Main results

* `TauCeti.ContinuousRep.det_eq_detChar`: on a finite free module, the determinant character is
  `Representation.detChar` of the underlying representation.
* `TauCeti.ContinuousRep.det_ind_apply`: `det (ind H σ)(g) = sgn_{Γ/H}(g) ^ r · det σ (Ver g)`.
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
  [IsTopologicalAddGroup U] [ContinuousSMul A U] {H : Subgroup Γ}

/-- **Equivariant functions out of an open subgroup are continuous.** For `H` open, forgetting
continuity identifies the induced module with Mathlib's coinduced module of all functions
`f : Γ → U` with `f (h * x) = σ h (f x)`. -/
noncomputable def indVLinearEquivCoindV (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ)) :
    indV H σ ≃ₗ[A] Representation.coindV H.subtype σ.toRepresentation where
  toFun f := ⟨⇑(f : C(Γ, U)), fun h x => (mem_indV _).1 f.property h x⟩
  invFun f := indVMk σ hH f.val fun h x => f.property h x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext <| ContinuousMap.ext fun x => indVMk_apply _ _ _ _ x
  right_inv _ := Subtype.ext <| funext fun x => indVMk_apply _ _ _ _ x

@[simp]
theorem indVLinearEquivCoindV_apply_coe (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ))
    (f : indV H σ) (x : Γ) : (indVLinearEquivCoindV σ hH f : Γ → U) x = (f : C(Γ, U)) x := by
  simp [indVLinearEquivCoindV]

/-- The inverse of `TauCeti.ContinuousRep.indVLinearEquivCoindV` keeps the function. -/
@[simp]
theorem indVLinearEquivCoindV_symm_apply_coe (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ))
    (f : Representation.coindV H.subtype σ.toRepresentation) (x : Γ) :
    (((indVLinearEquivCoindV σ hH).symm f : indV H σ) : C(Γ, U)) x = f.val x :=
  indVMk_apply _ _ _ _ x

variable [LocallyCompactSpace Γ]

/-- Through `TauCeti.ContinuousRep.indVLinearEquivCoindV`, the operators of the induced continuous
representation are those of Mathlib's coinduced representation. -/
theorem indVLinearEquivCoindV_conj_ind (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ))
    (g : Γ) :
    (indVLinearEquivCoindV σ hH).conj (ind H σ g : indV H σ →ₗ[A] indV H σ) =
      Representation.coind H.subtype σ.toRepresentation g := by
  refine LinearMap.ext fun f => Subtype.ext <| funext fun x => ?_
  obtain ⟨f, rfl⟩ := (indVLinearEquivCoindV σ hH).surjective f
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  rw [Representation.coind_apply_coe_apply, indVLinearEquivCoindV_apply_coe,
    indVLinearEquivCoindV_apply_coe, ind_apply_apply]

omit [LocallyCompactSpace Γ] in
/-- For `H` open of finite index and `U` free, the induced module is free. -/
theorem free_indV (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ)) [H.FiniteIndex]
    [Module.Free A U] : Module.Free A (indV H σ) :=
  have := H.fintypeQuotientOfFiniteIndex
  Module.Free.of_equiv ((indVLinearEquivCoindV σ hH).trans
    (Representation.coindVEquivPi H σ.toRepresentation)).symm

omit [LocallyCompactSpace Γ] in
/-- For `H` open of finite index and `U` finite, the induced module is finite. -/
theorem finite_indV (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ)) [H.FiniteIndex]
    [Module.Finite A U] : Module.Finite A (indV H σ) :=
  have := H.fintypeQuotientOfFiniteIndex
  Module.Finite.equiv ((indVLinearEquivCoindV σ hH).trans
    (Representation.coindVEquivPi H σ.toRepresentation)).symm

omit [IsTopologicalGroup Γ] [TopologicalSpace A] [IsTopologicalAddGroup U] [ContinuousSMul A U]
  [LocallyCompactSpace Γ] in
/-- On a finite free module, the determinant character `TauCeti.ContinuousRep.det` is the
determinant character `Representation.detChar` of the underlying representation. -/
theorem det_eq_detChar {M : Type*} [AddCommGroup M] [Module A M] [TopologicalSpace M]
    [Module.Free A M] [Module.Finite A M] (ρ : ContinuousRep Γ A M) :
    ρ.det = ρ.toRepresentation.detChar := by
  ext g
  rw [coe_det_apply_eq_linearMap_det, Representation.coe_detChar_apply, coe_toRepresentation]

/-- **The determinant of an induced continuous representation.** For `H` open of finite index and
`U` free of rank `r`, `det (ind H σ)(g) = sgn_{Γ/H}(g) ^ r · det σ (Ver g)`. -/
theorem det_ind_apply (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ)) [H.FiniteIndex]
    [Module.Free A U] [Module.Finite A U] (g : Γ) :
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
  rw [coe_det_apply_eq_linearMap_det, det_ind_apply σ hH]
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
