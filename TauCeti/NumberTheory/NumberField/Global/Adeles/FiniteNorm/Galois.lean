/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteNorm
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# Invariance of the finite adelic norm under field automorphisms

A ring automorphism `σ` of a number field `L` transports the finite adeles of `L`
(`TauCeti.GlobalNumberFields.finiteAdeleEquiv`), and this preserves the norm `‖x‖ = ∏_v ‖x_v‖`.
A finite idele `x` has the norm of the idele with finite part `x` and infinite part `1`
(`TauCeti.GlobalNumberFields.coe_ideleNorm_ofFiniteIdele`), whose transport is the translate by
`σ`, and the idele norm is invariant under automorphisms
(`TauCeti.GlobalNumberFields.ideleNorm_smul`). A finite adele that is not a unit is transported
to one that is not a unit, and both have norm `0`.

For a CM field `E`, the star structure on the finite adeles is the transport along complex
conjugation, so `‖star x‖ = ‖x‖`. As the norm is multiplicative, a matrix `g` over the finite
adeles of `E` and a matrix `J` satisfy `‖det (gᴴ J g)‖ = ‖det g‖² ‖det J‖`: if `gᴴ J g = J'`
with `det J` and `det J'` units, this computes `‖det g‖`.

## Main results

* `TauCeti.GlobalNumberFields.norm_finiteAdeleEquiv`: `‖σ x‖ = ‖x‖` for a ring automorphism `σ`.
* `TauCeti.GlobalNumberFields.norm_finiteAdeleGaloisAction`: the same for the action of
  `σ ∈ Aut(L/K)`.
* `NumberField.IsCMField.norm_star_finiteAdeleRing`: `‖star x‖ = ‖x‖` over a CM field.
* `NumberField.IsCMField.norm_det_conjTranspose_mul_mul_finiteAdeleRing`:
  `‖det (gᴴ J g)‖ = ‖det g‖² ‖det J‖` over a CM field.

## Attribution

`norm_star_finiteAdeleRing` is the finite part of `New.ideleAbs_star` in
`src/Lib/Adelic/Adeles/IdeleModulus.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean); here it is a
case of the invariance under every automorphism of a number field.
-/

public section

open IsDedekindDomain NumberField Matrix TauCeti.GlobalNumberFields
open scoped AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- Transport of finite adeles along a ring automorphism of a number field preserves the norm. -/
@[simp]
theorem norm_finiteAdeleEquiv (σ : L ≃+* L) (x : 𝔸ᶠ[L]) : ‖finiteAdeleEquiv L L σ x‖ = ‖x‖ := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have h : finiteAdeleEquiv L L σ u = (Units.map
        (finiteAdeleGaloisAction ℚ L σ.toRatAlgEquiv : 𝔸ᶠ[L] →* 𝔸ᶠ[L]) u : 𝔸ᶠ[L]) := by
      rw [Units.coe_map, MonoidHom.coe_ofClass, finiteAdeleGaloisAction_apply]
      rfl
    rw [h, ← coe_ideleNorm_ofFiniteIdele, ← coe_ideleNorm_ofFiniteIdele,
      ofFiniteIdele_map_finiteAdeleGaloisAction, ideleNorm_smul]
  · rw [FiniteAdeleRing.norm_eq_zero_of_not_isUnit hx,
      FiniteAdeleRing.norm_eq_zero_of_not_isUnit (by rwa [isUnit_map_iff])]

/-- The action of `σ ∈ Aut(L/K)` on the finite adeles of `L` preserves the norm. -/
@[simp]
theorem norm_finiteAdeleGaloisAction (σ : L ≃ₐ[K] L) (x : 𝔸ᶠ[L]) :
    ‖finiteAdeleGaloisAction K L σ x‖ = ‖x‖ := by
  rw [finiteAdeleGaloisAction_apply, norm_finiteAdeleEquiv]

end TauCeti.GlobalNumberFields

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Complex conjugation preserves the norm on the finite adeles of a CM field. -/
@[simp]
theorem norm_star_finiteAdeleRing (x : 𝔸ᶠ[E]) : ‖star x‖ = ‖x‖ := by
  rw [← finiteAdeleConj_apply, finiteAdeleConj_def, norm_finiteAdeleEquiv]

/-- For square matrices `g` and `J` over the finite adeles of a CM field,
`‖det (gᴴ J g)‖ = ‖det g‖² ‖det J‖`. -/
theorem norm_det_conjTranspose_mul_mul_finiteAdeleRing {n : Type*} [Fintype n] [DecidableEq n]
    (g J : Matrix n n 𝔸ᶠ[E]) : ‖(gᴴ * J * g).det‖ = ‖g.det‖ ^ 2 * ‖J.det‖ := by
  rw [det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star_finiteAdeleRing]
  ring

end NumberField.IsCMField
