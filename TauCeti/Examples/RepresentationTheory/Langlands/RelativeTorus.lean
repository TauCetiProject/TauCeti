/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.RepresentationTheory.Langlands.LGroup.RelativeTorus

/-!
# Checks for the relative dual torus

The points of a torus with character group `X` over an algebraically closed field `K` are the
homomorphisms `χ : X →* Kˣ`. If Frobenius acts on `X` through `f`, their classes in the L-group are
determined by the restriction of `χ` to the subgroup `X ^ f`.

* For a split torus `f` is the identity, and distinct points are not conjugate.
* For the norm-one torus of an unramified quadratic extension `X = ℤ` and `f` is the inversion. The
  relative torus is a point, so all points are conjugate over Frobenius.
* For the restriction of scalars of `𝔾ₘ` along an unramified quadratic extension `X = ℤ²` and `f`
  is the swap. The point `(a, b)` is conjugate to `(c, d)` exactly when `a * b = c * d`.
* The units of the coefficients have to be divisible: over `ℚ` the points `2` and `1` of the
  norm-one torus are not conjugate, although the relative torus is a point.
-/

namespace TauCeti.Langlands.LGroup.RelativeTorusChecks

open CategoryTheory SemidirectProduct WithConv TauCeti.DiagonalizableGroup
open MonoidHom (TwistedConjClasses compHom')

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Points of a split torus are conjugate only if they are equal. -/
example {X : Type*} [CommGroup X] {a b : X →* Kˣ} :
    TwistedConjClasses.mk (compHom' (.id X)) a = .mk _ b ↔ a = b := by
  simp [MonoidHom.mk_compHom'_eq_mk_iff, MonoidHom.ext_iff]

/-- If Frobenius swaps the factors of `ℤ²`, then `(a, b)` and `(c, d)` are conjugate exactly when
`a * b = c * d`. -/
example (a b c d : Kˣ) :
    TwistedConjClasses.mk
        (compHom' (MulEquiv.prodComm (M := Multiplicative ℤ)).toMonoidHom)
        ((zpowersHom Kˣ a).coprod (zpowersHom Kˣ b)) =
      .mk _ ((zpowersHom Kˣ c).coprod (zpowersHom Kˣ d)) ↔ a * b = c * d := by
  rw [MonoidHom.mk_compHom'_eq_mk_iff]
  refine ⟨fun h ↦ by simpa using h (.ofAdd 1, .ofAdd 1) rfl, fun h ⟨m, n⟩ hmn ↦ ?_⟩
  obtain rfl : n = m := congrArg Prod.fst hmn
  simp [← mul_zpow, h]

/-- Let `w` act on a one-dimensional torus in `G` through inversion on its character group `ℤ`, as
Frobenius does for the dual group of an unramified norm-one torus. Then all elements `(χ, w)` of the
L-group, for points `χ` of the torus, are conjugate. -/
example {H : CommHopfAlgCat ℤ} {W : Type*} [Group W] {σ : W →* Aut H} {w : W}
    {π : H →ₐc[ℤ] MonoidAlgebra ℤ (Multiplicative ℤ)}
    (hf : π.comp ((σ w)⁻¹).asIso.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom ℤ invMonoidHom).comp π) (χ χ' : Multiplicative ℤ →* Kˣ) :
    ∃ g, (inl g * ⟨π.mapDomain (pointsMulEquiv.symm χ'), w⟩ * (inl g)⁻¹ : LGroup σ K) =
      ⟨π.mapDomain (pointsMulEquiv.symm χ), w⟩ :=
  exists_inl_mul_mul_inv_eq hf <| MonoidHom.ext fun x ↦ by
    have hx : x.val = 1 := self_eq_inv.mp (mem_fixedSubgroup.mp x.property).symm
    simp [hx]

/-- Over `ℚ`, whose group of units is not divisible, `2` is not of the form `y / y⁻¹`. So the points
`2` and `1` of the norm-one torus are not twisted conjugate. -/
example : TwistedConjClasses.mk
      (compHom' (invMonoidHom : Multiplicative ℤ →* Multiplicative ℤ))
      (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)) ≠ .mk _ 1 := by
  rw [Ne, TwistedConjClasses.mk_eq_mk_iff]
  rintro ⟨y, hy⟩
  refine (by norm_num : ¬ IsSquare (2 : ℚ)) ⟨y (.ofAdd 1), ?_⟩
  simpa using (congrArg Units.val (DFunLike.congr_fun hy (.ofAdd 1))).symm

end TauCeti.Langlands.LGroup.RelativeTorusChecks
