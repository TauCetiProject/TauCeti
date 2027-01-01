/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Product
public import TauCeti.NumberTheory.Height.LineBundle.NeronTate.BaseChange
public import TauCeti.NumberTheory.Height.LineBundle.NeronTate.Quadratic

/-!
# Tests of the Néron–Tate height

* The structure sheaf has Néron–Tate height zero, and isomorphic line bundles have the same
  Néron–Tate height.
* On the trivial abelian variety every Néron–Tate height is zero.
* Every line bundle on an abelian variety that is a square root of the structure sheaf has
  Néron–Tate height zero.
* The Néron–Tate height of an exterior product `p₁^* a ⊗ p₂^* b` on `A × B` is the sum of the
  Néron–Tate heights of `a` and `b`.
* The Néron–Tate height of a line bundle is invariant under translation by a point `Q` with
  `3 Q = 0`.
* Over `ℚ` the absolute Néron–Tate height is equal to the relative one.
* Tate's limit is needed: on `y² = x³ - 2` over `ℚ`, the point `P = (3, 5)` has
  `x(2 P) = 129 / 100`, so the height of the `x`-coordinate is `log 3` at `P` and `log 129` at
  `2 P`. This is not `4 log 3`, although `x` is defined by sections of a symmetric line bundle.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Height
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.Examples.NeronTateHeight

section AbelianVariety

variable {K : Type u} [Field K] [GeneralizedGlobalField K] (A : AbelianVariety K)
  (Ω : Type u) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Check.** The Néron–Tate height of the structure sheaf is zero. -/
example : A.neronTateHeight Ω 1 = 0 := by
  simp

/-- **Check.** Isomorphic line bundles have the same Néron–Tate height. -/
example {L M : InvertibleSheaf A.toScheme} (e : L.obj ≅ M.obj) :
    A.neronTateHeight Ω (.mk L) = A.neronTateHeight Ω (.mk M) := by
  rw [LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩]

/-- **Check.** A line bundle whose square is trivial has Néron–Tate height zero. -/
example {c : LineBundleClass A.toScheme} (hc : c ^ 2 = 1) : A.neronTateHeight Ω c = 0 :=
  AbelianVariety.neronTateHeight_eq_zero_of_isOfFinOrder Ω
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hc⟩)

variable (K) in
/-- **Check.** On the trivial abelian variety every Néron–Tate height is zero. -/
example (c : LineBundleClass (AbelianVariety.trivial K).toScheme) :
    (AbelianVariety.trivial K).neronTateHeight Ω c = 0 := by
  funext P
  rw [Subsingleton.elim P 0, AbelianVariety.neronTateHeight_zero, Pi.zero_apply]

/-- **Check.** The Néron–Tate height of a product bundle is the sum of the Néron–Tate heights. -/
example (B : AbelianVariety K) (a : LineBundleClass A.toScheme) (b : LineBundleClass B.toScheme)
    (P : A.Points Ω) (Q : B.Points Ω) :
    (AbelianVariety.prod A B).neronTateHeight Ω
        (LineBundleClass.pullback
            (AbelianVariety.Hom.toSchemeHom (AbelianVariety.prod.fst A B)) a *
          LineBundleClass.pullback
            (AbelianVariety.Hom.toSchemeHom (AbelianVariety.prod.snd A B)) b)
        ((AbelianVariety.Points.prodEquiv A B Ω).symm (P, Q)) =
      A.neronTateHeight Ω a P + B.neronTateHeight Ω b Q := by
  rw [AbelianVariety.neronTateHeight_mul, Pi.add_apply,
    AbelianVariety.neronTateHeight_pullback_toSchemeHom,
    AbelianVariety.neronTateHeight_pullback_toSchemeHom, Function.comp_apply, Function.comp_apply,
    AbelianVariety.Points.mapHom_fst_prodEquiv_symm,
    AbelianVariety.Points.mapHom_snd_prodEquiv_symm]

/-- **Check.** The Néron–Tate height is invariant under translation by a point `Q` with
`3 Q = 0`. -/
example (c : LineBundleClass A.toScheme) (P Q : A.Points Ω) (hQ : 3 • Q = 0) :
    A.neronTateHeight Ω c (P + Q) = A.neronTateHeight Ω c P :=
  AbelianVariety.neronTateHeight_add_of_isOfFinAddOrder Ω c P
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by norm_num, hQ⟩)

end AbelianVariety

/-- **Check.** Over `ℚ` the absolute Néron–Tate height is the relative one. -/
example (A : AbelianVariety ℚ) (Ω : Type) [Field Ω] [Algebra ℚ Ω] [Algebra.IsAlgebraic ℚ Ω]
    (c : LineBundleClass A.toScheme) (P : A.Points Ω) :
    A.absoluteNeronTateHeight Ω c P = A.neronTateHeight Ω c P := by
  rw [AbelianVariety.absoluteNeronTateHeight_def, Module.finrank_self, Nat.cast_one, div_one]

section EllipticCurve

open WeierstrassCurve

/-- The elliptic curve `y² = x³ - 2` over `ℚ`. -/
def curve : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, 0, -2⟩

/-- The point `(3, 5)` lies on `y² = x³ - 2` and is nonsingular. -/
theorem nonsingular_three_five : curve.toAffine.Nonsingular 3 5 := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num [curve]

/-- The point `(129 / 100, -383 / 1000)` lies on `y² = x³ - 2` and is nonsingular. -/
theorem nonsingular_double :
    curve.toAffine.Nonsingular (129 / 100) (-383 / 1000) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num [curve]

/-- **Check.** On `y² = x³ - 2`, twice the point `(3, 5)` is `(129 / 100, -383 / 1000)`. -/
theorem two_nsmul_three_five :
    2 • Affine.Point.some 3 5 nonsingular_three_five =
      .some (129 / 100) (-383 / 1000) nonsingular_double := by
  have hy : (5 : ℚ) ≠ curve.toAffine.negY 3 5 := by norm_num [Affine.negY, curve]
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy]
  simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, curve]
  norm_num

/-- **Check.** The height of the `x`-coordinate `129 / 100` of `2 (3, 5)` is `log 129`, which is not
four times the height `log 3` of the `x`-coordinate of `(3, 5)`. -/
example : logHeight₁ (129 / 100 : ℚ) = Real.log 129 ∧ logHeight₁ (3 : ℚ) = Real.log 3 ∧
    logHeight₁ (129 / 100 : ℚ) ≠ 4 * logHeight₁ (3 : ℚ) := by
  have h₁ : logHeight₁ (129 / 100 : ℚ) = Real.log 129 := by
    rw [logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
    norm_num
  have h₂ : logHeight₁ (3 : ℚ) = Real.log 3 := by
    exact_mod_cast Rat.logHeight₁_natCast 3
  refine ⟨h₁, h₂, ?_⟩
  rw [h₁, h₂, show (4 : ℝ) * Real.log 3 = Real.log (3 ^ 4) by rw [Real.log_pow]; norm_num]
  intro h
  have := Real.log_injOn_pos (by simp) (by simp) h
  norm_num at this

end EllipticCurve

end TauCeti.Examples.NeronTateHeight
