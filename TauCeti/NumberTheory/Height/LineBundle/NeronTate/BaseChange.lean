/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Basic
public import TauCeti.NumberTheory.Height.LineBundle.NeronTate.Functoriality
import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension.NumberField

/-!
# Base change of the Néron–Tate height

Let `A` be an abelian variety over a generalized global field `K`, and `K'` a finite extension of
`K` inside an algebraic extension `Ω` of `K`, with the places extended from `K`. The Néron–Tate
height is relative to the base field: under the identification `A_{K'}(Ω) = A(Ω)`, the Néron–Tate
height of the base change to `A_{K'}` of a line-bundle class is `[K' : K]` times the Néron–Tate
height over `K`.

For a number field `K`, dividing by `[K : ℚ]` gives the *absolute* Néron–Tate height, which is
invariant under finite extension of `K`.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianVariety.absoluteNeronTateHeight`: the absolute Néron–Tate height
  over a number field, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.absoluteNeronTateHeightHom`, the same height as a
  homomorphism from the group of line-bundle classes.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_pullback_baseChangeπ`: base change along
  a finite extension of generalized global fields, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_pullback_baseChangeπ_of_numberField` for
  number fields with their own families of places.
* `TauCeti.AlgebraicGeometry.AbelianVariety.absoluteNeronTateHeight_pullback_baseChangeπ`: the
  absolute Néron–Tate height is invariant under base change.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9.
-/

public section

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

section GeneralizedGlobalField

variable {K : Type u} [Field K] [Height.GeneralizedGlobalField K]
  {A : AbelianVariety K} (Ω : Type u) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Base change of the Néron–Tate height.** Let `K'` be a finite extension of `K` inside `Ω`, with
the places extended from `K`. The Néron–Tate height relative to `K'` of the base change of `c` to
`A_{K'}` is `[K' : K]` times the Néron–Tate height of `c` relative to `K`. -/
theorem neronTateHeight_pullback_baseChangeπ (K' : Type u) [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [Algebra K' Ω] [IsScalarTower K K' Ω] [Algebra.IsAlgebraic K' Ω]
    (c : LineBundleClass A.toScheme) (P : (A.baseChange K').Points Ω) :
    (letI := Height.GeneralizedGlobalField.extend K K';
      (A.baseChange K').neronTateHeight Ω (LineBundleClass.pullback (A.baseChangeπ K') c) P) =
      finrank K K' * A.neronTateHeight Ω c (Points.baseChangeEquiv A K' Ω P) := by
  let := Height.GeneralizedGlobalField.extend K K'
  exact neronTateHeight_eq_mul_of_weilHeight_eq_smul_pullback Ω
    (Points.baseChangeEquiv A K' Ω).toAddMonoidHom
    (by rw [weilHeight_pullback_baseChangeπ, Nat.cast_smul_eq_nsmul,
      AddEquiv.coe_toAddMonoidHom]) P

end GeneralizedGlobalField

section NumberField

variable {K : Type u} [Field K] [NumberField K] {A B : AbelianVariety K} (Ω : Type u) [Field Ω]
  [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **Base change of the Néron–Tate height for number fields**, each with its own family of places:
the Néron–Tate height relative to `K'` of the base change of `c` is `[K' : K]` times the Néron–Tate
height of `c` relative to `K`. -/
theorem neronTateHeight_pullback_baseChangeπ_of_numberField (K' : Type u) [Field K']
    [NumberField K'] [Algebra K K'] [Algebra K' Ω] [IsScalarTower K K' Ω] [Algebra.IsAlgebraic K' Ω]
    (c : LineBundleClass A.toScheme) (P : (A.baseChange K').Points Ω) :
    (A.baseChange K').neronTateHeight Ω (LineBundleClass.pullback (A.baseChangeπ K') c) P =
      finrank K K' * A.neronTateHeight Ω c (Points.baseChangeEquiv A K' Ω P) := by
  have h := neronTateHeight_pullback_baseChangeπ Ω K' c P
  rwa [Height.GeneralizedGlobalField.extend_numberField] at h

variable (A) in
/-- **The absolute Néron–Tate height** of a line-bundle class `c` on an abelian variety over a
number field `K`: the Néron–Tate height relative to `K`, divided by `[K : ℚ]`. It is invariant under
finite extension of `K`
(`TauCeti.AlgebraicGeometry.AbelianVariety.absoluteNeronTateHeight_pullback_baseChangeπ`). -/
noncomputable def absoluteNeronTateHeight (c : LineBundleClass A.toScheme) (P : A.Points Ω) : ℝ :=
  A.neronTateHeight Ω c P / finrank ℚ K

theorem absoluteNeronTateHeight_def (c : LineBundleClass A.toScheme) (P : A.Points Ω) :
    A.absoluteNeronTateHeight Ω c P = A.neronTateHeight Ω c P / finrank ℚ K :=
  (rfl)

/-- The relative Néron–Tate height is `[K : ℚ]` times the absolute one. -/
theorem neronTateHeight_eq_finrank_mul_absoluteNeronTateHeight (c : LineBundleClass A.toScheme)
    (P : A.Points Ω) :
    A.neronTateHeight Ω c P = finrank ℚ K * A.absoluteNeronTateHeight Ω c P := by
  rw [absoluteNeronTateHeight_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne')]

/-- The absolute Néron–Tate height vanishes at the origin. -/
@[simp]
theorem absoluteNeronTateHeight_zero (c : LineBundleClass A.toScheme) :
    A.absoluteNeronTateHeight Ω c 0 = 0 := by
  rw [absoluteNeronTateHeight_def, neronTateHeight_zero, zero_div]

/-- The absolute Néron–Tate height is additive in the line bundle. -/
@[simp]
theorem absoluteNeronTateHeight_mul (a b : LineBundleClass A.toScheme) :
    A.absoluteNeronTateHeight Ω (a * b) =
      A.absoluteNeronTateHeight Ω a + A.absoluteNeronTateHeight Ω b := by
  funext P
  simp only [absoluteNeronTateHeight_def, neronTateHeight_mul, Pi.add_apply, add_div]

variable (A) in
/-- The absolute Néron–Tate height as a homomorphism from the group of line-bundle classes on `A`,
written additively, to the real functions on `A(Ω)`. -/
noncomputable def absoluteNeronTateHeightHom :
    Additive (LineBundleClass A.toScheme) →+ (A.Points Ω → ℝ) :=
  AddMonoidHom.mk' (fun c ↦ A.absoluteNeronTateHeight Ω c.toMul) fun a b ↦
    absoluteNeronTateHeight_mul Ω a.toMul b.toMul

@[simp]
theorem absoluteNeronTateHeightHom_apply (c : Additive (LineBundleClass A.toScheme)) :
    A.absoluteNeronTateHeightHom Ω c = A.absoluteNeronTateHeight Ω c.toMul :=
  (rfl)

/-- The absolute Néron–Tate height of the structure sheaf is zero. -/
@[simp]
theorem absoluteNeronTateHeight_one : A.absoluteNeronTateHeight Ω 1 = 0 :=
  map_zero (A.absoluteNeronTateHeightHom Ω)

/-- The absolute Néron–Tate height of the dual line bundle is the negative of the absolute
Néron–Tate height. -/
@[simp]
theorem absoluteNeronTateHeight_inv (c : LineBundleClass A.toScheme) :
    A.absoluteNeronTateHeight Ω c⁻¹ = -A.absoluteNeronTateHeight Ω c :=
  map_neg (A.absoluteNeronTateHeightHom Ω) (.ofMul c)

@[simp]
theorem absoluteNeronTateHeight_div (a b : LineBundleClass A.toScheme) :
    A.absoluteNeronTateHeight Ω (a / b) =
      A.absoluteNeronTateHeight Ω a - A.absoluteNeronTateHeight Ω b :=
  map_sub (A.absoluteNeronTateHeightHom Ω) (.ofMul a) (.ofMul b)

@[simp]
theorem absoluteNeronTateHeight_pow (c : LineBundleClass A.toScheme) (n : ℕ) :
    A.absoluteNeronTateHeight Ω (c ^ n) = n • A.absoluteNeronTateHeight Ω c :=
  map_nsmul (A.absoluteNeronTateHeightHom Ω) n (.ofMul c)

@[simp]
theorem absoluteNeronTateHeight_zpow (c : LineBundleClass A.toScheme) (n : ℤ) :
    A.absoluteNeronTateHeight Ω (c ^ n) = n • A.absoluteNeronTateHeight Ω c :=
  map_zsmul (A.absoluteNeronTateHeightHom Ω) n (.ofMul c)

/-- Functoriality of the absolute Néron–Tate height for homomorphisms. -/
theorem absoluteNeronTateHeight_pullback_toSchemeHom (φ : A ⟶ B) (c : LineBundleClass B.toScheme) :
    A.absoluteNeronTateHeight Ω (LineBundleClass.pullback (Hom.toSchemeHom φ) c) =
      B.absoluteNeronTateHeight Ω c ∘ Points.mapHom Ω φ := by
  funext P
  simp only [absoluteNeronTateHeight_def, neronTateHeight_pullback_toSchemeHom, Function.comp_apply]

/-- The absolute Néron–Tate height does not change under extension of the field of values. -/
@[simp]
theorem absoluteNeronTateHeight_map {Ω' : Type u} [Field Ω'] [Algebra K Ω']
    [Algebra.IsAlgebraic K Ω'] (f : Ω →ₐ[K] Ω') (c : LineBundleClass A.toScheme) (P : A.Points Ω) :
    A.absoluteNeronTateHeight Ω' c (Points.map f P) = A.absoluteNeronTateHeight Ω c P := by
  rw [absoluteNeronTateHeight_def, neronTateHeight_map, absoluteNeronTateHeight_def]

/-- **The absolute Néron–Tate height is invariant under finite extension of the number field.** -/
@[simp]
theorem absoluteNeronTateHeight_pullback_baseChangeπ (K' : Type u) [Field K'] [NumberField K']
    [Algebra K K'] [Algebra K' Ω] [IsScalarTower K K' Ω] [Algebra.IsAlgebraic K' Ω]
    (c : LineBundleClass A.toScheme) (P : (A.baseChange K').Points Ω) :
    (A.baseChange K').absoluteNeronTateHeight Ω
        (LineBundleClass.pullback (A.baseChangeπ K') c) P =
      A.absoluteNeronTateHeight Ω c (Points.baseChangeEquiv A K' Ω P) := by
  rw [absoluteNeronTateHeight_def, absoluteNeronTateHeight_def,
    neronTateHeight_pullback_baseChangeπ_of_numberField, ← finrank_mul_finrank ℚ K K', Nat.cast_mul,
    mul_comm, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr finrank_pos.ne')]

end NumberField

end TauCeti.AlgebraicGeometry.AbelianVariety
