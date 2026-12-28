/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.MvPolynomial.PolynomialGraph
public import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Example: rational lines fail, the Kronecker graph succeeds

Over `𝔽₂`, the cubic `h = X₀² X₁ - X₀ X₁² = X₀ X₁ (X₀ - X₁)` (`threeLines`) vanishes on each of
the `𝔽₂`-rational lines `T ↦ (a T, b T)` through the origin of the plane, since `a b (a - b) = 0`
for all `a, b ∈ 𝔽₂`; these are the three lines `X₀ = 0`, `X₁ = 0` and `X₀ = X₁`. So no
`𝔽₂`-rational line through the origin meets the principal open set `D(h)`, and curves through a
rational point meeting a prescribed dense open set cannot be found among rational straight lines.

The Kronecker graph `T ↦ (T, T³)`, the spectrum of `MvPolynomial.polynomialGraph R 2 3`, pulls
`h` back to `T⁵ - T⁷` over every commutative ring `R`; in characteristic two this is
`T⁵ (T + 1)²`, so the graph pulls `D(h)` back to `D(T (T + 1))`, the affine line with the points
`0` and `1` removed. This preimage is nonempty and dense, yet over `𝔽₂` it contains no
`𝔽₂`-point. Its points with values in a field `K` of characteristic two are the `a ∈ K` other than
`0` and `1`, at which `T⁵ (T + 1)²` does not vanish; for `K = 𝔽₄` these are the two elements of
`𝔽₄ ∖ 𝔽₂`.

The base `3` exceeds every exponent of `h`, which is why the pullback is nonzero
(`MvPolynomial.polynomialGraph_eq_zero_iff`); here it is computed explicitly.

## Main results

All names are in the namespace `TauCeti.AlgebraicGeometry.AvoidingGraphExample`.

* `aeval_threeLines`: the restriction of `h` to the line `T ↦ (a T, b T)` is `a b (a - b) T³`.
* `SpecMap_aeval_preimage_basicOpen_threeLines`: every `𝔽₂`-rational line through the origin
  pulls `D(h)` back to the empty set.
* `polynomialGraph_threeLines`: the graph `T ↦ (T, T³)` pulls `h` back to `T⁵ - T⁷`.
* `SpecMap_polynomialGraph_preimage_basicOpen_threeLines`: in characteristic two the graph pulls
  `D(h)` back to `D(T (T + 1))`, which is nonempty and dense
  (`nonempty_SpecMap_polynomialGraph_preimage_basicOpen_threeLines`,
  `dense_SpecMap_polynomialGraph_preimage_basicOpen_threeLines`).
* `preimage_SpecMap_polynomialGraph_preimage_basicOpen_threeLines`: over `𝔽₂` that preimage
  contains no `𝔽₂`-point.
* `eval_polynomialGraph_threeLines_ne_zero_iff`: in characteristic two, without zero divisors,
  the pullback is nonzero exactly away from `0` and `1`.
-/

public section

noncomputable section

open CategoryTheory MvPolynomial _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AvoidingGraphExample

universe u

section CommRing

variable (R : Type*) [CommRing R]

/-- The cubic `X₀² X₁ - X₀ X₁²` in two variables, the product of the equations `X₀`, `X₁` and
`X₀ - X₁` of three lines through the origin. -/
def threeLines : MvPolynomial (Fin 2) R :=
  X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2

variable {R}

theorem threeLines_def : threeLines R = X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2 :=
  (rfl)

/-- The cubic is the product `X₀ X₁ (X₀ - X₁)` of the equations of the three lines. -/
theorem threeLines_eq_mul : threeLines R = X 0 * X 1 * (X 0 - X 1) := by
  rw [threeLines_def]
  ring

/-- Restricted to the line `T ↦ (a T, b T)` through the origin, the cubic is `a b (a - b) T³`. -/
theorem aeval_threeLines (a b : R) :
    aeval ![Polynomial.C a * Polynomial.X, Polynomial.C b * Polynomial.X] (threeLines R) =
      Polynomial.C (a * b * (a - b)) * Polynomial.X ^ 3 := by
  simp only [threeLines_def, map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Along the Kronecker graph `T ↦ (T, T³)` the cubic pulls back to `T⁵ - T⁷`. -/
theorem polynomialGraph_threeLines :
    polynomialGraph R 2 3 (threeLines R) = Polynomial.X ^ 5 - Polynomial.X ^ 7 := by
  simp only [threeLines_def, map_sub, map_mul, map_pow, polynomialGraph_X, Fin.val_zero,
    Fin.val_one, pow_zero, pow_one]
  ring

end CommRing

section CharTwo

variable {R : Type u} [CommRing R] [CharP R 2]

/-- In characteristic two the pullback `T⁵ - T⁷` of the cubic along `T ↦ (T, T³)` factors as
`T⁵ (T + 1)²`. -/
theorem polynomialGraph_threeLines_of_charP_two :
    polynomialGraph R 2 3 (threeLines R) = Polynomial.X ^ 5 * (Polynomial.X + 1) ^ 2 := by
  rw [polynomialGraph_threeLines]
  linear_combination (-(Polynomial.X ^ 7 + Polynomial.X ^ 6)) *
    CharTwo.two_eq_zero (R := Polynomial R)

/-- In characteristic two, the Kronecker graph `T ↦ (T, T³)` pulls the principal open set
`D(X₀² X₁ - X₀ X₁²)` of the plane back to `D(T (T + 1))`, the affine line with the points `0`
and `1` removed. -/
theorem SpecMap_polynomialGraph_preimage_basicOpen_threeLines :
    Spec.map (CommRingCat.ofHom (polynomialGraph R 2 3)) ⁻¹ᵁ
        PrimeSpectrum.basicOpen (threeLines R) =
      PrimeSpectrum.basicOpen (Polynomial.X * (Polynomial.X + 1) : Polynomial R) := by
  have hb : PrimeSpectrum.basicOpen (Polynomial.X ^ 5 * (Polynomial.X + 1) ^ 2 : Polynomial R) =
      PrimeSpectrum.basicOpen (Polynomial.X * (Polynomial.X + 1)) := by
    rw [PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul,
      PrimeSpectrum.basicOpen_pow _ _ (by norm_num), PrimeSpectrum.basicOpen_pow _ _ (by norm_num)]
  exact (SpecMap_preimage_basicOpen _ _).trans
    ((congrArg PrimeSpectrum.basicOpen polynomialGraph_threeLines_of_charP_two).trans hb)

/-- In characteristic two, the preimage of `D(X₀² X₁ - X₀ X₁²)` under the graph `T ↦ (T, T³)` is
dense in the affine line, as `T (T + 1)` is monic, hence a nonzerodivisor. -/
theorem dense_SpecMap_polynomialGraph_preimage_basicOpen_threeLines :
    Dense (Spec.map (CommRingCat.ofHom (polynomialGraph R 2 3)) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (threeLines R) : Set (Spec (.of (Polynomial R)))) := by
  rw [SpecMap_polynomialGraph_preimage_basicOpen_threeLines]
  have hX1 : (Polynomial.X + 1 : Polynomial R).Monic := by
    simpa using Polynomial.monic_X_add_C (1 : R)
  exact PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors
    (Polynomial.monic_X.mul hX1).mem_nonZeroDivisors

/-- In characteristic two, the preimage of `D(X₀² X₁ - X₀ X₁²)` under the graph `T ↦ (T, T³)` is
nonempty. -/
theorem nonempty_SpecMap_polynomialGraph_preimage_basicOpen_threeLines :
    (Spec.map (CommRingCat.ofHom (polynomialGraph R 2 3)) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (threeLines R) : Set (Spec (.of (Polynomial R)))).Nonempty :=
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (v := 2) (by norm_num)
  dense_SpecMap_polynomialGraph_preimage_basicOpen_threeLines.nonempty

end CharTwo

/-- Over a ring of characteristic two without zero divisors, the pullback `T⁵ (T + 1)²` of the
cubic along `T ↦ (T, T³)` is nonzero at `a` exactly when `a` is neither `0` nor `1`. For `𝔽₄`
these are the two elements of `𝔽₄ ∖ 𝔽₂`. -/
theorem eval_polynomialGraph_threeLines_ne_zero_iff {K : Type*} [CommRing K] [NoZeroDivisors K]
    [CharP K 2] (a : K) :
    (polynomialGraph K 2 3 (threeLines K)).eval a ≠ 0 ↔ a ≠ 0 ∧ a ≠ 1 := by
  have h1 : a + 1 = 0 ↔ a = 1 :=
    ⟨fun h ↦ by linear_combination h - CharTwo.two_eq_zero (R := K),
      fun h ↦ by linear_combination h + CharTwo.two_eq_zero (R := K)⟩
  simp [polynomialGraph_threeLines_of_charP_two, h1]

section ZModTwo

/-- Every `𝔽₂`-rational line `T ↦ (a T, b T)` through the origin lies in the zero locus of the
cubic: its restriction there vanishes. -/
theorem aeval_threeLines_eq_zero (a b : ZMod 2) :
    aeval ![Polynomial.C a * Polynomial.X, Polynomial.C b * Polynomial.X]
      (threeLines (ZMod 2)) = 0 := by
  have hab : a * b * (a - b) = 0 := by decide +revert
  rw [aeval_threeLines, hab, map_zero, zero_mul]

/-- Every `𝔽₂`-rational line `T ↦ (a T, b T)` through the origin misses the principal open set
`D(X₀² X₁ - X₀ X₁²)` of the plane: its preimage is empty. -/
theorem SpecMap_aeval_preimage_basicOpen_threeLines (a b : ZMod 2) :
    Spec.map (CommRingCat.ofHom (aeval ![Polynomial.C a * Polynomial.X,
        Polynomial.C b * Polynomial.X] : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] _).toRingHom) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (threeLines (ZMod 2)) = ⊥ :=
  (SpecMap_preimage_basicOpen _ _).trans
    ((congrArg PrimeSpectrum.basicOpen (aeval_threeLines_eq_zero a b)).trans
      PrimeSpectrum.basicOpen_zero)

/-- Over `𝔽₂`, the preimage of `D(X₀² X₁ - X₀ X₁²)` under the graph `T ↦ (T, T³)` contains no
`𝔽₂`-point: every morphism `Spec 𝔽₂ ⟶ 𝔸¹_{𝔽₂}` pulls it back to the empty set. -/
theorem preimage_SpecMap_polynomialGraph_preimage_basicOpen_threeLines
    (t : Spec (.of (ZMod 2)) ⟶ Spec (.of (Polynomial (ZMod 2)))) :
    t ⁻¹ᵁ (Spec.map (CommRingCat.ofHom (polynomialGraph (ZMod 2) 2 3)) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (threeLines (ZMod 2))) = ⊥ := by
  rw [SpecMap_polynomialGraph_preimage_basicOpen_threeLines, ← Spec.map_preimage t,
    SpecMap_preimage_basicOpen, map_mul, map_add, map_one]
  generalize (Spec.preimage t).hom Polynomial.X = c
  have hc : c * (c + 1) = 0 := by decide +revert
  rw [hc]
  exact PrimeSpectrum.basicOpen_zero

end ZModTwo

end TauCeti.AlgebraicGeometry.AvoidingGraphExample
