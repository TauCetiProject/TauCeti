/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CubicAlgebra.Reduction
public import TauCeti.RingTheory.AdjoinRoot.Primary
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Affine and infinite factors of a cubic algebra

For a nonzero binary cubic form over a field, the Delone–Faddeev algebra is the product of
the coordinate algebra of the affine zeros and the truncated polynomial algebra at infinity.
The exponent at infinity is the drop in degree of the dehomogenization. In particular a
double or triple point at infinity contributes a nonreduced factor of length two or three.

This gives a way to read the local algebra off the factorization of the form, including over
the field with two elements where every rational point can be a zero. We use the basis and
sign conventions of `Cubic.CubicAlgebra.lift`. See M. Bhargava, A. Shankar and J. Tsimerman,
*On the Davenport–Heilbronn theorems and second order terms*, §4.
-/

public section

noncomputable section

open Polynomial AdjoinRoot

namespace Cubic.CubicAlgebra

variable {R : Type*} [CommRing R] (P : Cubic R)

-- The affine coordinate x = u/v gives ω = -ax and θ = -(ax² + bx + c).
private def affineHom : P.CubicAlgebra →ₐ[R] AdjoinRoot P.toPoly := by
  let x := root P.toPoly
  let i := algebraMap R (AdjoinRoot P.toPoly)
  have h : i P.a * x ^ 3 + i P.b * x ^ 2 + i P.c * x + i P.d = 0 := by
    have hx : aeval x P.toPoly = 0 := by rw [AdjoinRoot.aeval_eq, mk_self]
    conv at hx => lhs; arg 2; unfold toPoly
    simpa [i] using hx
  refine lift (-(i P.a * x)) (-(i P.a * x ^ 2 + i P.b * x + i P.c)) ?_ ?_ ?_
  · simp only [map_neg, map_mul]
    linear_combination i P.a * h
  · simp only [Algebra.smul_def, map_neg, map_mul]
    ring
  · simp only [Algebra.smul_def, map_neg, map_mul]
    linear_combination (i P.a * x + i P.b) * h

-- In the reciprocal coordinate y = v/u, only the component supported at y = 0 remains.
private theorem infinity_relation :
    let y := root (X ^ (3 - P.toPoly.natDegree) : R[X])
    let i := algebraMap R (AdjoinRoot (X ^ (3 - P.toPoly.natDegree) : R[X]))
    i P.d * y ^ 3 + i P.c * y ^ 2 + i P.b * y + i P.a = 0 := by
  have hd : X ^ (3 - P.toPoly.natDegree) ∣ (Cubic.mk P.d P.c P.b P.a).toPoly := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    have hj' : j ≤ 2 := by omega
    have h := coeff_eq_zero_of_natDegree_lt (p := P.toPoly) (n := 3 - j) (by omega)
    interval_cases j <;> simpa using h
  have h := AdjoinRoot.mk_eq_zero.mpr hd
  rw [← AdjoinRoot.aeval_eq] at h
  conv at h => lhs; arg 2; unfold toPoly
  simpa using h

private def infinityHom :
    P.CubicAlgebra →ₐ[R] AdjoinRoot (X ^ (3 - P.toPoly.natDegree) : R[X]) := by
  let y := root (X ^ (3 - P.toPoly.natDegree) : R[X])
  let i := algebraMap R (AdjoinRoot (X ^ (3 - P.toPoly.natDegree) : R[X]))
  have h := infinity_relation P
  refine lift (i P.d * y ^ 2 + i P.c * y + i P.b) (i P.d * y) ?_ ?_ ?_
  · simp only [map_neg, map_mul]
    linear_combination i P.d * h
  · simp only [Algebra.smul_def, map_neg, map_mul]
    linear_combination (i P.d * y + i P.c) * h
  · simp only [Algebra.smul_def, map_neg, map_mul]
    ring

private theorem affineHom_apply (z : P.CubicAlgebra) :
    affineHom P z = AdjoinRoot.mk P.toPoly (Cubic.mk 0 (-z.imTheta * P.a)
      (-(z.imOmega * P.a + z.imTheta * P.b)) (z.re - z.imTheta * P.c)).toPoly := by
  rw [← AdjoinRoot.aeval_eq, affineHom, lift_apply]
  rw [Cubic.of_a_eq_zero']
  simp [Algebra.smul_def, -AdjoinRoot.aeval_eq]
  ring

private theorem infinityHom_apply (z : P.CubicAlgebra) :
    infinityHom P z = AdjoinRoot.mk (X ^ (3 - P.toPoly.natDegree) : R[X])
      (Cubic.mk 0 (z.imOmega * P.d) (z.imOmega * P.c + z.imTheta * P.d)
        (z.re + z.imOmega * P.b)).toPoly := by
  rw [← AdjoinRoot.aeval_eq, infinityHom, lift_apply]
  rw [Cubic.of_a_eq_zero']
  simp [Algebra.smul_def, -AdjoinRoot.aeval_eq]
  ring

variable {K : Type*} [Field K] {F : Cubic K}

/-- When there is an affine factor, the displayed affine representative already has
degree strictly smaller than the modulus. -/
private theorem affine_coeffs_eq_zero {z : F.CubicAlgebra} (h : affineHom F z = 0)
    (hd : 0 < F.toPoly.natDegree) :
    -z.imTheta * F.a = 0 ∧ -(z.imOmega * F.a + z.imTheta * F.b) = 0 ∧
      z.re - z.imTheta * F.c = 0 := by
  rw [affineHom_apply, AdjoinRoot.mk_eq_zero] at h
  have he := eq_zero_of_dvd_of_natDegree_lt h (by
    by_cases ha : F.a = 0
    · by_cases hb : F.b = 0
      · simp only [ha, hb, mul_zero, add_zero, neg_zero, Cubic.natDegree_of_c_eq_zero']
        exact hd
      rw [F.natDegree_of_b_ne_zero ha hb]
      simp only [ha, mul_zero, zero_add]
      exact lt_of_le_of_lt Cubic.natDegree_of_b_eq_zero' (by decide)
    rw [F.natDegree_of_a_ne_zero ha]
    exact lt_of_le_of_lt Cubic.natDegree_of_a_eq_zero' (by decide))
  rw [toPoly_eq_zero_iff] at he
  exact ⟨congrArg Cubic.b he, congrArg Cubic.c he, congrArg Cubic.d he⟩

private theorem chart_injective (hF : F ≠ 0) :
    Function.Injective ((affineHom F).prod (infinityHom F)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  have h₁ : affineHom F z = 0 := congrArg Prod.fst hz
  have h₂ : infinityHom F z = 0 := congrArg Prod.snd hz
  rw [infinityHom_apply, AdjoinRoot.mk_eq_zero, X_pow_dvd_iff] at h₂
  -- The affine equations and successive coefficients at infinity are triangular.
  by_cases ha : F.a = 0
  · have h₀ := h₂ 0 (by have := F.natDegree_of_a_eq_zero ha; omega)
    rw [coeff_eq_d] at h₀
    by_cases hb : F.b = 0
    · have h₁' := h₂ 1 (by have := F.natDegree_of_b_eq_zero ha hb; omega)
      rw [coeff_eq_c] at h₁'
      by_cases hc : F.c = 0
      · have h₂' := h₂ 2 (by rw [F.natDegree_of_c_eq_zero ha hb hc]; decide)
        rw [coeff_eq_b] at h₂'
        have hd : F.d ≠ 0 := fun h ↦ hF (Cubic.ext ha hb hc h)
        simp [hb, hc, hd] at h₀ h₁' h₂'
        ext <;> simp [h₀, h₁', h₂']
      obtain ⟨-, -, h⟩ := affine_coeffs_eq_zero h₁ (by
        rw [F.natDegree_of_c_ne_zero ha hb hc]; decide)
      simp [hb] at h₀
      simp [h₀, hc] at h
      simp [h, hc] at h₁'
      ext <;> simp [h₀, h, h₁']
    obtain ⟨-, h, h'⟩ := affine_coeffs_eq_zero h₁ (by
      rw [F.natDegree_of_b_ne_zero ha hb]; decide)
    simp [ha, hb] at h
    simp [h] at h'
    simp [h', hb] at h₀
    ext <;> simp [h₀, h, h']
  obtain ⟨h, h', h''⟩ := affine_coeffs_eq_zero h₁ (by rw [F.natDegree_of_a_ne_zero ha]; decide)
  simp [ha] at h
  simp [h, ha] at h' h''
  ext <;> simp [h, h', h'']

/-- The cubic algebra of a nonzero binary cubic is the product of its affine coordinate
algebra and the algebra at infinity. The latter is the zero ring for affine degree three. -/
def equivAdjoinRootProd (hF : F ≠ 0) :
    F.CubicAlgebra ≃ₐ[K] AdjoinRoot F.toPoly × AdjoinRoot (X ^ (3 - F.toPoly.natDegree) : K[X]) :=
  AlgEquiv.ofBijective ((affineHom F).prod (infinityHom F)) <| by
    have hf := mt F.toPoly_eq_zero_iff.mp hF
    have hg := pow_ne_zero (3 - F.toPoly.natDegree) (X_ne_zero (R := K))
    let := (powerBasis hf).finite
    let := (powerBasis hg).finite
    refine ⟨chart_injective hF, ?_⟩
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((affineHom F).prod (infinityHom F)).toLinearMap) ?_).mp (chart_injective hF)
    rw [finrank_eq_three, Module.finrank_prod, (powerBasis hf).finrank,
      (powerBasis hg).finrank, powerBasis_dim, powerBasis_dim, natDegree_X_pow]
    exact (Nat.add_sub_of_le (natDegree_cubic_le (a := F.a) (b := F.b)
      (c := F.c) (d := F.d))).symm

/-- Polynomial representatives of the two components in terms of the basis coordinates. -/
theorem equivAdjoinRootProd_apply (hF : F ≠ 0) (z : F.CubicAlgebra) :
    equivAdjoinRootProd hF z =
      (AdjoinRoot.mk F.toPoly (Cubic.mk 0 (-z.imTheta * F.a)
        (-(z.imOmega * F.a + z.imTheta * F.b)) (z.re - z.imTheta * F.c)).toPoly,
      AdjoinRoot.mk (X ^ (3 - F.toPoly.natDegree) : K[X])
        (Cubic.mk 0 (z.imOmega * F.d) (z.imOmega * F.c + z.imTheta * F.d)
          (z.re + z.imOmega * F.b)).toPoly) :=
  Prod.ext (affineHom_apply F z) (infinityHom_apply F z)

@[simp]
theorem equivAdjoinRootProd_omega (hF : F ≠ 0) :
    equivAdjoinRootProd hF (ω F) =
      (-(of F.toPoly F.a * root F.toPoly),
        of _ F.d * root _ ^ 2 + of _ F.c * root _ + of _ F.b) := by
  simp [equivAdjoinRootProd, affineHom, infinityHom, AdjoinRoot.algebraMap_eq]

@[simp]
theorem equivAdjoinRootProd_theta (hF : F ≠ 0) :
    equivAdjoinRootProd hF (θ F) =
      (-(of F.toPoly F.a * root F.toPoly ^ 2 + of _ F.b * root _ + of _ F.c),
        of _ F.d * root _) := by
  simp [equivAdjoinRootProd, affineHom, infinityHom, AdjoinRoot.algebraMap_eq]

variable (G : Cubic ℤ) (p : ℕ) [Fact p.Prime]

/-- The reduction of an integral cubic ring at a prime where the form is nonzero modulo `p`.
Each monic irreducible affine factor `q` gives a truncated polynomial algebra over the
field of order `p ^ q.natDegree`, with truncation exponent the multiplicity of `q`.
The last factor corresponds to infinity, with exponent zero for a cubic of full degree. -/
def quotientSpanPrimeEquiv (h : G.map (Int.castRingHom (ZMod p)) ≠ 0) :
    let f := (G.map (Int.castRingHom (ZMod p))).toPoly
    G.CubicAlgebra ⧸ Ideal.span {(p : G.CubicAlgebra)} ≃+*
      ((q : f.Factors) → AdjoinRoot (X ^ multiplicity (q : (ZMod p)[X]) f :
        (AdjoinRoot (q : (ZMod p)[X]))[X])) × AdjoinRoot (X ^ (3 - f.natDegree) : (ZMod p)[X]) :=
  (quotientSpanNatEquiv G p).trans ((equivAdjoinRootProd h).trans
    (AlgEquiv.prodCongr (equivPiTruncated (mt (Cubic.toPoly_eq_zero_iff _).mp h)
      (fun q ↦ PerfectField.separable_of_irreducible q.irreducible))
      AlgEquiv.refl)).toRingEquiv

@[simp]
theorem quotientSpanPrimeEquiv_mk (h : G.map (Int.castRingHom (ZMod p)) ≠ 0)
    (x : G.CubicAlgebra) :
    quotientSpanPrimeEquiv G p h (Ideal.Quotient.mk _ x) =
      let z := equivAdjoinRootProd h (mapRingHom (Int.castRingHom (ZMod p)) G x)
      (equivPiTruncated (mt (Cubic.toPoly_eq_zero_iff _).mp h)
        (fun q ↦ PerfectField.separable_of_irreducible q.irreducible) z.1, z.2) := by
  simp [quotientSpanPrimeEquiv, Prod.map]

end Cubic.CubicAlgebra
