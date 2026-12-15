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

-- Both chart coordinates satisfy the cubic relation for their respective ordering of coefficients.
private theorem chart_relation {f : R[X]} (h : f ∣ P.toPoly) :
    let x := root f
    let i := algebraMap R (AdjoinRoot f)
    i P.a * x ^ 3 + i P.b * x ^ 2 + i P.c * x + i P.d = 0 := by
  have hx : aeval (root f) P.toPoly = 0 := by rw [AdjoinRoot.aeval_eq, mk_eq_zero]; exact h
  simpa only [toPoly, map_add, map_mul, map_pow, aeval_C, aeval_X] using hx

-- The affine coordinate x = u/v gives ω = -ax and θ = -(ax² + bx + c).
private def affineHom : P.CubicAlgebra →ₐ[R] AdjoinRoot P.toPoly :=
  let x := root P.toPoly
  let i := algebraMap R (AdjoinRoot P.toPoly)
  have h := chart_relation P dvd_rfl
  lift (-(i P.a * x)) (-(i P.a * x ^ 2 + i P.b * x + i P.c))
    (by
      simp only [map_neg, map_mul]
      linear_combination i P.a * h)
    (by
      simp only [Algebra.smul_def, map_neg, map_mul]
      ring)
    (by
      simp only [Algebra.smul_def, map_neg, map_mul]
      linear_combination (i P.a * x + i P.b) * h)

private theorem X_pow_dvd_reversed_toPoly :
    X ^ (3 - P.toPoly.natDegree) ∣ (Cubic.mk P.d P.c P.b P.a).toPoly := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hj' : j ≤ 2 := by omega
  have h := coeff_eq_zero_of_natDegree_lt (p := P.toPoly) (n := 3 - j) (by omega)
  interval_cases j <;> simpa using h

-- In the reciprocal coordinate y = v/u, only the component supported at y = 0 remains.
private def infinityHom :
    P.CubicAlgebra →ₐ[R] AdjoinRoot (X ^ (3 - P.toPoly.natDegree) : R[X]) :=
  let y := root (X ^ (3 - P.toPoly.natDegree) : R[X])
  let i := algebraMap R (AdjoinRoot (X ^ (3 - P.toPoly.natDegree) : R[X]))
  have h := chart_relation _ (X_pow_dvd_reversed_toPoly P)
  lift (i P.d * y ^ 2 + i P.c * y + i P.b) (i P.d * y)
    (by
      simp only [map_neg, map_mul]
      linear_combination i P.d * h)
    (by
      simp only [Algebra.smul_def, map_neg, map_mul]
      linear_combination (i P.d * y + i P.c) * h)
    (by
      simp only [Algebra.smul_def, map_neg, map_mul]
      ring)

private theorem affineHom_apply (z : P.CubicAlgebra) :
    affineHom P z = AdjoinRoot.mk P.toPoly (Cubic.mk 0 (-z.imTheta * P.a)
      (-(z.imOmega * P.a + z.imTheta * P.b)) (z.re - z.imTheta * P.c)).toPoly := by
  rw [← AdjoinRoot.aeval_eq, affineHom, lift_apply]
  rw [Cubic.of_a_eq_zero']
  simp only [Algebra.smul_def, map_mul, map_add, map_neg, map_sub, aeval_C, map_pow, aeval_X]
  ring

private theorem infinityHom_apply (z : P.CubicAlgebra) :
    infinityHom P z = AdjoinRoot.mk (X ^ (3 - P.toPoly.natDegree) : R[X])
      (Cubic.mk 0 (z.imOmega * P.d) (z.imOmega * P.c + z.imTheta * P.d)
        (z.re + z.imOmega * P.b)).toPoly := by
  rw [← AdjoinRoot.aeval_eq, infinityHom, lift_apply]
  rw [Cubic.of_a_eq_zero']
  simp only [Algebra.smul_def, map_mul, map_add, aeval_C, map_pow, aeval_X]
  ring

variable {K : Type*} [Field K] {F : Cubic K}

/-- When there is an affine factor, the displayed affine representative already has
degree strictly smaller than the modulus. -/
private theorem affine_coeffs_eq_zero {z : F.CubicAlgebra} (h : affineHom F z = 0)
    (hd : 0 < F.toPoly.natDegree) :
    -z.imTheta * F.a = 0 ∧ -(z.imOmega * F.a + z.imTheta * F.b) = 0 ∧
      z.re - z.imTheta * F.c = 0 := by
  rw [affineHom_apply, AdjoinRoot.mk_eq_zero] at h
  have he := eq_zero_of_dvd_of_degree_lt h (by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hd), degree_lt_iff_coeff_zero]
    intro j hj
    by_cases h₂ : 2 < j
    · exact coeff_eq_zero_of_natDegree_lt (Cubic.natDegree_of_a_eq_zero'.trans_lt h₂)
    -- The coefficient of Xʲ uses only coefficients of F above degree j.
    have ha := coeff_eq_zero_of_natDegree_lt (p := F.toPoly) (n := 3) (by omega)
    rw [coeff_eq_a] at ha
    have h₁ : 1 ≤ j := hd.trans_le hj
    interval_cases j
    · have hb := coeff_eq_zero_of_natDegree_lt (p := F.toPoly) (n := 2) (by omega)
      rw [coeff_eq_b] at hb
      simp [ha, hb]
    · simp [ha])
  rw [toPoly_eq_zero_iff] at he
  exact ⟨congrArg Cubic.b he, congrArg Cubic.c he, congrArg Cubic.d he⟩

private theorem chart_injective (hF : F ≠ 0) :
    Function.Injective ((affineHom F).prod (infinityHom F)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  rw [AlgHom.coe_prod, Function.prod_apply, Prod.mk_eq_zero] at hz
  obtain ⟨h₁, h₂⟩ := hz
  rw [infinityHom_apply, AdjoinRoot.mk_eq_zero, X_pow_dvd_iff] at h₂
  rw [CubicAlgebra.ext_iff, re_zero, imOmega_zero, imTheta_zero]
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
        grind
      obtain ⟨-, -, h⟩ := affine_coeffs_eq_zero h₁ (by
        rw [F.natDegree_of_c_ne_zero ha hb hc]; decide)
      grind
    obtain ⟨-, h, h'⟩ := affine_coeffs_eq_zero h₁ (by
      rw [F.natDegree_of_b_ne_zero ha hb]; decide)
    grind
  obtain ⟨h, h', h''⟩ := affine_coeffs_eq_zero h₁ (by rw [F.natDegree_of_a_ne_zero ha]; decide)
  grind

private theorem chart_bijective (hF : F ≠ 0) :
    Function.Bijective ((affineHom F).prod (infinityHom F)) := by
  have hf := mt F.toPoly_eq_zero_iff.mp hF
  have hg := pow_ne_zero (3 - F.toPoly.natDegree) (X_ne_zero (R := K))
  let := (powerBasis hf).finite
  let := (powerBasis hg).finite
  have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((affineHom F).prod (infinityHom F)).toLinearMap) (by
      rw [finrank_eq_three, Module.finrank_prod, (powerBasis hf).finrank,
        (powerBasis hg).finrank, powerBasis_dim, powerBasis_dim, natDegree_X_pow]
      exact (Nat.add_sub_of_le (natDegree_cubic_le (a := F.a) (b := F.b)
        (c := F.c) (d := F.d))).symm)
  rw [AlgHom.coe_toLinearMap] at h
  exact ⟨chart_injective hF, h.mp (chart_injective hF)⟩

/-- The cubic algebra of a nonzero binary cubic is the product of its affine coordinate
algebra and the algebra at infinity. The latter is the zero ring for affine degree three. -/
def equivAdjoinRootProd (hF : F ≠ 0) :
    F.CubicAlgebra ≃ₐ[K] AdjoinRoot F.toPoly × AdjoinRoot (X ^ (3 - F.toPoly.natDegree) : K[X]) :=
  AlgEquiv.ofBijective ((affineHom F).prod (infinityHom F)) (chart_bijective hF)

/-- Polynomial representatives of the two components in terms of the basis coordinates. -/
theorem equivAdjoinRootProd_apply (hF : F ≠ 0) (z : F.CubicAlgebra) :
    equivAdjoinRootProd hF z =
      (AdjoinRoot.mk F.toPoly (Cubic.mk 0 (-z.imTheta * F.a)
        (-(z.imOmega * F.a + z.imTheta * F.b)) (z.re - z.imTheta * F.c)).toPoly,
      AdjoinRoot.mk (X ^ (3 - F.toPoly.natDegree) : K[X])
        (Cubic.mk 0 (z.imOmega * F.d) (z.imOmega * F.c + z.imTheta * F.d)
          (z.re + z.imOmega * F.b)).toPoly) := by
  rw [equivAdjoinRootProd, AlgEquiv.ofBijective_apply, AlgHom.coe_prod, Function.prod_apply,
    affineHom_apply, infinityHom_apply]

@[simp]
theorem equivAdjoinRootProd_omega (hF : F ≠ 0) :
    equivAdjoinRootProd hF (ω F) =
      (-(of F.toPoly F.a * root F.toPoly),
        of _ F.d * root _ ^ 2 + of _ F.c * root _ + of _ F.b) := by
  rw [equivAdjoinRootProd_apply]
  simp [Cubic.of_a_eq_zero', neg_mul]

@[simp]
theorem equivAdjoinRootProd_theta (hF : F ≠ 0) :
    equivAdjoinRootProd hF (θ F) =
      (-(of F.toPoly F.a * root F.toPoly ^ 2 + of _ F.b * root _ + of _ F.c),
        of _ F.d * root _) := by
  rw [equivAdjoinRootProd_apply]
  simp [Cubic.of_a_eq_zero', neg_mul, -neg_add_rev, ← neg_add]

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
