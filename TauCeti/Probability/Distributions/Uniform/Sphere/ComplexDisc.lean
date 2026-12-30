/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.Bochner.StandardBorelMap
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.Radial
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# The law of `⟪η, ξ⟫` for a uniform point `ξ` of the complex sphere

Let `V` be a complex inner product space of finite dimension `n ≥ 2`, let `σ` be the uniform law on
its unit sphere (of real dimension `2n - 1`) and let `η` be a unit vector. The law of the complex
number `⟪η, ξ⟫` has the density

`((n - 1) / π) (1 - |w|²)^{n-2}`

on the unit disc `|w| < 1` of `ℂ`. Consequently
`∫ f(⟪η, ξ⟫) dσ(ξ) = ((n - 1) / π) ∫_{|w|<1} (1 - |w|²)^{n-2} f(w) dA(w)` for every function `f` on
`ℂ` with values in a real normed space. For `n = 1` there is no density: `⟪η, ξ⟫` is then on the
unit circle.

The first statement is the case `d = 2n`, `a = η`, `b = i η` of the following one. For orthonormal
vectors `a, b` of a real inner product space of finite dimension `d > 2`, the law of the pair
`(⟪a, x⟫, ⟪b, x⟫)` for a uniform point `x` of the unit sphere, written as the complex number
`⟪a, x⟫ + ⟪b, x⟫ i`, has the density `((d - 2) / 2π) (1 - |w|²)^{(d-4)/2}` on the unit disc. Indeed
this law is invariant under rotations, because the uniform law is, and the square of its absolute
value has the Beta law with shapes `1` and `(d - 2) / 2`; these two properties determine the density
(`MeasureTheory.Measure.eq_withDensity_of_map_norm_sq_eq`).

## Main statements

* `TauCeti.Probability.map_sq_inner_add_sq_inner_uniformSphereMeasure`: the Beta law of
  `⟪a, x⟫² + ⟪b, x⟫²`.
* `TauCeti.Probability.map_inner_add_inner_mul_I_uniformSphereMeasure`: the density of
  `⟪a, x⟫ + ⟪b, x⟫ i` on the disc.
* `TauCeti.Probability.map_complexInner_uniformSphereMeasure`: the density of `⟪η, ξ⟫` on the disc.
* `TauCeti.Probability.integral_comp_complexInner_uniformSphereMeasure`: the integral of a function
  of `⟪η, ξ⟫` over the complex sphere as an integral over the disc.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §11.1.8, formulas (1)–(3), p. 291.
* B. Braams, `lean-SFVK`, <https://github.com/bjbraams/lean-SFVK>, `SFVK/Spheres/Unitary.lean`,
  which proves the integral formula for continuous functions on `ℂⁿ`.
-/

public section

open Metric MeasureTheory Module ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

section Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a b : E}

/-- The law of the pair of coordinates along two orthonormal vectors, as a law on `ℂ`, is invariant
under multiplication by unit complex numbers. -/
private theorem map_circle_mul_map_inner_add_inner_mul_I (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) (u : Circle) :
    ((uniformSphereMeasure E).map fun x : sphere (0 : E) 1 ↦
        (⟪a, (x : E)⟫ : ℂ) + ⟪b, (x : E)⟫ * Complex.I).map (fun z ↦ (u : ℂ) * z) =
      (uniformSphereMeasure E).map fun x : sphere (0 : E) 1 ↦
        (⟪a, (x : E)⟫ : ℂ) + ⟪b, (x : E)⟫ * Complex.I := by
  set c := (u : ℂ).re
  set s := (u : ℂ).im
  have hu : (u : ℂ) = c + s * Complex.I := (Complex.re_add_im _).symm
  have hcs : c * c + s * s = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
  -- multiplication by `u` replaces `a, b` by the rotated pair `c a - s b, s a + c b`
  obtain ⟨e, he⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq (𝕜 := ℝ)
    (v := ![c • a - s • b, s • a + c • b]) (w := ![a, b]) (by
      simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left,
        inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, ha, hb, hab, hba]
      exact ⟨⟨by linear_combination hcs, by ring⟩, by ring, by linear_combination hcs⟩)
  have h0 : e (c • a - s • b) = a := he 0
  have h1 : e (s • a + c • b) = b := he 1
  conv_rhs => rw [← e.map_uniformSphereMeasure]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop)
    (e.continuous.measurable.subtype_map _)]
  congr 1
  funext x
  have h2 : ⟪a, e x⟫ = c * ⟪a, (x : E)⟫ - s * ⟪b, (x : E)⟫ := by
    rw [← h0, e.inner_map_map, h0, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have h3 : ⟪b, e x⟫ = s * ⟪a, (x : E)⟫ + c * ⟪b, (x : E)⟫ := by
    rw [← h1, e.inner_map_map, h1, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [Function.comp_apply, Subtype.map_coe, h2, h3, hu]
  push_cast
  linear_combination (s * ⟪b, (x : E)⟫ : ℂ) * Complex.I_mul_I

/-- For orthonormal `a, b` in dimension `d > 2`, the sum of the squares of the coordinates along
`a` and `b` of a uniform sphere point has the Beta law with shapes `1` and `(d - 2) / 2`. -/
theorem map_sq_inner_add_sq_inner_uniformSphereMeasure (hd : 2 < finrank ℝ E) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    (uniformSphereMeasure E).map (fun x : sphere (0 : E) 1 ↦
        ⟪a, (x : E)⟫ ^ 2 + ⟪b, (x : E)⟫ ^ 2) =
      betaMeasure 1 (((finrank ℝ E : ℝ) - 2) / 2) := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 3 := ⟨finrank ℝ E - 3, by omega⟩
  let i : Fin (m + 3) := 0
  let j : Fin (m + 3) := 1
  have hij : i ≠ j := by simp [i, j]
  -- an orthonormal basis whose first two vectors are `a` and `b`
  let v : Fin (m + 3) → E := fun k ↦ if k = i then a else b
  have hv : Orthonormal ℝ (({i, j} : Set (Fin (m + 3))).domRestrict v) := by
    have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
    rw [orthonormal_iff_ite]
    rintro ⟨k, rfl | rfl⟩ ⟨l, rfl | rfl⟩ <;>
      simp [v, hij.symm, ha, hb, hab, hba, Subtype.ext_iff, -Subtype.mk.injEq, hij]
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [hm])
  have hBi : B i = a := by simpa [v] using hB i (by simp)
  have hBj : B j = b := by simpa [v, hij.symm] using hB j (by simp)
  have hcard : (({i, j} : Finset (Fin (m + 3)))ᶜ.card : ℝ) = (finrank ℝ E : ℝ) - 2 := by
    rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin, hm]
    push_cast [show 2 ≤ m + 3 by omega]
    ring
  have hne : (({i, j} : Finset (Fin (m + 3)))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]
    omega
  have h := map_sum_sq_uniformSphereMeasure (s := {i, j}) (by simp) hne
  rw [hcard, Finset.card_pair hij, Nat.cast_two, div_self two_ne_zero,
    ← B.repr.map_uniformSphereMeasure, Measure.map_map (by fun_prop)
      (B.repr.continuous.measurable.subtype_map _)] at h
  rw [← h]
  congr 1
  funext x
  simp only [Function.comp_apply, Subtype.map_coe, Finset.sum_pair hij, B.repr_apply_apply, hBi,
    hBj]

/-- **The law of two orthonormal coordinates.** For orthonormal `a, b` in dimension `d > 2` and a
uniform sphere point `x`, the complex number `⟪a, x⟫ + ⟪b, x⟫ i` has the density
`((d - 2) / 2π) (1 - |w|²)^{(d-4)/2}` on the unit disc. -/
theorem map_inner_add_inner_mul_I_uniformSphereMeasure (hd : 2 < finrank ℝ E) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    (uniformSphereMeasure E).map (fun x : sphere (0 : E) 1 ↦
        (⟪a, (x : E)⟫ : ℂ) + ⟪b, (x : E)⟫ * Complex.I) =
      (volume.restrict (ball (0 : ℂ) 1)).withDensity fun w ↦
        ENNReal.ofReal (((finrank ℝ E : ℝ) - 2) / (2 * π) *
          (1 - ‖w‖ ^ 2) ^ (((finrank ℝ E : ℝ) - 4) / 2)) := by
  have hm : 0 < ((finrank ℝ E : ℝ) - 2) / 2 := by
    have : (2 : ℝ) < finrank ℝ E := by exact_mod_cast hd
    linarith
  have hsq : ((uniformSphereMeasure E).map fun x : sphere (0 : E) 1 ↦
      (⟪a, (x : E)⟫ : ℂ) + ⟪b, (x : E)⟫ * Complex.I).map (fun z ↦ ‖z‖ ^ 2) =
        volume.withDensity (betaPDF 1 (((finrank ℝ E : ℝ) - 2) / 2)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    exact map_sq_inner_add_sq_inner_uniformSphereMeasure hd ha hb hab
  rw [Measure.eq_withDensity_of_map_norm_sq_eq
    (map_circle_mul_map_inner_add_inner_mul_I ha hb hab) hsq,
    ← withDensity_indicator measurableSet_ball]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with w hw
  have hw : 0 < ‖w‖ := norm_pos_iff.2 hw
  by_cases h1 : ‖w‖ < 1
  · have h2 : ‖w‖ ^ 2 < 1 := by nlinarith
    rw [indicator_of_mem (by simpa using h1), betaPDF_of_pos_lt_one (by positivity) h2,
      beta_one_left hm.le, ← ENNReal.ofReal_inv_of_pos pi_pos,
      ← ENNReal.ofReal_mul (inv_pos.2 pi_pos).le, sub_self, rpow_zero, one_div_one_div]
    congr 1
    rw [show ((finrank ℝ E : ℝ) - 2) / 2 - 1 = ((finrank ℝ E : ℝ) - 4) / 2 by ring]
    field_simp
  · have h2 : ¬ ‖w‖ ^ 2 < 1 := by nlinarith
    rw [indicator_of_notMem (by simpa using h1), betaPDF_eq, ite_eq_right fun h ↦ h2 h.2,
      ENNReal.ofReal_zero, mul_zero]

end Real

section Complex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {η : V}

/-- **The disc density.** Let `V` be a complex inner product space of dimension `n ≥ 2` and `η` a
unit vector. For a uniform point `ξ` of the unit sphere of `V`, the complex number `⟪η, ξ⟫` has the
density `((n - 1) / π) (1 - |w|²)^{n-2}` on the unit disc. The real inner product, which enters
through the uniform law, is any one inducing the norm of `V`; it is then the real part of the
complex one. -/
theorem map_complexInner_uniformSphereMeasure (hd : 2 ≤ finrank ℂ V) (hη : ‖η‖ = 1) :
    (uniformSphereMeasure V).map (fun x : sphere (0 : V) 1 ↦ inner ℂ η (x : V)) =
      (volume.restrict (ball (0 : ℂ) 1)).withDensity fun w ↦
        ENNReal.ofReal (((finrank ℂ V : ℝ) - 1) / π * (1 - ‖w‖ ^ 2) ^ (finrank ℂ V - 2)) := by
  have hre (x y : V) : ⟪x, y⟫ = (inner ℂ x y).re := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      ← RCLike.re_eq_complex_re,
      re_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  have hdim : finrank ℝ V = 2 * finrank ℂ V := by
    rw [← finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
  have hself : inner ℂ η η = 1 := by rw [inner_self_eq_norm_sq_to_K, hη]; simp
  have hI (x : V) : ⟪Complex.I • η, x⟫ = (inner ℂ η x).im := by
    rw [hre, inner_smul_left]; simp
  have h := map_inner_add_inner_mul_I_uniformSphereMeasure (a := η) (b := Complex.I • η)
    (by omega) hη (by rw [norm_smul, Complex.norm_I, hη, one_mul])
    (by rw [real_inner_comm, hI, hself, Complex.one_im])
  simp only [hI, hre, Complex.re_add_im] at h
  rw [h]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem measurableSet_ball fun w _ ↦ ?_)
  obtain ⟨m, hm⟩ : ∃ m, finrank ℂ V = m + 2 := ⟨finrank ℂ V - 2, by omega⟩
  simp only [hdim, hm, Nat.add_sub_cancel]
  rw [← rpow_natCast _ m]
  push_cast
  congr 2
  · field_simp
  · congr 1
    ring

/-- **Integration of functions of `⟪η, ξ⟫` over the complex sphere.** For a complex inner product
space of dimension `n ≥ 2`, a unit vector `η` and the uniform law `σ` on the unit sphere,
`∫ f(⟪η, ξ⟫) dσ(ξ) = ((n - 1) / π) ∫_{|w|<1} (1 - |w|²)^{n-2} f(w) dA(w)`. No measurability or
integrability of `f` is assumed: when `f(⟪η, ·⟫)` is not integrable, both sides are `0`. -/
theorem integral_comp_complexInner_uniformSphereMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hd : 2 ≤ finrank ℂ V) (hη : ‖η‖ = 1) (f : ℂ → F) :
    ∫ x : sphere (0 : V) 1, f (inner ℂ η (x : V)) ∂uniformSphereMeasure V =
      ∫ w in ball (0 : ℂ) 1,
        (((finrank ℂ V : ℝ) - 1) / π * (1 - ‖w‖ ^ 2) ^ (finrank ℂ V - 2)) • f w := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have : StandardBorelSpace (sphere (0 : V) 1) := inferInstance
  rw [← integral_map_of_standardBorelSpace
      (p := fun x : sphere (0 : V) 1 ↦ inner ℂ η (x : V)) (by fun_prop) f,
    map_complexInner_uniformSphereMeasure hd hη,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)]
  refine ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_
  have h1 : (1 : ℝ) ≤ finrank ℂ V := by exact_mod_cast (by omega : 1 ≤ finrank ℂ V)
  have h2 : ‖w‖ < 1 := by simpa using hw
  have h3 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  exact mul_nonneg (div_nonneg (by linarith) pi_pos.le) (pow_nonneg h3 _)

end Complex

end TauCeti.Probability
