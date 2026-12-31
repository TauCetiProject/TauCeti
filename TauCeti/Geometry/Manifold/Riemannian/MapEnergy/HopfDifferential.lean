/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The Hopf differential of a map from the plane

Let `f : ℂ → N` be a map into a Riemannian manifold `(N, h)`, and write `f_x` and `f_y` for its
partial derivatives in the directions `1` and `i`. Its **Hopf differential** is the quadratic
differential `Φ(f) = φ dz²` whose coefficient is the value of the pulled-back metric `f*h`,
extended complex-bilinearly, on `∂_z = ½(∂_x − i∂_y)`:

`φ = h(f_z, f_z) = ¼(|f_x|² − |f_y|² − 2i h(f_x, f_y))`.

It vanishes exactly where `f` is weakly conformal, that is, where `|f_x| = |f_y|` and
`h(f_x, f_y) = 0`. With `e = ½(|f_x|² + |f_y|²)` the Dirichlet energy density of `f` and
`J f = √(|f_x|²|f_y|² − h(f_x, f_y)²)` its area density, the algebraic identity

`(J f)² + 4|φ|² = e²`

measures the defect between area and energy: `J f ≤ e`, with equality exactly where `Φ(f)`
vanishes. Integrating, a `C¹` map whose area on a set equals its finite energy there is weakly
conformal almost everywhere on the set, and conversely.

## Main definitions

* `TauCeti.hopfDifferential`: the coefficient `φ` of the Hopf differential of a map from `ℂ`.

## Main results

* `TauCeti.hopfDifferential_eq_zero_iff`: `Φ(f)` vanishes exactly where `f` is weakly conformal.
* `TauCeti.riemannianJacobian_sq_add_four_mul_norm_sq_hopfDifferential`: `(J f)² + 4|φ|² = e²`.
* `TauCeti.riemannianJacobian_eq_sqrt_sub_four_mul_norm_sq_hopfDifferential`:
  `J f = √(e² − 4|φ|²)`.
* `TauCeti.riemannianJacobian_eq_mapDirichletEnergyDensity_iff_hopfDifferential_eq_zero`: the area
  density equals the energy density exactly where `Φ(f)` vanishes.
* `TauCeti.ae_hopfDifferential_eq_zero_of_parametricAreaOn_eq`: if a `C¹` map has finite energy on
  a set, equal to its area there, its Hopf differential vanishes almost everywhere on
  the set. The converse, with no hypotheses, is
  `TauCeti.parametricAreaOn_eq_mapDirichletEnergyOn_of_ae_hopfDifferential_eq_zero`.
* `TauCeti.hopfDifferential_mul_add_mul_conj`: the real-linear map `z ↦ a z + b (conj z)` of the
  flat plane has Hopf differential `a (conj b)`, which fixes the normalisation.

## References

* H. Pan, M. Wolf, *Ray structures on Teichmüller space*, Acta Math. 236 (2026), §3.2.
* N. Sagman, P. Smillie, *Unstable minimal surfaces in symmetric spaces of non-compact type*,
  Ann. of Math. 204 (2026), §2.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ENNReal InnerProductSpace Manifold

namespace TauCeti

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

variable (J) in
/-- The coefficient `φ` of the **Hopf differential** `Φ(f) = φ dz²` of a map `f` from `ℂ` into a
Riemannian manifold: `φ = ¼(|f_x|² − |f_y|² − 2i h(f_x, f_y))`, the value of the pulled-back metric
`f*h` on `∂_z = ½(∂_x − i∂_y)` extended complex-bilinearly. Here `f_x` and `f_y` are the
differentials of `f` applied to `1` and `i`. Where `f` is not differentiable, `mfderiv` is `0` and
so is `φ`. -/
def hopfDifferential (f : ℂ → N) (z : ℂ) : ℂ :=
  (((‖mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ)‖ ^ 2 - ‖mfderiv 𝓘(ℝ, ℂ) J f z Complex.I‖ ^ 2 : ℝ) : ℂ) -
    2 * ((⟪mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) J f z Complex.I⟫_ℝ : ℝ) : ℂ) *
      Complex.I) / 4

variable {f : ℂ → N} {z : ℂ}

/-- The defining formula of the Hopf differential. -/
theorem hopfDifferential_def (f : ℂ → N) (z : ℂ) :
    hopfDifferential J f z =
      (((‖mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ)‖ ^ 2 - ‖mfderiv 𝓘(ℝ, ℂ) J f z Complex.I‖ ^ 2 : ℝ) : ℂ) -
        2 * ((⟪mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) J f z Complex.I⟫_ℝ : ℝ) : ℂ) *
          Complex.I) / 4 :=
  (rfl)

/-- The real part of the Hopf differential is `¼(|f_x|² − |f_y|²)`. -/
@[simp]
theorem hopfDifferential_re (f : ℂ → N) (z : ℂ) :
    (hopfDifferential J f z).re =
      (‖mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ)‖ ^ 2 - ‖mfderiv 𝓘(ℝ, ℂ) J f z Complex.I‖ ^ 2) / 4 := by
  simp [hopfDifferential_def, -Complex.ofReal_pow]

/-- The imaginary part of the Hopf differential is `−½ h(f_x, f_y)`. -/
@[simp]
theorem hopfDifferential_im (f : ℂ → N) (z : ℂ) :
    (hopfDifferential J f z).im =
      -⟪mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) J f z Complex.I⟫_ℝ / 2 := by
  simp [hopfDifferential_def, -Complex.ofReal_pow]
  ring

/-- The squared modulus of the Hopf differential: `16|φ|² = (|f_x|² − |f_y|²)² + 4 h(f_x, f_y)²`. -/
theorem sixteen_mul_norm_sq_hopfDifferential (f : ℂ → N) (z : ℂ) :
    16 * ‖hopfDifferential J f z‖ ^ 2 =
      (‖mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ)‖ ^ 2 - ‖mfderiv 𝓘(ℝ, ℂ) J f z Complex.I‖ ^ 2) ^ 2 +
        4 * ⟪mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) J f z Complex.I⟫_ℝ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, hopfDifferential_re, hopfDifferential_im]
  ring

/-- **The Hopf differential vanishes exactly where the map is weakly conformal**: where the
partial derivatives `f_x` and `f_y` are orthogonal and have equal length. -/
theorem hopfDifferential_eq_zero_iff :
    hopfDifferential J f z = 0 ↔
      ⟪mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) J f z Complex.I⟫_ℝ = 0 ∧
        ‖mfderiv 𝓘(ℝ, ℂ) J f z (1 : ℂ)‖ = ‖mfderiv 𝓘(ℝ, ℂ) J f z Complex.I‖ := by
  rw [Complex.ext_iff, hopfDifferential_re, hopfDifferential_im, Complex.zero_re,
    Complex.zero_im, div_eq_zero_iff, div_eq_zero_iff, neg_eq_zero, sub_eq_zero,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  norm_num
  exact and_comm

/-- **Area density, energy density and the Hopf differential.** For a map `f` from `ℂ` into a
Riemannian manifold, with `J f` its Riemannian Jacobian in any orthonormal basis of `ℂ`,
`e = ½(|f_x|² + |f_y|²)` its Dirichlet energy density and `φ` its Hopf differential,
`(J f)² + 4|φ|² = e²`. -/
theorem riemannianJacobian_sq_add_four_mul_norm_sq_hopfDifferential {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℝ ℂ) (f : ℂ → N) (z : ℂ) :
    riemannianJacobian (I := J) b.toBasis f z ^ 2 + 4 * ‖hopfDifferential J f z‖ ^ 2 =
      mapDirichletEnergyDensity J f z ^ 2 := by
  let D : ℂ →L[ℝ] TangentSpace J (f z) := mfderiv 𝓘(ℝ, ℂ) J f z
  let c := Complex.orthonormalBasisOneI
  have hpair : (fun i : Fin 2 ↦ D (c i)) = ![D 1, D Complex.I] := by
    funext i
    fin_cases i <;> simp [c]
  -- The Jacobian is the norm-determinant of `D`, whose square is the Gram determinant of the
  -- images `f_x, f_y` of the orthonormal basis `1, i`.
  have hJ : riemannianJacobian (I := J) b.toBasis f z ^ 2 =
      ‖D 1‖ ^ 2 * ‖D Complex.I‖ ^ 2 - ⟪D 1, D Complex.I⟫_ℝ ^ 2 := by
    rw [riemannianJacobian_eq_normDet]
    calc
      D.toLinearMap.normDet ^ 2 = (Matrix.gram ℝ ![D 1, D Complex.I]).det := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.coe_coe, hpair] using
          D.toLinearMap.normDet_sq_eq_det_gram c
      _ = _ := by
        rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hE : mapDirichletEnergyDensity J f z = (‖D 1‖ ^ 2 + ‖D Complex.I‖ ^ 2) / 2 := by
    rw [mapDirichletEnergyDensity_eq_sum c, Fin.sum_univ_two]
    simp [c, D]
    -- The two sides differ only in reading the source tangent space `TangentSpace 𝓘(ℝ, ℂ) z`
    -- as its model space `ℂ`, of which it is a type synonym.
    rfl
  have hφ := sixteen_mul_norm_sq_hopfDifferential (J := J) f z
  rw [hJ, hE]
  linear_combination hφ / 4

/-- **The area density in terms of the energy density and the Hopf differential**:
`J f = √(e² − 4|φ|²)`. -/
theorem riemannianJacobian_eq_sqrt_sub_four_mul_norm_sq_hopfDifferential {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℝ ℂ) (f : ℂ → N) (z : ℂ) :
    riemannianJacobian (I := J) b.toBasis f z =
      √(mapDirichletEnergyDensity J f z ^ 2 - 4 * ‖hopfDifferential J f z‖ ^ 2) := by
  rw [← riemannianJacobian_sq_add_four_mul_norm_sq_hopfDifferential b, add_sub_cancel_right,
    Real.sqrt_sq (riemannianJacobian_nonneg _ _ _)]

/-- **Area density equals energy density exactly where the Hopf differential vanishes.** -/
theorem riemannianJacobian_eq_mapDirichletEnergyDensity_iff_hopfDifferential_eq_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ ℂ) (f : ℂ → N) (z : ℂ) :
    riemannianJacobian (I := J) b.toBasis f z = mapDirichletEnergyDensity J f z ↔
      hopfDifferential J f z = 0 := by
  rw [← sq_eq_sq₀ (riemannianJacobian_nonneg _ _ _) (mapDirichletEnergyDensity_nonneg _ _),
    ← riemannianJacobian_sq_add_four_mul_norm_sq_hopfDifferential b, left_eq_add,
    mul_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero]
  norm_num

/-- If the Hopf differential of `f` vanishes almost everywhere on `s`, the area of `f` on `s`
equals its energy there. -/
theorem parametricAreaOn_eq_mapDirichletEnergyOn_of_ae_hopfDifferential_eq_zero {s : Set ℂ}
    (h : ∀ᵐ z ∂volume.restrict s, hopfDifferential J f z = 0) :
    parametricAreaOn J f s = mapDirichletEnergyOn J f s :=
  parametricAreaOn_eq_mapDirichletEnergyOn_of_ae Complex.orthonormalBasisOneI f s
    (h.mono fun z hz ↦ by simpa using hopfDifferential_eq_zero_iff.1 hz)

/-- **Equality of area and energy forces weak conformality.** Let `f : ℂ → N` be `C¹` on an open
set `U` containing a set `s`, into a Riemannian manifold with a continuous metric. If
the energy of `f` on `s` is finite and equal to its area on `s`, the Hopf differential of `f`
vanishes almost everywhere on `s`. Finiteness is needed: `(x, y) ↦ (2x, y)` has area and energy
`∞` on `ℂ` and Hopf differential `3/4`. The converse is
`TauCeti.parametricAreaOn_eq_mapDirichletEnergyOn_of_ae_hopfDifferential_eq_zero`. -/
theorem ae_hopfDifferential_eq_zero_of_parametricAreaOn_eq [IsManifold J 1 N]
    [IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace J y)] {U s : Set ℂ}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) J 1 f U) (hsU : s ⊆ U)
    (hE : mapDirichletEnergyOn J f s ≠ ⊤)
    (hA : parametricAreaOn J f s = mapDirichletEnergyOn J f s) :
    ∀ᵐ z ∂volume.restrict s, hopfDifferential J f z = 0 := by
  let b := stdOrthonormalBasis ℝ ℂ
  -- Match the classical `DecidableEq` fixed by `parametricAreaOn_eq_lintegral`.
  let : DecidableEq (Fin (Module.finrank ℝ ℂ)) := Classical.decEq _
  -- The energy density is continuous on `U`, hence almost everywhere measurable on `U ⊇ s`.
  have hcont : ContinuousOn (mapDirichletEnergyDensity J f) U := by
    have h1 := hf.continuousOn_norm_mfderiv le_rfl hU (1 : ℂ)
    have hI := hf.continuousOn_norm_mfderiv le_rfl hU Complex.I
    refine (((h1.pow 2).add (hI.pow 2)).div_const 2).congr fun z _ ↦ ?_
    rw [mapDirichletEnergyDensity_eq_sum Complex.orthonormalBasisOneI, Fin.sum_univ_two]
    simp
  have hmeas : AEMeasurable (fun z ↦ ENNReal.ofReal (mapDirichletEnergyDensity J f z))
      (volume.restrict s) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hcont.aemeasurable hU.measurableSet).mono_measure (Measure.restrict_mono hsU le_rfl))
  -- The area density is at most the energy density and has the same finite integral on `s`.
  have hae := ae_eq_of_ae_le_of_lintegral_le
    (f := fun z ↦ ENNReal.ofReal (riemannianJacobian (I := J) b.toBasis f z))
    (.of_forall fun z ↦ ENNReal.ofReal_le_ofReal <| by
      rw [riemannianJacobian_eq_sqrt_sub_four_mul_norm_sq_hopfDifferential b]
      exact (Real.sqrt_le_sqrt (sub_le_self _ (by positivity))).trans_eq
        (Real.sqrt_sq (mapDirichletEnergyDensity_nonneg f z)))
    (by rwa [← parametricAreaOn_eq_lintegral b, hA]) hmeas
    (by rw [← parametricAreaOn_eq_lintegral b, hA, mapDirichletEnergyOn_eq_lintegral])
  filter_upwards [hae] with z hz
  refine (riemannianJacobian_eq_mapDirichletEnergyDensity_iff_hopfDifferential_eq_zero b f z).1 ?_
  exact (ENNReal.ofReal_eq_ofReal_iff (riemannianJacobian_nonneg _ _ _)
    (mapDirichletEnergyDensity_nonneg _ _)).1 hz

open scoped ComplexConjugate in
/-- **The Hopf differential of a real-linear map of the flat plane.** Every real-linear map of `ℂ`
is `z ↦ a z + b (conj z)`, with Wirtinger derivatives `∂_z f = a` and `∂_(conj z) f = b`, and its
Hopf differential is `a (conj b)`. For instance `(x, y) ↦ (2x, y)`, which is
`z ↦ (3/2) z + (1/2) (conj z)`, has Hopf differential `3/4`, the map `z ↦ z + ½ (conj z)` has
`1/2`, and the conformal maps `z ↦ a z` and `z ↦ b (conj z)` have `0`. -/
theorem hopfDifferential_mul_add_mul_conj (a b w : ℂ) :
    hopfDifferential 𝓘(ℝ, ℂ) (fun z ↦ a * z + b * conj z) w = a * conj b := by
  let L : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hL : (fun z ↦ a * z + b * conj z) = ⇑L := by
    funext z; simp [L]
  -- Read the differential of `L` in the model space `ℂ`, where it is `L` itself.
  have hD (v : ℂ) : NormedSpace.fromTangentSpace (L w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) L w v) = L v := by
    rw [mfderiv_eq_fderiv, L.fderiv]
    -- `NormedSpace.fromTangentSpace` is by definition the identity of the model space.
    rfl
  have h1 : L 1 = a + b := by simp [L]
  have hI : L Complex.I = (a - b) * Complex.I := by simp [L]; ring
  rw [hL, hopfDifferential_def, norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace,
    Manifold.inner_tangentSpace_vectorSpace, hD, hD, h1, hI]
  apply Complex.ext <;>
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.inner] <;> ring

end TauCeti
