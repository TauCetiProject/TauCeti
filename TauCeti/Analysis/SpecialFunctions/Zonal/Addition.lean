/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.Analysis.SpecialFunctions.Zonal.Polynomial
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Analysis.MvPolynomial.Sphere.L2Pairing
import TauCeti.Analysis.SpecialFunctions.Zonal.FunkHecke

/-!
# The addition theorem for spherical harmonics

Let `n ≥ 3`, let `σ` be the uniform probability measure on the unit sphere `S^{n-1}` of `ℝⁿ`
(`TauCeti.Probability.uniformSphereMeasure`), and let `H_l` be the harmonic homogeneous
polynomials of degree `l` in `n` variables. For an `L²(σ)`-orthonormal basis `Y₁, …, Y_N` of
`H_l`, the **addition theorem** says that on the sphere

`∑ᵢ Yᵢ(x) Yᵢ(y) = dim H_l · ω_{n,l}(⟪x, y⟫)`,

where `ω_{n,l}` is the normalized zonal polynomial (`TauCeti.zonalPolynomial`). In particular the
left side does not depend on the orthonormal basis. Consequently, the function
`(x, y) ↦ dim H_l · ω_{n,l}(⟪x, y⟫)` is the integral kernel of the orthogonal projection of
`L²(σ)` onto the restrictions of `H_l` to the sphere.

## Main results

* `TauCeti.sum_sphereEval_mul_sphereEval_eq`: the addition theorem.
* `TauCeti.starProjection_ae_eq_finrank_mul_integral_zonalPolynomial`: the orthogonal projection
  of `f ∈ L²(σ)` onto the spherical harmonics of degree `l` is
  `y ↦ dim H_l ∫ f(x) ω_{n,l}(⟪x, y⟫) dσ(x)`.

## Implementation notes

An orthonormal family of `dim H_l` elements is a basis, and every `v ∈ H_l` expands as
`v = ∑ᵢ ⟪Yᵢ, v⟫ Yᵢ` in the `L²(σ)` pairing (`TauCeti.sphereForm`). Applied to the
zonal harmonic `Z_{l,y}`, whose restriction to the sphere is `x ↦ ω_{n,l}(⟪y, x⟫)`, the reproducing
property `TauCeti.integral_sphereEval_mul_zonalPolynomial` computes the coefficients
`⟪Yᵢ, Z_{l,y}⟫ = Yᵢ(y) / dim H_l`, and evaluating the expansion at `x` gives the addition
theorem. The projection kernel follows by writing the projection in an orthonormal basis of the
image of `H_l` in `L²(σ)` and exchanging the finite sum with the integral.

The results are stated for `n ≥ 3`, the range of the reproducing property used here. For
`n = 2` the addition theorem also holds, with `ω_{2,l}` the Chebyshev polynomial `T_l`; that case
is not treated here.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §10.2.1 (2)–(3), pp. 174–175.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, Problem 8 (a)–(c),
  p. 341.
-/

public section

noncomputable section

open MeasureTheory Metric Module MvPolynomial TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti

variable {n l : ℕ}

/-- **The addition theorem.** For `n ≥ 3` and a family `Y₁, …, Y_N` of `N = dim H_l` harmonic
homogeneous polynomials of degree `l` that is orthonormal in `L²(σ)` for the uniform law `σ` on
the sphere, `∑ᵢ Yᵢ(x) Yᵢ(y) = dim H_l · ω_{n,l}(⟪x, y⟫)` for `x`, `y` on the sphere. -/
theorem sum_sphereEval_mul_sphereEval_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (hn : 3 ≤ n)
    {Y : κ → harmonicSubmodule (Fin n) ℝ l}
    (hcard : Fintype.card κ = finrank ℝ (harmonicSubmodule (Fin n) ℝ l))
    (hY : ∀ i j, ∫ x, sphereEval (Y i : MvPolynomial (Fin n) ℝ) x *
        sphereEval (Y j : MvPolynomial (Fin n) ℝ) x
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = if i = j then 1 else 0)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∑ i, sphereEval (Y i : MvPolynomial (Fin n) ℝ) x *
        sphereEval (Y i : MvPolynomial (Fin n) ℝ) y =
      finrank ℝ (harmonicSubmodule (Fin n) ℝ l) *
        (zonalPolynomial n l).eval ⟪(x : EuclideanSpace ℝ (Fin n)), y⟫ := by
  set N := finrank ℝ (harmonicSubmodule (Fin n) ℝ l)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- `H_l = 0`: both sides vanish
    have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (hcard.trans hN)
    simp [hN]
  -- an orthonormal family of `dim H_l` elements is a basis, in which every `v ∈ H_l` has the
  -- coordinates `⟪Yᵢ, v⟫`
  have hB (i j : κ) : sphereForm (Fin n) l (Y i) (Y j) = if i = j then 1 else 0 := by
    rw [sphereForm_apply, hY]
  have hli : LinearIndependent ℝ Y :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := sphereForm (Fin n) l)
      (LinearMap.BilinForm.iIsOrtho_def.2 fun i j hij ↦ by simp [hB, hij]) fun i ↦ by simp [hB]
  let b := basisOfLinearIndependentOfCardEqFinrank' Y hli hcard
  have hb : ⇑b = Y := coe_basisOfLinearIndependentOfCardEqFinrank' Y hli hcard
  have hexp (v : harmonicSubmodule (Fin n) ℝ l) :
      v = ∑ i, sphereForm (Fin n) l (Y i) v • Y i := by
    have hrepr (i : κ) : sphereForm (Fin n) l (Y i) v = b.repr v i := by
      conv_lhs => rw [← b.sum_repr v]
      simp [hb, map_sum, hB]
    conv_lhs => rw [← b.sum_repr v]
    simp only [hrepr, hb]
  have hZ := zonalHarmonic_mem_harmonicSubmodule (by omega) l (norm_eq_of_mem_sphere y)
  -- the coefficients of `Z_{l,y}` are `⟪Yᵢ, Z_{l,y}⟫ = Yᵢ(y) / dim H_l`
  have hcoef (i : κ) : sphereForm (Fin n) l (Y i) ⟨_, hZ⟩ =
      sphereEval (Y i : MvPolynomial (Fin n) ℝ) y / N := by
    rw [sphereForm_apply, ← integral_sphereEval_mul_zonalPolynomial hn (Y i).property y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [eval_zonalHarmonic (by omega) l _ (norm_eq_of_mem_sphere z), real_inner_comm]
  have h := congrArg (fun v : harmonicSubmodule (Fin n) ℝ l ↦
    sphereEval (v : MvPolynomial (Fin n) ℝ) x) (hexp ⟨_, hZ⟩)
  simp only [hcoef, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  -- on the sphere, `Z_{l,y}(x) = ω_{n,l}(⟪y, x⟫)`
  simp only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply] at h ⊢
  rw [eval_zonalHarmonic (by omega) l _ (norm_eq_of_mem_sphere x), real_inner_comm] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp

/-- The addition theorem integrated against an integrable `f`: for an `L²(σ)`-orthonormal family
`Y₁, …, Y_N` of `N = dim H_l` elements of `H_l`,
`∑ᵢ (∫ Yᵢ f dσ) Yᵢ(y) = dim H_l ∫ f(x) ω_{n,l}(⟪x, y⟫) dσ(x)`. -/
private theorem sum_integral_mul_sphereEval_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hn : 3 ≤ n) {Y : κ → harmonicSubmodule (Fin n) ℝ l}
    (hcard : Fintype.card κ = finrank ℝ (harmonicSubmodule (Fin n) ℝ l))
    (hY : ∀ i j, ∫ x, sphereEval (Y i : MvPolynomial (Fin n) ℝ) x *
        sphereEval (Y j : MvPolynomial (Fin n) ℝ) x
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = if i = j then 1 else 0)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Integrable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∑ i, (∫ x, sphereEval (Y i : MvPolynomial (Fin n) ℝ) x * f x
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) *
          sphereEval (Y i : MvPolynomial (Fin n) ℝ) y =
      finrank ℝ (harmonicSubmodule (Fin n) ℝ l) *
        ∫ x, f x * (zonalPolynomial n l).eval ⟪(x : EuclideanSpace ℝ (Fin n)), y⟫
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hint (i : κ) : Integrable (fun x ↦ sphereEval (Y i : MvPolynomial (Fin n) ℝ) x * f x)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    hf.bdd_mul (sphereEval _).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (sphereEval _).norm_coe_le_norm x)
  -- exchange the finite sum with the integral and apply the addition theorem
  simp_rw [← integral_mul_const, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ ↦ (hint i).mul_const _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [mul_left_comm, ← sum_sphereEval_mul_sphereEval_eq hn hcard hY x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **The projection kernel.** For `n ≥ 3`, the orthogonal projection of `f ∈ L²(σ)` onto the
image of the spherical harmonics of degree `l` is, almost everywhere,
`y ↦ dim H_l ∫ f(x) ω_{n,l}(⟪x, y⟫) dσ(x)`: the function `dim H_l · ω_{n,l}(⟪x, y⟫)` of
`(x, y)` is the integral kernel of this projection. -/
theorem starProjection_ae_eq_finrank_mul_integral_zonalPolynomial (hn : 3 ≤ n) (l : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(((LinearMap.range (harmonicSphereRestriction (Fin n) (R := ℝ) l)).map
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ℝ).toLinearMap)
          |>.starProjection f) =ᵐ[uniformSphereMeasure (EuclideanSpace ℝ (Fin n))] fun y ↦
      finrank ℝ (harmonicSubmodule (Fin n) ℝ l) *
        ∫ x, f x * (zonalPolynomial n l).eval ⟪(x : EuclideanSpace ℝ (Fin n)), y⟫
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  -- abbreviate the measure; `f` is reverted so that its type is abbreviated too
  revert f
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  intro f
  set T : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) →L[ℝ] Lp ℝ 2 σ :=
    ContinuousMap.toLp 2 σ ℝ
  set W := (LinearMap.range (harmonicSphereRestriction (Fin n) (R := ℝ) l)).map T.toLinearMap
    with hW
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- the image `W` of `H_l` in `L²(σ)` has dimension `dim H_l`
  have hrank : finrank ℝ W = finrank ℝ (harmonicSubmodule (Fin n) ℝ l) := by
    rw [hW, ← LinearMap.range_comp, LinearMap.finrank_range_of_inj]
    rw [LinearMap.coe_comp]
    exact (ContinuousMap.toLp_injective _).comp (harmonicSphereRestriction_injective (R := ℝ) l)
  -- an orthonormal basis of `W` and the harmonic polynomials it comes from
  let b := stdOrthonormalBasis ℝ W
  have hq (i : Fin (finrank ℝ W)) : ∃ q : harmonicSubmodule (Fin n) ℝ l,
      T (harmonicSphereRestriction (Fin n) l q) = b i := by
    obtain ⟨_, ⟨q, rfl⟩, h⟩ := Submodule.mem_map.1 (b i).property
    exact ⟨q, h⟩
  choose q hq using hq
  have hqY (i j : Fin (finrank ℝ W)) : ∫ x, sphereEval (q i : MvPolynomial (Fin n) ℝ) x *
      sphereEval (q j : MvPolynomial (Fin n) ℝ) x ∂σ = if i = j then 1 else 0 := by
    rw [← sphereForm_apply, sphereForm_eq_inner, hq, hq, ← Submodule.coe_inner,
      orthonormal_iff_ite.1 b.orthonormal]
  -- the coefficients `⟪bᵢ, f⟫ = ∫ qᵢ f dσ`
  have hcoef (i : Fin (finrank ℝ W)) :
      ⟪(b i : Lp ℝ 2 σ), f⟫ =
        ∫ x, sphereEval (q i : MvPolynomial (Fin n) ℝ) x * f x ∂σ := by
    rw [← hq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := σ) (𝕜 := ℝ)
      (harmonicSphereRestriction (Fin n) l (q i))] with x hx
    rw [hx, harmonicSphereRestriction_coe, Real.inner_apply]
  have hP : W.starProjection f = T (∑ i, (∫ x, sphereEval (q i : MvPolynomial (Fin n) ℝ) x *
      f x ∂σ) • harmonicSphereRestriction (Fin n) l (q i)) := by
    rw [b.starProjection_eq_sum_rankOne, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [InnerProductSpace.rankOne_apply, hcoef, map_smul, hq]
  rw [hP]
  refine (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) σ _).trans
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    harmonicSphereRestriction_coe, smul_eq_mul]
  exact sum_integral_mul_sphereEval_eq hn (by rw [Fintype.card_fin, hrank]) hqY
    ((Lp.memLp f).integrable one_le_two) y

end TauCeti
