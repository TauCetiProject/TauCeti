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
import TauCeti.Analysis.MvPolynomial.Sphere.L2Pairing
import TauCeti.Analysis.SpecialFunctions.Zonal.Uniqueness
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.RepresentationTheory.InvariantForm

/-!
# The addition theorem for the zonal polynomials

Let `H_l` be the space of harmonic homogeneous polynomials of degree `l` in `n ≥ 2` real
variables, `σ` the rotation-invariant probability measure on the unit sphere `S^{n-1}`
(`uniformSphereMeasure`) and `ω_{n,l}` the zonal polynomial (`TauCeti.zonalPolynomial`),
normalized by `ω_{n,l}(1) = 1`.

* **Addition theorem.** For a family `Y₁, …, Y_N` in `H_l` that is orthonormal in `L²(σ)`, with
  `N = dim H_l`, `∑ᵢ Yᵢ(x) Yᵢ(y) = dim H_l · ω_{n,l}(⟪x, y⟫)` for `x, y` on the sphere.
* **Reproducing property.** For `p ∈ H_l` and `y` on the sphere,
  `∫ p(x) ω_{n,l}(⟪x, y⟫) dσ(x) = p(y) / dim H_l`.

## Main results

* `TauCeti.sum_sphereEval_mul_sphereEval_eq`: the addition theorem.
* `TauCeti.integral_sphereEval_mul_zonalPolynomial`: the reproducing property.
* `TauCeti.starProjection_ae_eq_finrank_mul_integral_zonalPolynomial`: the orthogonal projection
  of `f ∈ L²(σ)` onto the spherical harmonics of degree `l` is
  `y ↦ dim H_l ∫ f(x) ω_{n,l}(⟪x, y⟫) dσ(x)`.

## Implementation notes

For an orthonormal family `Y` of `dim H_l` elements, which is a basis of `H_l`, the polynomial
`K_y = ∑ᵢ Yᵢ(y) Yᵢ` is the element of `H_l` that represents the evaluation at `y` for the
`L²(σ)` pairing. Since `σ` is invariant under the linear isometries `e` of `ℝⁿ`, which act on
`H_l` (`MvPolynomial.harmonicRep`), the representer is equivariant: `K_y ∘ e⁻¹ = K_{e y}`. This
equivariance gives two facts. The value `K_y(x)` depends only on `⟪y, x⟫` and `|x|`,
so `K_y = K_y(y) Z_{l,y}` by the uniqueness of the zonal harmonic
(`TauCeti.eq_smul_zonalHarmonic_of_forall_eval_eq`), which holds in this form also for `n = 2`.
And `K_y(y) = ∑ᵢ Yᵢ(y)²` does not depend on `y`, so it equals its mean `∑ᵢ ∫ Yᵢ² dσ = dim H_l`.
The reproducing property follows by applying this to an orthonormal basis, obtained by
the positive definiteness of the pairing. The projection kernel follows by writing the
projection in an orthonormal basis of the image of `H_l` in `L²(σ)` and exchanging the finite
sum with the integral.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §10.2.1 (2)–(3), pp. 174–175.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, Problem 8 (a)–(c),
  p. 341.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial TauCeti.Probability
open scoped InnerProductSpace

namespace TauCeti

variable {n l : ℕ}

section Kernel

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕊" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
local notation "ℋ" => harmonicSubmodule (Fin n) ℝ l
local notation "σ" => uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
local notation "ρ" => harmonicRep (Fin n) ℝ l

section Orthonormal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → harmonicSubmodule (Fin n) ℝ l}

/-- The kernel `K_y = ∑ᵢ Yᵢ(y) Yᵢ` of a family `Y`. -/
private def kernel (Y : ι → ℋ) (y : 𝕊) : ℋ :=
  ∑ i, sphereEval (Y i : MvPolynomial (Fin n) ℝ) y • Y i

/-- For an orthonormal basis `Y`, the kernel `K_y` represents the evaluation at `y`. -/
private theorem sphereForm_kernel
    (hY : ∀ i j, sphereForm (Fin n) l (Y i) (Y j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ) (p : ℋ) (y : 𝕊) :
    sphereForm (Fin n) l p (kernel Y y) = sphereEval (p : MvPolynomial (Fin n) ℝ) y := by
  have hspan := (LinearMap.linearIndependent_of_apply_eq_ite hY).span_eq_top_of_card_eq_finrank'
    hcard
  have heq : LinearMap.flip (sphereForm (Fin n) l) (kernel Y y) =
      (ContinuousMap.evalCLM ℝ y).toLinearMap.comp (harmonicSphereRestriction (Fin n) l) := by
    refine LinearMap.ext_on_range hspan fun j ↦ ?_
    rw [LinearMap.comp_apply, harmonicSphereRestriction_coe, LinearMap.flip_apply]
    simp [kernel, map_sum, hY]
  simpa only [LinearMap.comp_apply, harmonicSphereRestriction_coe, LinearMap.flip_apply,
    ContinuousLinearMap.coe_coe, ContinuousMap.evalCLM_apply] using LinearMap.congr_fun heq p

/-- The kernel is equivariant: `K_y ∘ e⁻¹ = K_{e y}`. -/
private theorem harmonicRep_kernel
    (hY : ∀ i j, sphereForm (Fin n) l (Y i) (Y j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ) (e : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (y : 𝕊) :
    ρ (Matrix.UnitaryGroup.ofLinearIsometryEquiv e) (kernel Y y) =
      kernel Y ⟨e y, by simp⟩ := by
  have : Nonempty (Fin n) := by
    by_contra! h
    exact ne_zero_of_mem_unit_sphere y (Subsingleton.elim _ _)
  refine sphereForm_nondegenerate.2.flip_injective (LinearMap.ext fun p ↦ ?_)
  set g := Matrix.UnitaryGroup.ofLinearIsometryEquiv e
  have hg : g⁻¹ = Matrix.UnitaryGroup.ofLinearIsometryEquiv e⁻¹ := (map_inv _ e).symm
  have hB : Representation.IsInvariantForm ρ (sphereForm (Fin n) l) :=
    Representation.isInvariantForm_iff.mpr sphereForm_harmonicRep
  calc sphereForm (Fin n) l p (ρ g (kernel Y y))
      = sphereForm (Fin n) l (ρ g⁻¹ p) (kernel Y y) := hB.flip.apply_left g (kernel Y y) p
    _ = sphereEval (ρ g⁻¹ p : MvPolynomial (Fin n) ℝ) y := sphereForm_kernel hY hcard _ _
    _ = sphereForm (Fin n) l p (kernel Y ⟨e y, by simp⟩) := by
      rw [sphereForm_kernel hY hcard, sphereEval_apply, sphereEval_apply, hg]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [eval_harmonicRep_ofLinearIsometryEquiv, ← LinearIsometryEquiv.coe_inv,
        inv_inv]

/-- The diagonal value `K_y(y)` of the kernel does not depend on `y`. -/
private theorem sphereEval_kernel_self_eq
    (hY : ∀ i j, sphereForm (Fin n) l (Y i) (Y j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ) (y y' : 𝕊) :
    sphereEval (kernel Y y : MvPolynomial (Fin n) ℝ) y =
      sphereEval (kernel Y y' : MvPolynomial (Fin n) ℝ) y' := by
  obtain ⟨e, he⟩ := MulAction.exists_smul_eq (𝔼 ≃ₗᵢ[ℝ] 𝔼) y y'
  have hk : kernel Y y' = ρ (Matrix.UnitaryGroup.ofLinearIsometryEquiv e)
      (kernel Y y) := by
    rw [harmonicRep_kernel hY hcard, ← he]
    exact congrArg _ (Subtype.ext (LinearIsometryEquiv.coe_smul_unitSphere e y))
  rw [← sphereForm_kernel hY hcard _ y, ← sphereForm_kernel hY hcard _ y', hk,
    sphereForm_harmonicRep]

/-- The diagonal value `K_y(y) = ∑ᵢ Yᵢ(y)²` of the kernel is `dim H_l`. -/
private theorem sphereEval_kernel_self
    (hY : ∀ i j, sphereForm (Fin n) l (Y i) (Y j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ) (y : 𝕊) :
    sphereEval (kernel Y y : MvPolynomial (Fin n) ℝ) y = Module.finrank ℝ ℋ := by
  have : Nontrivial 𝔼 := ⟨_, _, ne_zero_of_mem_unit_sphere y⟩
  -- the mean of the diagonal over the sphere is `∑ᵢ ∫ Yᵢ² dσ = dim H_l`
  have hint : ∫ z, sphereEval (kernel Y z : MvPolynomial (Fin n) ℝ) z ∂σ = Module.finrank ℝ ℋ := by
    simp only [kernel, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ fun i _ ↦
      (sphereEval (Y i : MvPolynomial _ ℝ) * sphereEval (Y i : MvPolynomial _ ℝ)).integrable σ]
    simp only [← sphereForm_apply, hY, ite_true, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, mul_one]
  rw [← hint, integral_congr_ae (.of_forall fun z ↦ sphereEval_kernel_self_eq hY hcard z y),
    integral_const, probReal_univ, one_smul]

/-- The kernel is `dim H_l` times the zonal harmonic. -/
private theorem kernel_eq_smul_zonalHarmonic (hn : 2 ≤ n)
    (hY : ∀ i j, sphereForm (Fin n) l (Y i) (Y j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ) (y : 𝕊) :
    (kernel Y y : MvPolynomial (Fin n) ℝ) =
      (Module.finrank ℝ ℋ : ℝ) • zonalHarmonic n l (y : 𝔼) := by
  have hy : ‖(y : 𝔼)‖ = 1 := by simp
  have hval := sphereEval_kernel_self hY hcard y
  rw [sphereEval_apply] at hval
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hval
  rw [← hval]
  refine eq_smul_zonalHarmonic_of_forall_eval_eq hn hy (kernel Y y).property
    fun x x' hinner hnorm ↦ ?_
  obtain ⟨e, hey, hex⟩ := exists_linearIsometryEquiv_apply_eq_self_and_apply_eq
    (𝕜 := ℝ) (y : 𝔼) x' x hnorm.symm hinner.symm
  have hk : ρ (Matrix.UnitaryGroup.ofLinearIsometryEquiv e) (kernel Y y) = kernel Y y := by
    rw [harmonicRep_kernel hY hcard]
    exact congrArg _ (Subtype.ext hey)
  conv_lhs => rw [← hk]
  rw [eval_harmonicRep_ofLinearIsometryEquiv, e.symm_apply_eq.mpr hex.symm]

/-- The values of the kernel: `K_y(x) = dim H_l · ω_{n,l}(⟪x, y⟫)` on the sphere. -/
private theorem sphereEval_kernel (hn : 2 ≤ n)
    (hY : ∀ i j, sphereForm (Fin n) l (Y i) (Y j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ) (x y : 𝕊) :
    sphereEval (kernel Y y : MvPolynomial (Fin n) ℝ) x =
      Module.finrank ℝ ℋ * (zonalPolynomial n l).eval ⟪(x : 𝔼), y⟫_ℝ := by
  rw [kernel_eq_smul_zonalHarmonic hn hY hcard, map_smul, smul_apply, smul_eq_mul,
    sphereEval_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [eval_zonalHarmonic hn l (y : 𝔼) (by simp), real_inner_comm]

/-- **Addition theorem for the zonal polynomials** (Vilenkin–Klimyk, Vol. 2, §10.2.1 (3),
p. 175; Wawrzyńczyk, Problem 8 (c), p. 341). For `n ≥ 2`, let `Y₁, …, Y_N` be harmonic
homogeneous polynomials of degree `l` in `n` variables, orthonormal in `L²(σ)` for the
rotation-invariant probability measure `σ` on the unit sphere, with `N = dim H_l`. Then
`∑ᵢ Yᵢ(x) Yᵢ(y) = dim H_l · ω_{n,l}(⟪x, y⟫)` for `x, y` on the sphere. -/
theorem sum_sphereEval_mul_sphereEval_eq (hn : 2 ≤ n)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ)
    (hY : ∀ i j, ∫ x, sphereEval (Y i : MvPolynomial (Fin n) ℝ) x *
      sphereEval (Y j : MvPolynomial (Fin n) ℝ) x ∂σ = if i = j then 1 else 0)
    (x y : 𝕊) :
    ∑ i, sphereEval (Y i : MvPolynomial (Fin n) ℝ) x * sphereEval (Y i : MvPolynomial (Fin n) ℝ) y =
      Module.finrank ℝ ℋ * (zonalPolynomial n l).eval ⟪(x : 𝔼), y⟫_ℝ := by
  simp_rw [← sphereForm_apply] at hY
  rw [← sphereEval_kernel hn hY hcard x y]
  simp only [kernel, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end Orthonormal

/-- **Reproducing property of the zonal polynomials** (Vilenkin–Klimyk, Vol. 2, §10.2.1 (2),
p. 174; Wawrzyńczyk, Problem 8 (a), p. 341). For `n ≥ 2`, a harmonic homogeneous polynomial
`p` of degree `l` in `n` variables and `y` on the unit sphere,
`∫ p(x) ω_{n,l}(⟪x, y⟫) dσ(x) = p(y) / dim H_l`, where `σ` is the rotation-invariant probability
measure on the sphere. -/
theorem integral_sphereEval_mul_zonalPolynomial (hn : 2 ≤ n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ ℋ) (y : 𝕊) :
    ∫ x, sphereEval p x * (zonalPolynomial n l).eval ⟪(x : 𝔼), y⟫_ℝ ∂σ =
      sphereEval p y / Module.finrank ℝ ℋ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨Y, hY⟩ := exists_orthonormal_sphereEval (Fin n) l
  simp_rw [← sphereForm_apply] at hY
  have hd : (Module.finrank ℝ ℋ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (finrank_harmonicSubmodule_pos (by simpa using hn) l).ne'
  rw [eq_div_iff hd, ← integral_mul_const, ← sphereForm_kernel hY (Fintype.card_fin _) ⟨p, hp⟩ y,
    sphereForm_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [sphereEval_kernel hn hY (Fintype.card_fin _)]
  ring

end Kernel

open Metric Module
open scoped RealInnerProductSpace

/-- The addition theorem integrated against an integrable `f`: for an `L²(σ)`-orthonormal family
`Y₁, …, Y_N` of `N = dim H_l` elements of `H_l`,
`∑ᵢ (∫ Yᵢ f dσ) Yᵢ(y) = dim H_l ∫ f(x) ω_{n,l}(⟪x, y⟫) dσ(x)`. -/
private theorem sum_integral_mul_sphereEval_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hn : 2 ≤ n) {Y : κ → harmonicSubmodule (Fin n) ℝ l}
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

/-- **The projection kernel.** For `n ≥ 2`, the orthogonal projection of `f ∈ L²(σ)` onto the
image of the spherical harmonics of degree `l` is, almost everywhere,
`y ↦ dim H_l ∫ f(x) ω_{n,l}(⟪x, y⟫) dσ(x)`: the function `dim H_l · ω_{n,l}(⟪x, y⟫)` of
`(x, y)` is the integral kernel of this projection. -/
theorem starProjection_ae_eq_finrank_mul_integral_zonalPolynomial (hn : 2 ≤ n) (l : ℕ)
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
