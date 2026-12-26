/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.Analysis.SpecialFunctions.Zonal.Polynomial
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Analysis.SpecialFunctions.Zonal.Uniqueness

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

## Implementation notes

For an orthonormal family `Y` of `dim H_l` elements, which is a basis of `H_l`, the polynomial
`K_y = ∑ᵢ Yᵢ(y) Yᵢ` is the element of `H_l` that represents the evaluation at `y` for the
`L²(σ)` pairing. Since `σ` is invariant under the linear isometries `e` of `ℝⁿ`, which act on
`H_l` (`MvPolynomial.harmonicRep`), the representer is equivariant: `K_y ∘ e⁻¹ = K_{e y}`. With
the reflections `e` this gives two facts. The value `K_y(x)` depends only on `⟪y, x⟫` and `|x|`,
so `K_y = K_y(y) Z_{l,y}` by the uniqueness of the zonal harmonic
(`TauCeti.eq_smul_zonalHarmonic_of_forall_eval_eq`), which holds in this form also for `n = 2`.
And `K_y(y) = ∑ᵢ Yᵢ(y)²` does not depend on `y`, so it equals its mean `∑ᵢ ∫ Yᵢ² dσ = dim H_l`.
The reproducing property follows by applying this to an orthonormal basis, obtained by
normalizing an orthogonal basis of the symmetric pairing.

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

/-- The product of two polynomials restricted to the unit sphere is integrable for `σ`. -/
private theorem integrable_sphereEval_mul (p q : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x ↦ sphereEval p x * sphereEval q x)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  ((sphereEval p).continuous.mul (sphereEval q).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The `L²` pairing `(p, q) ↦ ∫ p q dσ` of harmonic polynomials restricted to the unit
sphere. -/
private def sphereForm (n l : ℕ) : LinearMap.BilinForm ℝ (harmonicSubmodule (Fin n) ℝ l) :=
  LinearMap.mk₂ ℝ (fun p q ↦ ∫ x, sphereEval (p : MvPolynomial (Fin n) ℝ) x *
      sphereEval (q : MvPolynomial (Fin n) ℝ) x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    (fun p p' q ↦ by
      simp only [Submodule.coe_add, map_add, add_apply, add_mul]
      exact integral_add (integrable_sphereEval_mul _ _) (integrable_sphereEval_mul _ _))
    (fun c p q ↦ by
      simp only [Submodule.coe_smul, map_smul, smul_apply, smul_eq_mul, mul_assoc]
      exact integral_const_mul c _)
    (fun p q q' ↦ by
      simp only [Submodule.coe_add, map_add, add_apply, mul_add]
      exact integral_add (integrable_sphereEval_mul _ _) (integrable_sphereEval_mul _ _))
    (fun c p q ↦ by
      simp only [Submodule.coe_smul, map_smul, smul_apply, smul_eq_mul,
        mul_left_comm _ c]
      exact integral_const_mul c _)

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝕊" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
local notation "ℋ" => harmonicSubmodule (Fin n) ℝ l
local notation "σ" => uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
local notation "ρ" => harmonicRep (Fin n) ℝ l

/-- The defining formula of the pairing. -/
private theorem sphereForm_apply (p q : ℋ) :
    sphereForm n l p q = ∫ x, sphereEval (p : MvPolynomial (Fin n) ℝ) x *
      sphereEval (q : MvPolynomial (Fin n) ℝ) x ∂σ :=
  rfl

/-- The pairing is symmetric. -/
private theorem sphereForm_isSymm : LinearMap.IsSymm (sphereForm n l) :=
  ⟨fun _ _ ↦ integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)⟩

/-- The pairing is positive semidefinite. -/
private theorem sphereForm_self_nonneg (p : ℋ) : 0 ≤ sphereForm n l p p :=
  integral_nonneg fun _ ↦ mul_self_nonneg _

/-- The pairing is definite: a harmonic polynomial with `∫ p² dσ = 0` is zero. -/
private theorem eq_zero_of_sphereForm_self_eq_zero (hn : n ≠ 0) {p : ℋ}
    (h : sphereForm n l p p = 0) : p = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [sphereForm_apply, integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg _)
    (integrable_sphereEval_mul _ _)] at h
  have h0 := (Continuous.ae_eq_iff_eq σ
    ((sphereEval _).continuous.mul (sphereEval _).continuous) continuous_const).1 h
  refine Subtype.ext ((mem_harmonicSubmodule_iff.1 p.property).1.eq_zero_of_sphereEval_eq_zero ?_)
  ext x
  exact mul_self_eq_zero.1 (congrFun h0 x)

/-- An element of `H_l` is determined by its pairings. -/
private theorem eq_of_forall_sphereForm_eq (hn : n ≠ 0) {q q' : ℋ}
    (h : ∀ p, sphereForm n l p q = sphereForm n l p q') : q = q' :=
  sub_eq_zero.1 <| eq_zero_of_sphereForm_self_eq_zero hn <| by rw [map_sub, h, sub_self]

/-- A linear isometry `e` acts on `H_l` by `p ↦ p ∘ e⁻¹`. -/
private theorem eval_harmonicRep_symm (e : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (p : ℋ) (x : 𝔼) :
    eval (fun i ↦ x i) (ρ (Matrix.UnitaryGroup.toLinearIsometryEquiv.symm e) p :
      MvPolynomial (Fin n) ℝ) = eval (fun i ↦ e.symm x i) (p : MvPolynomial (Fin n) ℝ) := by
  have he : Matrix.UnitaryGroup.toLinearIsometryEquiv
      (Matrix.UnitaryGroup.toLinearIsometryEquiv.symm e)⁻¹ = e⁻¹ := by
    rw [map_inv, MulEquiv.apply_symm_apply]
  rw [eval_harmonicRep_apply, ← LinearIsometryEquiv.coe_inv, ← he,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

/-- The pairing is invariant under the linear isometries. -/
private theorem sphereForm_harmonicRep (e : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (p q : ℋ) :
    sphereForm n l (ρ (Matrix.UnitaryGroup.toLinearIsometryEquiv.symm e) p)
      (ρ (Matrix.UnitaryGroup.toLinearIsometryEquiv.symm e) q) = sphereForm n l p q := by
  simp only [sphereForm_apply, sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply,
    eval_harmonicRep_symm]
  exact e.symm.integral_comp_uniformSphereMeasure
    fun z ↦ eval (fun i ↦ z i) (p : MvPolynomial (Fin n) ℝ) * eval (fun i ↦ z i) (q : _)

section Orthonormal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → harmonicSubmodule (Fin n) ℝ l}

/-- The kernel `K_y = ∑ᵢ Yᵢ(y) Yᵢ` of a family `Y`. -/
private def kernel (Y : ι → ℋ) (y : 𝕊) : ℋ :=
  ∑ i, sphereEval (Y i : MvPolynomial (Fin n) ℝ) y • Y i

/-- For an orthonormal basis `Y`, the kernel `K_y` represents the evaluation at `y`. -/
private theorem sphereForm_kernel
    (hY : ∀ i j, sphereForm n l (Y i) (Y j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ) (p : ℋ) (y : 𝕊) :
    sphereForm n l p (kernel Y y) = sphereEval (p : MvPolynomial (Fin n) ℝ) y := by
  have hp : p ∈ Submodule.span ℝ (Set.range Y) :=
    ((LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := sphereForm n l)
      (fun i j hij ↦ (hY i j).trans (ite_eq_right hij)) fun i ↦ by
        simp [hY]).span_eq_top_of_card_eq_finrank' hcard) ▸ Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h
    simp [kernel, map_sum, hY]
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq]
  | smul c p _ hp => simp [hp]

/-- The kernel is equivariant: `K_y ∘ e⁻¹ = K_{e y}`. -/
private theorem harmonicRep_kernel (hn : n ≠ 0)
    (hY : ∀ i j, sphereForm n l (Y i) (Y j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ) (e : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (y : 𝕊) :
    ρ (Matrix.UnitaryGroup.toLinearIsometryEquiv.symm e) (kernel Y y) =
      kernel Y ⟨e y, by simp⟩ := by
  refine eq_of_forall_sphereForm_eq hn fun p ↦ ?_
  set g := Matrix.UnitaryGroup.toLinearIsometryEquiv.symm e
  have hg : g⁻¹ = Matrix.UnitaryGroup.toLinearIsometryEquiv.symm e⁻¹ := (map_inv _ e).symm
  calc sphereForm n l p (ρ g (kernel Y y))
      = sphereForm n l (ρ g (ρ g⁻¹ p)) (ρ g (kernel Y y)) := by rw [Representation.self_inv_apply]
    _ = sphereEval (ρ g⁻¹ p : MvPolynomial (Fin n) ℝ) y := by
      rw [sphereForm_harmonicRep, sphereForm_kernel hY hcard]
    _ = sphereForm n l p (kernel Y ⟨e y, by simp⟩) := by
      rw [sphereForm_kernel hY hcard, sphereEval_apply, sphereEval_apply, hg]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [eval_harmonicRep_symm, ← LinearIsometryEquiv.coe_inv, inv_inv]

/-- The diagonal value `K_y(y)` of the kernel does not depend on `y`. -/
private theorem sphereEval_kernel_self_eq (hn : n ≠ 0)
    (hY : ∀ i j, sphereForm n l (Y i) (Y j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ) (y y' : 𝕊) :
    sphereEval (kernel Y y : MvPolynomial (Fin n) ℝ) y =
      sphereEval (kernel Y y' : MvPolynomial (Fin n) ℝ) y' := by
  -- the reflection in the hyperplane orthogonal to `y - y'` maps `y` to `y'`
  have hk : kernel Y y' = ρ (Matrix.UnitaryGroup.toLinearIsometryEquiv.symm
      (ℝ ∙ ((y : 𝔼) - y'))ᗮ.reflection) (kernel Y y) := by
    rw [harmonicRep_kernel hn hY hcard]
    congr
    exact Subtype.ext (Submodule.reflection_sub (by simp)).symm
  rw [← sphereForm_kernel hY hcard _ y, ← sphereForm_kernel hY hcard _ y', hk,
    sphereForm_harmonicRep]

/-- The diagonal value `K_y(y) = ∑ᵢ Yᵢ(y)²` of the kernel is `dim H_l`. -/
private theorem sphereEval_kernel_self (hn : n ≠ 0)
    (hY : ∀ i j, sphereForm n l (Y i) (Y j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ) (y : 𝕊) :
    sphereEval (kernel Y y : MvPolynomial (Fin n) ℝ) y = Module.finrank ℝ ℋ := by
  have : Nontrivial 𝔼 := by
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    infer_instance
  -- the mean of the diagonal over the sphere is `∑ᵢ ∫ Yᵢ² dσ = dim H_l`
  have hint : ∫ z, sphereEval (kernel Y z : MvPolynomial (Fin n) ℝ) z ∂σ = Module.finrank ℝ ℋ := by
    simp only [kernel, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ fun i _ ↦ integrable_sphereEval_mul _ _]
    simp only [← sphereForm_apply, hY, ite_true, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, mul_one]
  rw [← hint, integral_congr_ae (.of_forall fun z ↦ sphereEval_kernel_self_eq hn hY hcard z y),
    integral_const, probReal_univ, one_smul]

/-- The kernel is `dim H_l` times the zonal harmonic. -/
private theorem kernel_eq_smul_zonalHarmonic (hn : 2 ≤ n)
    (hY : ∀ i j, sphereForm n l (Y i) (Y j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ ℋ) (y : 𝕊) :
    (kernel Y y : MvPolynomial (Fin n) ℝ) =
      (Module.finrank ℝ ℋ : ℝ) • zonalHarmonic n l (y : 𝔼) := by
  have hn₀ : n ≠ 0 := by omega
  have hy : ‖(y : 𝔼)‖ = 1 := by simp
  have hval := sphereEval_kernel_self hn₀ hY hcard y
  rw [sphereEval_apply] at hval
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hval
  rw [← hval]
  refine eq_smul_zonalHarmonic_of_forall_eval_eq hn hy (kernel Y y).property
    fun x x' hinner hnorm ↦ ?_
  -- the reflection in the hyperplane orthogonal to `x - x'` fixes `y` and maps `x` to `x'`
  set e := (ℝ ∙ (x - x'))ᗮ.reflection
  have hey : e y = y := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      rw [inner_sub_left, real_inner_comm, hinner, real_inner_comm, sub_self]))
  have hk : ρ (Matrix.UnitaryGroup.toLinearIsometryEquiv.symm e) (kernel Y y) = kernel Y y := by
    rw [harmonicRep_kernel hn₀ hY hcard]
    exact congrArg _ (Subtype.ext hey)
  conv_lhs => rw [← hk]
  rw [eval_harmonicRep_symm, Submodule.reflection_symm, Submodule.reflection_sub hnorm]

/-- The values of the kernel: `K_y(x) = dim H_l · ω_{n,l}(⟪x, y⟫)` on the sphere. -/
private theorem sphereEval_kernel (hn : 2 ≤ n)
    (hY : ∀ i j, sphereForm n l (Y i) (Y j) = if i = j then 1 else 0)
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
theorem sum_sphereEval_mul_sphereEval_eq (hn : 2 ≤ n) (l : ℕ)
    (Y : ι → harmonicSubmodule (Fin n) ℝ l)
    (hY : ∀ i j, ∫ x, sphereEval (Y i : MvPolynomial (Fin n) ℝ) x *
      sphereEval (Y j : MvPolynomial (Fin n) ℝ) x ∂σ = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l)) (x y : 𝕊) :
    ∑ i, sphereEval (Y i : MvPolynomial (Fin n) ℝ) x * sphereEval (Y i : MvPolynomial (Fin n) ℝ) y =
      Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) *
        (zonalPolynomial n l).eval ⟪(x : 𝔼), y⟫_ℝ := by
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
  -- normalize an orthogonal basis of the pairing
  obtain ⟨v, hv⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (sphereForm_isSymm (n := n) (l := l))
  have hpos (i) : 0 < sphereForm n l (v i) (v i) := (sphereForm_self_nonneg _).lt_of_ne fun h ↦
    v.ne_zero i (eq_zero_of_sphereForm_self_eq_zero (by omega) h.symm)
  let Y i := (√(sphereForm n l (v i) (v i)))⁻¹ • v i
  have hY : ∀ i j, sphereForm n l (Y i) (Y j) = if i = j then 1 else 0 := by
    intro i j
    simp only [Y, map_smul, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne']
    · rw [hv h, mul_zero, mul_zero]
  have hd : (Module.finrank ℝ ℋ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (finrank_harmonicSubmodule_pos (by simpa using hn) l).ne'
  rw [eq_div_iff hd, ← integral_mul_const, ← sphereForm_kernel hY (Fintype.card_fin _) ⟨p, hp⟩ y,
    sphereForm_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [sphereEval_kernel hn hY (Fintype.card_fin _)]
  ring

end TauCeti
