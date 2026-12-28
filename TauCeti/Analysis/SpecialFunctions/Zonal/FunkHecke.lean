/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.Analysis.SpecialFunctions.Zonal.Orthogonality
public import TauCeti.Analysis.SpecialFunctions.Zonal.Uniqueness
public import TauCeti.Probability.Distributions.Uniform.Sphere.PolarAngle
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SpecialOrthogonal
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# The Funk–Hecke formula and the reproducing property

Let `n ≥ 3`, let `η` be a unit vector of `ℝⁿ`, and let `σ` be the uniform probability measure on
the unit sphere (`TauCeti.Probability.uniformSphereMeasure`). For a harmonic homogeneous
polynomial `p` of degree `l` and a function `f` on `(-1, 1)` with
`∫ |f(t)| (1 - t²)^{(n-3)/2} dt < ∞`, the **Funk–Hecke formula** says

`∫ p(x) f(⟪η, x⟫) dσ(x) = p(η) λ_l(f)`,

with `λ_l(f) = c_n ∫_{-1}^{1} (1 - t²)^{(n-3)/2} ω_{n,l}(t) f(t) dt`, where `ω_{n,l}` is the
normalized zonal polynomial and `c_n` the polar constant. Taking for `f` the zonal polynomial
`ω_{n,l}` itself and using the orthogonality of the zonal polynomials gives the
**reproducing property** `∫ p(x) ω_{n,l}(⟪x, y⟫) dσ(x) = p(y) / dim H_l` for `y` on the sphere.

## Main results

* `TauCeti.apply_eq_eval_smul_apply_zonalHarmonic`: a linear map on polynomials that is
  invariant on `H_l` under the stabilizer `K_η` of `η` in `SO(n)` takes the value
  `p(η) Λ(Z_{l,η})` at `p ∈ H_l`.
* `TauCeti.integral_sphereEval_smul_comp_inner`: the Funk–Hecke formula, for `f` with values in a
  real normed space and weighted integrable on `(-1, 1)`.
* `TauCeti.integral_sphereEval_smul_comp_inner_of_continuous`: the same for continuous `f`.
* `TauCeti.integral_sphereEval_mul_zonalPolynomial`: the reproducing property.

## Implementation notes

The sources average `p` over `K_η`. Instead, the argument here works with the dual space. The
`L²(σ)` pairing `B(p, q) = ∫ p q dσ` is positive definite on `H_l` (a harmonic homogeneous
polynomial vanishing on the sphere is zero, and `σ` charges every open set), so a linear
functional `Λ` on `H_l` is `B(q, ·)` for a unique `q ∈ H_l`. Because `σ` is invariant under
rotations, `q` is `K_η`-invariant when `Λ` is, hence `q = q(η) Z_{l,η}` by the uniqueness of the
zonal harmonic (`TauCeti.eq_smul_zonalHarmonic`). So all `K_η`-invariant functionals are
proportional to `B(Z_{l,η}, ·)`. Comparing with the invariant functional `p ↦ p(η)`, which takes
the value `1` at `Z_{l,η}`, gives `Λ(p) = p(η) Λ(Z_{l,η})`. The functional
`p ↦ ∫ p(x) f(⟪η, x⟫) dσ(x)` is `K_η`-invariant, and its value at `Z_{l,η}`, which is
`ω_{n,l}(⟪η, x⟫)` on the sphere, is `λ_l(f)` by the polar-angle density
(`TauCeti.Probability.integral_comp_inner_uniformSphereMeasure`).

For `n = 2` the formula is also true, but the stabilizer of `η` is trivial and the uniqueness
of the zonal harmonic fails; that case needs a separate argument and is not treated here.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §10.2.1 (2)–(6), pp. 174–175.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, Problem 8,
  p. 341.
-/

public section

noncomputable section

open MeasureTheory Metric MvPolynomial Set TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti

variable {n l : ℕ} {η : EuclideanSpace ℝ (Fin n)} {p : MvPolynomial (Fin n) ℝ}

/-- Evaluating a polynomial at `k • x` is evaluating its substitution along `k` at `x`. -/
private theorem eval_smul_eq_eval_linearSubst (k : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (q : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval (fun i ↦ (k • x) i) q =
      MvPolynomial.eval (fun i ↦ x i) (linearSubst (k : Matrix (Fin n) (Fin n) ℝ) q) := by
  rw [eval_linearSubst, Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec]

/-- The product of the restrictions of two polynomials to the sphere is integrable for the
uniform law. -/
private theorem integrable_sphereEval_mul (q q' : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x ↦ sphereEval q x * sphereEval q' x)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  ((sphereEval q).continuous.mul (sphereEval q').continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The `L²` pairing `∫ p q dσ` of the uniform law on the sphere, on the harmonic homogeneous
polynomials of degree `l`. -/
private def sphereForm (n l : ℕ) : LinearMap.BilinForm ℝ (harmonicSubmodule (Fin n) ℝ l) :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ ∫ x, sphereEval (p : MvPolynomial (Fin n) ℝ) x *
      sphereEval (q : MvPolynomial (Fin n) ℝ) x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    (fun p p' q ↦ by
      simp only [Submodule.coe_add, map_add, FunLike.coe_add, Pi.add_apply, add_mul]
      exact integral_add (integrable_sphereEval_mul _ _) (integrable_sphereEval_mul _ _))
    (fun c p q ↦ by
      simp only [Submodule.coe_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_assoc]
      exact integral_const_mul c _)
    (fun p q q' ↦ by
      simp only [Submodule.coe_add, map_add, FunLike.coe_add, Pi.add_apply, mul_add]
      exact integral_add (integrable_sphereEval_mul _ _) (integrable_sphereEval_mul _ _))
    (fun c p q ↦ by
      simp only [Submodule.coe_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ c]
      exact integral_const_mul c _)

/-- The defining formula of `sphereForm`. -/
private theorem sphereForm_apply (p q : harmonicSubmodule (Fin n) ℝ l) :
    sphereForm n l p q = ∫ x, sphereEval (p : MvPolynomial (Fin n) ℝ) x *
      sphereEval (q : MvPolynomial (Fin n) ℝ) x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- The pairing `∫ p q dσ` is anisotropic on `H_l`: a harmonic homogeneous polynomial with
`∫ p² dσ = 0` vanishes on the sphere, hence is zero. -/
private theorem eq_zero_of_sphereForm_self (hn : 1 ≤ n) {p : harmonicSubmodule (Fin n) ℝ l}
    (h : sphereForm n l p p = 0) : p = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [sphereForm_apply, integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg _)
    (integrable_sphereEval_mul _ _)] at h
  have hc := ((sphereEval (p : MvPolynomial (Fin n) ℝ)).continuous.mul
    (sphereEval (p : MvPolynomial (Fin n) ℝ)).continuous).ae_eq_iff_eq _ continuous_zero |>.1 h
  refine Subtype.ext
    ((mem_harmonicSubmodule_iff.1 p.property).1.eq_zero_of_sphereEval_eq_zero ?_)
  ext x
  simpa using congrFun hc x

/-- The pairing `∫ p q dσ` is nondegenerate on `H_l`. -/
private theorem sphereForm_nondegenerate (hn : 1 ≤ n) : (sphereForm n l).Nondegenerate :=
  ⟨fun p hp ↦ eq_zero_of_sphereForm_self hn (hp p),
    fun p hp ↦ eq_zero_of_sphereForm_self hn (hp p)⟩

/-- The pairing `∫ p q dσ` is invariant under rotations: `B(q ∘ k, v) = B(q, v ∘ k⁻¹)`. -/
private theorem sphereForm_linearSubst (k : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (q v : harmonicSubmodule (Fin n) ℝ l) :
    sphereForm n l ⟨linearSubst (k : Matrix (Fin n) (Fin n) ℝ) q,
        linearSubst_mem_harmonicSubmodule ((Matrix.mem_orthogonalGroup_iff _ _).1 k.property.1)
          q.property⟩ v =
      sphereForm n l q ⟨linearSubst ((k⁻¹ : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) v,
        linearSubst_mem_harmonicSubmodule ((Matrix.mem_orthogonalGroup_iff _ _).1 k⁻¹.property.1)
          v.property⟩ := by
  have hkk : ((k⁻¹ : Matrix.specialOrthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      (k : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
  -- the rotation `k` preserves the uniform law on the sphere
  have h := (Matrix.UnitaryGroup.toLinearIsometryEquiv
    (⟨k, k.property.1⟩ : Matrix.unitaryGroup (Fin n) ℝ)).integral_comp_uniformSphereMeasure
      fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (fun i ↦ y i) (q : MvPolynomial _ ℝ) *
        MvPolynomial.eval (fun i ↦ y i) (linearSubst ((k⁻¹ : Matrix.specialOrthogonalGroup
          (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) (v : MvPolynomial _ ℝ))
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    ← Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec] at h
  rw [sphereForm_apply, sphereForm_apply]
  simp only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [eval_smul_eq_eval_linearSubst, eval_smul_eq_eval_linearSubst, ← linearSubst_mul_apply, hkk,
    linearSubst_one, AlgHom.id_apply]

/-- A `K_η`-invariant linear functional on `H_l` is a multiple of `∫ Z_{l,η} · dσ`. -/
private theorem exists_eq_mul_sphereForm (hn : 3 ≤ n) (hη : ‖η‖ = 1)
    (Λ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (hΛ : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η,
      ∀ q ∈ harmonicSubmodule (Fin n) ℝ l,
        Λ (linearSubst (k : Matrix (Fin n) (Fin n) ℝ) q) = Λ q) :
    ∃ c : ℝ, ∀ v : harmonicSubmodule (Fin n) ℝ l,
      Λ v = c * sphereForm n l ⟨zonalHarmonic n l η, zonalHarmonic_mem_harmonicSubmodule
        (by omega) l hη⟩ v := by
  set V := harmonicSubmodule (Fin n) ℝ l
  have hB := sphereForm_nondegenerate (l := l) (by omega : 1 ≤ n)
  set q : V := ((sphereForm n l).toDual hB).symm (Λ ∘ₗ V.subtype) with hq_def
  have hq (v : V) : sphereForm n l q v = Λ v := by
    rw [hq_def, LinearMap.BilinForm.apply_toDual_symm_apply, LinearMap.comp_apply,
      Submodule.subtype_apply]
  -- the representing vector `q` is fixed by every rotation fixing `η`
  have hinv : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η,
      ∀ x : EuclideanSpace ℝ (Fin n),
        MvPolynomial.eval (fun i ↦ (k • x) i) (q : MvPolynomial _ ℝ) =
          MvPolynomial.eval (fun i ↦ x i) (q : MvPolynomial _ ℝ) := by
    intro k hk x
    have hzero : (⟨linearSubst (k : Matrix (Fin n) (Fin n) ℝ) q,
        linearSubst_mem_harmonicSubmodule ((Matrix.mem_orthogonalGroup_iff _ _).1 k.property.1)
          q.property⟩ : V) - q = 0 :=
      hB.1 _ fun v ↦ by
        rw [LinearMap.map_sub₂, sphereForm_linearSubst, hq, hq]
        exact sub_eq_zero.2 (hΛ _ (inv_mem hk) _ v.property)
    rw [eval_smul_eq_eval_linearSubst]
    exact congrArg (fun r : V ↦ MvPolynomial.eval (fun i ↦ x i) (r : MvPolynomial _ ℝ))
      (sub_eq_zero.1 hzero)
  have hqZ := eq_smul_zonalHarmonic hn hη q.property hinv
  obtain ⟨c, hc⟩ : ∃ c : ℝ, q = c •
      (⟨zonalHarmonic n l η, zonalHarmonic_mem_harmonicSubmodule (by omega) l hη⟩ : V) :=
    ⟨_, Subtype.ext hqZ⟩
  refine ⟨c, fun v ↦ ?_⟩
  rw [← hq v, hc, LinearMap.map_smul₂, smul_eq_mul]

/-- **Invariant functionals on the spherical harmonics.** For `n ≥ 3` and a unit vector `η`, let
`Λ` be a linear map on polynomials whose restriction to the harmonic homogeneous polynomials `H_l`
of degree `l` is invariant under the rotations fixing `η`. Then `Λ(p) = p(η) Λ(Z_{l,η})` for
`p ∈ H_l`, where `Z_{l,η}` is the zonal harmonic. -/
theorem apply_eq_eval_smul_apply_zonalHarmonic {F : Type*} [AddCommGroup F] [Module ℝ F]
    (hn : 3 ≤ n) (hη : ‖η‖ = 1) (Λ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] F)
    (hΛ : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η,
      ∀ q ∈ harmonicSubmodule (Fin n) ℝ l,
        Λ (linearSubst (k : Matrix (Fin n) (Fin n) ℝ) q) = Λ q)
    (hp : p ∈ harmonicSubmodule (Fin n) ℝ l) :
    Λ p = MvPolynomial.eval (fun i ↦ η i) p • Λ (zonalHarmonic n l η) := by
  have hZ := zonalHarmonic_mem_harmonicSubmodule (by omega) l hη
  -- the scalar case, from the comparison with evaluation at `η`
  have hscalar (φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
      (hφ : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η,
        ∀ q ∈ harmonicSubmodule (Fin n) ℝ l,
          φ (linearSubst (k : Matrix (Fin n) (Fin n) ℝ) q) = φ q) :
      φ p = MvPolynomial.eval (fun i ↦ η i) p * φ (zonalHarmonic n l η) := by
    obtain ⟨c, hc⟩ := exists_eq_mul_sphereForm hn hη φ hφ
    let ev : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := MvPolynomial.eval fun i ↦ η i
        map_add' := map_add _
        map_smul' := fun c q ↦ by simp [MvPolynomial.smul_eval] }
    have hev : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η,
        ∀ q ∈ harmonicSubmodule (Fin n) ℝ l,
          ev (linearSubst (k : Matrix (Fin n) (Fin n) ℝ) q) = ev q := by
      intro k hk q _
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← eval_smul_eq_eval_linearSubst, (MulAction.mem_stabilizer_iff.1 hk : k • η = η)]
    obtain ⟨c₁, hc₁⟩ := exists_eq_mul_sphereForm hn hη ev hev
    have h1 := hc ⟨p, hp⟩
    have h2 := hc ⟨_, hZ⟩
    have h3 := hc₁ ⟨p, hp⟩
    have h4 := hc₁ ⟨_, hZ⟩
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk] at h3 h4
    rw [eval_zonalHarmonic_self (by omega) l hη] at h4
    rw [h1, h2, h3]
    linear_combination (c * sphereForm n l ⟨_, hZ⟩ ⟨p, hp⟩) * h4
  -- the general case, by separating points of `F` with linear functionals
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro φ
  have h := hscalar (φ ∘ₗ Λ) fun k hk q hq ↦ by
    simp only [LinearMap.comp_apply, hΛ k hk q hq]
  simp only [LinearMap.comp_apply] at h
  rw [map_sub, map_smul, h, smul_eq_mul, sub_self]

/-- The functional `q ↦ ∫ q(x) f(⟪η, x⟫) dσ(x)` is invariant under the rotations fixing `η`. -/
private theorem integral_sphereEval_linearSubst_smul_comp_inner {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hk : k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η)
    (q : MvPolynomial (Fin n) ℝ) (f : ℝ → F) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        sphereEval (linearSubst (k : Matrix (Fin n) (Fin n) ℝ) q) x • f ⟪η, x⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sphereEval q x • f ⟪η, x⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hkη : k • η = η := MulAction.mem_stabilizer_iff.1 hk
  let e := Matrix.UnitaryGroup.toLinearIsometryEquiv
    (⟨k, k.property.1⟩ : Matrix.unitaryGroup (Fin n) ℝ)
  have he (y : EuclideanSpace ℝ (Fin n)) : e y = k • y := by
    simp only [e, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec]
  simp only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
  -- the rotation `k` preserves the uniform law on the sphere and fixes `η`
  refine Eq.trans ?_ (e.integral_comp_uniformSphereMeasure
    fun y ↦ MvPolynomial.eval (fun i ↦ y i) q • f ⟪η, y⟫)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← e.inner_map_map η x, he η, hkη, he, eval_smul_eq_eval_linearSubst]

/-- **The Funk–Hecke formula.** For `n ≥ 3`, a unit vector `η`, a harmonic homogeneous
polynomial `p` of degree `l` and a function `f` with `∫ |f(t)| (1 - t²)^{(n-3)/2} dt < ∞` on
`(-1, 1)`, `∫ p(x) f(⟪η, x⟫) dσ(x) = p(η) λ_l(f)` for the uniform law `σ` on the sphere, with
`λ_l(f) = c_n ∫_{-1}^{1} (1 - t²)^{(n-3)/2} ω_{n,l}(t) f(t) dt`. -/
theorem integral_sphereEval_smul_comp_inner {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 3 ≤ n) (hη : ‖η‖ = 1) (hp : p ∈ harmonicSubmodule (Fin n) ℝ l) {f : ℝ → F}
    (hfi : IntegrableOn (fun t ↦ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) • f t) (Ioo (-1) 1)) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sphereEval p x • f ⟪η, x⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      MvPolynomial.eval (fun i ↦ η i) p • polarConstant n •
        ∫ t in Ioo (-1 : ℝ) 1,
          (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) • (zonalPolynomial n l).eval t • f t := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by
    rw [finrank_euclideanSpace_fin]
  -- `f` is measurable on `(-1, 1)`, where the weight `(1 - t²)^{(n-3)/2}` is positive
  have hf : AEStronglyMeasurable f (volume.restrict (Ioo (-1) 1)) := by
    refine (((by fun_prop : Measurable fun t : ℝ ↦ ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))⁻¹)
      |>.aestronglyMeasurable).smul hfi.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hw : 0 < (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) :=
      Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _
    simp only [Pi.smul_apply', smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
  have hint' (q : MvPolynomial (Fin n) ℝ) :
      Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ sphereEval q x • f ⟪η, x⟫)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    ((integrable_comp_inner_uniformSphereMeasure_iff hd hη hf).2 (by rwa [hfin])).bdd_smul
      ‖sphereEval q‖ (sphereEval q).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (sphereEval q).norm_coe_le_norm x)
  -- the functional `q ↦ ∫ q(x) f(⟪η, x⟫) dσ(x)`
  let Λ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] F :=
    { toFun q :=
        ∫ x, sphereEval q x • f ⟪η, x⟫ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      map_add' q q' := by
        simp only [map_add, FunLike.coe_add, Pi.add_apply, add_smul]
        exact integral_add (hint' q) (hint' q')
      map_smul' c q := by
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply]
        exact integral_smul c _ }
  have hΛ : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup (Fin n) ℝ) η,
      ∀ q ∈ harmonicSubmodule (Fin n) ℝ l,
        Λ (linearSubst (k : Matrix (Fin n) (Fin n) ℝ) q) = Λ q :=
    fun k hk q _ ↦ integral_sphereEval_linearSubst_smul_comp_inner hk q f
  have key := apply_eq_eval_smul_apply_zonalHarmonic hn hη Λ hΛ hp
  simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at key
  rw [key]
  congr 1
  -- on the sphere, `Z_{l,η}(x) = ω_{n,l}(⟪η, x⟫)`
  have hZ (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      sphereEval (zonalHarmonic n l η) x • f ⟪η, x⟫ =
        (fun t ↦ (zonalPolynomial n l).eval t • f t) ⟪η, (x : EuclideanSpace ℝ (Fin n))⟫ := by
    simp only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [eval_zonalHarmonic (by omega) l η (by simp)]
  simp_rw [hZ]
  rw [integral_comp_inner_uniformSphereMeasure (f := fun t ↦ (zonalPolynomial n l).eval t • f t)
    hd hη (((zonalPolynomial n l).continuous.aestronglyMeasurable).smul hf),
    finrank_euclideanSpace_fin]

/-- **The Funk–Hecke formula for continuous functions.** For `n ≥ 3`, a unit vector `η`, a
harmonic homogeneous polynomial `p` of degree `l` and a continuous `f`,
`∫ p(x) f(⟪η, x⟫) dσ(x) = p(η) λ_l(f)` with
`λ_l(f) = c_n ∫_{-1}^{1} (1 - t²)^{(n-3)/2} ω_{n,l}(t) f(t) dt`. -/
theorem integral_sphereEval_smul_comp_inner_of_continuous {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hn : 3 ≤ n) (hη : ‖η‖ = 1) (hp : p ∈ harmonicSubmodule (Fin n) ℝ l)
    {f : ℝ → F} (hf : Continuous f) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sphereEval p x • f ⟪η, x⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      MvPolynomial.eval (fun i ↦ η i) p • polarConstant n •
        ∫ t in Ioo (-1 : ℝ) 1,
          (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) • (zonalPolynomial n l).eval t • f t := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  refine integral_sphereEval_smul_comp_inner hn hη hp ?_
  have h := (integrable_comp_inner_uniformSphereMeasure_iff hd hη hf.aestronglyMeasurable).1
    (hf.comp (continuous_const.inner continuous_id)).integrable_uniformSphereMeasure
  rwa [finrank_euclideanSpace_fin] at h

/-- **The reproducing property of the zonal polynomial.** For `n ≥ 3`, a harmonic homogeneous
polynomial `p` of degree `l` and a point `y` of the unit sphere,
`∫ p(x) ω_{n,l}(⟪x, y⟫) dσ(x) = p(y) / dim H_l` for the uniform law `σ` on the sphere. -/
theorem integral_sphereEval_mul_zonalPolynomial (hn : 3 ≤ n)
    (hp : p ∈ harmonicSubmodule (Fin n) ℝ l) (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sphereEval p x *
        (zonalPolynomial n l).eval ⟪(x : EuclideanSpace ℝ (Fin n)), y⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      sphereEval p y / Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ l) := by
  simp_rw [real_inner_comm (y : EuclideanSpace ℝ (Fin n))]
  have h := integral_sphereEval_smul_comp_inner_of_continuous hn (norm_eq_of_mem_sphere y) hp
    (zonalPolynomial n l).continuous
  simp only [smul_eq_mul] at h
  rw [h, sphereEval_apply, Algebra.algebraMap_self, div_eq_mul_inv (MvPolynomial.eval _ p)]
  congr 1
  have horth := integral_zonalPolynomial_mul_zonalPolynomial (by omega : 2 ≤ n) l l
  simp only [↓reduceIte, ← polarConstant_def, one_div] at horth
  rw [← horth]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  ring

end TauCeti
