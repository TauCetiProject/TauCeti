/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Minkowski
public import TauCeti.Geometry.Manifold.Lorentzian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius

/-!
# De Sitter space

Let `V` be a real inner product space of dimension `n + 1`. *De Sitter space* of dimension `n + 1`
is `ℝ × Sⁿ`, with `Sⁿ` the unit sphere of `V`, and the Lorentzian metric

`-dt² + cosh² t g_{Sⁿ}`,

the Robertson–Walker spacetime with scale factor `cosh` and round spherical fibre. It has signature
`(n, 1)` and is time oriented by `∂_t`. The map `(t, ω) ↦ (sinh t, cosh t • ω)` embeds it smoothly
and isometrically in Minkowski space `ℝ × V`, with image the hyperquadric `-s² + ‖x‖² = 1`.

## Main definitions

* `TauCeti.Manifold.deSitterMetric` and `TauCeti.Manifold.deSitterTimeOrientation`: de Sitter
  space and its time orientation `[∂_t]`.
* `TauCeti.Manifold.deSitterToMinkowski`: the embedding in Minkowski space.

## Main results

* `TauCeti.Manifold.minkowskiMetric_mfderiv_deSitterToMinkowski`: the embedding is isometric.
* `TauCeti.Manifold.isSmoothEmbedding_deSitterToMinkowski` and
  `TauCeti.Manifold.range_deSitterToMinkowski`: it is a smooth embedding onto the hyperquadric.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n + 1)] {k : ℕ∞ω}

variable (n k) in
/-- **De Sitter space**: the Lorentzian metric `-dt² + cosh² t g_{Sⁿ}` on `ℝ × Sⁿ`, with `Sⁿ` the
round unit sphere of the `(n + 1)`-dimensional space `V`. It has every class `C^k`. -/
def deSitterMetric : LorentzianMetric (𝓘(ℝ).prod (𝓡 n)) (ℝ × Metric.sphere (0 : V) 1) k :=
  robertsonWalkerMetric Real.cosh Real.contDiff_cosh (fun t ↦ (Real.cosh_pos t).ne')
    (sphereRoundMetric.ofLE le_top)

variable {V}

/-- The metric of de Sitter space is `-dt² + cosh² t g_{Sⁿ}`. -/
@[simp]
theorem deSitterMetric_apply (p : ℝ × Metric.sphere (0 : V) 1)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :
    deSitterMetric V n k p v w =
      -(NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
          NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1) +
        Real.cosh p.1 ^ 2 * sphereRoundMetric.inner p.2 (tangentSpaceProdEquiv p v).2
          (tangentSpaceProdEquiv p w).2 := by
  rw [deSitterMetric, robertsonWalkerMetric_apply, ContMDiffRiemannianMetric.ofLE_inner]

/-- De Sitter space `ℝ × Sⁿ` has signature `(n, 1)`. -/
@[simp]
theorem signature_deSitterMetric (p : ℝ × Metric.sphere (0 : V) 1) :
    (deSitterMetric V n k).val.signature p = (n, 1) := by
  rw [deSitterMetric, signature_robertsonWalkerMetric, finrank_euclideanSpace_fin]

variable (V n k) in
/-- The time orientation `[∂_t]` of de Sitter space. -/
def deSitterTimeOrientation : (deSitterMetric V n k).TimeOrientation :=
  robertsonWalkerTimeOrientation _ _ _

instance : Nonempty (deSitterMetric V n k).TimeOrientation :=
  ⟨deSitterTimeOrientation V n k⟩

/-- **Future-directed causal vectors of de Sitter space.** A tangent vector is future-directed
causal for `[∂_t]` exactly when it is causal and its time component is positive. -/
theorem isFutureCausal_deSitterTimeOrientation_iff {p : ℝ × Metric.sphere (0 : V) 1}
    {v : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p} :
    (deSitterTimeOrientation V n k).IsFutureCausal v ↔
      (deSitterMetric V n k p).toBilinForm.IsCausal v ∧
        0 < NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 :=
  isFutureCausal_robertsonWalkerTimeOrientation_iff _ _ _

/-! ### The hyperquadric -/

variable (V) in
/-- The map `(t, ω) ↦ (sinh t, cosh t • ω)` of de Sitter space to Minkowski space `ℝ × V`. -/
@[expose]
def deSitterToMinkowski (p : ℝ × Metric.sphere (0 : V) 1) : ℝ × V :=
  (Real.sinh p.1, Real.cosh p.1 • (p.2 : V))

/-- The map of de Sitter space to Minkowski space is of every class. -/
theorem contMDiff_deSitterToMinkowski :
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × V) k (deSitterToMinkowski V) :=
  (Real.contDiff_sinh.contMDiff.comp contMDiff_fst).prodMk_space
    ((Real.contDiff_cosh.contMDiff.comp contMDiff_fst).smul
      (contMDiff_coe_sphere.comp contMDiff_snd))

/-- The differential of `deSitterToMinkowski`. -/
theorem mvfderiv_deSitterToMinkowski (p : ℝ × Metric.sphere (0 : V) 1)
    (v : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :
    mvfderiv (𝓘(ℝ).prod (𝓡 n)) (deSitterToMinkowski V) p v =
      (Real.cosh p.1 * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1,
        (Real.sinh p.1 * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1) •
            (p.2 : V) +
          Real.cosh p.1 • mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : V) 1 → V) p.2
            (tangentSpaceProdEquiv p v).2) := by
  have key (r c : ℝ) : fderiv ℝ (fun y ↦ (Real.sinh y, Real.cosh y • (p.2 : V))) r c =
      (Real.cosh r * c, (Real.sinh r * c) • (p.2 : V)) := by
    have h : HasDerivAt (fun y ↦ (Real.sinh y, Real.cosh y • (p.2 : V)))
        (Real.cosh r, Real.sinh r • (p.2 : V)) r :=
      (Real.hasDerivAt_sinh r).prodMk ((Real.hasDerivAt_cosh r).smul_const (p.2 : V))
    rw [h.hasFDerivAt.fderiv]
    simp [smul_smul, mul_comm]
  have hS : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V)
      (fun q : Metric.sphere (0 : V) 1 ↦ Real.cosh p.1 • (q : V)) p.2 :=
    ((contDiff_const_smul (Real.cosh p.1)).contMDiff.comp
      (contMDiff_coe_sphere (m := 1))).mdifferentiable one_ne_zero p.2
  have hd := (contMDiff_deSitterToMinkowski (V := V) (n := n) (k := 1)).mdifferentiable
    one_ne_zero p
  rw [hd.mvfderiv_prod_eq_add_apply v, tangentSpaceProdEquiv_apply]
  refine (congrArg₂ (· + ·) ((mvfderiv_eq_fderiv_apply _ _ _).trans (key _ _))
    ((mdifferentiableAt_const.mvfderiv_prodMk_apply hS _).trans (congrArg₂ Prod.mk
      (DFunLike.congr_fun (mvfderiv_const (Real.sinh p.1)) _)
      (DFunLike.congr_fun (mvfderiv_const_smul_coe_sphere (Real.cosh p.1) p.2) _)))).trans ?_
  exact Prod.ext (add_zero _) rfl

variable [FiniteDimensional ℝ V]

/-- **De Sitter space is isometrically immersed in Minkowski space**: `deSitterToMinkowski` pulls
the Minkowski metric back to the metric of de Sitter space. -/
theorem minkowskiMetric_mfderiv_deSitterToMinkowski (p : ℝ × Metric.sphere (0 : V) 1)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :
    minkowskiMetric V k (deSitterToMinkowski V p)
        (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × V) (deSitterToMinkowski V) p v)
        (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × V) (deSitterToMinkowski V) p w) =
      deSitterMetric V n k p v w := by
  have hω : ⟪(p.2 : V), p.2⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have ht (u : TangentSpace (𝓡 n) p.2) := inner_coe_mvfderiv_subtypeVal_sphere p.2 u
  have ht' (u : TangentSpace (𝓡 n) p.2) := (real_inner_comm _ _).trans (ht u)
  refine (minkowskiMetric_apply _ _ _).trans ?_
  refine (congrArg₂ (fun a b : ℝ × V ↦ minkowskiForm V a b) (mvfderiv_deSitterToMinkowski p v)
    (mvfderiv_deSitterToMinkowski p w)).trans ?_
  rw [minkowskiForm_apply, deSitterMetric_apply, sphereRoundMetric_inner]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hω, ht,
    ht']
  linear_combination -(NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
    NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1) * Real.cosh_sq p.1

/-- **De Sitter space is embedded in Minkowski space**: `deSitterToMinkowski` is a smooth
embedding. -/
theorem isSmoothEmbedding_deSitterToMinkowski :
    Manifold.IsSmoothEmbedding (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × V) ∞ (deSitterToMinkowski V) where
  isImmersion := by
    refine contMDiff_deSitterToMinkowski.isImmersion_of_injective_mfderiv (by simp) fun p ↦ ?_
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    refine (deSitterMetric V n ∞).val.nondegenerate p |>.1 v fun w ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, LorentzianMetric.val_apply,
      ← minkowskiMetric_mfderiv_deSitterToMinkowski, hv, map_zero, zero_apply]
  isEmbedding := by
    -- `(s, x) ↦ (arsinh s, x / √(1 + s²))` is a continuous left inverse.
    have hg : Continuous fun q : ℝ × V ↦ (Real.arsinh q.1, (√(1 + q.1 ^ 2))⁻¹ • q.2) :=
      (Real.continuous_arsinh.comp continuous_fst).prodMk
        ((((continuous_const.add (continuous_fst.pow 2)).sqrt).inv₀ fun q ↦
          (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + q.1 ^ 2)).ne').smul continuous_snd)
    refine .of_comp (contMDiff_deSitterToMinkowski (n := n) (k := 0)).continuous hg ?_
    convert Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.subtypeVal
      (p := (· ∈ Metric.sphere (0 : V) 1))) using 1
    funext p
    refine Prod.ext (Real.arsinh_sinh p.1) ?_
    simp [deSitterToMinkowski, ← Real.cosh_sq', smul_smul,
      inv_mul_cancel₀ (Real.cosh_pos p.1).ne', Real.sqrt_sq (Real.cosh_pos p.1).le]

omit [Fact (Module.finrank ℝ V = n + 1)] [FiniteDimensional ℝ V] in
/-- **The image of de Sitter space** in Minkowski space is the hyperquadric `-s² + ‖x‖² = 1`. -/
theorem range_deSitterToMinkowski :
    range (deSitterToMinkowski V) = {q : ℝ × V | -q.1 ^ 2 + ‖q.2‖ ^ 2 = 1} := by
  ext ⟨s, x⟩
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp
    simp only [mem_ofPred_eq, deSitterToMinkowski, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, sq_abs, Real.cosh_sq]
    ring
  · intro h
    have hx : ‖x‖ = √(1 + s ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg x)]
      congr 1
      have h' : -s ^ 2 + ‖x‖ ^ 2 = 1 := h
      linear_combination h'
    have hx0 : ‖x‖ ≠ 0 := hx ▸ (Real.sqrt_pos.mpr (by positivity)).ne'
    refine ⟨(Real.arsinh s, ⟨‖x‖⁻¹ • x, ?_⟩), Prod.ext (Real.sinh_arsinh s) ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
    · simp only [deSitterToMinkowski, Real.cosh_arsinh, ← hx, smul_smul, mul_inv_cancel₀ hx0,
        one_smul]

end TauCeti.Manifold
