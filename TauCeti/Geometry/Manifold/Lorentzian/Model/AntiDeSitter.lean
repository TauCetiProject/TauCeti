/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Static
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace

/-!
# Anti-de Sitter space

Let `E` be a real inner product space of dimension `n ≥ 0`. The upper sheet of the hyperboloid
`{s² = 1 + ‖x‖²}` in Minkowski space `ℝ × E` is the graph of `x ↦ √(1 + ‖x‖²)`, and the metric
induced on it, read on `E`, is

`h_x(v, w) = ⟪v, w⟫ - ⟪x, v⟫ ⟪x, w⟫ / (1 + ‖x‖²)`,

the metric of hyperbolic space. *Anti-de Sitter space* of dimension `n + 1`, with time coordinate
running over all of `ℝ`, is the static spacetime `ℝ × E` with this spatial metric and lapse
`√(1 + ‖x‖²)`: its metric is `-(1 + ‖x‖²) dt² + h`. In these coordinates it is smooth everywhere,
including at `x = 0`. In polar coordinates `x = sinh r • ω`, with `ω` in the unit sphere, it is

`-cosh² r dt² + dr² + sinh² r g_{S^{n-1}}`.

The map `(t, x) ↦ (√(1 + ‖x‖²) cos t, √(1 + ‖x‖²) sin t, x)` pulls the form `-du² - dw² + dx²` of
`ℝ × ℝ × E` back to the metric of anti-de Sitter space, and takes values in the quadric
`-u² - w² + ‖x‖² = -1`. It has period `2π` in `t`, so the quadric has closed timelike curves; the
time coordinate `t` on `ℝ × E` unrolls them.

## Main definitions

* `TauCeti.Manifold.hyperboloidGraphMetric`: the hyperbolic metric on `E` read on the graph.
* `TauCeti.Manifold.antiDeSitterMetric` and `TauCeti.Manifold.antiDeSitterTimeOrientation`:
  anti-de Sitter space, with the time orientation `[∂_t]`.
* `TauCeti.Manifold.antiDeSitterToQuadric`: the map to the quadric.

## Main results

* `TauCeti.Manifold.antiDeSitterMetric_apply_mfderiv_polar`: the metric in polar coordinates.
* `TauCeti.Manifold.antiDeSitterToQuadric_mem` and
  `TauCeti.Manifold.antiDeSitterMetric_eq_antiDeSitterToQuadric`: the metric is induced from the
  quadric.
* `TauCeti.Manifold.signature_antiDeSitterMetric`: the signature is `(n, 1)`.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The spatial metric and the lapse -/

variable {E} in
omit [InnerProductSpace ℝ E] in
private theorem one_add_norm_sq_pos (x : E) : 0 < 1 + ‖x‖ ^ 2 := by positivity

-- Cache the canonical operator norm on bilinear forms, to keep instance search within its limit.
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The coefficients of the hyperbolic metric on the graph of `x ↦ √(1 + ‖x‖²)`. -/
private def hyperboloidGraphForm (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let b : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  b - (1 + ‖x‖ ^ 2)⁻¹ • (b x).smulRight (b x)

variable {E} in
private theorem hyperboloidGraphForm_apply (x v w : E) :
    hyperboloidGraphForm E x v w = ⟪v, w⟫_ℝ - ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ / (1 + ‖x‖ ^ 2) := by
  -- `innerSL ℝ`, read as a bilinear map, evaluates to the inner product.
  have h (a c : E) : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) a c = ⟪a, c⟫_ℝ := rfl
  simp only [hyperboloidGraphForm, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    h, smul_eq_mul]
  ring

variable {E} in
private theorem hyperboloidGraphForm_comm (x v w : E) :
    hyperboloidGraphForm E x v w = hyperboloidGraphForm E x w v := by
  rw [hyperboloidGraphForm_apply, hyperboloidGraphForm_apply, real_inner_comm, mul_comm ⟪x, v⟫_ℝ]

private theorem contDiff_hyperboloidGraphForm (k : ℕ∞ω) :
    ContDiff ℝ k (hyperboloidGraphForm E) := by
  have h1 : ContDiff ℝ k fun x : E ↦ (1 + ‖x‖ ^ 2)⁻¹ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun x ↦ (one_add_norm_sq_pos x).ne'
  have h2 : ContDiff ℝ k fun x : E ↦
      ((innerSL ℝ x).smulRight (innerSL ℝ x) : E →L[ℝ] E →L[ℝ] ℝ) :=
    (innerSL ℝ).contDiff.smulRight (innerSL ℝ).contDiff
  exact contDiff_const.sub (h1.smul h2)

variable {E} in
private theorem hyperboloidGraphForm_self_pos (x : E) {v : E} (hv : v ≠ 0) :
    0 < hyperboloidGraphForm E x v v := by
  have h1 := real_inner_mul_inner_self_le x v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h2 : 0 < ‖v‖ ^ 2 := by positivity
  rw [hyperboloidGraphForm_apply, real_inner_self_eq_norm_sq, sub_pos,
    div_lt_iff₀ (one_add_norm_sq_pos x)]
  nlinarith

variable [FiniteDimensional ℝ E]

/-- The **hyperbolic metric on the graph of the hyperboloid**: the Riemannian metric on `E`
pairing `v` and `w` at `x` to `⟪v, w⟫ - ⟪x, v⟫ ⟪x, w⟫ / (1 + ‖x‖²)`. It is induced from the
Minkowski metric by `x ↦ (√(1 + ‖x‖²), x)`, see `hyperboloidGraphMetric_inner_eq`. -/
def hyperboloidGraphMetric (k : ℕ∞ω := ∞) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) k E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  let b : BilinearSection 𝓘(ℝ, E) E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) ℝ k :=
    ⟨hyperboloidGraphForm E,
      contMDiff_section_model_space_iff.mpr (contDiff_hyperboloidGraphForm E k)⟩
  .ofPositiveDefiniteSection b ((mem_positiveDefiniteBilinearSections b).mpr
    ⟨(mem_symmetricBilinearSections b).mpr hyperboloidGraphForm_comm,
      fun x _ hv ↦ hyperboloidGraphForm_self_pos x hv⟩)

variable {E} {k : ℕ∞ω}

/-- The hyperbolic metric on the graph, in coordinates. -/
@[simp]
theorem hyperboloidGraphMetric_inner (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (hyperboloidGraphMetric E k).inner x v w =
      ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ -
        ⟪x, NormedSpace.fromTangentSpace x v⟫_ℝ * ⟪x, NormedSpace.fromTangentSpace x w⟫_ℝ /
          (1 + ‖x‖ ^ 2) :=
  (ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x v w).trans
    (hyperboloidGraphForm_apply x v w)

omit [FiniteDimensional ℝ E] in
private theorem contDiff_sqrt_one_add_norm_sq (k : ℕ∞ω) :
    ContDiff ℝ k (fun x : E ↦ √(1 + ‖x‖ ^ 2)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x ↦ (one_add_norm_sq_pos x).ne'

omit [FiniteDimensional ℝ E] in
private theorem fderiv_sqrt_one_add_norm_sq (x v : E) :
    fderiv ℝ (fun x : E ↦ √(1 + ‖x‖ ^ 2)) x v = ⟪x, v⟫_ℝ / √(1 + ‖x‖ ^ 2) := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).sqrt
    (one_add_norm_sq_pos x).ne'
  rw [h.fderiv]
  simp
  ring

omit [FiniteDimensional ℝ E] in
/-- The differential of the lapse `√(1 + ‖x‖²)` is `v ↦ ⟪x, v⟫ / √(1 + ‖x‖²)`. -/
private theorem mvfderiv_sqrt_one_add_norm_sq (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun x : E ↦ √(1 + ‖x‖ ^ 2)) x v =
      ⟪x, NormedSpace.fromTangentSpace x v⟫_ℝ / √(1 + ‖x‖ ^ 2) :=
  (mvfderiv_eq_fderiv_apply _ x v).trans (fderiv_sqrt_one_add_norm_sq x v)

/-- **The hyperboloid.** The metric `hyperboloidGraphMetric` is induced from the Minkowski form
`-ds² + dx²` by the graph `x ↦ (√(1 + ‖x‖²), x)` of the upper hyperboloid. -/
theorem hyperboloidGraphMetric_inner_eq (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (hyperboloidGraphMetric E k).inner x v w =
      -(mvfderiv 𝓘(ℝ, E) (fun x : E ↦ √(1 + ‖x‖ ^ 2)) x v *
          mvfderiv 𝓘(ℝ, E) (fun x : E ↦ √(1 + ‖x‖ ^ 2)) x w) +
        ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ := by
  rw [hyperboloidGraphMetric_inner, mvfderiv_sqrt_one_add_norm_sq,
    mvfderiv_sqrt_one_add_norm_sq, div_mul_div_comm,
    Real.mul_self_sqrt (one_add_norm_sq_pos x).le]
  ring

/-! ### Anti-de Sitter space -/

variable (E k) in
/-- **Anti-de Sitter space**: the static Lorentzian metric `-(1 + ‖x‖²) dt² + h` on `ℝ × E`, with
`h` the hyperbolic metric `hyperboloidGraphMetric`. For `dim E = n` it has dimension `n + 1`. In
polar coordinates it is `-cosh² r dt² + dr² + sinh² r g_{S^{n-1}}`, see
`antiDeSitterMetric_apply_mfderiv_polar`. -/
def antiDeSitterMetric : LorentzianMetric (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℝ × E) k :=
  staticMetric (fun x : E ↦ √(1 + ‖x‖ ^ 2)) (contDiff_sqrt_one_add_norm_sq k).contMDiff
    (fun x ↦ (Real.sqrt_pos.mpr (one_add_norm_sq_pos x)).ne') (hyperboloidGraphMetric E k)

/-- The metric of anti-de Sitter space is `-(1 + ‖x‖²) dt² + h`. -/
@[simp]
theorem antiDeSitterMetric_apply (p : ℝ × E) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    antiDeSitterMetric E k p v w =
      -((1 + ‖p.2‖ ^ 2) * (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
          NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1)) +
        (hyperboloidGraphMetric E k).inner p.2 (tangentSpaceProdEquiv p v).2
          (tangentSpaceProdEquiv p w).2 := by
  rw [antiDeSitterMetric, staticMetric_apply, Real.sq_sqrt (one_add_norm_sq_pos p.2).le]

/-- Anti-de Sitter space of dimension `n + 1` has signature `(n, 1)`. -/
@[simp]
theorem signature_antiDeSitterMetric (p : ℝ × E) :
    (antiDeSitterMetric E k).val.signature p = (Module.finrank ℝ E, 1) := by
  rw [antiDeSitterMetric, signature_staticMetric]

variable (E k) in
/-- The time orientation `[∂_t]` of anti-de Sitter space. -/
def antiDeSitterTimeOrientation : (antiDeSitterMetric E k).TimeOrientation :=
  staticTimeOrientation _ _ _

instance : Nonempty (antiDeSitterMetric E k).TimeOrientation :=
  ⟨antiDeSitterTimeOrientation E k⟩

/-- **Future-directed causal vectors of anti-de Sitter space.** A tangent vector is future-directed
causal for `[∂_t]` exactly when it is causal and its time component is positive. -/
theorem isFutureCausal_antiDeSitterTimeOrientation_iff {p : ℝ × E}
    {v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p} :
    (antiDeSitterTimeOrientation E k).IsFutureCausal v ↔
      (antiDeSitterMetric E k p).toBilinForm.IsCausal v ∧
        0 < NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 :=
  isFutureCausal_staticTimeOrientation_iff _ _ _

/-! ### Polar coordinates -/

section Polar

variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_polar :
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, E) 1
      (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) :=
  (Real.contDiff_sinh.contMDiff.comp contMDiff_fst).smul
    ((contMDiff_coe_sphere (m := 1)).comp contMDiff_snd)

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_polar (q : ℝ × Metric.sphere (0 : E) 1)
    (v : TangentSpace (𝓘(ℝ).prod (𝓡 n)) q) :
    mvfderiv (𝓘(ℝ).prod (𝓡 n))
        (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) q v =
      (Real.cosh q.1 * NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q v).1) •
          (q.2 : E) +
        Real.sinh q.1 • mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) q.2
          (tangentSpaceProdEquiv q v).2 := by
  rw [((contMDiff_polar (n := n)).mdifferentiable one_ne_zero q).mvfderiv_prod_eq_add_apply v,
    tangentSpaceProdEquiv_apply]
  have key (r c : ℝ) : fderiv ℝ (fun y ↦ Real.sinh y • (q.2 : E)) r c =
      (Real.cosh r * c) • (q.2 : E) := by
    rw [((Real.hasDerivAt_sinh r).smul_const (q.2 : E)).hasFDerivAt.fderiv]
    simp [smul_smul, mul_comm]
  exact congrArg₂ (· + ·) ((mvfderiv_eq_fderiv_apply _ _ _).trans (key _ _))
    (DFunLike.congr_fun (mvfderiv_const_smul_coe_sphere (Real.sinh q.1) q.2) _)

/-- **The hyperbolic metric in polar coordinates.** The map `(r, ω) ↦ sinh r • ω` pulls the
hyperbolic metric on `E` back to `dr² + sinh² r g_{S^{n-1}}`. -/
theorem hyperboloidGraphMetric_inner_mfderiv_polar (q : ℝ × Metric.sphere (0 : E) 1)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓡 n)) q) :
    (hyperboloidGraphMetric E k).inner (Real.sinh q.1 • (q.2 : E))
        (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, E)
          (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) q v)
        (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, E)
          (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) q w) =
      NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q v).1 *
          NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q w).1 +
        Real.sinh q.1 ^ 2 * sphereRoundMetric.inner q.2 (tangentSpaceProdEquiv q v).2
          (tangentSpaceProdEquiv q w).2 := by
  have hω : ⟪(q.2 : E), q.2⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have ht (u : TangentSpace (𝓡 n) q.2) := inner_coe_mvfderiv_subtypeVal_sphere q.2 u
  have hnorm : 1 + ‖Real.sinh q.1 • (q.2 : E)‖ ^ 2 = Real.cosh q.1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, hω,
      Real.cosh_sq]
    ring
  -- The differential of the polar map, read in `E`.
  have hd (u : TangentSpace (𝓘(ℝ).prod (𝓡 n)) q) :=
    (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply
      (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) q u).symm.trans
        (mvfderiv_polar q u)
  rw [hyperboloidGraphMetric_inner, hd, hd, hnorm, sphereRoundMetric_inner]
  have ht' (u : TangentSpace (𝓡 n) q.2) := (real_inner_comm _ _).trans (ht u)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hω, ht,
    ht']
  field_simp [(Real.cosh_pos q.1).ne']
  linear_combination (Real.cosh q.1 ^ 2 *
    NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q v).1 *
      NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q w).1) * Real.cosh_sq q.1

/-- **Anti-de Sitter space in polar coordinates.** The map `(t, (r, ω)) ↦ (t, sinh r • ω)` pulls
the metric of anti-de Sitter space back to `-cosh² r dt² + dr² + sinh² r g_{S^{n-1}}`. -/
theorem antiDeSitterMetric_apply_mfderiv_polar (p : ℝ × ℝ × Metric.sphere (0 : E) 1)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) p) :
    letI Φ := Prod.map (id : ℝ → ℝ)
      fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)
    antiDeSitterMetric E k (Φ p)
        (mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) (𝓘(ℝ).prod 𝓘(ℝ, E)) Φ p v)
        (mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) (𝓘(ℝ).prod 𝓘(ℝ, E)) Φ p w) =
      -(Real.cosh p.2.1 ^ 2 *
          (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
            NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1)) +
        (NormedSpace.fromTangentSpace p.2.1
              (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p v).2).1 *
            NormedSpace.fromTangentSpace p.2.1
              (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p w).2).1 +
          Real.sinh p.2.1 ^ 2 * sphereRoundMetric.inner p.2.2
            (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p v).2).2
            (tangentSpaceProdEquiv p.2 (tangentSpaceProdEquiv p w).2).2) := by
  have hnorm : 1 + ‖Real.sinh p.2.1 • (p.2.2 : E)‖ ^ 2 = Real.cosh p.2.1 ^ 2 := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs, Real.cosh_sq]
    ring
  have hP := (contMDiff_polar (n := n)).mdifferentiable one_ne_zero p.2
  -- The differential of the product map acts componentwise.
  have hd (u : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) p) :
      tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ, E)) (p.1, Real.sinh p.2.1 • (p.2.2 : E))
          (mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) (𝓘(ℝ).prod 𝓘(ℝ, E)) (Prod.map (id : ℝ → ℝ)
            fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) p u) =
        ((tangentSpaceProdEquiv p u).1, mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, E)
          (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) p.2
            (tangentSpaceProdEquiv p u).2) := by
    have h := mfderiv_prodMap_apply (mdifferentiableAt_id (I := 𝓘(ℝ))) hP
      (tangentSpaceProdEquiv p u)
    rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_id] at h
    exact (congrArg _ h).trans (ContinuousLinearEquiv.apply_symm_apply _ _)
  rw [← hyperboloidGraphMetric_inner_mfderiv_polar (k := k), ← hnorm]
  refine (antiDeSitterMetric_apply _ _ _).trans ?_
  exact congrArg₂ (fun a b : TangentSpace 𝓘(ℝ) p.1 ×
      TangentSpace 𝓘(ℝ, E) (Real.sinh p.2.1 • (p.2.2 : E)) ↦
    -((1 + ‖Real.sinh p.2.1 • (p.2.2 : E)‖ ^ 2) * (NormedSpace.fromTangentSpace p.1 a.1 *
      NormedSpace.fromTangentSpace p.1 b.1)) +
        (hyperboloidGraphMetric E k).inner (Real.sinh p.2.1 • (p.2.2 : E)) a.2 b.2) (hd v) (hd w)

end Polar

/-! ### The quadric -/

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
variable (E) in
/-- The map `(t, x) ↦ (√(1 + ‖x‖²) cos t, √(1 + ‖x‖²) sin t, x)` of anti-de Sitter space to the
quadric `-u² - w² + ‖x‖² = -1` of `ℝ × ℝ × E`. -/
@[expose]
def antiDeSitterToQuadric (p : ℝ × E) : ℝ × ℝ × E :=
  (√(1 + ‖p.2‖ ^ 2) * Real.cos p.1, √(1 + ‖p.2‖ ^ 2) * Real.sin p.1, p.2)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- The map `antiDeSitterToQuadric` takes values in the quadric `-u² - w² + ‖x‖² = -1`. -/
theorem antiDeSitterToQuadric_mem (p : ℝ × E) :
    -(antiDeSitterToQuadric E p).1 ^ 2 - (antiDeSitterToQuadric E p).2.1 ^ 2 +
      ‖(antiDeSitterToQuadric E p).2.2‖ ^ 2 = -1 := by
  have h := Real.sq_sqrt (one_add_norm_sq_pos p.2).le
  simp only [antiDeSitterToQuadric, mul_pow]
  linear_combination (-1 : ℝ) * h - √(1 + ‖p.2‖ ^ 2) ^ 2 * Real.sin_sq_add_cos_sq p.1

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_lapse_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {φ' : ℝ} {p : ℝ × E}
    (hφ' : HasDerivAt φ φ' p.1) (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (fun q : ℝ × E ↦ √(1 + ‖q.2‖ ^ 2) * φ q.1) p v =
      √(1 + ‖p.2‖ ^ 2) * φ' * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 +
        ⟪p.2, NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2⟫_ℝ /
          √(1 + ‖p.2‖ ^ 2) * φ p.1 := by
  have hd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (fun q : ℝ × E ↦ √(1 + ‖q.2‖ ^ 2) * φ q.1) p :=
    (((contDiff_sqrt_one_add_norm_sq 1).contMDiff.comp contMDiff_snd).mul
      (hφ.contMDiff.comp contMDiff_fst)).mdifferentiable one_ne_zero p
  have h1 (c : ℝ) : fderiv ℝ (fun y ↦ √(1 + ‖p.2‖ ^ 2) * φ y) p.1 c =
      √(1 + ‖p.2‖ ^ 2) * φ' * c := by
    rw [(hφ'.const_mul (√(1 + ‖p.2‖ ^ 2))).hasFDerivAt.fderiv]
    simp [mul_comm]
  have h2 (c : E) : fderiv ℝ (fun y : E ↦ √(1 + ‖y‖ ^ 2) * φ p.1) p.2 c =
      ⟪p.2, c⟫_ℝ / √(1 + ‖p.2‖ ^ 2) * φ p.1 := by
    rw [fderiv_mul_const ((contDiff_sqrt_one_add_norm_sq 1).differentiable one_ne_zero p.2),
      smul_apply, fderiv_sqrt_one_add_norm_sq, smul_eq_mul, mul_comm]
  rw [hd.mvfderiv_prod_eq_add_apply v, tangentSpaceProdEquiv_apply]
  exact congrArg₂ (· + ·) ((mvfderiv_eq_fderiv_apply _ _ _).trans (h1 _))
    ((mvfderiv_eq_fderiv_apply _ _ _).trans (h2 _))

/-- **Anti-de Sitter space is induced from the quadric**: the map `antiDeSitterToQuadric` pulls
the form `-du² - dw² + dx²` on `ℝ × ℝ × E` back to the metric of anti-de Sitter space. -/
theorem antiDeSitterMetric_eq_antiDeSitterToQuadric (p : ℝ × E)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    letI D := mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (antiDeSitterToQuadric E) p
    antiDeSitterMetric E k p v w =
      -((D v).1 * (D w).1) - (D v).2.1 * (D w).2.1 + ⟪(D v).2.2, (D w).2.2⟫_ℝ := by
  have hc1 := (contDiff_sqrt_one_add_norm_sq (E := E) 1).contMDiff.comp
    (contMDiff_snd (I := 𝓘(ℝ)) (M := ℝ) (J := 𝓘(ℝ, E)))
  have hU := (hc1.mul (Real.contDiff_cos.contMDiff.comp contMDiff_fst)).mdifferentiable
    one_ne_zero p
  have hW := (hc1.mul (Real.contDiff_sin.contMDiff.comp contMDiff_fst)).mdifferentiable
    one_ne_zero p
  have hD (u : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
      mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (antiDeSitterToQuadric E) p u =
        (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (fun q : ℝ × E ↦ √(1 + ‖q.2‖ ^ 2) * Real.cos q.1) p u,
          mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (fun q : ℝ × E ↦ √(1 + ‖q.2‖ ^ 2) * Real.sin q.1) p u,
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2) := by
    refine (hU.mvfderiv_prodMk_apply (hW.prodMk_space mdifferentiableAt_snd) u).trans ?_
    refine congrArg (Prod.mk _) ((hW.mvfderiv_prodMk_apply mdifferentiableAt_snd u).trans ?_)
    exact congrArg (Prod.mk _) (congrArg (NormedSpace.fromTangentSpace p.2)
      ((mfderiv_snd_apply p u).trans (congrArg Prod.snd (tangentSpaceProdEquiv_apply p u)).symm))
  have hL := Real.mul_self_sqrt (one_add_norm_sq_pos p.2).le
  have hL0 := (Real.sqrt_pos.mpr (one_add_norm_sq_pos p.2)).ne'
  simp only [hD, mvfderiv_lapse_mul Real.contDiff_cos (Real.hasDerivAt_cos _),
    mvfderiv_lapse_mul Real.contDiff_sin (Real.hasDerivAt_sin _), antiDeSitterMetric_apply,
    hyperboloidGraphMetric_inner]
  generalize √(1 + ‖p.2‖ ^ 2) = L at hL hL0 ⊢
  rw [← hL]
  field_simp
  linear_combination (L ^ 4 * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
    NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1 +
      ⟪p.2, NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2⟫_ℝ *
        ⟪p.2, NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2⟫_ℝ) *
          Real.sin_sq_add_cos_sq p.1

end TauCeti.Manifold
