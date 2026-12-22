/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Static
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Hyperboloid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Anti-de Sitter space

Let `E` be a real inner product space of dimension `n ≥ 0`, and let `h` be the hyperbolic metric
`TauCeti.Manifold.hyperboloidGraphMetric` on `E`,

`h_x(v, w) = ⟪v, w⟫ - ⟪x, v⟫ ⟪x, w⟫ / (1 + ‖x‖²)`,

induced from Minkowski space `ℝ × E` on the graph of `x ↦ √(1 + ‖x‖²)`, the upper sheet of the
hyperboloid. *Anti-de Sitter space* of dimension `n + 1`, with time coordinate running over all of
`ℝ`, is the static spacetime `ℝ × E` with spatial metric `h` and lapse `√(1 + ‖x‖²)`: its metric is
`-(1 + ‖x‖²) dt² + h`. In these coordinates it is smooth everywhere, including at `x = 0`. In polar
coordinates `x = sinh r • ω`, with `ω` in the unit sphere, it is

`-cosh² r dt² + dr² + sinh² r g_{S^{n-1}}`.

The map `(t, x) ↦ (√(1 + ‖x‖²) cos t, √(1 + ‖x‖²) sin t, x)` pulls the form `-du² - dw² + dx²` of
`ℝ × ℝ × E` back to the metric of anti-de Sitter space, and takes values in the quadric
`-u² - w² + ‖x‖² = -1`. It has period `2π` in `t`, so the quadric has closed timelike curves; the
time coordinate `t` on `ℝ × E` unrolls them.

## Main definitions

* `TauCeti.Manifold.antiDeSitterMetric` and `TauCeti.Manifold.antiDeSitterTimeOrientation`:
  anti-de Sitter space, with the time orientation `[∂_t]`.
* `TauCeti.Manifold.antiDeSitterQuadric`: the quadric `-u² - w² + ‖x‖² = -1` in `ℝ × ℝ × E`.
* `TauCeti.Manifold.antiDeSitterToQuadric`: the map to the quadric.

## Main results

* `TauCeti.Manifold.antiDeSitterMetric_eq` and `TauCeti.Manifold.antiDeSitterTimeOrientation_eq`:
  anti-de Sitter space is a static spacetime.
* `TauCeti.Manifold.isFutureCausal_antiDeSitterTimeOrientation_iff` and
  `TauCeti.Manifold.isFutureTimelike_antiDeSitterTimeOrientation_iff`: the future-directed vectors.
* `TauCeti.Manifold.antiDeSitterMetric_apply_mfderiv_polar`: the metric in polar coordinates.
* `TauCeti.Manifold.antiDeSitterToQuadric_mem` and
  `TauCeti.Manifold.antiDeSitterMetric_apply_eq_mvfderiv_antiDeSitterToQuadric`: the metric is
  induced from the quadric.
* `TauCeti.Manifold.signature_antiDeSitterMetric`: the signature is `(n, 1)`.

## References

* S. W. Hawking, G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University
  Press (1973), Section 5.2 (anti-de Sitter space).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω}

/-! ### Anti-de Sitter space -/

variable (E k) in
/-- **Anti-de Sitter space**: the static Lorentzian metric `-(1 + ‖x‖²) dt² + h` on `ℝ × E`, with
`h` the hyperbolic metric `hyperboloidGraphMetric`. For `dim E = n` it has dimension `n + 1`. In
polar coordinates it is `-cosh² r dt² + dr² + sinh² r g_{S^{n-1}}`, see
`antiDeSitterMetric_apply_mfderiv_polar`. -/
@[expose]
def antiDeSitterMetric : LorentzianMetric (𝓘(ℝ).prod 𝓘(ℝ, E)) (ℝ × E) k :=
  staticMetric (fun x : E ↦ √(1 + ‖x‖ ^ 2)) (by exact (contDiff_sqrt_add_norm_sq one_pos).contMDiff)
    (fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne') (hyperboloidGraphMetric E k)

/-- Anti-de Sitter space is the static spacetime with lapse `√(1 + ‖x‖²)` and spatial metric
the hyperbolic metric `hyperboloidGraphMetric`. -/
theorem antiDeSitterMetric_eq :
    antiDeSitterMetric E k =
      staticMetric (fun x : E ↦ √(1 + ‖x‖ ^ 2))
        (by exact (contDiff_sqrt_add_norm_sq one_pos).contMDiff)
        (fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne') (hyperboloidGraphMetric E k) :=
  (rfl)

/-- The metric of anti-de Sitter space is `-(1 + ‖x‖²) dt² + h`. -/
@[simp]
theorem antiDeSitterMetric_apply (p : ℝ × E) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    antiDeSitterMetric E k p v w =
      -((1 + ‖p.2‖ ^ 2) * (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
          NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1)) +
        (hyperboloidGraphMetric E k).inner p.2 (tangentSpaceProdEquiv p v).2
          (tangentSpaceProdEquiv p w).2 := by
  rw [antiDeSitterMetric_eq, staticMetric_apply, Real.sq_sqrt (by positivity)]

/-- Anti-de Sitter space of dimension `n + 1` has signature `(n, 1)`. -/
@[simp]
theorem signature_antiDeSitterMetric (p : ℝ × E) :
    (antiDeSitterMetric E k).val.signature p = (Module.finrank ℝ E, 1) := by
  rw [antiDeSitterMetric_eq, signature_staticMetric]

variable (E k) in
/-- The time orientation `[∂_t]` of anti-de Sitter space. -/
def antiDeSitterTimeOrientation : (antiDeSitterMetric E k).TimeOrientation :=
  staticTimeOrientation _ _ _

/-- The time orientation `[∂_t]` of anti-de Sitter space is that of the static spacetime. -/
theorem antiDeSitterTimeOrientation_eq :
    antiDeSitterTimeOrientation E k =
      staticTimeOrientation (L := fun x : E ↦ √(1 + ‖x‖ ^ 2)) _ _ (hyperboloidGraphMetric E k) :=
  (rfl)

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

/-- **Future-directed timelike vectors of anti-de Sitter space.** A tangent vector is
future-directed timelike for `[∂_t]` exactly when it is timelike and its time component is
positive. -/
theorem isFutureTimelike_antiDeSitterTimeOrientation_iff {p : ℝ × E}
    {v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p} :
    (antiDeSitterTimeOrientation E k).IsFutureTimelike v ↔
      (antiDeSitterMetric E k p).toBilinForm.IsTimelike v ∧
        0 < NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 :=
  isFutureTimelike_staticTimeOrientation_iff _ _ _

/-! ### Polar coordinates -/

section Polar

variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- **Anti-de Sitter space in polar coordinates.** The map `(t, (r, ω)) ↦ (t, sinh r • ω)` pulls
the metric of anti-de Sitter space back to `-cosh² r dt² + dr² + sinh² r g_{S^n}`, where
`dim E = n + 1` and `g_{S^n}` is the round metric of the unit sphere of `E`. -/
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
  set P := fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)
  have hP := (contMDiff_sinh_smul_coe_sphere (n := n) (m := 1)).mdifferentiable one_ne_zero p.2
  -- The differential of the product map acts componentwise.
  have hd (u : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) p) :
      tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ, E)) (Prod.map id P p)
          (mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) (𝓘(ℝ).prod 𝓘(ℝ, E)) (Prod.map id P) p u) =
        ((tangentSpaceProdEquiv p u).1,
          mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, E) P p.2 (tangentSpaceProdEquiv p u).2) := by
    have h := mfderiv_prodMap_apply (mdifferentiableAt_id (I := 𝓘(ℝ))) hP
      (tangentSpaceProdEquiv p u)
    rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_id] at h
    exact (congrArg _ h).trans (ContinuousLinearEquiv.apply_symm_apply _ _)
  simp only [antiDeSitterMetric_apply, hd, Prod.map_fst, Prod.map_snd, id_eq, P,
    one_add_norm_sinh_smul_coe_sphere_sq, hyperboloidGraphMetric_inner_mfderiv_polar]

end Polar

/-! ### The quadric -/

variable (E) in
/-- The quadric `-u² - w² + ‖x‖² = -1` in `ℝ × ℝ × E`. -/
def antiDeSitterQuadric : Set (ℝ × ℝ × E) :=
  {q | -q.1 ^ 2 - q.2.1 ^ 2 + ‖q.2.2‖ ^ 2 = -1}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
@[simp]
theorem mem_antiDeSitterQuadric {q : ℝ × ℝ × E} :
    q ∈ antiDeSitterQuadric E ↔ -q.1 ^ 2 - q.2.1 ^ 2 + ‖q.2.2‖ ^ 2 = -1 :=
  Iff.rfl

variable (E) in
/-- The map `(t, x) ↦ (√(1 + ‖x‖²) cos t, √(1 + ‖x‖²) sin t, x)` of anti-de Sitter space to the
quadric `antiDeSitterQuadric`. -/
def antiDeSitterToQuadric (p : ℝ × E) : ℝ × ℝ × E :=
  (√(1 + ‖p.2‖ ^ 2) * Real.cos p.1, √(1 + ‖p.2‖ ^ 2) * Real.sin p.1, p.2)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
@[simp]
theorem antiDeSitterToQuadric_apply (p : ℝ × E) :
    antiDeSitterToQuadric E p =
      (√(1 + ‖p.2‖ ^ 2) * Real.cos p.1, √(1 + ‖p.2‖ ^ 2) * Real.sin p.1, p.2) :=
  (rfl)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- The map `antiDeSitterToQuadric` takes values in the quadric `-u² - w² + ‖x‖² = -1`. -/
theorem antiDeSitterToQuadric_mem (p : ℝ × E) :
    antiDeSitterToQuadric E p ∈ antiDeSitterQuadric E := by
  have h : √(1 + ‖p.2‖ ^ 2) ^ 2 = 1 + ‖p.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [mem_antiDeSitterQuadric, antiDeSitterToQuadric_apply]
  simp only [mul_pow]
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
    (((contDiff_sqrt_add_norm_sq one_pos).contMDiff.comp contMDiff_snd).mul
      (hφ.contMDiff.comp contMDiff_fst)).mdifferentiable one_ne_zero p
  have h1 (c : ℝ) : fderiv ℝ (fun y ↦ √(1 + ‖p.2‖ ^ 2) * φ y) p.1 c =
      √(1 + ‖p.2‖ ^ 2) * φ' * c := by
    rw [(hφ'.const_mul (√(1 + ‖p.2‖ ^ 2))).hasFDerivAt.fderiv]
    simp [mul_comm]
  have h2 (c : E) : fderiv ℝ (fun y : E ↦ √(1 + ‖y‖ ^ 2) * φ p.1) p.2 c =
      ⟪p.2, c⟫_ℝ / √(1 + ‖p.2‖ ^ 2) * φ p.1 := by
    rw [((hasFDerivAt_sqrt_add_norm_sq (by positivity)).mul_const (φ p.1)).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [hd.mvfderiv_prod_eq_add_apply v, tangentSpaceProdEquiv_apply]
  exact congrArg₂ (· + ·) ((mvfderiv_eq_fderiv_apply _ _ _).trans (h1 _))
    ((mvfderiv_eq_fderiv_apply _ _ _).trans (h2 _))

/-- **Anti-de Sitter space is induced from the quadric**: the map `antiDeSitterToQuadric` pulls
the form `-du² - dw² + dx²` on `ℝ × ℝ × E` back to the metric of anti-de Sitter space. -/
theorem antiDeSitterMetric_apply_eq_mvfderiv_antiDeSitterToQuadric (p : ℝ × E)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, E)) p) :
    letI D := mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (antiDeSitterToQuadric E) p
    antiDeSitterMetric E k p v w =
      -((D v).1 * (D w).1) - (D v).2.1 * (D w).2.1 + ⟪(D v).2.2, (D w).2.2⟫_ℝ := by
  have hc1 := ((contDiff_sqrt_add_norm_sq (F := E) one_pos).contMDiff (n := 1)).comp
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
    rw [show antiDeSitterToQuadric E = _ from funext antiDeSitterToQuadric_apply]
    refine (hU.mvfderiv_prodMk_apply (hW.prodMk_space mdifferentiableAt_snd) u).trans ?_
    refine congrArg (Prod.mk _) ((hW.mvfderiv_prodMk_apply mdifferentiableAt_snd u).trans ?_)
    exact congrArg (Prod.mk _) (congrArg (NormedSpace.fromTangentSpace p.2)
      ((mfderiv_snd_apply p u).trans (congrArg Prod.snd (tangentSpaceProdEquiv_apply p u)).symm))
  have hL := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖p.2‖ ^ 2)
  simp only [hD, mvfderiv_lapse_mul Real.contDiff_cos (Real.hasDerivAt_cos _),
    mvfderiv_lapse_mul Real.contDiff_sin (Real.hasDerivAt_sin _), antiDeSitterMetric_apply,
    hyperboloidGraphMetric_inner]
  -- Write `1 + ‖x‖²` as the square of the lapse `L`, and the radial components as `α`, `β`.
  generalize √(1 + ‖p.2‖ ^ 2) = L at hL ⊢
  rw [← hL, ← div_mul_div_comm]
  generalize ⟪p.2, NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2⟫_ℝ / L = α
  generalize ⟪p.2, NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2⟫_ℝ / L = β
  linear_combination (L * L * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
    NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1 + α * β) *
      Real.sin_sq_add_cos_sq p.1

end TauCeti.Manifold
