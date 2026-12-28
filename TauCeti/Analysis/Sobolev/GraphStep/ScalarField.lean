/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import TauCeti.MeasureTheory.Function.Lp.CompLpSMul

/-!
# The scalar field of the Banach-valued Sobolev spaces

Let `X` be a real Banach space that is also a normed space over a field `𝕜` containing `ℝ`,
compatibly with its real structure (`IsScalarTower ℝ 𝕜 X`); typically `𝕜 = ℂ`. Weak
differentiation in the iterated weak-derivative graph `TauCeti.sobolevGraph μ Ω p X k` uses real
directions, but multiplying a function by `c : 𝕜` multiplies each of its weak derivatives by `c`.
So the graph `W^{k,p}(Ω; X)` is a normed space over `𝕜`
(`TauCeti.sobolevGraphNormedSpace`): `c • u` is the unique element of the graph whose value is
`c` times the value of `u`. For this structure

* the value map to `Lᵖ(Ω; X)` and the highest derivative map are `𝕜`-linear
  (`TauCeti.sobolevGraph_value_smul`, `TauCeti.sobolevGraph_highest_smul`);
* so are the weak iterated line derivatives of every order at most `k`, hence the weak partial
  derivatives `∂ᵅu`, `|α| ≤ k`, in the coordinates of a basis of `E`, and the maps to the graphs of
  lower order (`TauCeti.sobolevGraphIteratedLineDerivL_smul`,
  `TauCeti.sobolevGraphCoordinatesL_smul`, `TauCeti.sobolevGraphToOrderL_smul`); as continuous
  `𝕜`-linear maps the derivatives are `TauCeti.sobolevGraphIteratedLineDerivScalarL` and
  `TauCeti.sobolevGraphCoordinatesScalarL`;
* the real scalar multiplication of the graph is the restriction of the `𝕜`-scalar
  multiplication (`TauCeti.sobolevGraph_isScalarTower`);
* it is the only `𝕜`-module structure making the value map `𝕜`-linear
  (`TauCeti.eq_sobolevGraphNormedSpace_toModule`); for `𝕜 = ℝ` it is the real structure of
  the graph (`TauCeti.sobolevGraphNormedSpace_real_toModule`).

The norm is the graph norm itself, which is `𝕜`-homogeneous: `‖c • u‖ = ‖c‖ ‖u‖`.

## Implementation notes

`TauCeti.sobolevGraphNormedSpace` is a definition, not an instance. For `𝕜 = ℝ` it would be a
second real structure on the graph, equal to the one carried by `TauCeti.SobolevGraphStage` but
not definitionally so, so instance search would meet a diamond. Use it with `letI`. The type
synonym `TauCeti.SobolevCoordinateSpace` of the graph, with the equivalent coordinate norm, has the
corresponding instances.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5 (weak derivatives of Bochner functions).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal

universe u v

variable {𝕜 : Type*} [NormedField 𝕜] [Algebra ℝ 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedSpace 𝕜 X]
  [IsScalarTower ℝ 𝕜 X] {n : ℕ}

/-! ### Scalar multiplication on a single stage -/

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- On the stage of order zero, multiplying the value by `c` multiplies the highest field and the
norm. -/
private theorem base_smul_compat (c : 𝕜) (u w : Lp X p (μ.restrict Ω))
    (h : (SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).value w =
      c • (SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).value u) :
    (SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).highest w =
      c • (SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).highest u ∧
      ‖w‖ = ‖c‖ * ‖u‖ := by
  rw [SobolevGraphStage.base_value_apply, SobolevGraphStage.base_value_apply] at h
  subst h
  refine ⟨ContinuousLinearMap.compLpL_smul_of_map_smul _ (fun x => ?_) u, norm_smul c u⟩
  ext v
  simp

/-- If `w₀` has `c` times the highest field of the preceding component of `u`, then `c` times the
adjoined weak derivative of `u` is a weak derivative of the highest field of `w₀`. -/
private theorem next_hasWeakFDerivOn_smul (S : SobolevGraphStage μ Ω p X n) (c : 𝕜)
    (u : S.next.Carrier) {w₀ : S.Carrier}
    (h : S.highest w₀ = c • S.highest (WeakDerivStep.prev S.highest u)) :
    HasWeakFDerivOn μ Ω (S.highest w₀)
      (c • WeakDerivStep.weakFDeriv S.highest u : Lp (E →L[ℝ] E [×n]→L[ℝ] X) p (μ.restrict Ω)) := by
  refine (((WeakDerivStep.hasWeakFDerivOn_base_prev S.highest u).const_smul c).congr_ae
    ?_).congr_ae_deriv (Lp.coeFn_smul c _).symm
  rw [h]
  exact (Lp.coeFn_smul c _).symm

/-- Adjoining a weak derivative preserves the property that multiplying the value by `c`
multiplies the highest field and the norm by `c`. -/
private theorem next_smul_compat (S : SobolevGraphStage μ Ω p X n)
    (hS : ∀ (c : 𝕜) (u w : S.Carrier), S.value w = c • S.value u →
      S.highest w = c • S.highest u ∧ ‖w‖ = ‖c‖ * ‖u‖)
    (c : 𝕜) (u w : S.next.Carrier) (h : S.next.value w = c • S.next.value u) :
    S.next.highest w = c • S.next.highest u ∧ ‖w‖ = ‖c‖ * ‖u‖ := by
  rw [SobolevGraphStage.next_value_apply, SobolevGraphStage.next_value_apply] at h
  obtain ⟨hhigh, hnorm⟩ := hS c _ _ h
  -- The adjoined weak derivative of `w` is `c` times that of `u`, by uniqueness of weak
  -- derivatives.
  have hD : WeakDerivStep.weakFDeriv S.highest w = c • WeakDerivStep.weakFDeriv S.highest u := by
    have hw : w = WeakDerivStep.mk S.highest _ _ (next_hasWeakFDerivOn_smul S c u hhigh) :=
      WeakDerivStep.ext (WeakDerivStep.prev_mk ..).symm
    rw [hw, WeakDerivStep.weakFDeriv_mk]
  refine ⟨?_, ?_⟩
  · rw [SobolevGraphStage.next_highest_apply, SobolevGraphStage.next_highest_apply, hD]
    refine ContinuousLinearMap.compLpL_smul_of_map_smul _ (fun D => ?_) _
    ext m
    simp
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq S.highest w,
      WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq S.highest u, hnorm, hD,
      norm_smul]
    ring

/-- Adjoining a weak derivative preserves the property that `c` times a value is again a value. -/
private theorem next_exists_value_eq_smul (S : SobolevGraphStage μ Ω p X n)
    (hS : ∀ (c : 𝕜) (u w : S.Carrier), S.value w = c • S.value u →
      S.highest w = c • S.highest u ∧ ‖w‖ = ‖c‖ * ‖u‖)
    (hex : ∀ (c : 𝕜) (u : S.Carrier), ∃ w, S.value w = c • S.value u)
    (c : 𝕜) (u : S.next.Carrier) : ∃ w, S.next.value w = c • S.next.value u := by
  obtain ⟨w₀, hw₀⟩ := hex c (WeakDerivStep.prev S.highest u)
  refine ⟨WeakDerivStep.mk S.highest w₀ _ (next_hasWeakFDerivOn_smul S c u (hS c _ _ hw₀).1), ?_⟩
  rw [SobolevGraphStage.next_value_apply, SobolevGraphStage.next_value_apply,
    WeakDerivStep.prev_mk, hw₀]

private theorem sobolevGraph_smul_compat (k : ℕ) :
    ∀ (c : 𝕜) (u w : (sobolevGraph μ Ω p X k).Carrier),
      (sobolevGraph μ Ω p X k).value w = c • (sobolevGraph μ Ω p X k).value u →
        (sobolevGraph μ Ω p X k).highest w = c • (sobolevGraph μ Ω p X k).highest u ∧
          ‖w‖ = ‖c‖ * ‖u‖ := by
  induction k with
  | zero => rw [sobolevGraph_zero]; exact base_smul_compat
  | succ k ih => rw [sobolevGraph_succ]; exact next_smul_compat _ ih

private theorem sobolevGraph_exists_value_eq_smul (k : ℕ) :
    ∀ (c : 𝕜) (u : (sobolevGraph μ Ω p X k).Carrier),
      ∃ w, (sobolevGraph μ Ω p X k).value w = c • (sobolevGraph μ Ω p X k).value u := by
  induction k with
  | zero => rw [sobolevGraph_zero]; exact fun c u => ⟨c • u, by simp⟩
  | succ k ih =>
    rw [sobolevGraph_succ]
    exact next_exists_value_eq_smul _ (sobolevGraph_smul_compat k) ih

/-! ### The normed space structure over the scalar field -/

variable (𝕜 μ Ω p X) in
/-- The graph `W^{k,p}(Ω; X)` is a normed space over the scalar field `𝕜` of `X`: `c • u` is the
unique element of the graph whose value is `c` times the value of `u`. This is a definition, not an
instance; see the module docstring. -/
@[instance_reducible]
def sobolevGraphNormedSpace (k : ℕ) : NormedSpace 𝕜 (sobolevGraph μ Ω p X k).Carrier :=
  letI : SMul 𝕜 (sobolevGraph μ Ω p X k).Carrier :=
    ⟨fun c u => Classical.choose (sobolevGraph_exists_value_eq_smul k c u)⟩
  letI : Module 𝕜 (sobolevGraph μ Ω p X k).Carrier :=
    (sobolevGraph_value_injective k).module 𝕜
      (sobolevGraph μ Ω p X k).value.toLinearMap.toAddMonoidHom
      fun c u => Classical.choose_spec (sobolevGraph_exists_value_eq_smul k c u)
  { norm_smul_le := fun c u => (sobolevGraph_smul_compat k c u (c • u)
      (Classical.choose_spec (sobolevGraph_exists_value_eq_smul k c u))).2.le }

variable {k : ℕ}

/-- **The value map is `𝕜`-linear.** The value of `c • u` is `c` times the value of `u`. -/
@[simp]
theorem sobolevGraph_value_smul (c : 𝕜) (u : (sobolevGraph μ Ω p X k).Carrier) :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    (sobolevGraph μ Ω p X k).value (c • u) = c • (sobolevGraph μ Ω p X k).value u :=
  Classical.choose_spec (sobolevGraph_exists_value_eq_smul k c u)

/-- **The highest derivative map is `𝕜`-linear.** The highest field of `c • u` is `c` times the
highest field of `u`. -/
@[simp]
theorem sobolevGraph_highest_smul (c : 𝕜) (u : (sobolevGraph μ Ω p X k).Carrier) :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    (sobolevGraph μ Ω p X k).highest (c • u) = c • (sobolevGraph μ Ω p X k).highest u :=
  (sobolevGraph_smul_compat k c u _ (sobolevGraph_value_smul c u)).1

/-- **Forgetting derivatives is `𝕜`-linear.** The image of `c • u` in the graph of a lower order
is `c` times the image of `u`. -/
@[simp]
theorem sobolevGraphToOrderL_smul {m : ℕ} (h : m ≤ k) (c : 𝕜)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X m
    sobolevGraphToOrderL h (c • u) = c • sobolevGraphToOrderL h u :=
  sobolevGraph_value_injective m <| by simp only [sobolevGraph_value_toOrderL,
    sobolevGraph_value_smul]

/-- **The weak iterated line derivatives are `𝕜`-linear.** Although the directions are real, the
weak iterated line derivative of `c • u` along `v` is `c` times that of `u`. -/
@[simp]
theorem sobolevGraphIteratedLineDerivL_smul {m : ℕ} (h : m ≤ k) (v : Fin m → E) (c : 𝕜)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    sobolevGraphIteratedLineDerivL h v (c • u) = c • sobolevGraphIteratedLineDerivL h v u := by
  rw [sobolevGraphIteratedLineDerivL_apply_eq_iff, sobolevGraph_value_smul]
  exact (((hasWeakIteratedLineDerivOn_sobolevGraphIteratedLineDerivL h v u).const_smul c).congr_ae
    (Lp.coeFn_smul c _).symm).congr_ae_deriv (Lp.coeFn_smul c _).symm

variable (𝕜) in
/-- The weak iterated line derivative `TauCeti.sobolevGraphIteratedLineDerivL` along
`v : Fin m → E`, as a continuous linear map over the scalar field `𝕜` of `X`, for the structure
`TauCeti.sobolevGraphNormedSpace` on the graph. -/
def sobolevGraphIteratedLineDerivScalarL {m : ℕ} (h : m ≤ k) (v : Fin m → E) :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    (sobolevGraph μ Ω p X k).Carrier →L[𝕜] Lp X p (μ.restrict Ω) :=
  letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
  { sobolevGraphIteratedLineDerivL h v with
    map_smul' := sobolevGraphIteratedLineDerivL_smul h v }

/-- As a function, the `𝕜`-linear weak iterated line derivative is the real-linear one. -/
@[simp]
theorem sobolevGraphIteratedLineDerivScalarL_apply {m : ℕ} (h : m ≤ k) (v : Fin m → E)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    sobolevGraphIteratedLineDerivScalarL 𝕜 h v u = sobolevGraphIteratedLineDerivL h v u :=
  (rfl)

/-- **The coordinate map is `𝕜`-linear.** Each weak partial derivative `∂ᵅ(c • u)`, `|α| ≤ k`, in
the coordinates of a basis is `c • ∂ᵅu`. -/
@[simp]
theorem sobolevGraphCoordinatesL_smul {ι : Type*} [LinearOrder ι] (b : Module.Basis ι ℝ E) (c : 𝕜)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    sobolevGraphCoordinatesL b k (c • u) = c • sobolevGraphCoordinatesL b k u :=
  funext fun a => by
    simp only [sobolevGraphCoordinatesL_apply, sobolevGraphIteratedLineDerivL_smul, Pi.smul_apply]

variable (𝕜) in
/-- **The weak partial derivatives over `𝕜`.** The coordinate map
`TauCeti.sobolevGraphCoordinatesL` of a basis `b` of `E`, listing the weak partial derivatives
`∂ᵅu`, `|α| ≤ k`, as a continuous linear map over the scalar field `𝕜` of `X`, for the structure
`TauCeti.sobolevGraphNormedSpace` on the graph. -/
def sobolevGraphCoordinatesScalarL {ι : Type*} [LinearOrder ι] (b : Module.Basis ι ℝ E) (k : ℕ) :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    (sobolevGraph μ Ω p X k).Carrier →L[𝕜]
      ((a : Σ n : Fin (k + 1), {w : Fin n → ι // Monotone w}) → Lp X p (μ.restrict Ω)) :=
  letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
  { sobolevGraphCoordinatesL b k with
    map_smul' := sobolevGraphCoordinatesL_smul b }

/-- As a function, the `𝕜`-linear coordinate map is the real-linear one. -/
@[simp]
theorem sobolevGraphCoordinatesScalarL_apply {ι : Type*} [LinearOrder ι] (b : Module.Basis ι ℝ E)
    (u : (sobolevGraph μ Ω p X k).Carrier) :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    sobolevGraphCoordinatesScalarL 𝕜 b k u = sobolevGraphCoordinatesL b k u :=
  (rfl)

/-- The real scalar multiplication of the graph is the restriction of its `𝕜`-scalar
multiplication. -/
theorem sobolevGraph_isScalarTower :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    IsScalarTower ℝ 𝕜 (sobolevGraph μ Ω p X k).Carrier :=
  letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
  ⟨fun r c u => sobolevGraph_value_injective k <| by
    simp only [sobolevGraph_value_smul, map_smul, smul_assoc]⟩

/-- **Uniqueness of the scalar structure.** `TauCeti.sobolevGraphNormedSpace` is the only
`𝕜`-module structure on the graph for which the value map is `𝕜`-linear. -/
theorem eq_sobolevGraphNormedSpace_toModule (m : Module 𝕜 (sobolevGraph μ Ω p X k).Carrier)
    (h : ∀ (c : 𝕜) (u : (sobolevGraph μ Ω p X k).Carrier),
      (sobolevGraph μ Ω p X k).value (letI := m; c • u) = c • (sobolevGraph μ Ω p X k).value u) :
    m = (sobolevGraphNormedSpace 𝕜 μ Ω p X k).toModule :=
  Module.ext' _ _ fun c u => sobolevGraph_value_injective k <|
    (h c u).trans (sobolevGraph_value_smul c u).symm

omit [Algebra ℝ 𝕜] [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
/-- For `𝕜 = ℝ`, `TauCeti.sobolevGraphNormedSpace` gives back the real module structure of the
graph. -/
theorem sobolevGraphNormedSpace_real_toModule :
    (sobolevGraphNormedSpace ℝ μ Ω p X k).toModule =
      (inferInstance : Module ℝ (sobolevGraph μ Ω p X k).Carrier) :=
  (eq_sobolevGraphNormedSpace_toModule _ fun c u => map_smul _ c u).symm

end TauCeti
