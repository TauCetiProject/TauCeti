/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Sphere.MorseChart
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.EuclideanMetric
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Gradient
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Interpolation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Diffeomorphism.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# A metric on the sphere, standard near the poles and invariant under the axial isometries

Let `Sⁿ` be the unit sphere of a real inner product space `E` of dimension `n + 1`, `u` a point of
`Sⁿ` and `h = ⟪·, u⟫` the height function (`TauCeti.sphereHeight u`). The linear isometries `σ` of
`E` preserving `h` are those fixing `u`: the rotations about the axis `ℝ u` and the reflections in
the hyperplanes containing it (the meridian reflections). This file constructs a smooth Riemannian
metric on `Sⁿ` which is invariant under all of them and which near the two poles `±u` is the
Euclidean metric of Morse charts of `h`
(`TauCeti.exists_invariant_contMDiffRiemannianMetric_sphereHeight`). Its negative gradient is
therefore an adapted pseudo-gradient of `h` commuting with every such `σ`
(`TauCeti.exists_isAdaptedPseudoGradient_sphereHeight_mfderiv_unitSphereEquiv`).

Such a metric is the input for Morse–Bott functions built from `h` on quotients by symmetries of
`h`. On the oriented mapping torus of `(p, w) ↦ (ρ p, conj w)` on `S² × S¹`, with `ρ` a meridian
reflection of `S²`, the Morse–Bott regularity of the function `[t, p, w] ↦ ⟪p, u⟫ + ε Re w` of
`TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereCircle.Basic` asks for a product metric
invariant under `ρ` and `conj` and standard in the Morse coordinates of both factors; the metric
here is such a metric on the factor `S²`. Averaging an arbitrary adapted metric over the
symmetries does not work: the averaged metric is Euclidean in no Morse chart unless the symmetries
act linearly in the charts. They do in the explicit charts of
`TauCeti.Geometry.Manifold.Morse.Sphere.MorseChart` (`TauCeti.sphereHeightChart`), in which the
linear isometries fixing `u` act by linear isometries of `ℝⁿ`
(`TauCeti.inner_mfderiv_sphereHeightChart_unitSphereEquiv`).

**Construction.** Take a smooth metric `g₁` equal to the Euclidean metric of the Morse chart
`TauCeti.sphereHeightMorseChartSelf u` on the cap `h ≥ 1/2` and to that of
`TauCeti.sphereHeightMorseChartNeg u` on the cap `h ≤ -1/2` (by a partition of unity). Interpolate
between the round metric and `g₁` with the weight `χ(h)`, for a smooth cutoff `χ` vanishing on
`[-1/2, 1/2]` and equal to `1` for `|t| ≥ 1/√2`. Where `χ(h) ≠ 0` the metric `g₁` is one of the two
chart metrics, which are invariant, and the round metric and the weight `χ(h)` are invariant
everywhere; so the interpolated metric is invariant under every linear isometry fixing `u`, and it
is the chart metric on the caps `|h| > 3/4`.

## Main results

* `TauCeti.exists_invariant_contMDiffRiemannianMetric_sphereHeight`: a smooth metric invariant
  under the linear isometries fixing `u` and Euclidean in Morse charts of `h` at `u` and at `-u`.
* `TauCeti.exists_isAdaptedPseudoGradient_sphereHeight_mfderiv_unitSphereEquiv`: an adapted
  pseudo-gradient of `h` commuting with every linear isometry fixing `u`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.2 (adapted pseudo-gradients and metrics Euclidean in Morse charts).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (Morse–Bott functions on mapping tori).
-/

public section

noncomputable section

open Bundle Metric Module Set Function TauCeti.Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The Euclidean metric of the Morse chart of the height at its maximum is four times the
Euclidean inner product of the differentials of `TauCeti.sphereHeightChart`. -/
theorem euclideanForm_sphereHeightMorseChartSelf (c y : sphere (0 : E) 1)
    (v w : TangentSpace (𝓡 n) y) :
    (sphereHeightMorseChartSelf (n := n) c).euclideanForm y v w =
      4 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _
        (mfderiv (𝓡 n) (𝓡 n) (sphereHeightChart (n := n) c) y v)
        (mfderiv (𝓡 n) (𝓡 n) (sphereHeightChart (n := n) c) y w) := by
  rw [MorseChart.euclideanForm_apply, sphereHeightMorseChartSelf_toChart,
    sphereHeightMorseChartSelf_coord]
  exact sphereHeightCoord_dotProduct _ _

/-- The Euclidean metric of the Morse chart of the height at its minimum is four times the
Euclidean inner product of the differentials of `TauCeti.sphereHeightChart` centred at `-c`. -/
theorem euclideanForm_sphereHeightMorseChartNeg (c y : sphere (0 : E) 1)
    (v w : TangentSpace (𝓡 n) y) :
    (sphereHeightMorseChartNeg (n := n) c).euclideanForm y v w =
      4 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _
        (mfderiv (𝓡 n) (𝓡 n) (sphereHeightChart (n := n) (-c)) y v)
        (mfderiv (𝓡 n) (𝓡 n) (sphereHeightChart (n := n) (-c)) y w) := by
  rw [MorseChart.euclideanForm_apply, sphereHeightMorseChartNeg_toChart,
    sphereHeightMorseChartNeg_coord]
  exact sphereHeightCoord_dotProduct _ _

/-- The Euclidean metric of the Morse chart of the height at its maximum `c` is invariant under
the linear isometries fixing `c`. -/
theorem euclideanForm_sphereHeightMorseChartSelf_unitSphereEquiv {σ : E ≃ₗᵢ[ℝ] E}
    {c : sphere (0 : E) 1} (hσ : σ c = c) {x : sphere (0 : E) 1} (hx : x ≠ -c)
    (v w : TangentSpace (𝓡 n) x) :
    (sphereHeightMorseChartSelf (n := n) c).euclideanForm (σ.unitSphereEquiv x)
        (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x v) (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x w) =
      (sphereHeightMorseChartSelf (n := n) c).euclideanForm x v w := by
  rw [euclideanForm_sphereHeightMorseChartSelf, euclideanForm_sphereHeightMorseChartSelf,
    inner_mfderiv_sphereHeightChart_unitSphereEquiv c hσ (by simpa using hx)]

/-- The Euclidean metric of the Morse chart of the height at its minimum `-c` is invariant under
the linear isometries fixing `c`. -/
theorem euclideanForm_sphereHeightMorseChartNeg_unitSphereEquiv {σ : E ≃ₗᵢ[ℝ] E}
    {c : sphere (0 : E) 1} (hσ : σ c = c) {x : sphere (0 : E) 1} (hx : x ≠ c)
    (v w : TangentSpace (𝓡 n) x) :
    (sphereHeightMorseChartNeg (n := n) c).euclideanForm (σ.unitSphereEquiv x)
        (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x v) (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x w) =
      (sphereHeightMorseChartNeg (n := n) c).euclideanForm x v w := by
  have hσ' : σ ((-c : sphere (0 : E) 1) : E) = (-c : sphere (0 : E) 1) := by
    rw [coe_neg_sphere, map_neg, hσ]
  rw [euclideanForm_sphereHeightMorseChartNeg, euclideanForm_sphereHeightMorseChartNeg,
    inner_mfderiv_sphereHeightChart_unitSphereEquiv (-c) hσ' (by simpa using hx)]

/-- A smooth metric equal to the Euclidean metrics of the Morse charts of the height on the caps
`h ≥ 1/2` and `h ≤ -1/2`, obtained by a partition of unity. -/
private theorem exists_contMDiffRiemannianMetric_eq_euclideanForm_caps (u : sphere (0 : E) 1) :
    ∃ g₁ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x),
      (∀ x, 1 / 2 ≤ sphereHeight u x →
        g₁.inner x = (sphereHeightMorseChartSelf (n := n) u).euclideanForm x) ∧
      ∀ x, sphereHeight u x ≤ -1 / 2 →
        g₁.inner x = (sphereHeightMorseChartNeg (n := n) u).euclideanForm x := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hcont : Continuous (sphereHeight u : sphere (0 : E) 1 → ℝ) :=
    (contMDiff_sphereHeight (n := n) (m := 0) u).continuous
  -- The caps, indexed by `true` (around `u`) and `false` (around `-u`), lie in the chart sources.
  let A : Bool → Set (sphere (0 : E) 1) := fun b ↦
    if b then {x | 1 / 2 ≤ sphereHeight u x} else {x | sphereHeight u x ≤ -1 / 2}
  let U : Bool → Set (sphere (0 : E) 1) := fun b ↦
    if b then (sphereHeightMorseChartSelf (n := n) u).toChart.source
    else (sphereHeightMorseChartNeg (n := n) u).toChart.source
  let β : Bool → (x : sphere (0 : E) 1) →
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ := fun b ↦
    if b then (sphereHeightMorseChartSelf (n := n) u).euclideanForm
    else (sphereHeightMorseChartNeg (n := n) u).euclideanForm
  have hAU : ∀ b, A b ⊆ U b := by
    rintro (_ | _) x hx
    · simp only [A, U, sphereHeightMorseChartNeg_toChart, sphereHeightChart_source, neg_neg,
        Bool.false_eq_true, ite_false, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff] at hx ⊢
      rintro rfl
      rw [sphereHeight_self] at hx
      norm_num at hx
    · simp only [A, U, sphereHeightMorseChartSelf_toChart, sphereHeightChart_source,
        ite_true, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff] at hx ⊢
      rintro rfl
      rw [sphereHeight_neg_self] at hx
      norm_num at hx
  obtain ⟨g₁, hg₁⟩ := exists_contMDiffRiemannianMetric_inner_eq_of_locallyFinite
    (IB := 𝓡 n) (n := ⊤) (F := EuclideanSpace ℝ (Fin n))
    (E := fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) (A := A) (U := U) (β := β)
    (by rintro (_ | _) <;> simp only [A] <;> [exact isClosed_le hcont continuous_const;
      exact isClosed_le continuous_const hcont])
    (locallyFinite_of_finite _)
    (by
      rintro (_ | _) (_ | _) h <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq,
        not_false_eq_true] at h
      all_goals
        rw [Function.onFun, Set.disjoint_left]
        intro x hx hx'
        simp only [A, Bool.false_eq_true, ite_false, ite_true, mem_ofPred_eq] at hx hx'
        linarith)
    (by rintro (_ | _) <;> exact OpenPartialHomeomorph.open_source _) hAU
    (by rintro (_ | _) <;> exact MorseChart.contMDiffOn_euclideanForm _)
    (by rintro (_ | _) <;> exact fun _ _ _ _ ↦ MorseChart.euclideanForm_comm _ _ _ _)
    (by rintro (_ | _) <;> exact fun _ hy _ hv ↦ MorseChart.euclideanForm_self_pos _ hy hv)
  exact ⟨g₁, fun x hx ↦ hg₁ true x hx, fun x hx ↦ hg₁ false x hx⟩

/-- The cutoff in the height: `0` on `|t| ≤ 1 / 2` and `1` on `|t| ≥ 1 / √2`. -/
private def heightCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t ^ 2 - 1)

private theorem lt_or_lt_of_heightCutoff_ne_zero {t : ℝ} (ht : heightCutoff t ≠ 0) :
    1 / 2 < t ∨ t < -1 / 2 := by
  by_contra h
  simp only [not_or, not_lt] at h
  apply ht
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [h.1, h.2]

private theorem heightCutoff_eq_one {t : ℝ} (ht : 3 / 4 < |t|) : heightCutoff t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : (3 / 4 : ℝ) ^ 2 < |t| ^ 2 := pow_lt_pow_left₀ ht (by norm_num) two_ne_zero
  rw [sq_abs] at h
  linarith

/-- Interpolating between the round metric and a metric `g₁` equal to the chart metrics on the
caps, with the weight `χ(h)`, gives a metric invariant under the linear isometries fixing `u`. -/
private theorem inner_convexCombinationFun_unitSphereEquiv {u : sphere (0 : E) 1}
    {g₁ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x)}
    (hN : ∀ x, 1 / 2 ≤ sphereHeight u x →
      g₁.inner x = (sphereHeightMorseChartSelf (n := n) u).euclideanForm x)
    (hS : ∀ x, sphereHeight u x ≤ -1 / 2 →
      g₁.inner x = (sphereHeightMorseChartNeg (n := n) u).euclideanForm x)
    {σ : E ≃ₗᵢ[ℝ] E} (hσ : σ u = u) (x : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) x) :
    (1 - heightCutoff (sphereHeight u (σ.unitSphereEquiv x))) *
        (sphereRoundMetric (E := E)).inner (σ.unitSphereEquiv x)
          (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x v)
          (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x w) +
      heightCutoff (sphereHeight u (σ.unitSphereEquiv x)) *
        g₁.inner (σ.unitSphereEquiv x) (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x v)
          (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x w) =
      (1 - heightCutoff (sphereHeight u x)) * (sphereRoundMetric (E := E)).inner x v w +
        heightCutoff (sphereHeight u x) * g₁.inner x v w := by
  have hhx := sphereHeight_unitSphereEquiv (v := u) hσ x
  -- The round metric is the inner product of the tangent spaces of the sphere, for which the
  -- restriction of `σ` is a local Riemannian isometry.
  have hround : (sphereRoundMetric (E := E)).inner (σ.unitSphereEquiv x)
      (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x v) (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x w) =
      (sphereRoundMetric (E := E)).inner x v w :=
    (σ.isLocalRiemannianIsometry_unitSphereEquiv (n := n) (k := n)).inner_mfderiv x v w
  rw [hhx, hround]
  by_cases hχx : heightCutoff (sphereHeight u x) = 0
  · rw [hχx]
    ring
  -- Where the weight is nonzero, `g₁` is one of the two invariant chart metrics.
  congr 2
  rcases lt_or_lt_of_heightCutoff_ne_zero hχx with hx | hx
  · rw [hN _ (hhx ▸ hx.le), hN _ hx.le]
    refine euclideanForm_sphereHeightMorseChartSelf_unitSphereEquiv hσ ?_ v w
    rintro rfl
    rw [sphereHeight_neg_self] at hx
    norm_num at hx
  · rw [hS _ (hhx ▸ hx.le), hS _ hx.le]
    refine euclideanForm_sphereHeightMorseChartNeg_unitSphereEquiv hσ ?_ v w
    rintro rfl
    rw [sphereHeight_self] at hx
    norm_num at hx

/-- **A metric standard near the poles and invariant under the axial isometries.** There is a
smooth Riemannian metric on the unit sphere which is invariant under every linear isometry `σ` of
`E` fixing `u`, and which near `u` and near `-u` is the Euclidean metric of Morse charts of the
height `⟪·, u⟫` at these critical points. -/
theorem exists_invariant_contMDiffRiemannianMetric_sphereHeight (u : sphere (0 : E) 1) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x),
      (∀ σ : E ≃ₗᵢ[ℝ] E, σ u = u → ∀ x (v w : TangentSpace (𝓡 n) x),
        g.inner (σ.unitSphereEquiv x) (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x v)
          (mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x w) = g.inner x v w) ∧
      (∃ φ : MorseChart (EuclideanSpace ℝ (Fin n)) (sphereHeight u) u,
        ∀ y ∈ φ.toChart.source, g.inner y = φ.euclideanForm y) ∧
      ∃ φ : MorseChart (EuclideanSpace ℝ (Fin n)) (sphereHeight u) (-u),
        ∀ y ∈ φ.toChart.source, g.inner y = φ.euclideanForm y := by
  obtain ⟨g₁, hN, hS⟩ := exists_contMDiffRiemannianMetric_eq_euclideanForm_caps (n := n) u
  have hcont : Continuous (sphereHeight u : sphere (0 : E) 1 → ℝ) :=
    (contMDiff_sphereHeight (n := n) (m := 0) u).continuous
  -- Interpolate between the round metric and `g₁` with a cutoff in the height.
  have hχ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun x : sphere (0 : E) 1 ↦ heightCutoff (sphereHeight u x) :=
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)).contMDiff.comp
        (contMDiff_sphereHeight u)
  let g := ((sphereRoundMetric (E := E) (n := n)).ofLE le_top).convexCombinationFun g₁
    (fun x ↦ heightCutoff (sphereHeight u x)) hχ (fun _ ↦ Real.smoothTransition.nonneg _)
    (fun _ ↦ Real.smoothTransition.le_one _)
  have hg : ∀ x (v w : TangentSpace (𝓡 n) x), g.inner x v w =
      (1 - heightCutoff (sphereHeight u x)) * (sphereRoundMetric (E := E)).inner x v w +
        heightCutoff (sphereHeight u x) * g₁.inner x v w := fun x v w ↦ by
    simp [g]
  refine ⟨g, fun σ hσ x v w ↦ ?_, ?_, ?_⟩
  · rw [hg, hg]
    exact inner_convexCombinationFun_unitSphereEquiv hN hS hσ x v w
  -- On the caps `|h| > 3/4` the weight is `1`, so `g` is the chart metric there.
  · refine ⟨(sphereHeightMorseChartSelf u).restr (isOpen_lt continuous_const hcont)
      (show (3 / 4 : ℝ) < sphereHeight u u by rw [sphereHeight_self]; norm_num), fun y hy ↦ ?_⟩
    rw [MorseChart.restr_euclideanForm]
    have hy' : 3 / 4 < sphereHeight u y := ((MorseChart.restr_source _ _ _).subset hy).2
    ext v w
    rw [hg, heightCutoff_eq_one (by rw [abs_of_pos (by linarith)]; exact hy'), hN y (by linarith)]
    simp
  · refine ⟨(sphereHeightMorseChartNeg u).restr (isOpen_lt hcont continuous_const)
      (show sphereHeight u (-u) < -3 / 4 by rw [sphereHeight_neg_self]; norm_num), fun y hy ↦ ?_⟩
    rw [MorseChart.restr_euclideanForm]
    have hy' : sphereHeight u y < -3 / 4 := ((MorseChart.restr_source _ _ _).subset hy).2
    ext v w
    rw [hg, heightCutoff_eq_one (by rw [abs_of_neg (by linarith)]; linarith), hS y (by linarith)]
    simp

/-- **An adapted pseudo-gradient of the height commuting with the axial isometries.** The height
`⟪·, u⟫` on the unit sphere has an adapted pseudo-gradient `X` which commutes with every linear
isometry `σ` of `E` fixing `u`: `dσ (X x) = X (σ x)`. It is the negative gradient of the metric of
`TauCeti.exists_invariant_contMDiffRiemannianMetric_sphereHeight`. -/
theorem exists_isAdaptedPseudoGradient_sphereHeight_mfderiv_unitSphereEquiv
    (u : sphere (0 : E) 1) :
    ∃ X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x,
      IsAdaptedPseudoGradient (sphereHeight u) X ∧
        ∀ σ : E ≃ₗᵢ[ℝ] E, σ u = u → ∀ x,
          mfderiv (𝓡 n) (𝓡 n) σ.unitSphereEquiv x (X x) = X (σ.unitSphereEquiv x) := by
  obtain ⟨g, hiso, ⟨φN, hφN⟩, ⟨φS, hφS⟩⟩ :=
    exists_invariant_contMDiffRiemannianMetric_sphereHeight (n := n) u
  let : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
    ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
    ⟨⟨g.inner, g.contMDiff, g.inner_eq⟩⟩
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (sphereHeight u : sphere (0 : E) 1 → ℝ) :=
    contMDiff_sphereHeight u
  refine ⟨fun y ↦ -mgradient (𝓡 n) (sphereHeight u) y,
    isAdaptedPseudoGradient_neg_mgradient hf fun x hx ↦ ?_, fun σ hσ x ↦ ?_⟩
  · rcases mem_criticalPoints_sphereHeight_iff.1 (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx)
      with rfl | rfl
    · exact ⟨φN, φN.isEuclidean_iff_euclideanForm.2 fun y hy v w ↦ by rw [g.inner_eq, hφN y hy]⟩
    · exact ⟨φS, φS.isEuclidean_iff_euclideanForm.2 fun y hy v w ↦ by rw [g.inner_eq, hφS y hy]⟩
  -- The gradient of an invariant function for an invariant metric is equivariant.
  have hloc : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) σ.unitSphereEquiv :=
    { contMDiff := LinearIsometryEquiv.contMDiff_unitSphereEquiv σ
      isInvertible_mfderiv := fun x ↦ by
        have h := (σ.unitSphereDiffeomorph (n := n) (k := n) 1).isInvertible_mfderiv (x := x)
          one_ne_zero
        rwa [LinearIsometryEquiv.coe_unitSphereDiffeomorph] at h
      inner_mfderiv := fun x v w ↦ by rw [g.inner_eq, g.inner_eq, hiso σ hσ] }
  have h := hloc.mfderiv_mgradient_comp (hf.mdifferentiableAt (by simp)
    (x := σ.unitSphereEquiv x))
  rw [show sphereHeight u ∘ σ.unitSphereEquiv = sphereHeight u from
    funext (sphereHeight_unitSphereEquiv hσ)] at h
  rw [map_neg, h]

end TauCeti
