/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Surgery.NeckMetric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.MetricComparison
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curve

/-!
# Length and area for a metric interpolating from a surgery neck to a cap

The pointwise quadratic bounds for the interpolated metric compare lengths of curves
and areas of parametrizations with those for a reference metric on the cap domain.
Only the background metrics with nonzero weight need to satisfy the bounds. In the
retained region, length and area agree with those of the composition with the neck
map into the old manifold. At height at least three they agree with those for the
cap metric.

Each direction uses only the corresponding comparisons on the active background metrics.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §13 and §18.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti TauCeti.WithMetric
open scoped ContDiff ENNReal Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {cap : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {old : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {f : M → N} {s : M → ℝ} {hs : ContMDiff I 𝓘(ℝ) ∞ s}
  {hf : ContMDiffOn I J ∞ f {x | s x < 2}}
  {hinj : ∀ x, s x ≤ 5 / 4 → Injective (mfderiv I J f x)} {C q ε : ℝ}

local notation "gS" => (surgeryNeckMetric cap old f s hs hf hinj C q ε)

include hs hf in
omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold J 1 N] in
private theorem mdifferentiableAt_of_height_nonpos {x : M} (hx : s x ≤ 0) :
    MDifferentiableAt I J f x := by
  have hx' : x ∈ {y | s y < 2} := hx.trans_lt (by norm_num)
  exact ((hf x hx').contMDiffAt
    ((isOpen_lt hs.continuous continuous_const).mem_nhds hx')).mdifferentiableAt (by simp)

variable [FiniteDimensional ℝ F] in
/-- A curve in the retained part has the same length in the surgery metric as its
image under the neck map has in the old metric. -/
theorem pathELength_surgeryNeckMetric_of_nonpos {γ : ℝ → M} {a b : ℝ}
    (hq : 0 < q) (hγ : ∀ᵐ t ∂volume.restrict (Ioo a b),
      MDifferentiableAt 𝓘(ℝ) I γ t ∧ s (γ t) ≤ 0) :
    pathELength I (toWithMetric gS ∘ γ) a b =
      pathELength J (toWithMetric old ∘ (f ∘ γ)) a b := by
  rw [pathELength_toWithMetric_eq_lintegral_inner, pathELength_toWithMetric_eq_lintegral_inner]
  exact lintegral_congr_ae (hγ.mono fun t ht ↦ by
    dsimp only [comp_apply]
    rw [TauCeti.Manifold.curveVelocity_map
      (mdifferentiableAt_of_height_nonpos (hs := hs) (hf := hf) ht.2) ht.1,
      surgeryNeckMetric_inner_of_nonpos hq ht.2])

/-- A curve at height at least three has the same length in the surgery and cap metrics. -/
theorem pathELength_surgeryNeckMetric_of_three_le {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ᵐ t ∂volume.restrict (Ioo a b), 3 ≤ s (γ t)) :
    pathELength I (toWithMetric gS ∘ γ) a b = pathELength I (toWithMetric cap ∘ γ) a b := by
  rw [pathELength_toWithMetric_eq_lintegral_inner, pathELength_toWithMetric_eq_lintegral_inner]
  exact lintegral_congr_ae (hγ.mono fun _ ht ↦ by
    dsimp only
    rw [surgeryNeckMetric_inner_of_three_le ht])

section Area

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]

/-- The area of a parametrization in the retained part agrees with its area in the old
metric after postcomposition with the neck map. -/
theorem parametricAreaOn_surgeryNeckMetric_of_nonpos {φ : P → M} {U : Set P}
    (hq : 0 < q) (hφ : ∀ᵐ z ∂volume.restrict U,
      MDifferentiableAt 𝓘(ℝ, P) I φ z ∧ s (φ z) ≤ 0) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(gS).toRiemannianMetric⟩
     parametricAreaOn I φ U) =
      (letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨old.toRiemannianMetric⟩
       parametricAreaOn J (f ∘ φ) U) := by
  let b := stdOrthonormalBasis ℝ P
  -- Use the same decidable equality as the area integral's Jacobian.
  let _ : DecidableEq (Fin (Module.finrank ℝ P)) := Classical.decEq _
  rw [(gS).parametricAreaOn_eq_lintegral b φ U,
    old.parametricAreaOn_eq_lintegral b (f ∘ φ) U]
  apply lintegral_congr_ae
  filter_upwards [hφ] with z hz
  have hfz := mdifferentiableAt_of_height_nonpos (hs := hs) (hf := hf) hz.2
  have hcomp (v : P) : mfderiv 𝓘(ℝ, P) J (f ∘ φ) z v =
      mfderiv I J f (φ z) (mfderiv 𝓘(ℝ, P) I φ z v) :=
    mfderiv_comp_apply z hfz hz.1 v
  rw [(gS).riemannianJacobian_eq_sqrt_det_inner, old.riemannianJacobian_eq_sqrt_det_inner,
    comp_apply]
  simp only [surgeryNeckMetric_inner_of_nonpos hq hz.2, hcomp]

/-- The area of a parametrization at height at least three agrees in the surgery and cap
metrics, including at singular points. -/
theorem parametricAreaOn_surgeryNeckMetric_of_three_le {φ : P → M} {U : Set P}
    (hφ : ∀ᵐ z ∂volume.restrict U, 3 ≤ s (φ z)) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(gS).toRiemannianMetric⟩
     parametricAreaOn I φ U) =
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cap.toRiemannianMetric⟩
       parametricAreaOn I φ U) := by
  let b := stdOrthonormalBasis ℝ P
  -- Use the same decidable equality as the area integral's Jacobian.
  let _ : DecidableEq (Fin (Module.finrank ℝ P)) := Classical.decEq _
  rw [(gS).parametricAreaOn_eq_lintegral b φ U,
    cap.parametricAreaOn_eq_lintegral b φ U]
  apply lintegral_congr_ae
  filter_upwards [hφ] with z hz
  rw [(gS).riemannianJacobian_eq_sqrt_det_inner, cap.riemannianJacobian_eq_sqrt_det_inner]
  simp only [surgeryNeckMetric_inner_of_three_le hz]

end Area

section Bounds

variable {n : ℕ∞ω} {g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)}
  {V : Set M} {U : ℝ} (hCε : 0 ≤ C * ε)

section Upper

variable
  (hcap : ∀ x ∈ V, ∀ v, neckCutoff (-2) (s x - 5 / 4) ≠ 1 →
    cap.inner x v v ≤ U * g.inner x v v)
  (hold : ∀ x ∈ V, ∀ v : TangentSpace I x, neckCutoff (-2) (s x - 5 / 4) ≠ 0 →
    old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ U * g.inner x v v)

include hCε hcap hold

private theorem inner_self_le_on_reference {x : M} (hx : x ∈ V) (v : TangentSpace I x) :
    (gS).inner x v v ≤ U * g.inner x v v :=
  (surgeryNeckMetric_inner_self_bounds (L := 0) v hCε
    (fun h ↦ ⟨cap.toRiemannianMetric.inner_self_nonneg x v, hcap x hx v h⟩)
    (fun h ↦ ⟨old.toRiemannianMetric.inner_self_nonneg (f x) _, hold x hx v h⟩)).2

/-- An upper quadratic comparison on the active metrics gives an upper length bound
for curves lying almost everywhere in the comparison region. -/
theorem pathELength_surgeryNeckMetric_le {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ᵐ t ∂volume.restrict (Ioo a b), γ t ∈ V) :
    pathELength I (toWithMetric gS ∘ γ) a b ≤
      ENNReal.ofReal (Real.sqrt U) * pathELength I (toWithMetric g ∘ γ) a b :=
  pathELength_toWithMetric_le_of_inner_le g gS (hγ.mono fun t ht ↦
    inner_self_le_on_reference hCε hcap hold ht (TauCeti.Manifold.curveVelocity I γ t))

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]

/-- An upper quadratic comparison on the active metrics gives an upper area bound
for parametrizations lying almost everywhere in the comparison region. -/
theorem parametricAreaOn_surgeryNeckMetric_le {φ : P → M} {D : Set P}
    (hφ : ∀ᵐ z ∂volume.restrict D, φ z ∈ V) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(gS).toRiemannianMetric⟩
     parametricAreaOn I φ D) ≤ ENNReal.ofReal (Real.sqrt U ^ Module.finrank ℝ P) *
      (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
       parametricAreaOn I φ D) :=
  g.parametricAreaOn_le_of_inner_le gS φ (hφ.mono fun _ hz v ↦
    inner_self_le_on_reference hCε hcap hold hz v)

end Upper

variable {L : ℝ}

section Lower

variable
  (hcap : ∀ x ∈ V, ∀ v, neckCutoff (-2) (s x - 5 / 4) ≠ 1 →
    L * g.inner x v v ≤ cap.inner x v v)
  (hold : ∀ x ∈ V, ∀ v : TangentSpace I x, neckCutoff (-2) (s x - 5 / 4) ≠ 0 →
    L * g.inner x v v ≤ old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v))

include hCε hcap hold

private theorem inner_self_lower_on_reference {x : M} (hx : x ∈ V) (v : TangentSpace I x) :
    Real.exp (-2 * (C * ε)) * L * g.inner x v v ≤ (gS).inner x v v := by
  rw [mul_assoc]
  exact (surgeryNeckMetric_inner_self_bounds
    (U := max (cap.inner x v v) (old.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v))) v hCε
    (fun h ↦ ⟨hcap x hx v h, le_max_left _ _⟩)
    (fun h ↦ ⟨hold x hx v h, le_max_right _ _⟩)).1

/-- A lower comparison on the active metrics bounds the reference length, allowing for
the conformal contraction in the surgery metric. -/
theorem pathELength_le_surgeryNeckMetric (hL : 0 < L)
    {γ : ℝ → M} {a b : ℝ} (hγ : ∀ᵐ t ∂volume.restrict (Ioo a b), γ t ∈ V) :
    pathELength I (toWithMetric g ∘ γ) a b ≤
      ENNReal.ofReal (Real.sqrt ((Real.exp (-2 * (C * ε)) * L)⁻¹)) *
        pathELength I (toWithMetric gS ∘ γ) a b := by
  have hpos := mul_pos (Real.exp_pos (-2 * (C * ε))) hL
  refine pathELength_toWithMetric_le_of_inner_le gS g ?_
  exact hγ.mono fun t ht ↦ (le_inv_mul_iff₀ hpos).2
    (inner_self_lower_on_reference hCε hcap hold ht (TauCeti.Manifold.curveVelocity I γ t))

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]

/-- A lower comparison on the active metrics bounds the reference area, with the inverse
length factor raised to the parameter dimension. -/
theorem parametricAreaOn_le_surgeryNeckMetric (hL : 0 < L)
    {φ : P → M} {D : Set P} (hφ : ∀ᵐ z ∂volume.restrict D, φ z ∈ V) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
     parametricAreaOn I φ D) ≤
      ENNReal.ofReal (Real.sqrt ((Real.exp (-2 * (C * ε)) * L)⁻¹) ^ Module.finrank ℝ P) *
        (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(gS).toRiemannianMetric⟩
         parametricAreaOn I φ D) := by
  have hpos := mul_pos (Real.exp_pos (-2 * (C * ε))) hL
  refine (gS).parametricAreaOn_le_of_inner_le g φ ?_
  exact hφ.mono fun _ hz v ↦ (le_inv_mul_iff₀ hpos).2
    (inner_self_lower_on_reference hCε hcap hold hz v)

end Lower

end Bounds

end Bundle.ContMDiffRiemannianMetric
