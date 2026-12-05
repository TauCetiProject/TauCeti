/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.LipschitzFilling
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Lipschitz

/-!
# Filling area of a sphere map

The filling area of a continuous map from the unit sphere is the infimum of
the parametric areas of its Lipschitz fillings on the closed unit ball. For
a circle, an admissible filling has finite area. A `C^1` circle map has finite
filling area exactly when it is nullhomotopic.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, proof of Lemma 19.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal

namespace ContinuousMap

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

variable (I) in
/-- Areas of the Lipschitz fillings of `f` with its prescribed boundary values. -/
def diskFillingAreas (f : C(sphere (0 : F) 1, M)) : Set ℝ≥0∞ :=
  {a | ∃ (g : F → M) (L : ℝ≥0), LipschitzOnWith L g (closedBall 0 1) ∧
    (∀ x : sphere (0 : F) 1, g x = f x) ∧ parametricAreaOn I g (closedBall 0 1) = a}

/-- Membership is witnessed by a Lipschitz disk with the prescribed trace and area. -/
@[simp]
theorem mem_diskFillingAreas_iff {f : C(sphere (0 : F) 1, M)} {a : ℝ≥0∞} :
    a ∈ f.diskFillingAreas I ↔
      ∃ (g : F → M) (L : ℝ≥0), LipschitzOnWith L g (closedBall 0 1) ∧
        (∀ x : sphere (0 : F) 1, g x = f x) ∧ parametricAreaOn I g (closedBall 0 1) = a :=
  Iff.rfl

variable (I) in
/-- Infimum of the areas of Lipschitz disks spanning `f`, with value `⊤` when there are none. -/
def fillingArea (f : C(sphere (0 : F) 1, M)) : ℝ≥0∞ :=
  sInf (f.diskFillingAreas I)

/-- The filling area is the infimum over all admissible disk areas. -/
theorem fillingArea_eq_sInf (f : C(sphere (0 : F) 1, M)) :
    f.fillingArea I = sInf (f.diskFillingAreas I) := by
  rw [fillingArea]

/-- A lower bound for every admissible disk is a lower bound for the filling area. -/
theorem le_fillingArea_iff {f : C(sphere (0 : F) 1, M)} {a : ℝ≥0∞} :
    a ≤ f.fillingArea I ↔
      ∀ (g : F → M) (L : ℝ≥0), LipschitzOnWith L g (closedBall 0 1) →
        (∀ x : sphere (0 : F) 1, g x = f x) → a ≤ parametricAreaOn I g (closedBall 0 1) := by
  rw [fillingArea_eq_sInf, le_sInf_iff]
  constructor
  · exact fun h g L hg heq ↦ h _ (mem_diskFillingAreas_iff.mpr ⟨g, L, hg, heq, rfl⟩)
  · intro h _ ha
    obtain ⟨g, L, hg, heq, rfl⟩ := mem_diskFillingAreas_iff.mp ha
    exact h g L hg heq

/-- The filling-area infimum is bounded by the area of each admissible disk. -/
theorem fillingArea_le {f : C(sphere (0 : F) 1, M)} {g : F → M} {L : ℝ≥0}
    (hg : LipschitzOnWith L g (closedBall 0 1)) (heq : ∀ x : sphere (0 : F) 1, g x = f x) :
    f.fillingArea I ≤ parametricAreaOn I g (closedBall 0 1) :=
  sInf_le ⟨g, L, hg, heq, rfl⟩

/-- A strict upper bound for the infimum is attained as a strict bound for some filling. -/
theorem exists_parametricAreaOn_lt_of_fillingArea_lt {f : C(sphere (0 : F) 1, M)} {a : ℝ≥0∞}
    (ha : f.fillingArea I < a) :
    ∃ (g : F → M) (L : ℝ≥0), LipschitzOnWith L g (closedBall 0 1) ∧
      (∀ x : sphere (0 : F) 1, g x = f x) ∧ parametricAreaOn I g (closedBall 0 1) < a := by
  obtain ⟨_, ⟨g, L, hg, heq, rfl⟩, hlt⟩ := sInf_lt_iff.mp ha
  exact ⟨g, L, hg, heq, hlt⟩

/-- Finite filling area implies nullhomotopy by restriction to the closed ball. -/
theorem nullhomotopic_of_fillingArea_lt_top {f : C(sphere (0 : F) 1, M)}
    (hf : f.fillingArea I < ⊤) : f.Nullhomotopic := by
  obtain ⟨g, _, hg, heq, _⟩ := exists_parametricAreaOn_lt_of_fillingArea_lt hf
  exact f.nullhomotopic_iff_exists_extension_closedBall.2
    ⟨⟨_, hg.to_restrict.continuous⟩, heq⟩

section Lipschitz

variable [IsManifold I 1 M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A single Lipschitz filling of a circle makes the filling-area infimum finite. -/
theorem fillingArea_lt_top_of_lipschitzOnWith (b : OrthonormalBasis (Fin 2) ℝ F)
    {f : C(sphere (0 : F) 1, M)} {g : F → M} {L : ℝ≥0}
    (hg : LipschitzOnWith L g (closedBall 0 1)) (heq : ∀ x : sphere (0 : F) 1, g x = f x) :
    f.fillingArea I < ⊤ :=
  (fillingArea_le hg heq).trans_lt (parametricAreaOn_lt_top_of_isCompact_convex b
    (isCompact_closedBall _ _) (convex_closedBall _ _) hg)

end Lipschitz

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A `C^1` circle map has finite filling area exactly when it is nullhomotopic. -/
theorem fillingArea_lt_top_iff_nullhomotopic
    [Fact (Module.finrank ℝ F = 1 + 1)]
    {f : C(sphere (0 : F) 1, M)} (hf : ContMDiff (𝓡 1) I 1 f) :
    f.fillingArea I < ⊤ ↔ f.Nullhomotopic := by
  refine ⟨nullhomotopic_of_fillingArea_lt_top, ?_⟩
  intro hnull
  let b : OrthonormalBasis (Fin 2) ℝ F :=
    (stdOrthonormalBasis ℝ F).reindex (finCongr Fact.out)
  obtain ⟨g, L, _, hg, heq⟩ := f.exists_contMDiff_lipschitzOnWith_extension le_rfl hf hnull
  exact fillingArea_lt_top_of_lipschitzOnWith b hg heq

end ContinuousMap
