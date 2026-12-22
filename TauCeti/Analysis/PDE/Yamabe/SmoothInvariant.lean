/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.FirstEigenvalue
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Basic
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-!
# The smooth Yamabe invariant

Let `M` be a closed smooth manifold of dimension `n > 2`. For a smooth Riemannian metric `g` on
`M`, the Yamabe invariant `Y(M, [g])` is the infimum of the weak Yamabe quotient over the nonzero
elements of `H¹(M, g)`; it depends only on the conformal class `[g]`. The **smooth Yamabe
invariant**, or **σ-invariant**, of Kobayashi and Schoen is
`σ(M) = sup_g Y(M, [g])`, the supremum over all smooth Riemannian metrics on `M`
(`TauCeti.Yamabe.smoothYamabeInvariant`). Here a metric `g` acts through the copy
`TauCeti.WithMetric g` of `M`, so that no metric instance is fixed on `M` itself.

We prove:

* **Aubin's bound** `σ(M) ≤ Y(Sⁿ) = n (n - 1) |Sⁿ| ^ (2 / n)`
  (`smoothYamabeInvariant_le_sphereYamabeConstant`), from Aubin's bound `Y(M, [g]) ≤ Y(Sⁿ)` for
  each metric, and the bound `Y(M, [g]) ≤ σ(M)` for every metric `g`
  (`sInf_weakYamabeQuotient_le_smoothYamabeInvariant`).
* **Diffeomorphism invariance**: diffeomorphic closed manifolds have the same smooth Yamabe
  invariant (`Diffeomorph.smoothYamabeInvariant_eq`), since a diffeomorphism `Φ` is a Riemannian
  isometry from `Φ^* g` to `g`.
* **The positive case of the trichotomy**: on a connected closed manifold, `Y(M, [g]) > 0` if and
  only if `[g]` contains a metric of positive scalar curvature
  (`sInf_weakYamabeQuotient_pos_iff_exists_mem_conformalClass_hasPositiveScalarCurvature`). If
  `Y(M, [g]) > 0`, the first eigenvalue `λ₁` of the conformal Laplacian `L_g` is positive, and for
  the positive first eigenfunction `φ` of `L_g` the metric `φ ^ (4 / (n - 2)) g` has scalar
  curvature `λ₁ φ ^ (-4 / (n - 2)) > 0`.
* **The sign of `σ`**: `σ(M) > 0` if and only if `M` carries a metric of positive scalar curvature
  (`smoothYamabeInvariant_pos_iff`).

## References

* O. Kobayashi, *Scalar curvature of a metric with unit volume*, Math. Ann. 279 (1987), 253–265.
* R. Schoen, *Variational theory for the total scalar curvature functional for Riemannian metrics
  and related topics*, in *Topics in Calculus of Variations*, Lecture Notes in Math. 1365,
  Springer (1989), 120–154.
* B. Ammann, M. Dahl, E. Humbert, *Smooth Yamabe invariant and surgery*, J. Differential Geom.
  94 (2013), 1–58, §1.
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), 37–91,
  Lemma 3.4 (Aubin's bound) and the sign of `λ₁(L_g)`.
-/

public section

open Bundle Module Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]

/-! ### Positive Yamabe invariant and positive scalar curvature -/

/-- **The positive case of the Yamabe trichotomy.** On a connected closed manifold of dimension
`n > 2`, the Yamabe invariant `Y(M, [g])` of a smooth metric `g` is positive if and only if the
conformal class of `g` contains a metric of positive scalar curvature. -/
theorem sInf_weakYamabeQuotient_pos_iff_exists_mem_conformalClass_hasPositiveScalarCurvature
    [I.Boundaryless] [ConnectedSpace M] (hn : 2 < finrank ℝ E)
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} :
    0 < sInf (weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g) | w ≠ 0}) ↔
      ∃ g' ∈ g.conformalClass, g'.HasPositiveScalarCurvature := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  constructor
  · intro hY
    -- Install `g` on `M`, where the Yamabe invariant is the one of `WithMetric g`.
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      instIsContMDiffRiemannianBundle g
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    rw [sInf_weakYamabeQuotient_eq_of_riemannianIsometry (WithMetric.riemannianIsometry g)] at hY
    -- The first eigenvalue of `L_g` has the sign of the Yamabe invariant.
    have hlam : 0 < firstEigenvalue I M := by
      have hsign := sign_sInf_weakYamabeQuotient_eq (I := I) (M := M) hn
      rw [sign_pos hY] at hsign
      exact sign_eq_one_iff.1 hsign.symm
    obtain ⟨φ, hφ_pos, hφ, -⟩ := exists_pos_conformalLaplacian_eq_firstEigenvalue_mul (I := I)
      (M := M) hn
    let p := 4 / ((finrank ℝ E : ℝ) - 2)
    refine ⟨g.rescale (fun x ↦ φ x ^ p)
      (φ.contMDiff.rpow_const_of_ne (fun x ↦ (hφ_pos x).ne') p)
      (fun x ↦ Real.rpow_pos_of_pos (hφ_pos x) p), g.rescale_mem_conformalClass,
      (ContMDiffRiemannianMetric.hasPositiveScalarCurvature_iff _).2 fun x ↦ ?_⟩
    rw [g.scalarCurvature_rescale_of_conformalLaplacian_eq_mul hφ_pos (hφ x)]
    exact mul_pos hlam (Real.rpow_pos_of_pos (hφ_pos x) _)
  · rintro ⟨g', hg', hS⟩
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      instIsContMDiffRiemannianBundle g'
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g'.toContinuousRiemannianMetric
    rw [← sInf_weakYamabeQuotient_eq_of_mem_conformalClass (by omega) hg',
      sInf_weakYamabeQuotient_eq_of_riemannianIsometry (WithMetric.riemannianIsometry g')]
    exact sInf_weakYamabeQuotient_pos_of_scalarCurvature_pos hn fun x ↦ by
      rw [← g'.scalarCurvature_def x]
      exact (ContMDiffRiemannianMetric.hasPositiveScalarCurvature_iff g').1 hS x

/-! ### The smooth Yamabe invariant -/

variable (I M) in
/-- The **smooth Yamabe invariant** `σ(M) = sup_g Y(M, [g])` of a closed manifold `M`: the
supremum, over all smooth Riemannian metrics `g` on `M`, of the Yamabe invariant `Y(M, [g])`, the
infimum of the weak Yamabe quotient over the nonzero elements of `H¹(M, g)`.

In dimension `n > 2` the supremum is bounded by `Y(Sⁿ)`
(`TauCeti.Yamabe.smoothYamabeInvariant_le_sphereYamabeConstant`). -/
def smoothYamabeInvariant : ℝ :=
  ⨆ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
    sInf (weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g) | w ≠ 0})

variable (I M) in
/-- Unfolding lemma for `TauCeti.Yamabe.smoothYamabeInvariant`. -/
theorem smoothYamabeInvariant_def :
    smoothYamabeInvariant I M =
      ⨆ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        sInf (weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g) | w ≠ 0}) :=
  (rfl)

variable [I.Boundaryless]

/-- On a closed manifold of dimension `n > 2`, the Yamabe invariants of the smooth metrics are
bounded above, by Aubin's bound `Y(M, [g]) ≤ Y(Sⁿ)`. -/
private theorem bddAbove_range_sInf_weakYamabeQuotient (hn : 2 < finrank ℝ E) :
    BddAbove (range fun g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) ↦
      sInf (weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g) | w ≠ 0})) := by
  refine ⟨sphereYamabeConstant (finrank ℝ E), ?_⟩
  rintro _ ⟨g, rfl⟩
  exact sInf_weakYamabeQuotient_le_sphereYamabeConstant hn

/-- On a closed manifold of dimension `n > 2`, the Yamabe invariant `Y(M, [g])` of every smooth
metric `g` is at most the smooth Yamabe invariant `σ(M)`. -/
theorem sInf_weakYamabeQuotient_le_smoothYamabeInvariant (hn : 2 < finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    sInf (weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g) | w ≠ 0}) ≤
      smoothYamabeInvariant I M :=
  le_ciSup (bddAbove_range_sInf_weakYamabeQuotient hn) g

/-- **Aubin's bound for the smooth Yamabe invariant.** On a closed manifold of dimension `n > 2`,
`σ(M) ≤ Y(Sⁿ) = n (n - 1) |Sⁿ| ^ (2 / n)`. -/
theorem smoothYamabeInvariant_le_sphereYamabeConstant (hn : 2 < finrank ℝ E) :
    smoothYamabeInvariant I M ≤ sphereYamabeConstant (finrank ℝ E) :=
  Real.iSup_le (fun _ ↦ sInf_weakYamabeQuotient_le_sphereYamabeConstant hn)
    (sphereYamabeConstant_pos (by omega)).le

/-- **The sign of the smooth Yamabe invariant.** A connected closed manifold of dimension `n > 2`
has positive smooth Yamabe invariant `σ(M)` if and only if it carries a smooth metric of positive
scalar curvature. -/
theorem smoothYamabeInvariant_pos_iff [ConnectedSpace M] (hn : 2 < finrank ℝ E) :
    0 < smoothYamabeInvariant I M ↔
      ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        g.HasPositiveScalarCurvature := by
  constructor
  · intro hσ
    rcases isEmpty_or_nonempty (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      with hE | hE
    · rw [smoothYamabeInvariant_def, Real.iSup_of_isEmpty] at hσ
      exact (lt_irrefl 0 hσ).elim
    obtain ⟨g, hg⟩ := exists_lt_of_lt_ciSup hσ
    obtain ⟨g', -, hg'⟩ :=
      (sInf_weakYamabeQuotient_pos_iff_exists_mem_conformalClass_hasPositiveScalarCurvature
        hn).1 hg
    exact ⟨g', hg'⟩
  · rintro ⟨g, hg⟩
    exact ((sInf_weakYamabeQuotient_pos_iff_exists_mem_conformalClass_hasPositiveScalarCurvature
      hn).2 ⟨g, g.self_mem_conformalClass, hg⟩).trans_le
        (sInf_weakYamabeQuotient_le_smoothYamabeInvariant hn g)

end TauCeti.Yamabe

namespace Diffeomorph

open TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [CompactSpace N]
  [IsManifold I' ∞ N]

/-- Every Yamabe invariant of a smooth metric on `N` is the Yamabe invariant of its pullback along
a diffeomorphism `Φ : M → N`. -/
private theorem range_sInf_weakYamabeQuotient_subset (Φ : M ≃ₘ^∞⟮I, I'⟯ N) :
    (range fun g : ContMDiffRiemannianMetric I' ∞ E (fun y : N ↦ TangentSpace I' y) ↦
      sInf (weakYamabeQuotient I' '' {w : SobolevH1 I' (WithMetric g) | w ≠ 0})) ⊆
    range fun g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) ↦
      sInf (weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g) | w ≠ 0}) := by
  rintro _ ⟨g, rfl⟩
  have hΦ : ContMDiff I I' (∞ + 1) Φ := by simpa using Φ.contMDiff
  have hinj (x : M) : Function.Injective (mfderiv I I' Φ x) :=
    (Φ.isInvertible_mfderiv (by simp) (x := x)).injective
  exact ⟨g.pullback Φ hΦ hinj, sInf_weakYamabeQuotient_eq_of_riemannianIsometry
    (Φ.withMetricPullbackRiemannianIsometry g hΦ hinj)⟩

/-- **Diffeomorphism invariance of the smooth Yamabe invariant.** Diffeomorphic closed manifolds
have the same smooth Yamabe invariant. -/
theorem smoothYamabeInvariant_eq (Φ : M ≃ₘ^∞⟮I, I'⟯ N) :
    smoothYamabeInvariant I M = smoothYamabeInvariant I' N := by
  rw [smoothYamabeInvariant_def, smoothYamabeInvariant_def, iSup, iSup]
  exact congrArg sSup ((range_sInf_weakYamabeQuotient_subset Φ.symm).antisymm
    (range_sInf_weakYamabeQuotient_subset Φ))

end Diffeomorph
