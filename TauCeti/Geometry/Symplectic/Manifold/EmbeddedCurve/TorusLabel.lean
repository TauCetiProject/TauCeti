/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
public import TauCeti.Geometry.Symplectic.JHolomorphic.TorusWeight
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic

/-!
# The label and the weights of a torus in a four-manifold

Taubes's weighted count of pseudoholomorphic curves in a symplectic four-manifold `X` runs over
configurations of embedded images `S ⊆ X` with multiplicities, and an embedded square-zero torus
taken `m` times contributes the weight `w_(σ, i)(m)` of its label `(σ, i)`. The label is read off a
uniformization `ℂ ⧸ Λ` of the torus, a parametrization and a frame of its normal line
(`TauCeti.NormallyFramedTorus.label`), and it depends only on the image
(`TauCeti.NormallyFramedTorus.label_eq_of_range_eq`). This file attaches the label and the weights
to the subset `S` itself, in the form in which `TauCeti.configurationCount` takes its weights, a
function of the subset and of the multiplicity.

## Main definitions

* `TauCeti.embeddedTorusLabel J hW S`: the label `(σ, i)` of a subset `S` of `X`.
* `TauCeti.embeddedTorusWeight J hW S m`: its weight in multiplicity `m`.

## Main results

* `TauCeti.NormallyFramedTorus.isEmbeddedPseudoholomorphicImage`: the image of a framed torus is an
  embedded pseudoholomorphic image, one of the candidates of the count.
* `TauCeti.embeddedTorusLabel_range`, `TauCeti.embeddedTorusWeight_range`: the label and the weights
  of the image of a framed torus are those of the framed torus.
* `TauCeti.embeddedTorusWeight_range_of_torusConjCoeff_eq_zero`: a nondegenerate torus with
  complex-linear normal operator has weight `1` in every multiplicity.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti

section Image

variable {W H' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  {X : Type} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}

/-- The image of a framed pseudoholomorphic torus is an embedded pseudoholomorphic image. -/
theorem NormallyFramedTorus.isEmbeddedPseudoholomorphicImage (T : NormallyFramedTorus J hW) :
    IsEmbeddedPseudoholomorphicImage J (range T.toSmoothEmbedding) :=
  isEmbeddedPseudoholomorphicImage_iff.2 ⟨{
     carrier := ℂ ⧸ T.lattice
     toFun := T.toSmoothEmbedding
     isImmersion := T.toSmoothEmbedding.isImmersion.of_le (by simp)
     injective := T.toSmoothEmbedding.isSmoothEmbedding_toFun.isEmbedding.injective
     isPseudoholomorphic := T.isPseudoholomorphic }, rfl⟩

end Image

variable {W H' X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]

section Defs

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  (J : SmoothAlmostComplexStructure I' X) (hW : finrank ℝ W = 4)

open Classical in
/-- **The label `(σ, i)` of a torus in a four-manifold**, attached to its image `S`: the label of
any framed pseudoholomorphic torus with image `S` (`TauCeti.embeddedTorusLabel_range`). It is `0`
for a subset which is not such an image (`TauCeti.embeddedTorusLabel_of_not`). -/
def embeddedTorusLabel (S : Set X) : SignType × Fin 4 :=
  if h : ∃ T : NormallyFramedTorus J hW, range T.toSmoothEmbedding = S then h.choose.label else 0

/-- **The weight of a torus in a four-manifold** taken with multiplicity `m`: the local weight
`w_(σ, i)(m)` (`TauCeti.torusWeight`) of the label `(σ, i)` of its image `S`. It is meaningful for
the images of framed tori whose sign `σ` is not `0`. -/
def embeddedTorusWeight (S : Set X) (m : ℕ) : ℤ :=
  torusWeight (decide ((embeddedTorusLabel J hW S).1 = 1)) (embeddedTorusLabel J hW S).2 m

theorem embeddedTorusWeight_def (S : Set X) (m : ℕ) :
    embeddedTorusWeight J hW S m =
      torusWeight (decide ((embeddedTorusLabel J hW S).1 = 1)) (embeddedTorusLabel J hW S).2 m :=
  (rfl)

/-- A subset taken with multiplicity `0` has weight `1`. -/
@[simp]
theorem embeddedTorusWeight_zero (S : Set X) : embeddedTorusWeight J hW S 0 = 1 :=
  torusWeight_zero _ _

variable {J hW}

/-- **The label of the image of a framed torus** is the label of the framed torus. -/
@[simp]
theorem embeddedTorusLabel_range (T : NormallyFramedTorus J hW) :
    embeddedTorusLabel J hW (range T.toSmoothEmbedding) = T.label := by
  have h : ∃ T' : NormallyFramedTorus J hW,
    range T'.toSmoothEmbedding = range T.toSmoothEmbedding := ⟨T, rfl⟩
  rw [embeddedTorusLabel, dite_eq_left h]
  exact NormallyFramedTorus.label_eq_of_range_eq h.choose_spec

theorem embeddedTorusLabel_of_not {S : Set X}
    (hS : ¬∃ T : NormallyFramedTorus J hW, range T.toSmoothEmbedding = S) :
    embeddedTorusLabel J hW S = 0 :=
  dite_eq_right hS

/-- **The weight of the image of a framed torus** is the weight of the label of the framed torus. -/
@[simp]
theorem embeddedTorusWeight_range (T : NormallyFramedTorus J hW) (m : ℕ) :
    embeddedTorusWeight J hW (range T.toSmoothEmbedding) m =
      torusWeight (decide (T.label.1 = 1)) T.label.2 m := by
  rw [embeddedTorusWeight_def, embeddedTorusLabel_range]

/-- **A nondegenerate torus with complex-linear normal operator has weight `1`** in every
multiplicity: its label is `(+, 0)`. -/
theorem embeddedTorusWeight_range_of_torusConjCoeff_eq_zero (T : NormallyFramedTorus J hW)
    (h : ∀ x, torusConjCoeff T.normalOperator x = 0) (h₀ : T.twistSign 0 ≠ 0) (m : ℕ) :
    embeddedTorusWeight J hW (range T.toSmoothEmbedding) m = 1 := by
  rw [embeddedTorusWeight_range, T.label_eq_of_torusConjCoeff_eq_zero h h₀]
  simp

end Defs

section Metric

variable (J : SmoothAlmostComplexStructure I' X) (hW : finrank ℝ W = 4)

/-- **The label of a torus in a four-manifold does not depend on the metric.** -/
theorem embeddedTorusLabel_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I' y))
    (hg : letI := g; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y))
    (S : Set X) :
    (letI := g; embeddedTorusLabel J hW S) = (letI := g'; embeddedTorusLabel J hW S) := by
  by_cases hS : ∃ T : NormallyFramedTorus J hW, range T.toSmoothEmbedding = S
  · obtain ⟨T, rfl⟩ := hS
    exact (letI := g; embeddedTorusLabel_range T).trans
      ((T.label_congr_riemannianBundle g g' hg hg').trans
        (letI := g'; embeddedTorusLabel_range T).symm)
  · exact (letI := g; embeddedTorusLabel_of_not hS).trans
      (letI := g'; embeddedTorusLabel_of_not hS).symm

end Metric

end TauCeti
