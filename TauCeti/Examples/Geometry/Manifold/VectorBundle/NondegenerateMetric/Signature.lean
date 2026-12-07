/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import TauCeti.Analysis.Normed.Operator.Bilinear
public import TauCeti.Geometry.Manifold.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
public import TauCeti.LinearAlgebra.BilinearForm.Basic
public import TauCeti.LinearAlgebra.BilinearForm.ContinuousProd
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Signatures of constant metrics

Examples of constant nondegenerate metrics on normed spaces, which are
`ContMDiffNondegenerateMetric`s of every regularity class `C^k`, and their signatures.

* For a finite-dimensional real inner product space `E`, the Minkowski metric
  `((t, x), (s, y)) ↦ −ts + ⟪x, y⟫` on `ℝ × E`, given by the Lorentz form `TauCeti.lorentzForm`,
  has signature `(dim E, 1)`, so it is Lorentzian.
* The Euclidean metric `⟪x, y⟫` on `E`, Mathlib's `riemannianMetricVectorSpace E`, has signature
  `(dim E, 0)`; on a real Hilbert space it is strong.
* `−dt² − dx² + dy²` on `ℝ × (ℝ × ℝ)` is nondegenerate of signature `(1, 2)`, so it is not
  Lorentzian.
* The product of two copies of `−dt² + dx²` has signature `(2, 2)`.

The last two forms are orthogonal products `ContinuousLinearMap.prodForm`, whose inertia indices
add (`QuadraticForm.sigPos_prod`).
-/

public section

noncomputable section

open TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Examples.NondegenerateMetricSignature

/-! ### Euclidean metrics -/

section Euclidean

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean metric `⟪x, y⟫` on a real inner product space: the standard Riemannian metric
`riemannianMetricVectorSpace E`, as a nondegenerate metric of class `C^k`. -/
def euclidean (k : ℕ∞ω) : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) k :=
  ((riemannianMetricVectorSpace E).ofLE le_top).toNondegenerateMetric

/-- The Euclidean metric is the constant metric `innerSL ℝ`. -/
private theorem euclidean_eq_const (k : ℕ∞ω) :
    euclidean E k = const (innerSL ℝ) (toBilinForm_innerSL (E := E) ▸ isSymm_innerₗ)
      (toBilinForm_innerSL (E := E) ▸ nondegenerate_inner) :=
  ContMDiffNondegenerateMetric.ext fun _ _ _ ↦ by
    simp only [euclidean, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      Bundle.ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner, const_apply]
    -- `fromTangentSpace` is the identity of `E`.
    rfl

/-- **Check.** A Euclidean metric has signature `(dim E, 0)`. -/
theorem signature_euclidean [FiniteDimensional ℝ E] (k : ℕ∞ω) (x : E) :
    (euclidean E k).signature x = (Module.finrank ℝ E, 0) := by
  rw [euclidean_eq_const, signature_const]
  simp [QuadraticForm.sigPos_eq_finrank_of_posDef posDef_toQuadraticMap_innerₗ,
    QuadraticForm.sigNeg_eq_zero_of_posDef posDef_toQuadraticMap_innerₗ]

/-- **Check.** The inner product on a real Hilbert space is a strong metric. -/
theorem isStrong_euclidean [CompleteSpace E] (k : ℕ∞ω) : (euclidean E k).IsStrong := by
  rw [euclidean_eq_const, isStrong_const_iff]
  exact ⟨(InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv, by
    ext x y
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply ℝ]⟩

end Euclidean

/-! ### Lorentzian and other signatures -/

section Lorentzian

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Minkowski metric `((t, x), (s, y)) ↦ −ts + ⟪x, y⟫` on `ℝ × E`, of class `C^k`. -/
def minkowski (k : ℕ∞ω) : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × E)) (M := ℝ × E) k :=
  const lorentzForm (toBilinForm_lorentzForm (E := E) ▸ isSymm_minkowskiForm)
    (toBilinForm_lorentzForm (E := E) ▸ nondegenerate_minkowskiForm)

/-- The Minkowski metric pairs `(t, x)` and `(s, y)` to `−ts + ⟪x, y⟫`. -/
@[simp]
theorem minkowski_apply (k : ℕ∞ω) (p : ℝ × E) (u v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    minkowski E k p u v = -(u.1 * v.1) + ⟪u.2, v.2⟫_ℝ := by
  rw [minkowski, const_apply, neg_add_eq_sub]
  -- `lorentzForm_apply` read at `u v : TangentSpace 𝓘(ℝ, ℝ × E) p = ℝ × E`.
  exact lorentzForm_apply u v

/-- **Check.** For a finite-dimensional real inner product space `E`, the metric
`−ts + ⟪x, y⟫` on `ℝ × E` has signature `(dim E, 1)`. -/
theorem signature_minkowski [FiniteDimensional ℝ E] (k : ℕ∞ω) (p : ℝ × E) :
    (minkowski E k).signature p = (Module.finrank ℝ E, 1) := by
  rw [minkowski, signature_const]
  simp [toBilinForm_lorentzForm]

/-- **Check.** The metric `−ts + ⟪x, y⟫` on `ℝ × E` is Lorentzian. -/
theorem isLorentzian_minkowski [FiniteDimensional ℝ E] (k : ℕ∞ω) :
    (minkowski E k).IsLorentzian :=
  (isLorentzian_iff_signature _).2 fun p ↦ by rw [signature_minkowski]

end Lorentzian

/-- The metric `−dt² − dx² + dy²` on `ℝ × (ℝ × ℝ)`, of class `C^k`: the orthogonal product of
`−dt²` with the Minkowski form `−dx² + dy²` on `ℝ × ℝ`. -/
def indexTwo (k : ℕ∞ω) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × (ℝ × ℝ))) (M := ℝ × (ℝ × ℝ)) k :=
  -- `innerSL ℝ` is semilinear over `starRingEnd ℝ`, so `simp` cannot match
  -- `ContinuousLinearMap.toBilinForm_neg` on its negation; `rw` can.
  const ((-innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).prodForm lorentzForm)
    (by
      rw [ContinuousLinearMap.toBilinForm_prodForm, ContinuousLinearMap.toBilinForm_neg]
      simp [LinearMap.BilinForm.isSymm_prod_iff, toBilinForm_lorentzForm, isSymm_innerₗ,
        isSymm_minkowskiForm])
    (by
      rw [ContinuousLinearMap.toBilinForm_prodForm, ContinuousLinearMap.toBilinForm_neg]
      simp [LinearMap.BilinForm.nondegenerate_prod_iff, toBilinForm_lorentzForm,
        nondegenerate_inner, nondegenerate_minkowskiForm])

/-- **Check.** `−dt² − dx² + dy²` has signature `(1, 2)`. -/
theorem signature_indexTwo (k : ℕ∞ω) (p : ℝ × (ℝ × ℝ)) :
    (indexTwo k).signature p = (1, 2) := by
  rw [indexTwo, signature_const, ContinuousLinearMap.toBilinForm_prodForm,
    ContinuousLinearMap.toBilinForm_neg]
  simp [toBilinForm_lorentzForm,
    QuadraticForm.sigPos_eq_finrank_of_posDef posDef_toQuadraticMap_innerₗ,
    QuadraticForm.sigNeg_eq_zero_of_posDef posDef_toQuadraticMap_innerₗ]

/-- **Check.** `−dt² − dx² + dy²` is nondegenerate of index two, so it is not Lorentzian. -/
theorem not_isLorentzian_indexTwo (k : ℕ∞ω) : ¬(indexTwo k).IsLorentzian := fun h ↦ by
  simpa [signature_indexTwo] using (isLorentzian_iff_signature _).1 h 0

/-- The product of two copies of the Minkowski form `−dt² + dx²` on `ℝ × ℝ`, a metric of class
`C^k` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
def splitProduct (k : ℕ∞ω) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))) (M := (ℝ × ℝ) × (ℝ × ℝ)) k :=
  const ((lorentzForm (E := ℝ)).prodForm lorentzForm)
    (by simp [LinearMap.BilinForm.isSymm_prod_iff, toBilinForm_lorentzForm, isSymm_minkowskiForm])
    (by simp [LinearMap.BilinForm.nondegenerate_prod_iff, toBilinForm_lorentzForm,
      nondegenerate_minkowskiForm])

/-- **Check.** The product of two copies of `−dt² + dx²` has signature `(2, 2)`. -/
theorem signature_splitProduct (k : ℕ∞ω) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    (splitProduct k).signature p = (2, 2) := by
  rw [splitProduct, signature_const]
  simp [toBilinForm_lorentzForm]

end TauCeti.Examples.NondegenerateMetricSignature
