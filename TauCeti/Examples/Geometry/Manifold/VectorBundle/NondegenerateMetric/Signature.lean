/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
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
* The Euclidean metric `⟪x, y⟫` on `E` has signature `(dim E, 0)`; on a real Hilbert space it is
  strong.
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

/-- The Euclidean metric `⟪x, y⟫` on a real inner product space, as a constant metric of class
`C^k`. -/
def euclidean (k : ℕ∞ω) : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) k :=
  const (innerSL ℝ) (toBilinForm_innerSL (E := E) ▸ isSymm_innerₗ)
    (toBilinForm_innerSL (E := E) ▸ nondegenerate_inner)

/-- **Check.** A Euclidean metric has signature `(dim E, 0)`. -/
theorem signature_euclidean [FiniteDimensional ℝ E] (k : ℕ∞ω) (x : E) :
    (euclidean E k).signature x = (Module.finrank ℝ E, 0) := by
  rw [euclidean, signature_const, toBilinForm_innerSL,
    QuadraticForm.sigPos_eq_finrank_of_posDef posDef_toQuadraticMap_innerₗ,
    QuadraticForm.sigNeg_eq_zero_of_posDef posDef_toQuadraticMap_innerₗ]

/-- **Check.** The constant inner product on a real Hilbert space is a strong metric. -/
theorem isStrong_euclidean [CompleteSpace E] (k : ℕ∞ω) : (euclidean E k).IsStrong := by
  rw [euclidean, isStrong_const_iff]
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
  rw [minkowski, signature_const, toBilinForm_lorentzForm, sigPos_minkowskiForm,
    sigNeg_minkowskiForm]

/-- **Check.** The metric `−ts + ⟪x, y⟫` on `ℝ × E` is Lorentzian. -/
theorem isLorentzian_minkowski [FiniteDimensional ℝ E] (k : ℕ∞ω) :
    (minkowski E k).IsLorentzian :=
  (isLorentzian_iff_signature _).2 fun p ↦ by rw [signature_minkowski]

end Lorentzian

/-- The form `−dt²` on `ℝ` is the negated inner product of `ℝ`. -/
private theorem toBilinForm_neg_innerSL :
    (-innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).toBilinForm = -innerₗ ℝ := by
  refine LinearMap.ext₂ fun s t ↦ ?_
  simp [innerSL_apply_apply ℝ]

/-- The metric `−dt² − dx² + dy²` on `ℝ × (ℝ × ℝ)`, of class `C^k`: the orthogonal product of
`−dt²` with the Minkowski form `−dx² + dy²` on `ℝ × ℝ`. -/
def indexTwo (k : ℕ∞ω) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × (ℝ × ℝ))) (M := ℝ × (ℝ × ℝ)) k :=
  const ((-innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).prodForm lorentzForm)
    (by
      rw [ContinuousLinearMap.toBilinForm_prodForm, toBilinForm_neg_innerSL,
        toBilinForm_lorentzForm]
      exact LinearMap.BilinForm.isSymm_prod_iff.2
        ⟨LinearMap.BilinForm.isSymm_neg.2 isSymm_innerₗ, isSymm_minkowskiForm⟩)
    (by
      rw [ContinuousLinearMap.toBilinForm_prodForm, toBilinForm_neg_innerSL,
        toBilinForm_lorentzForm]
      exact LinearMap.BilinForm.nondegenerate_prod_iff.2
        ⟨BilinForm.nondegenerate_neg_iff.2 nondegenerate_inner,
          nondegenerate_minkowskiForm⟩)

/-- **Check.** `−dt² − dx² + dy²` has signature `(1, 2)`. -/
theorem signature_indexTwo (k : ℕ∞ω) (p : ℝ × (ℝ × ℝ)) :
    (indexTwo k).signature p = (1, 2) := by
  rw [indexTwo, signature_const, ContinuousLinearMap.toBilinForm_prodForm,
    toBilinForm_neg_innerSL, toBilinForm_lorentzForm, LinearMap.BilinForm.toQuadraticMap_prod,
    LinearMap.BilinMap.toQuadraticMap_neg, QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod,
    sigPos_neg, sigNeg_neg, sigPos_minkowskiForm, sigNeg_minkowskiForm,
    QuadraticForm.sigPos_eq_finrank_of_posDef posDef_toQuadraticMap_innerₗ,
    QuadraticForm.sigNeg_eq_zero_of_posDef posDef_toQuadraticMap_innerₗ, Module.finrank_self]

/-- **Check.** `−dt² − dx² + dy²` is nondegenerate of index two, so it is not Lorentzian. -/
theorem not_isLorentzian_indexTwo (k : ℕ∞ω) : ¬(indexTwo k).IsLorentzian := fun h ↦ by
  simpa [signature_indexTwo] using (isLorentzian_iff_signature _).1 h 0

/-- The product of two copies of the Minkowski form `−dt² + dx²` on `ℝ × ℝ`, a metric of class
`C^k` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
def splitProduct (k : ℕ∞ω) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))) (M := (ℝ × ℝ) × (ℝ × ℝ)) k :=
  const ((lorentzForm (E := ℝ)).prodForm lorentzForm)
    (by
      rw [ContinuousLinearMap.toBilinForm_prodForm, toBilinForm_lorentzForm]
      exact LinearMap.BilinForm.isSymm_prod_iff.2 ⟨isSymm_minkowskiForm, isSymm_minkowskiForm⟩)
    (by
      rw [ContinuousLinearMap.toBilinForm_prodForm, toBilinForm_lorentzForm]
      exact LinearMap.BilinForm.nondegenerate_prod_iff.2
        ⟨nondegenerate_minkowskiForm, nondegenerate_minkowskiForm⟩)

/-- **Check.** The product of two copies of `−dt² + dx²` has signature `(2, 2)`. -/
theorem signature_splitProduct (k : ℕ∞ω) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    (splitProduct k).signature p = (2, 2) := by
  rw [splitProduct, signature_const, ContinuousLinearMap.toBilinForm_prodForm,
    toBilinForm_lorentzForm, LinearMap.BilinForm.toQuadraticMap_prod, QuadraticForm.sigPos_prod,
    QuadraticForm.sigNeg_prod, sigPos_minkowskiForm, sigNeg_minkowskiForm, Module.finrank_self]

end TauCeti.Examples.NondegenerateMetricSignature
