/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Signatures of constant metrics

Checks of SemiRiemannianFoundations §2.2 for constant metrics on normed spaces, which are metrics
of every regularity class `C^k` in the shared carrier.

* For a finite-dimensional real inner product space `E`, the metric
  `((t, x), (s, y)) ↦ −ts + ⟪x, y⟫` on `ℝ × E` has signature `(dim E, 1)`, so it is Lorentzian.
* The Euclidean metric `⟪x, y⟫` on `E` has signature `(dim E, 0)`; on a real Hilbert space it is
  strong.
* `−dt² − dx² + dy²` on `ℝ × (ℝ × ℝ)` is nondegenerate of signature `(1, 2)`, so it is not
  Lorentzian.
* The product of two copies of `−dt² + dx²` has signature `(2, 2)`.

The forms are built as orthogonal products `B ⊕ B'` of continuous bilinear forms, whose quadratic
forms are the products of quadratic forms, so their inertia indices add (`sigPos_prod`).
-/

public section

noncomputable section

open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Examples.NondegenerateMetricSignature

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The orthogonal product `((v, w), (v', w')) ↦ B v v' + B' w w'` of two continuous bilinear
forms. -/
def prodForm (B : V →L[ℝ] V →L[ℝ] ℝ) (B' : W →L[ℝ] W →L[ℝ] ℝ) :
    V × W →L[ℝ] V × W →L[ℝ] ℝ :=
  B.bilinearComp (ContinuousLinearMap.fst ℝ V W) (ContinuousLinearMap.fst ℝ V W) +
    B'.bilinearComp (ContinuousLinearMap.snd ℝ V W) (ContinuousLinearMap.snd ℝ V W)

/-- The orthogonal product pairs the components separately. -/
@[simp]
theorem prodForm_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (B' : W →L[ℝ] W →L[ℝ] ℝ) (p q : V × W) :
    prodForm B B' p q = B p.1 q.1 + B' p.2 q.2 :=
  (rfl)

/-- The orthogonal product of symmetric forms is symmetric. -/
theorem isSymm_prodForm {B : V →L[ℝ] V →L[ℝ] ℝ} {B' : W →L[ℝ] W →L[ℝ] ℝ}
    (hB : B.toBilinForm.IsSymm) (hB' : B'.toBilinForm.IsSymm) :
    (prodForm B B').toBilinForm.IsSymm :=
  ⟨fun p q ↦ by
    simpa [ContinuousLinearMap.toBilinForm] using
      congrArg₂ (· + ·) (hB.eq p.1 q.1) (hB'.eq p.2 q.2)⟩

/-- The orthogonal product of nondegenerate forms is nondegenerate. -/
theorem nondegenerate_prodForm {B : V →L[ℝ] V →L[ℝ] ℝ} {B' : W →L[ℝ] W →L[ℝ] ℝ}
    (hB : B.toBilinForm.Nondegenerate) (hB' : B'.toBilinForm.Nondegenerate) :
    (prodForm B B').toBilinForm.Nondegenerate := by
  refine ⟨fun p hp ↦ Prod.ext ?_ ?_, fun q hq ↦ Prod.ext ?_ ?_⟩
  · exact hB.1 p.1 fun v ↦ by simpa [ContinuousLinearMap.toBilinForm] using hp (v, 0)
  · exact hB'.1 p.2 fun w ↦ by simpa [ContinuousLinearMap.toBilinForm] using hp (0, w)
  · exact hB.2 q.1 fun v ↦ by simpa [ContinuousLinearMap.toBilinForm] using hq (v, 0)
  · exact hB'.2 q.2 fun w ↦ by simpa [ContinuousLinearMap.toBilinForm] using hq (0, w)

/-- The quadratic form of an orthogonal product is the product of the quadratic forms. -/
theorem toQuadraticMap_prodForm (B : V →L[ℝ] V →L[ℝ] ℝ) (B' : W →L[ℝ] W →L[ℝ] ℝ) :
    (prodForm B B').toBilinForm.toQuadraticMap =
      B.toBilinForm.toQuadraticMap.prod B'.toBilinForm.toQuadraticMap := by
  ext p
  simp [ContinuousLinearMap.toBilinForm]

/-- The form `(s, t) ↦ s t` on `ℝ`, that is `dt²`. -/
def sqForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.mul ℝ ℝ

/-- The form `dt²` multiplies its arguments. -/
@[simp]
theorem sqForm_apply (s t : ℝ) : sqForm s t = s * t :=
  (rfl)

/-- The form `dt²` is symmetric. -/
theorem isSymm_sqForm : sqForm.toBilinForm.IsSymm :=
  ⟨fun s t ↦ by simp [ContinuousLinearMap.toBilinForm, mul_comm]⟩

/-- The form `−dt²` is symmetric. -/
theorem isSymm_neg_sqForm : (-sqForm).toBilinForm.IsSymm :=
  ⟨fun s t ↦ by simp [ContinuousLinearMap.toBilinForm, mul_comm]⟩

/-- The form `dt²` is nondegenerate. -/
theorem nondegenerate_sqForm : sqForm.toBilinForm.Nondegenerate := by
  refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · simpa [ContinuousLinearMap.toBilinForm] using hs 1
  · simpa [ContinuousLinearMap.toBilinForm] using ht 1

/-- The form `−dt²` is nondegenerate. -/
theorem nondegenerate_neg_sqForm : (-sqForm).toBilinForm.Nondegenerate := by
  refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · simpa [ContinuousLinearMap.toBilinForm] using hs 1
  · simpa [ContinuousLinearMap.toBilinForm] using ht 1

/-- The form `dt²` is positive definite. -/
theorem posDef_sqForm : sqForm.toBilinForm.toQuadraticMap.PosDef := fun s hs ↦ by
  simpa [ContinuousLinearMap.toBilinForm] using mul_self_pos.2 hs

/-- The form `dt²` has positive index one. -/
@[simp]
theorem sigPos_sqForm : sigPos sqForm.toBilinForm.toQuadraticMap = 1 := by
  rw [QuadraticForm.sigPos_eq_finrank_of_posDef posDef_sqForm, Module.finrank_self]

/-- The form `dt²` has negative index zero. -/
@[simp]
theorem sigNeg_sqForm : sigNeg sqForm.toBilinForm.toQuadraticMap = 0 :=
  QuadraticForm.sigNeg_eq_zero_of_posDef posDef_sqForm

/-- The quadratic form of `−dt²` is the negative of that of `dt²`. -/
theorem toQuadraticMap_neg_sqForm :
    (-sqForm).toBilinForm.toQuadraticMap = -sqForm.toBilinForm.toQuadraticMap := by
  ext s
  simp [ContinuousLinearMap.toBilinForm]

/-- The form `−dt²` has positive index zero. -/
@[simp]
theorem sigPos_neg_sqForm : sigPos (-sqForm).toBilinForm.toQuadraticMap = 0 := by
  rw [toQuadraticMap_neg_sqForm, sigPos_neg, sigNeg_sqForm]

/-- The form `−dt²` has negative index one. -/
@[simp]
theorem sigNeg_neg_sqForm : sigNeg (-sqForm).toBilinForm.toQuadraticMap = 1 := by
  rw [toQuadraticMap_neg_sqForm, sigNeg_neg, sigPos_sqForm]

/-! ### Euclidean metrics -/

section Euclidean

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product is a symmetric bilinear form. -/
theorem isSymm_innerSL : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).toBilinForm.IsSymm :=
  ⟨fun x y ↦ real_inner_comm y x⟩

/-- The inner product is a nondegenerate bilinear form. -/
theorem nondegenerate_innerSL : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).toBilinForm.Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · exact inner_self_eq_zero.1 (hx x)
  · exact inner_self_eq_zero.1 (hy y)

/-- The quadratic form `‖x‖²` of the inner product is positive definite. -/
theorem posDef_innerSL : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).toBilinForm.toQuadraticMap.PosDef :=
  fun _ hx ↦
  real_inner_self_pos.2 hx

/-- The Euclidean metric `⟪x, y⟫` on a real inner product space, as a constant metric of class
`C^k`. -/
def euclidean (k : ℕ∞ω) : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) k :=
  const (innerSL ℝ) (isSymm_innerSL E) (nondegenerate_innerSL E)

/-- **Check.** A Euclidean metric has signature `(d, 0)`. -/
theorem signature_euclidean [FiniteDimensional ℝ E] (k : ℕ∞ω) (x : E) :
    (euclidean E k).signature x = (Module.finrank ℝ E, 0) := by
  rw [euclidean, signature_const, QuadraticForm.sigPos_eq_finrank_of_posDef (posDef_innerSL E),
    QuadraticForm.sigNeg_eq_zero_of_posDef (posDef_innerSL E)]

/-- **Check.** The constant inner product on a real Hilbert space is a strong metric. -/
theorem isStrong_euclidean [CompleteSpace E] (k : ℕ∞ω) : (euclidean E k).IsStrong := by
  rw [euclidean, isStrong_const_iff]
  exact ⟨(InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv, by ext x y; rfl⟩

end Euclidean

/-! ### Lorentzian and other signatures -/

section Lorentzian

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Minkowski metric `((t, x), (s, y)) ↦ −ts + ⟪x, y⟫` on `ℝ × E`, of class `C^k`. -/
def minkowski (k : ℕ∞ω) : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × E)) (M := ℝ × E) k :=
  const (prodForm (-sqForm) (innerSL ℝ)) (isSymm_prodForm isSymm_neg_sqForm (isSymm_innerSL E))
    (nondegenerate_prodForm nondegenerate_neg_sqForm (nondegenerate_innerSL E))

/-- The Minkowski metric pairs `(t, x)` and `(s, y)` to `−ts + ⟪x, y⟫`. -/
@[simp]
theorem minkowski_apply (k : ℕ∞ω) (p : ℝ × E) (u v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    minkowski E k p u v = -(u.1 * v.1) + ⟪u.2, v.2⟫_ℝ := by
  rw [minkowski, const_apply]
  rfl

/-- **Check.** For a finite-dimensional real inner product space `E`, the metric
`−ts + ⟪x, y⟫` on `ℝ × E` has signature `(dim E, 1)`. -/
theorem signature_minkowski [FiniteDimensional ℝ E] (k : ℕ∞ω) (p : ℝ × E) :
    (minkowski E k).signature p = (Module.finrank ℝ E, 1) := by
  rw [minkowski, signature_const, toQuadraticMap_prodForm, QuadraticForm.sigPos_prod,
    QuadraticForm.sigNeg_prod, sigPos_neg_sqForm, sigNeg_neg_sqForm,
    QuadraticForm.sigPos_eq_finrank_of_posDef (posDef_innerSL E),
    QuadraticForm.sigNeg_eq_zero_of_posDef (posDef_innerSL E)]
  simp

/-- **Check.** The metric `−ts + ⟪x, y⟫` on `ℝ × E` is Lorentzian. -/
theorem isLorentzian_minkowski [FiniteDimensional ℝ E] (k : ℕ∞ω) :
    (minkowski E k).IsLorentzian :=
  (isLorentzian_iff_signature _).2 fun p ↦ by rw [signature_minkowski]

end Lorentzian

/-- The metric `−dt² − dx² + dy²` on `ℝ × (ℝ × ℝ)`, of class `C^k`. -/
def indexTwo (k : ℕ∞ω) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × (ℝ × ℝ))) (M := ℝ × (ℝ × ℝ)) k :=
  const (prodForm (-sqForm) (prodForm (-sqForm) sqForm))
    (isSymm_prodForm isSymm_neg_sqForm (isSymm_prodForm isSymm_neg_sqForm isSymm_sqForm))
    (nondegenerate_prodForm nondegenerate_neg_sqForm
      (nondegenerate_prodForm nondegenerate_neg_sqForm nondegenerate_sqForm))

/-- **Check.** `−dt² − dx² + dy²` has signature `(1, 2)`. -/
theorem signature_indexTwo (k : ℕ∞ω) (p : ℝ × (ℝ × ℝ)) :
    (indexTwo k).signature p = (1, 2) := by
  rw [indexTwo, signature_const, toQuadraticMap_prodForm, toQuadraticMap_prodForm]
  simp

/-- **Check.** `−dt² − dx² + dy²` is nondegenerate of index two, so it is not Lorentzian. -/
theorem not_isLorentzian_indexTwo (k : ℕ∞ω) : ¬(indexTwo k).IsLorentzian := fun h ↦ by
  simpa [signature_indexTwo] using (isLorentzian_iff_signature _).1 h 0

/-- The product of two copies of `−dt² + dx²`, a metric of class `C^k` on
`(ℝ × ℝ) × (ℝ × ℝ)`. -/
def splitProduct (k : ℕ∞ω) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))) (M := (ℝ × ℝ) × (ℝ × ℝ)) k :=
  const (prodForm (prodForm (-sqForm) sqForm) (prodForm (-sqForm) sqForm))
    (isSymm_prodForm (isSymm_prodForm isSymm_neg_sqForm isSymm_sqForm)
      (isSymm_prodForm isSymm_neg_sqForm isSymm_sqForm))
    (nondegenerate_prodForm (nondegenerate_prodForm nondegenerate_neg_sqForm nondegenerate_sqForm)
      (nondegenerate_prodForm nondegenerate_neg_sqForm nondegenerate_sqForm))

/-- **Check.** The product of two copies of `−dt² + dx²` has signature `(2, 2)`. -/
theorem signature_splitProduct (k : ℕ∞ω) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    (splitProduct k).signature p = (2, 2) := by
  rw [splitProduct, signature_const, toQuadraticMap_prodForm, toQuadraticMap_prodForm]
  simp

end TauCeti.Examples.NondegenerateMetricSignature
