/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.MeasureTheory.Varifold.Restrict

/-!
# Regular and singular sets of a varifold on a manifold

Let `V` be a `k`-varifold on a manifold `B`: a measure on the Grassmann bundle of the `k`-planes of
a vector bundle over `B`, for instance of the tangent bundle. For `r ∈ {1, 2, …} ∪ {∞}`, a point
`x` of the support `spt ‖V‖` of the weight is `C^r`-regular when the support is a `C^r` embedded
`k`-dimensional submanifold of `B` near `x`. The **regular set** `reg^r V`
(`TauCeti.grassmannBundle.regularSet I r V`) is the set of these points, and the **singular set**
`sing^r V` (`TauCeti.grassmannBundle.singularSet I r V`) is the rest of the support. Both depend on
the support only, not on the planes or on the multiplicity that `V` carries.

* `reg^r V` is open in `spt ‖V‖`
  (`TauCeti.grassmannBundle.isOpen_preimage_subtypeVal_regularSet`) and `sing^r V` is closed
  (`TauCeti.grassmannBundle.isClosed_singularSet`).
* `reg^{r'} V ⊆ reg^r V` for `r ≤ r'` (`TauCeti.grassmannBundle.regularSet_antitone`).
* For an open submanifold `U ⊆ B`, the regular set of the restriction of `V` to `U` is
  `reg^r V ∩ U`, as a subset of `U` (`TauCeti.grassmannBundle.regularSet_restrictOpens`), and
  likewise for the singular set.

For varifolds on an open subset of a Euclidean space, in the form of measures on
`W × Euclidean.grassmannian ℝ E k`, see `TauCeti.Geometry.MeasureTheory.Varifold.Regular`.

## References

* M. Agnoletto, J. C. Correa Hoyos, M. F. da Silva, S. Nardulli, *Allard's interior ε-regularity
  theorem in Alexandrov spaces*, arXiv 2504.10758v3, Section 2 (varifolds on
  Riemannian manifolds) and Definition 1.2 (the case `r = 1`).
* L. Simon, *Stable minimal hypersurfaces in `ℝ^{N+1+ℓ}` with singular set an arbitrary closed
  `K ⊆ {0} × ℝ^ℓ`*, Ann. of Math. 197 (2023), arXiv 2101.06401v2 (the case `r = ∞`, for
  hypersurfaces).
-/

public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold

namespace TauCeti.grassmannBundle

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
  {B F : Type*} {E : B → Type*} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)] [∀ b, CompleteSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [MeasurableSpace B] {k : ℕ} {r : ℕ∞ω}
  {V : Measure (grassmannBundle F E k)} {x : B}

/-- The **regular set** `reg^r V` of a `k`-varifold on a manifold: the points of the support of the
weight near which this support is a `C^r` embedded `k`-dimensional submanifold. -/
def regularSet (I : ModelWithCorners ℝ G H) (r : ℕ∞ω) (V : Measure (grassmannBundle F E k)) :
    Set B :=
  regularLocus I r k (weight V).support

/-- The **singular set** `sing^r V` of a `k`-varifold on a manifold: the points of the support of
the weight that are not in the regular set `reg^r V`. -/
def singularSet (I : ModelWithCorners ℝ G H) (r : ℕ∞ω) (V : Measure (grassmannBundle F E k)) :
    Set B :=
  singularLocus I r k (weight V).support

variable (I) in
theorem regularSet_def (r : ℕ∞ω) (V : Measure (grassmannBundle F E k)) :
    regularSet I r V = regularLocus I r k (weight V).support :=
  (rfl)

variable (I) in
theorem singularSet_def (r : ℕ∞ω) (V : Measure (grassmannBundle F E k)) :
    singularSet I r V = singularLocus I r k (weight V).support :=
  (rfl)

@[simp]
theorem mem_regularSet : x ∈ regularSet I r V ↔
    x ∈ (weight V).support ∧ IsEmbeddedSubmanifoldAt I r k (weight V).support x :=
  mem_regularLocus

@[simp]
theorem mem_singularSet : x ∈ singularSet I r V ↔
    x ∈ (weight V).support ∧ ¬ IsEmbeddedSubmanifoldAt I r k (weight V).support x :=
  mem_singularLocus

variable (I) in
/-- The support of the weight is the union of the regular and the singular set. -/
theorem regularSet_union_singularSet (r : ℕ∞ω) (V : Measure (grassmannBundle F E k)) :
    regularSet I r V ∪ singularSet I r V = (weight V).support :=
  regularLocus_union_singularLocus _ _ _ _

variable (I) in
/-- The regular and the singular set are disjoint. -/
theorem disjoint_regularSet_singularSet (r : ℕ∞ω) (V : Measure (grassmannBundle F E k)) :
    Disjoint (regularSet I r V) (singularSet I r V) :=
  disjoint_regularLocus_singularLocus _ _ _ _

variable (I) in
/-- `reg^{r'} V ⊆ reg^r V` for `r ≤ r'`. -/
theorem regularSet_antitone (V : Measure (grassmannBundle F E k)) :
    Antitone fun r ↦ regularSet I r V :=
  regularLocus_antitone _ _ _

variable (I) in
/-- `sing^r V ⊆ sing^{r'} V` for `r ≤ r'`. -/
theorem singularSet_monotone (V : Measure (grassmannBundle F E k)) :
    Monotone fun r ↦ singularSet I r V :=
  singularLocus_monotone _ _ _

variable (I) in
/-- The regular set is open in the support of the weight. -/
theorem isOpen_preimage_subtypeVal_regularSet (r : ℕ∞ω) (V : Measure (grassmannBundle F E k)) :
    IsOpen (Subtype.val ⁻¹' regularSet I r V : Set (weight V).support) :=
  isOpen_preimage_subtypeVal_regularLocus _ _ _ _

variable (I) in
/-- The singular set is closed. -/
theorem isClosed_singularSet (r : ℕ∞ω) (V : Measure (grassmannBundle F E k)) :
    IsClosed (singularSet I r V) :=
  Measure.isClosed_support.singularLocus

@[simp]
theorem regularSet_zero : regularSet I r (0 : Measure (grassmannBundle F E k)) = ∅ := by
  simp [regularSet]

@[simp]
theorem singularSet_zero : singularSet I r (0 : Measure (grassmannBundle F E k)) = ∅ := by
  simp [singularSet]

variable [BorelSpace B]

/-- The regular set does not see a constant multiplicity. -/
theorem regularSet_smul {c : ℝ≥0∞} (hc : c ≠ 0) : regularSet I r (c • V) = regularSet I r V := by
  rw [regularSet, regularSet, weight_smul, Measure.support_smul_measure _ _ hc]

/-- The singular set does not see a constant multiplicity. -/
theorem singularSet_smul {c : ℝ≥0∞} (hc : c ≠ 0) :
    singularSet I r (c • V) = singularSet I r V := by
  rw [singularSet, singularSet, weight_smul, Measure.support_smul_measure _ _ hc]

variable [T2Space B] [FiniteDimensional ℝ F] [ContinuousFiberNorm F E]

/-- The regular set of the restriction of `V` to an open submanifold `U` is `reg^r V ∩ U`. -/
@[simp]
theorem regularSet_restrictOpens (U : Opens B) :
    regularSet (B := U) I r (restrictOpens (U : Set B) V) = Subtype.val ⁻¹' regularSet I r V := by
  rw [regularSet, support_weight_restrictOpens _ U.isOpen]
  exact regularLocus_preimage_subtypeVal U

/-- The singular set of the restriction of `V` to an open submanifold `U` is `sing^r V ∩ U`. -/
@[simp]
theorem singularSet_restrictOpens (U : Opens B) :
    singularSet (B := U) I r (restrictOpens (U : Set B) V) =
      Subtype.val ⁻¹' singularSet I r V := by
  rw [singularSet, support_weight_restrictOpens _ U.isOpen]
  exact singularLocus_preimage_subtypeVal U

end TauCeti.grassmannBundle
