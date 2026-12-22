/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.MeasureTheory.Varifold.Euclidean

/-!
# Regular and singular sets of a varifold on an open subset of a Euclidean space

Let `V` be a `k`-varifold on an open subset `W` of a Euclidean space `E` and let `spt ‖V‖ ∩ W` be
the support of its weight in `W`. For `r ∈ {1, 2, …} ∪ {∞}`, a point `x` of the support is
`C^r`-regular when the support is a `C^r` embedded `k`-dimensional submanifold near `x`. The
**regular set** `reg^r V` (`Euclidean.regularSet r V`) is the set of these points, and the
**singular set** `sing^r V` (`Euclidean.singularSet r V`) is the rest of the support. Both depend on
the support only, not on the planes or on the multiplicity that `V` carries.

* `reg^r V` is open in `spt ‖V‖ ∩ W` (`Euclidean.isOpen_preimage_subtypeVal_regularSet`) and
  `sing^r V` is closed in `W` (`Euclidean.isClosed_preimage_subtypeVal_singularSet`).
* `reg^{r'} V ⊆ reg^r V` for `r ≤ r'` (`Euclidean.regularSet_antitone`).
* For open `W' ⊆ W`, the regular set of the restriction of `V` to `W'` is `reg^r V ∩ W'`
  (`Euclidean.regularSet_restrictOpens`), and likewise for the singular set.

The same notions for varifolds on a manifold are in
`TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Regular`.

## References

* M. Agnoletto, J. C. Correa Hoyos, M. F. da Silva, S. Nardulli, *Allard's interior ε-regularity
  theorem in Alexandrov spaces*, arXiv 2504.10758v3, Definition 1.2 (the case `r = 1`).
* L. Simon, *Stable minimal hypersurfaces in `ℝ^{N+1+ℓ}` with singular set an arbitrary closed
  `K ⊆ {0} × ℝ^ℓ`*, Ann. of Math. 197 (2023), arXiv 2101.06401v2 (the case `r = ∞`, for
  hypersurfaces).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Manifold

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ}
  {W W' : Opens E} [MeasurableSpace E] {r : ℕ∞ω} {V : Measure (W × grassmannian ℝ E k)} {x : E}

/-- The **regular set** `reg^r V` of a `k`-varifold on `W ⊆ E`: the points of `W` in the support of
the weight near which this support is a `C^r` embedded `k`-dimensional submanifold. -/
def regularSet (r : ℕ∞ω) (V : Measure (W × grassmannian ℝ E k)) : Set E :=
  regularLocus 𝓘(ℝ, E) r k ((weight V).support ∩ W)

/-- The **singular set** `sing^r V` of a `k`-varifold on `W ⊆ E`: the points of `W` in the support
of the weight that are not in the regular set `reg^r V`. -/
def singularSet (r : ℕ∞ω) (V : Measure (W × grassmannian ℝ E k)) : Set E :=
  singularLocus 𝓘(ℝ, E) r k ((weight V).support ∩ W)

theorem regularSet_def (r : ℕ∞ω) (V : Measure (W × grassmannian ℝ E k)) :
    regularSet r V = regularLocus 𝓘(ℝ, E) r k ((weight V).support ∩ W) :=
  (rfl)

theorem singularSet_def (r : ℕ∞ω) (V : Measure (W × grassmannian ℝ E k)) :
    singularSet r V = singularLocus 𝓘(ℝ, E) r k ((weight V).support ∩ W) :=
  (rfl)

theorem mem_regularSet : x ∈ regularSet r V ↔ x ∈ (weight V).support ∧ x ∈ W ∧
    IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k (weight V).support x := by
  rw [regularSet, regularLocus_inter_of_isOpen W.isOpen, mem_inter_iff, mem_regularLocus,
    SetLike.mem_coe, and_assoc, and_comm (a := IsEmbeddedSubmanifoldAt _ _ _ _ _)]

theorem mem_singularSet : x ∈ singularSet r V ↔ x ∈ (weight V).support ∧ x ∈ W ∧
    ¬ IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k (weight V).support x := by
  rw [singularSet, singularLocus_inter_of_isOpen W.isOpen, mem_inter_iff, mem_singularLocus,
    SetLike.mem_coe, and_assoc, and_comm (a := ¬ IsEmbeddedSubmanifoldAt _ _ _ _ _)]

/-- The support of the weight in `W` is the union of the regular and the singular set. -/
theorem regularSet_union_singularSet (r : ℕ∞ω) (V : Measure (W × grassmannian ℝ E k)) :
    regularSet r V ∪ singularSet r V = (weight V).support ∩ W :=
  regularLocus_union_singularLocus _ _ _ _

/-- The regular and the singular set are disjoint. -/
theorem disjoint_regularSet_singularSet (r : ℕ∞ω) (V : Measure (W × grassmannian ℝ E k)) :
    Disjoint (regularSet r V) (singularSet r V) :=
  disjoint_regularLocus_singularLocus _ _ _ _

/-- `reg^{r'} V ⊆ reg^r V` for `r ≤ r'`. -/
theorem regularSet_antitone (V : Measure (W × grassmannian ℝ E k)) :
    Antitone fun r ↦ regularSet r V :=
  regularLocus_antitone _ _ _

/-- `sing^r V ⊆ sing^{r'} V` for `r ≤ r'`. -/
theorem singularSet_monotone (V : Measure (W × grassmannian ℝ E k)) :
    Monotone fun r ↦ singularSet r V :=
  singularLocus_monotone _ _ _

/-- The regular set is open in the support of the weight in `W`. -/
theorem isOpen_preimage_subtypeVal_regularSet (r : ℕ∞ω) (V : Measure (W × grassmannian ℝ E k)) :
    IsOpen (Subtype.val ⁻¹' regularSet r V : Set ↥((weight V).support ∩ W)) :=
  isOpen_preimage_subtypeVal_regularLocus _ _ _ _

/-- The singular set is closed in `W`. -/
theorem isClosed_preimage_subtypeVal_singularSet (r : ℕ∞ω)
    (V : Measure (W × grassmannian ℝ E k)) :
    IsClosed (Subtype.val ⁻¹' singularSet r V : Set W) := by
  convert (Measure.isClosed_support.singularLocus (I := 𝓘(ℝ, E)) (r := r) (k := k)
    (A := (weight V).support)).preimage (continuous_subtypeVal : Continuous ((↑) : W → E)) using 1
  ext y
  simp [mem_singularSet]

@[simp]
theorem regularSet_zero : regularSet r (0 : Measure (W × grassmannian ℝ E k)) = ∅ := by
  simp [regularSet]

@[simp]
theorem singularSet_zero : singularSet r (0 : Measure (W × grassmannian ℝ E k)) = ∅ := by
  simp [singularSet]

/-- The regular set does not see a constant multiplicity. -/
theorem regularSet_smul {c : ℝ≥0∞} (hc : c ≠ 0) : regularSet r (c • V) = regularSet r V := by
  rw [regularSet, regularSet, weight_smul, Measure.support_smul_measure _ _ hc]

/-- The singular set does not see a constant multiplicity. -/
theorem singularSet_smul {c : ℝ≥0∞} (hc : c ≠ 0) : singularSet r (c • V) = singularSet r V := by
  rw [singularSet, singularSet, weight_smul, Measure.support_smul_measure _ _ hc]

variable [BorelSpace E]

/-- The regular set of the restriction of `V` to an open `W' ⊆ W` is `reg^r V ∩ W'`. -/
@[simp]
theorem regularSet_restrictOpens (h : W' ≤ W) :
    regularSet r (restrictOpens V h) = regularSet r V ∩ W' := by
  rw [regularSet, regularSet, support_weight_restrictOpens_inter,
    regularLocus_inter_of_isOpen W'.isOpen, regularLocus_inter_of_isOpen W.isOpen, inter_assoc,
    inter_eq_right.2 (SetLike.coe_subset_coe.2 h)]

/-- The singular set of the restriction of `V` to an open `W' ⊆ W` is `sing^r V ∩ W'`. -/
@[simp]
theorem singularSet_restrictOpens (h : W' ≤ W) :
    singularSet r (restrictOpens V h) = singularSet r V ∩ W' := by
  rw [singularSet, singularSet, support_weight_restrictOpens_inter,
    singularLocus_inter_of_isOpen W'.isOpen, singularLocus_inter_of_isOpen W.isOpen, inter_assoc,
    inter_eq_right.2 (SetLike.coe_subset_coe.2 h)]

end Euclidean
