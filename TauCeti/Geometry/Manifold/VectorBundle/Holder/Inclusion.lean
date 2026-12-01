/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
import TauCeti.Analysis.Holder.OpenSet.Compact
import TauCeti.Analysis.Normed.Operator.Compact.Pi

/-!
# Inclusions between the Hölder spaces of sections

Let `V → M` be a real vector bundle with normed model fibre `F` over a manifold modelled on a real
normed space `E`, and let `A` be a finite bundle atlas. For `β ≤ α` a section with `C^{k,α}`
readings has `C^{k,β}` readings, so the Hölder space `C^{k,α}(V)` of `TauCeti.HolderSection` lies
in `C^{k,β}(V)`. This file constructs the inclusion as a bounded operator
(`TauCeti.HolderSection.inclusionL`), which keeps the underlying section
(`TauCeti.HolderSection.toSection_inclusionL`), and proves that for `k = 0`, `β < α` and a proper
(for instance finite-dimensional) model fibre it is a compact operator
(`TauCeti.HolderSection.isCompactOperator_inclusionL`).

Compactness is chartwise: the chart images of a finite bundle atlas have compact closures, so they
are totally bounded, and on a totally bounded open set the inclusion `C^{0,α} → C^{0,β}` is compact
by the Arzelà–Ascoli theorem (`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL`). There are
finitely many charts, so the inclusion into the product of the chartwise spaces is compact
(`IsCompactOperator.pi`), and `C^{0,β}(V)` is a closed subspace of that product
(`TauCeti.FiniteBundleAtlas.isClosed_holderSections`).

This is the compactness of the Hölder embeddings on strict exponent margins: composed with a
bounded operator into `C^{0,α}(V)`, such as Morrey's embedding of a Sobolev space, it gives a
compact operator into `C^{0,β}(V)`.

## Main declarations

* `TauCeti.HolderSection.inclusionL`: the inclusion `C^{k,α}(V) → C^{k,β}(V)` for `β ≤ α`.
* `TauCeti.HolderSection.isCompactOperator_inclusionL`: it is compact for `k = 0` and `β < α`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.33 (compactness of the Hölder inclusions on bounded domains).
-/

public section

noncomputable section

open Bundle Set
open scoped NNReal

namespace TauCeti

namespace HolderSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) {k : ℕ} {α β : ℝ≥0}

/-- The chart components of an element of `C^{k,α}(V)`, included into the spaces `C^{k,β}` of the
chart images. -/
private def componentsInclusionL (hβα : β ≤ α) :
    HolderSection A k α →L[ℝ] ∀ i : Fin A.n, CkHolderSpaceOn k β (A.image i) F :=
  ContinuousLinearMap.pi fun i ↦
    (CkHolderSpaceOn.inclusionL hβα :
      CkHolderSpaceOn k α (A.image i) F →L[ℝ] CkHolderSpaceOn k β (A.image i) F) ∘L
    (ContinuousLinearMap.proj i :
      (∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) →L[ℝ] CkHolderSpaceOn k α (A.image i) F) ∘L
    (A.holderSections k α).subtypeL

private theorem componentsInclusionL_apply (hβα : β ≤ α) (w : HolderSection A k α)
    (i : Fin A.n) :
    componentsInclusionL A hβα w i =
      CkHolderSpaceOn.inclusionL hβα ((w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i) :=
  (rfl)

/-- The inclusion `C^{k,α}(V) → C^{k,β}(V)` of the Hölder spaces of sections for `β ≤ α`: the
chart components of an element are included componentwise, and the underlying section does not
change (`TauCeti.HolderSection.toSection_inclusionL`). -/
def inclusionL (hβα : β ≤ α) : HolderSection A k α →L[ℝ] HolderSection A k β :=
  (componentsInclusionL A hβα).codRestrict (A.holderSections k β) fun w ↦
    FiniteBundleAtlas.mem_holderSections_iff.2 ⟨toSection w, fun i y ↦ by
      rw [componentsInclusionL_apply, CkHolderSpaceOn.inclusionL_apply, coord_toSection]⟩

variable {A}

/-- The inclusion `C^{k,α}(V) → C^{k,β}(V)` keeps the underlying section. -/
@[simp]
theorem toSection_inclusionL (hβα : β ≤ α) (w : HolderSection A k α) :
    toSection (inclusionL A hβα w) = toSection w :=
  toSection_eq_iff.2 fun i y ↦ by
    rw [inclusionL, ContinuousLinearMap.coe_codRestrict_apply, componentsInclusionL_apply,
      CkHolderSpaceOn.inclusionL_apply, coord_toSection]

/-- **Compactness of the Hölder inclusion of sections.** For a proper model fibre and `β < α`, the
inclusion `C^{0,α}(V) → C^{0,β}(V)` is a compact operator. -/
theorem isCompactOperator_inclusionL [ProperSpace F] (hβα : β < α) :
    IsCompactOperator (inclusionL A (k := 0) hβα.le) := by
  have hc (i : Fin A.n) : IsCompactOperator fun w ↦ componentsInclusionL A hβα.le w i :=
    (CkHolderSpaceOn.isCompactOperator_inclusionL
      ((A.isCompact_closure_image i).totallyBounded.subset subset_closure) hβα).comp_clm
      ((ContinuousLinearMap.proj i : (∀ i : Fin A.n, CkHolderSpaceOn 0 α (A.image i) F) →L[ℝ]
        CkHolderSpaceOn 0 α (A.image i) F) ∘L (A.holderSections 0 α).subtypeL)
  exact (IsCompactOperator.pi hc).codRestrict _ (A.isClosed_holderSections 0 β)

end HolderSection

end TauCeti
