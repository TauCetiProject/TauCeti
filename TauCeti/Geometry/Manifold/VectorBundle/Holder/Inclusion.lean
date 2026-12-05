/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Holder.Inclusion
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
import TauCeti.Analysis.Holder.OpenSet.Compact
import TauCeti.Analysis.Normed.Operator.Compact.Pi
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas

/-!
# Inclusions between the Hölder spaces of sections

Let `V → M` be a real vector bundle with normed model fibre `F` over a manifold modelled on a real
normed space `E`, and let `A` be a finite bundle atlas. For `β ≤ α` a section with `C^{k,α}`
readings has `C^{k,β}` readings (`TauCeti.FiniteBundleAtlas.MemHolderSection.mono_exponent`), so
the Hölder space `C^{k,α}(V)` of `TauCeti.HolderSection` lies in `C^{k,β}(V)`. This file constructs
the inclusion as a bounded operator (`TauCeti.HolderSection.inclusionL`), which keeps the
underlying section (`TauCeti.HolderSection.toSection_inclusionL`), and proves that for `k = 0`,
`β < α` and a proper (for instance finite-dimensional) model fibre it is a compact operator
(`TauCeti.HolderSection.isCompactOperator_inclusionL`). For a `Cⁿ` vector bundle with
finite-dimensional model fibre over a `Cⁿ` manifold modelled on a finite-dimensional space, it is
compact for every `k` with `k + 1 ≤ n`, `β < α ≤ 1`
(`TauCeti.HolderSection.isCompactOperator_inclusionL_of_le_one`).

Compactness is chartwise: the chart images of a finite bundle atlas have compact closures, so they
are totally bounded, and on a totally bounded open set the inclusion `C^{0,α} → C^{0,β}` is compact
by the Arzelà–Ascoli theorem (`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL`). There are
finitely many charts, so the inclusion into the product of the chartwise spaces is compact
(`IsCompactOperator.pi`), and `C^{0,β}(V)` is a closed subspace of that product
(`TauCeti.FiniteBundleAtlas.isClosed_holderSections`).

For `k ≥ 1` the chartwise inclusion `C^{k,α} → C^{k,β}` is compact only on chart images where the
lower derivative fields are controlled by the next ones, for instance convex ones
(`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL_of_convex`). The chart images of an
arbitrary atlas need not be convex, but there is always an atlas whose chart images are balls
(`TauCeti.FiniteBundleAtlas.exists_image_eq_ball`), and for `α ≤ 1` the Hölder spaces of two
atlases are isomorphic by the identity on sections (`TauCeti.HolderSection.atlasEquiv`). So the
inclusion for any atlas is that for an atlas with round chart images, conjugated by these
isomorphisms.

This is the compactness of the Hölder embeddings on strict exponent margins: composed with a
bounded operator into `C^{0,α}(V)`, such as Morrey's embedding of a Sobolev space, it gives a
compact operator into `C^{0,β}(V)`.

Lowering the order instead of the exponent, for an atlas whose chart images are convex and
`α ≤ 1`, the chartwise inclusions `C^{k+1,α} → C^{k,α}` (`TauCeti.CkHolderSpaceOn.inclusionSuccL`)
give the inclusion `C^{k+1,α}(V) → C^{k,α}(V)` (`TauCeti.HolderSection.inclusionSuccL`), which
also keeps the underlying section (`TauCeti.HolderSection.toSection_inclusionSuccL`). It supplies
the lower-order term of norms measured through a first-order operator, such as the connection
norm of `TauCeti.Geometry.Manifold.VectorBundle.Holder.CovariantDerivative`.

## Main declarations

* `TauCeti.HolderSection.inclusionL`: the inclusion `C^{k,α}(V) → C^{k,β}(V)` for `β ≤ α`.
* `TauCeti.FiniteBundleAtlas.MemHolderSection.mono_exponent`: a section with `C^{k,α}` readings
  has `C^{k,β}` readings for `β ≤ α`.
* `TauCeti.HolderSection.isCompactOperator_inclusionL_of_forall`: it is compact when every
  chartwise inclusion is.
* `TauCeti.HolderSection.isCompactOperator_inclusionL`: it is compact for `k = 0` and `β < α`.
* `TauCeti.HolderSection.isCompactOperator_inclusionL_of_le_one`: it is compact for every `k`,
  for `β < α ≤ 1` and finite-dimensional model spaces.
* `TauCeti.HolderSection.inclusionSuccL`: the inclusion `C^{k+1,α}(V) → C^{k,α}(V)` for an atlas
  with convex chart images and `α ≤ 1`, with its chart components
  `TauCeti.HolderSection.coe_inclusionSuccL`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.33 (compactness of the Hölder inclusions on bounded domains).
-/

public section

noncomputable section

open Bundle Set
open scoped NNReal Manifold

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

/-- A section with `C^{k,α}` readings has `C^{k,β}` readings for every `β ≤ α`. -/
theorem _root_.TauCeti.FiniteBundleAtlas.MemHolderSection.mono_exponent (hβα : β ≤ α)
    {s : ∀ x, V x} (hs : A.MemHolderSection k α s) : A.MemHolderSection k β s :=
  FiniteBundleAtlas.memHolderSection_iff_exists_toSection_eq.2
    ⟨inclusionL A hβα (ofSection s hs), by rw [toSection_inclusionL, toSection_ofSection]⟩

variable (A) in
/-- The chart components of an element of `C^{k+1,α}(V)`, included into the spaces `C^{k,α}` of the
convex chart images. -/
private def componentsInclusionSuccL (hconv : ∀ i, Convex ℝ (A.image i : Set E)) (hα : α ≤ 1) :
    HolderSection A (k + 1) α →L[ℝ] ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F :=
  ContinuousLinearMap.pi fun i ↦
    (CkHolderSpaceOn.inclusionSuccL (hconv i) hα :
      CkHolderSpaceOn (k + 1) α (A.image i) F →L[ℝ] CkHolderSpaceOn k α (A.image i) F) ∘L
    (ContinuousLinearMap.proj i : (∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) →L[ℝ]
      CkHolderSpaceOn (k + 1) α (A.image i) F) ∘L
    (A.holderSections (k + 1) α).subtypeL

variable (A) in
/-- The inclusion `C^{k+1,α}(V) → C^{k,α}(V)` of the Hölder spaces of sections, for an atlas whose
chart images are convex and `α ≤ 1`: the chart components of an element are included
componentwise, and the underlying section does not change
(`TauCeti.HolderSection.toSection_inclusionSuccL`). -/
def inclusionSuccL (hconv : ∀ i, Convex ℝ (A.image i : Set E)) (hα : α ≤ 1) :
    HolderSection A (k + 1) α →L[ℝ] HolderSection A k α :=
  (componentsInclusionSuccL A hconv hα).codRestrict (A.holderSections k α) fun w ↦
    FiniteBundleAtlas.mem_holderSections_iff.2 ⟨toSection w, fun i y ↦ by
      rw [componentsInclusionSuccL, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, CkHolderSpaceOn.inclusionSuccL_apply,
        ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply, coord_toSection]⟩

/-- The chart components of the inclusion `C^{k+1,α}(V) → C^{k,α}(V)` are the inclusions of the
chart components. -/
theorem coe_inclusionSuccL (hconv : ∀ i, Convex ℝ (A.image i : Set E)) (hα : α ≤ 1)
    (w : HolderSection A (k + 1) α) (i : Fin A.n) :
    (inclusionSuccL A hconv hα w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i =
      CkHolderSpaceOn.inclusionSuccL (hconv i) hα
        ((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i) :=
  (rfl)

/-- The inclusion `C^{k+1,α}(V) → C^{k,α}(V)` keeps the underlying section. -/
@[simp]
theorem toSection_inclusionSuccL (hconv : ∀ i, Convex ℝ (A.image i : Set E)) (hα : α ≤ 1)
    (w : HolderSection A (k + 1) α) : toSection (inclusionSuccL A hconv hα w) = toSection w :=
  toSection_eq_iff.2 fun i y ↦ by
    rw [coe_inclusionSuccL, CkHolderSpaceOn.inclusionSuccL_apply, coord_toSection]

/-- The inclusion `C^{k,α}(V) → C^{k,β}(V)` is a compact operator when every chartwise inclusion
`C^{k,α} → C^{k,β}` on the chart images of the atlas is. -/
theorem isCompactOperator_inclusionL_of_forall (hβα : β ≤ α)
    (h : ∀ i, IsCompactOperator
      (CkHolderSpaceOn.inclusionL (k := k) (Ω := A.image i) (F := F) hβα)) :
    IsCompactOperator (inclusionL A (k := k) hβα) := by
  have hc (i : Fin A.n) : IsCompactOperator fun w ↦ componentsInclusionL A hβα w i :=
    (h i).comp_clm ((ContinuousLinearMap.proj i : (∀ i : Fin A.n,
      CkHolderSpaceOn k α (A.image i) F) →L[ℝ] CkHolderSpaceOn k α (A.image i) F) ∘L
        (A.holderSections k α).subtypeL)
  exact (IsCompactOperator.pi hc).codRestrict _ (A.isClosed_holderSections k β)

/-- **Compactness of the Hölder inclusion of sections.** For a proper model fibre and `β < α`, the
inclusion `C^{0,α}(V) → C^{0,β}(V)` is a compact operator. -/
theorem isCompactOperator_inclusionL [ProperSpace F] (hβα : β < α) :
    IsCompactOperator (inclusionL A (k := 0) hβα.le) :=
  isCompactOperator_inclusionL_of_forall hβα.le fun i ↦
    CkHolderSpaceOn.isCompactOperator_inclusionL
      ((A.isCompact_closure_image i).totallyBounded.subset subset_closure) hβα

/-- **Compactness of the Hölder inclusion of sections, every order.** For a `Cⁿ` vector bundle
with finite-dimensional model fibre over a `Cⁿ` Hausdorff manifold modelled on a
finite-dimensional space, the inclusion `C^{k,α}(V) → C^{k,β}(V)` is a compact operator whenever
`k + 1 ≤ n` and `β < α ≤ 1`. -/
theorem isCompactOperator_inclusionL_of_le_one [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [T2Space M] {n : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) n M] [ContMDiffVectorBundle n F V 𝓘(ℝ, E)]
    (hα : α ≤ 1) (hn : (k : WithTop ℕ∞) + 1 ≤ n) (hβα : β < α) :
    IsCompactOperator (inclusionL A (k := k) hβα.le) := by
  have := A.compactSpace
  obtain ⟨B, hB⟩ := FiniteBundleAtlas.exists_image_eq_ball (E := E) (M := M) (F := F) (V := V)
  -- For an atlas with balls as chart images, the inclusion is compact chartwise.
  have hB' : IsCompactOperator (inclusionL B (k := k) hβα.le) :=
    isCompactOperator_inclusionL_of_forall hβα.le fun i ↦ by
      obtain ⟨r, hr⟩ := hB i
      exact CkHolderSpaceOn.isCompactOperator_inclusionL_of_convex
        ((B.isCompact_closure_image i).totallyBounded.subset subset_closure)
        (hr ▸ convex_ball _ _) hα hβα
  -- The inclusion for `A` is that for `B`, read through the isomorphisms of the two atlases.
  have h : inclusionL A (k := k) hβα.le =
      (atlasEquiv B A k β (hβα.le.trans hα) hn : HolderSection B k β →L[ℝ] HolderSection A k β) ∘L
        inclusionL B hβα.le ∘L
          (atlasEquiv A B k α hα hn : HolderSection A k α →L[ℝ] HolderSection B k α) :=
    ContinuousLinearMap.ext fun w ↦ ext (by simp)
  rw [h, ContinuousLinearMap.coe_comp]
  exact (hB'.comp_clm _).clm_comp _

end HolderSection

end TauCeti
