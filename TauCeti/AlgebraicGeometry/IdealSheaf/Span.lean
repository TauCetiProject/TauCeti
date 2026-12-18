/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.CategoryTheory.Bicategory.Span.Iterate

/-!
# Inverse images of an ideal sheaf under composites of spans

An ideal sheaf `I` on a scheme `Z` has two inverse images on a span `Z ⟵ U ⟶ Z`, under the left
leg and under the right leg. Three relations between them pass to composites of spans: an
inclusion of their supports, an inequality between their powers, whose exponents multiply, and the
containment of one support in the interior of the other, which is needed for only one of the two
spans. The first two also pass to iterates of a span, with exponents `a ^ n` and `b ^ n`.

A composite is given here by a scheme `P` with maps `π₁ : P ⟶ U` and `π₂ : P ⟶ V` to the sources of
two spans, with legs `(a₁, a₂)` and `(b₁, b₂)`, such that `π₁ ≫ a₂ = π₂ ≫ b₁`. Its legs are
`π₁ ≫ a₁` and `π₂ ≫ b₂`. The results bound the inverse image under one composite leg by that under
the other. They are stated in one direction, since exchanging the two spans, and the two legs of
each, gives the other direction.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.coe_support_comap_comp`: the support of the inverse image
  under a composite, as a preimage.
* `AlgebraicGeometry.Scheme.IdealSheafData.support_comap_comp_le`: inclusions of supports compose.
* `AlgebraicGeometry.Scheme.IdealSheafData.comap_comp_pow_le`: inequalities between powers compose.
* `AlgebraicGeometry.Scheme.IdealSheafData.support_comap_comp_subset_interior_left`,
  `AlgebraicGeometry.Scheme.IdealSheafData.support_comap_comp_subset_interior_right`: the
  containment of one support in the interior of the other, for one of the two spans, passes to the
  composite.
* `AlgebraicGeometry.Scheme.IdealSheafData.support_comap_iterate_r_le`,
  `AlgebraicGeometry.Scheme.IdealSheafData.support_comap_iterate_l_le`,
  `AlgebraicGeometry.Scheme.IdealSheafData.comap_iterate_l_pow_le`,
  `AlgebraicGeometry.Scheme.IdealSheafData.comap_iterate_r_pow_le`: the statements for iterates.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

section Composite

variable {P U V Z : Scheme.{u}} {π₁ : P ⟶ U} {π₂ : P ⟶ V} {a₁ a₂ : U ⟶ Z} {b₁ b₂ : V ⟶ Z}
  {I : Z.IdealSheafData}

/-- The support of the inverse image of `I` under `π ≫ a` is the preimage under `π` of the support
of its inverse image under `a`. -/
theorem coe_support_comap_comp (π : P ⟶ U) (a : U ⟶ Z) :
    ((I.comap (π ≫ a)).support : Set P) = π ⁻¹' (I.comap a).support := by
  rw [comap_comp, support_comap, TopologicalSpace.Closeds.coe_preimage]

/-- Inclusions of supports compose. Suppose that `V(I)` has a smaller inverse image under `a₂` than
under `a₁`, and a smaller one under `b₂` than under `b₁`. Then it has a smaller inverse image under
the right composite leg than under the left one. -/
theorem support_comap_comp_le (h : π₁ ≫ a₂ = π₂ ≫ b₁)
    (ha : (I.comap a₂).support ≤ (I.comap a₁).support)
    (hb : (I.comap b₂).support ≤ (I.comap b₁).support) :
    (I.comap (π₂ ≫ b₂)).support ≤ (I.comap (π₁ ≫ a₁)).support := by
  rw [← SetLike.coe_subset_coe] at ha hb ⊢
  calc ((I.comap (π₂ ≫ b₂)).support : Set P)
      ⊆ π₂ ⁻¹' (I.comap b₁).support := by
        rw [coe_support_comap_comp]; exact Set.preimage_mono hb
    _ = π₁ ⁻¹' (I.comap a₂).support := by
        rw [← coe_support_comap_comp, ← h, coe_support_comap_comp]
    _ ⊆ (I.comap (π₁ ≫ a₁)).support := by
        rw [coe_support_comap_comp]; exact Set.preimage_mono ha

/-- Inequalities between powers of the inverse images of an ideal sheaf compose, and their
exponents multiply. -/
theorem comap_comp_pow_le (h : π₁ ≫ a₂ = π₂ ≫ b₁) {a b a' b' : ℕ}
    (ha : I.comap a₁ ^ a ≤ I.comap a₂ ^ b) (hb : I.comap b₁ ^ a' ≤ I.comap b₂ ^ b') :
    I.comap (π₁ ≫ a₁) ^ (a * a') ≤ I.comap (π₂ ≫ b₂) ^ (b * b') := by
  have ha' := comap_mono π₁ ha
  have hb' := comap_mono π₂ hb
  simp only [comap_pow, ← comap_comp, h] at ha' hb'
  calc I.comap (π₁ ≫ a₁) ^ (a * a')
      ≤ (I.comap (π₂ ≫ b₁) ^ b) ^ a' := by rw [pow_mul]; exact pow_le_pow_left ha' a'
    _ = (I.comap (π₂ ≫ b₁) ^ a') ^ b := pow_right_comm _ _ _
    _ ≤ I.comap (π₂ ≫ b₂) ^ (b * b') := by rw [pow_mul']; exact pow_le_pow_left hb' b

/-- If the inverse image of `V(I)` under `a₂` lies in the interior of that under `a₁`, and the one
under `b₂` lies in that under `b₁`, then the inverse image under the right composite leg lies in
the interior of that under the left one. -/
theorem support_comap_comp_subset_interior_left (h : π₁ ≫ a₂ = π₂ ≫ b₁)
    (ha : ((I.comap a₂).support : Set U) ⊆ interior ((I.comap a₁).support : Set U))
    (hb : (I.comap b₂).support ≤ (I.comap b₁).support) :
    ((I.comap (π₂ ≫ b₂)).support : Set P) ⊆ interior ((I.comap (π₁ ≫ a₁)).support : Set P) := by
  calc ((I.comap (π₂ ≫ b₂)).support : Set P)
      ⊆ π₂ ⁻¹' (I.comap b₁).support := by
        rw [coe_support_comap_comp]; exact Set.preimage_mono hb
    _ = π₁ ⁻¹' (I.comap a₂).support := by
        rw [← coe_support_comap_comp, ← h, coe_support_comap_comp]
    _ ⊆ π₁ ⁻¹' interior (I.comap a₁).support := Set.preimage_mono ha
    _ ⊆ interior (I.comap (π₁ ≫ a₁)).support := by
        rw [coe_support_comap_comp]
        exact preimage_interior_subset_interior_preimage π₁.continuous

/-- If the inverse image of `V(I)` under `a₂` lies in that under `a₁`, and the one under `b₂` lies
in the interior of that under `b₁`, then the inverse image under the right composite leg lies in
the interior of that under the left one. -/
theorem support_comap_comp_subset_interior_right (h : π₁ ≫ a₂ = π₂ ≫ b₁)
    (ha : (I.comap a₂).support ≤ (I.comap a₁).support)
    (hb : ((I.comap b₂).support : Set V) ⊆ interior ((I.comap b₁).support : Set V)) :
    ((I.comap (π₂ ≫ b₂)).support : Set P) ⊆ interior ((I.comap (π₁ ≫ a₁)).support : Set P) := by
  calc ((I.comap (π₂ ≫ b₂)).support : Set P)
      ⊆ π₂ ⁻¹' interior (I.comap b₁).support := by
        rw [coe_support_comap_comp]; exact Set.preimage_mono hb
    _ ⊆ interior (π₂ ⁻¹' (I.comap b₁).support) :=
        preimage_interior_subset_interior_preimage π₂.continuous
    _ = interior (π₁ ⁻¹' (I.comap a₂).support) := by
        rw [← coe_support_comap_comp, ← h, coe_support_comap_comp]
    _ ⊆ interior (I.comap (π₁ ≫ a₁)).support := by
        rw [coe_support_comap_comp]; exact interior_mono (Set.preimage_mono ha)

end Composite

section Iterate

open Limits

variable {Z : Scheme.{u}} {t : Span (⊤ : MorphismProperty Scheme.{u}) ⊤ Z Z} {I : Z.IdealSheafData}

/-- If the inverse image of `V(I)` under the right leg of a span lies in that under the left leg,
the same holds for the iterates of the span. -/
theorem support_comap_iterate_r_le (h : (I.comap t.r).support ≤ (I.comap t.l).support) (n : ℕ) :
    (I.comap (t.iterate n).r).support ≤ (I.comap (t.iterate n).l).support := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Span.iterate_succ, Span.comp_l, Span.comp_r]
    exact support_comap_comp_le pullback.condition ih h

/-- If the inverse image of `V(I)` under the left leg of a span lies in that under the right leg,
the same holds for the iterates of the span. -/
theorem support_comap_iterate_l_le (h : (I.comap t.l).support ≤ (I.comap t.r).support) (n : ℕ) :
    (I.comap (t.iterate n).l).support ≤ (I.comap (t.iterate n).r).support := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Span.iterate_succ, Span.comp_l, Span.comp_r]
    exact support_comap_comp_le pullback.condition.symm h ih

/-- An inequality between powers of the inverse images of `I` under the left and the right leg of a
span gives one for its `n`-th iterate, with the `n`-th powers of the exponents. -/
theorem comap_iterate_l_pow_le {a b : ℕ} (h : I.comap t.l ^ a ≤ I.comap t.r ^ b) (n : ℕ) :
    I.comap (t.iterate n).l ^ a ^ n ≤ I.comap (t.iterate n).r ^ b ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Span.iterate_succ, Span.comp_l, Span.comp_r, pow_succ, pow_succ]
    exact comap_comp_pow_le pullback.condition ih h

/-- An inequality between powers of the inverse images of `I` under the right and the left leg of a
span gives one for its `n`-th iterate, with the `n`-th powers of the exponents. -/
theorem comap_iterate_r_pow_le {a b : ℕ} (h : I.comap t.r ^ a ≤ I.comap t.l ^ b) (n : ℕ) :
    I.comap (t.iterate n).r ^ a ^ n ≤ I.comap (t.iterate n).l ^ b ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Span.iterate_succ, Span.comp_l, Span.comp_r, pow_succ', pow_succ']
    exact comap_comp_pow_le pullback.condition.symm h ih

end Iterate

end AlgebraicGeometry.Scheme.IdealSheafData
