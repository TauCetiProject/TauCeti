/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Restrictions of bilinear forms

Restricting an alternating form to any submodule preserves alternation.

For a reflexive bilinear form `B` (one with `B x y = 0 → B y x = 0`, for instance a symmetric one)
and a family `v` of vectors, the restriction of `B` to the span `W` of `v` is nondegenerate
exactly when no nonzero `x ∈ W` pairs to zero with every `v i`. Linearity reduces pairing with
all of `W` to pairing with the spanning family, and reflexivity makes the left-separating
condition enough.

## Main results

* `LinearMap.BilinForm.IsRefl.restrict_span_range_nondegenerate_iff`: for a reflexive `B`, the
  restriction of `B` to `span R (range v)` is nondegenerate iff the only `x` in that span with
  `B x (v i) = 0` for every `i` is `0`.
-/

public section

namespace LinearMap.BilinForm

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The restriction of an alternating bilinear form to a submodule is alternating. -/
theorem IsAlt.restrict {B : LinearMap.BilinForm R M} (hB : B.IsAlt) (p : Submodule R M) :
    (B.restrict p).IsAlt :=
  fun x ↦ by
    rw [BilinForm.restrict_apply, domRestrict_apply]
    exact hB x

/-- **A reflexive form on the span of a family**: the restriction of a reflexive bilinear form
`B` to the `R`-span of `v` is nondegenerate exactly when no nonzero `x` in that span has
`B x (v i) = 0` for every `i`. -/
theorem IsRefl.restrict_span_range_nondegenerate_iff {B : LinearMap.BilinForm R M} (hB : B.IsRefl)
    (v : ι → M) :
    (B.restrict (Submodule.span R (Set.range v))).Nondegenerate ↔
      ∀ x ∈ Submodule.span R (Set.range v), (∀ i, B x (v i) = 0) → x = 0 := by
  set W := Submodule.span R (Set.range v)
  refine ⟨fun h x hx hxv ↦ ?_, fun h ↦ ?_⟩
  · -- `B x` is linear and vanishes on `v`, hence on its span
    have hW : ∀ y ∈ W, B x y = 0 := by
      refine fun y hy ↦ LinearMap.eqOn_span (f := B x) (g := 0) ?_ hy
      rintro _ ⟨i, rfl⟩
      rw [LinearMap.zero_apply]
      exact hxv i
    refine congrArg Subtype.val (h.1 ⟨x, hx⟩ fun y ↦ ?_)
    rw [restrict_apply, LinearMap.domRestrict_apply]
    exact hW y y.property
  · have hleft : (B.restrict W).SeparatingLeft := fun x hx ↦ Subtype.ext <|
      h x x.property fun i ↦ by
        simpa only [restrict_apply, LinearMap.domRestrict_apply] using
          hx ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    refine ⟨hleft, fun y hy ↦ hleft y fun x ↦ ?_⟩
    simp only [restrict_apply, LinearMap.domRestrict_apply] at hy ⊢
    exact hB.eq_zero (hy x)

end LinearMap.BilinForm
