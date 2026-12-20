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

The restriction identity holds over commutative semirings and the index formula over rings.
For submodules `M ≤ S`,
`dualMap_inclusion_restrict` identifies the restriction to `M` of the character of a vector
in `M`. If restriction of duals and the pairing on `S` are injective,
`natCard_range_restrict_quotient_comap` identifies `[S : M]` with the index in the pairing
image of `S` of those characters that restrict to the pairing image of `M`.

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

open Module

section Restriction

/-- Restriction of the character of a vector agrees with the smaller pairing. -/
@[simp↓] theorem dualMap_inclusion_restrict {R A : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] (B : LinearMap.BilinForm R A) {M S : Submodule R A} (hMS : M ≤ S) (u : M) :
    (Submodule.inclusion hMS).dualMap (B.restrict S (Submodule.inclusion hMS u)) =
      B.restrict M u := by
  ext v
  simp only [LinearMap.dualMap_apply, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply, Submodule.coe_inclusion]

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  (B : LinearMap.BilinForm R A) {M S : Submodule R A}

/-- The pairing identifies a submodule index with the corresponding dual image index. -/
theorem natCard_range_restrict_quotient_comap
    (hMS : M ≤ S) (hinj : Function.Injective (Submodule.inclusion hMS).dualMap)
    (hB : Function.Injective (B.restrict S)) :
    Nat.card (HasQuotient.Quotient ↥(B.restrict S).range (self := Submodule.hasQuotient (R := R))
      (((B.restrict M).range.comap (Submodule.inclusion hMS).dualMap).submoduleOf
        (B.restrict S).range)) = Nat.card (S ⧸ M.submoduleOf S) := by
  let g := (B.restrict S).rangeRestrict
  have hginj : Function.Injective g := fun _ _ hxy ↦
    hB (congrArg Subtype.val hxy)
  let eg := LinearEquiv.ofBijective g ⟨hginj, LinearMap.surjective_rangeRestrict _⟩
  have hmap : (M.submoduleOf S).map eg.toLinearMap =
      ((LinearMap.range (B.restrict M)).comap
        (Submodule.inclusion hMS).dualMap).submoduleOf
        (LinearMap.range (B.restrict S)) := by
    ext ⟨f, hf⟩; simp only [Submodule.mem_map, Submodule.mem_submoduleOf, Submodule.mem_comap]
    refine ⟨fun ⟨x, hxM, hxf⟩ ↦ ⟨⟨x.val, hxM⟩, by
      rw [← B.dualMap_inclusion_restrict hMS]
      exact congrArg (Submodule.inclusion hMS).dualMap (congrArg Subtype.val hxf)⟩, ?_⟩
    rintro ⟨⟨u, huM⟩, hu⟩
    refine ⟨⟨u, hMS huM⟩, huM, Subtype.ext (hinj ?_)⟩
    exact (B.dualMap_inclusion_restrict hMS ⟨u, huM⟩).trans hu
  exact (Nat.card_congr
    (Submodule.Quotient.equiv (M.submoduleOf S) _ eg hmap).toEquiv).symm

end Restriction

end LinearMap.BilinForm
