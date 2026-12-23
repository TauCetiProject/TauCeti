/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import Mathlib.Order.WellFoundedSet

/-!
# Classes of subquotients in abelian `K₀`

The class in `TauCeti.AbelianK0 C` of an object presented as a subquotient `Z / B` of an object
`A` is the difference of the classes of `Z` and `B`. In particular, for subobjects `K ≤ X` of `A`,
the class of the quotient `X / K` is `[X] - [K]`. The classes of the successive quotients of an
increasing sequence of subobjects therefore telescope.

The preimage in `Z` of a subobject `K` of `Z / B` has the class `[B] + [K]`. So if the values of an
additive invariant on the subobjects of `A` form a well-founded set, the values on the subobjects of
a subquotient of `A` do so too.

## Main results

* `TauCeti.AbelianK0.of_eq_sub_of_subquotientPresentation`: `[Y] = [Z] - [B]` for a subquotient
  presentation of `Y` by subobjects `B ≤ Z`.
* `TauCeti.AbelianK0.of_cokernel_ofLE`: `[X / K] = [X] - [K]` for subobjects `K ≤ X`.
* `TauCeti.AbelianK0.sum_range_of_cokernel_ofLE`: `∑ j < i, [cⱼ₊₁ / cⱼ] = [cᵢ] - [c₀]` for an
  increasing sequence `c` of subobjects.
* `TauCeti.AbelianK0.of_preimage`: `[P⁻¹(K)] = [B] + [K]` for a subquotient presentation `P` of `Y`
  by `B ≤ Z` and a subobject `K` of `Y`.
* `TauCeti.AbelianK0.isWF_range_of_subquotientPresentation`: well-foundedness of the values of an
  additive invariant on subobjects passes to subquotients.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti.AbelianK0

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C] {A : C}

/-- The class of an object presented as a subquotient `Z / B` is `[Z] - [B]`. -/
theorem of_eq_sub_of_subquotientPresentation {Y : C} (P : SubquotientPresentation A Y) :
    (of Y : AbelianK0 C) = of (P.Z : C) - of (P.B : C) := by
  rw [← of_congr P.iso, of_eq_add_of_cokernel (Subobject.ofLE P.B P.Z P.le), add_sub_cancel_left]

/-- The class of the quotient `X / K` of subobjects `K ≤ X` is `[X] - [K]`. -/
theorem of_cokernel_ofLE {K X : Subobject A} (h : K ≤ X) :
    (of (cokernel (Subobject.ofLE K X h)) : AbelianK0 C) = of (X : C) - of (K : C) :=
  of_eq_sub_of_subquotientPresentation (SubquotientPresentation.quotient K X h)

/-- The classes of the successive quotients of an increasing sequence `c` of subobjects telescope:
`∑ j < i, [cⱼ₊₁ / cⱼ] = [cᵢ] - [c₀]`. -/
theorem sum_range_of_cokernel_ofLE {c : ℕ → Subobject A} (hc : Monotone c) (i : ℕ) :
    ∑ j ∈ Finset.range i,
      (of (cokernel (Subobject.ofLE (c j) (c (j + 1)) (hc j.le_succ))) : AbelianK0 C) =
        of (c i : C) - of (c 0 : C) := by
  simp_rw [of_cokernel_ofLE]
  exact Finset.sum_range_sub (fun j ↦ (of (c j : C) : AbelianK0 C)) i

/-- The preimage of a subobject `K` of `Y` under a presentation of `Y` as a subquotient `Z / B` has
the class `[B] + [K]`. -/
theorem of_preimage {Y : C} (P : SubquotientPresentation A Y) (K : Subobject Y) :
    (of (P.preimage K : C) : AbelianK0 C) = of (P.B : C) + of (K : C) := by
  have h := of_eq_sub_of_subquotientPresentation (P.subquotient ⊥ K bot_le)
  rw [of_cokernel_ofLE, of_eq_zero_of_isZero ((isZero_zero C).of_iso Subobject.botCoeIsoZero),
    sub_zero, SubquotientPresentation.subquotient_Z, SubquotientPresentation.subquotient_B,
    SubquotientPresentation.preimage_bot] at h
  rw [h, add_sub_cancel]

/-- If the values of an additive invariant `f` on the subobjects of `A` form a well-founded set, so
do its values on the subobjects of a subquotient `Y` of `A`. For the quotient of `A` by an
epimorphism, use `TauCeti.SubquotientPresentation.ofEpiTop`. -/
theorem isWF_range_of_subquotientPresentation {G : Type*} [AddZeroClass G] [Preorder G]
    [AddLeftStrictMono G] (f : AbelianK0 C →+ G) {Y : C} (P : SubquotientPresentation A Y)
    (hf : (Set.range fun K : Subobject A ↦ f (of (K : C))).IsWF) :
    (Set.range fun K : Subobject Y ↦ f (of (K : C))).IsWF := by
  rw [Set.isWF_iff_no_descending_seq] at hf ⊢
  intro g hg hmem
  choose K hK using hmem
  exact hf _ (hg.const_add (f (of (P.B : C)))) fun n ↦
    ⟨P.preimage (K n), by simp only [of_preimage, map_add, ← hK]⟩

end TauCeti.AbelianK0
