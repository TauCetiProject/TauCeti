/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.Cartesianization.Basic
import Mathlib.Order.Minimal

/-!
# Generators of maps in an exact diagram

For a finite poset, an inclusion of nonempty upper sets can be factored by
removing one minimal element at a time. In an exact diagram each such step
is a base change of the map from a principal upper set to its strict part.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.19.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Cartesianization

variable {P : Type u} [PartialOrder P] [OrderTop P]

namespace Shape

/-- The upper set of points strictly greater than a given nonmaximal point. -/
def strict (x : P) (hx : x ≠ ⊤) : Shape P :=
  ⟨UpperSet.Ioi x, UpperSet.le_Ici.mpr (UpperSet.mem_Ioi_iff.mpr (lt_top_iff_ne_top.mpr hx))⟩

/-- Removing the generating point gives the strict upper set. -/
lemma principal_le_strict (x : P) (hx : x ≠ ⊤) : principal P x ≤ strict x hx :=
  UpperSet.Ici_le_Ioi x

end Shape

open Shape

variable {C : Type v} [Category.{w} C] {G : Shape P ⥤ C}

/-- In an exact square, the map from the meet to one vertex is the base change
of the map from the other vertex to the join. -/
lemma IsExact.map_of_exact_square (h : IsExact G) (E : MorphismProperty C)
    [E.IsStableUnderBaseChange] {U W A B : Shape P} (hUW : U ≤ W) (hAB : A ≤ B)
    (hU : A ⊓ W = U) (hB : A ⊔ W = B) (he : E (G.map (homOfLE hAB))) :
    E (G.map (homOfLE hUW)) := by
  subst U B
  exact E.of_isPullback (h A W) he

/-- In an exact diagram, a class stable under composition and base change
contains the map from `U` to `V` if it contains the generators for the points
of `U` omitted from `V`. -/
theorem IsExact.map_of_generators [Finite P] (h : IsExact G) (E : MorphismProperty C)
    [E.IsStableUnderBaseChange] [E.IsMultiplicative] {U V : Shape P} (hUV : U ≤ V)
    (hw : ∀ x, x ∈ U.val → x ∉ V.val → ∀ hx : x ≠ ⊤,
      E (G.map (homOfLE (principal_le_strict x hx)))) :
    E (G.map (homOfLE hUV)) := by
  induction U using WellFoundedGT.induction with
  | ind U ih =>
    rcases hUV.eq_or_lt with rfl | hlt
    · change E (G.map (𝟙 U))
      rw [G.map_id]
      exact E.id_mem _
    obtain ⟨x, ⟨hx, hx'⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
      (fun x ↦ x ∈ U.val ∧ x ∉ V.val) (Set.exists_of_ssubset hlt)
    have hxt : x ≠ ⊤ := by rintro rfl; exact hx' (top_mem V)
    have hn {y} (hyx : y ≤ x) : y ∉ V.val := fun hy ↦ hx' (V.val.upper hyx hy)
    let W : Shape P := ⟨U.val.erase x, UpperSet.le_Ici.mpr
      ⟨top_mem U, (lt_top_iff_ne_top.mpr hxt).not_ge⟩⟩
    have huw : U < W := UpperSet.lt_erase.mpr hx
    have hwv : W ≤ V := fun _ hy ↦ ⟨hUV hy, fun hyx ↦ hn hyx hy⟩
    have hu : principal P x ⊓ W = U := Subtype.ext
      (UpperSet.Ici_inf_erase hx fun y hy hyx ↦ hyx.antisymm (hmin ⟨hy, hn hyx⟩ hyx))
    have hs : principal P x ⊔ W = strict x hxt := by
      refine Subtype.ext (SetLike.ext fun y ↦ ?_)
      exact ⟨fun hy ↦ lt_of_le_not_ge hy.1 hy.2.2,
        fun hy ↦ ⟨hy.le, U.val.upper hy.le hx, hy.not_ge⟩⟩
    rw [← homOfLE_comp huw.le hwv, G.map_comp]
    exact E.comp_mem _ _ (h.map_of_exact_square E huw.le (principal_le_strict x hxt)
      hu hs (hw x hx hx' hxt)) (ih W huw hwv fun y hy ↦ hw y hy.1)

end CategoryTheory.Cartesianization
