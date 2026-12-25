/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Slices of strict Segal simplicial sets

A cone over `p : K ⟶ C`, with `C` a strict Segal simplicial set such as the nerve of a category,
is determined by its cone point and its legs (`SSet.slice.ext_of_leg`), and an edge of the slice
by its projection and its target (`SSet.slice.eq_of_π_eq_of_δ_zero_eq`). Simplices lift along the
projection of the slice with prescribed last vertex, because this projection is a right fibration.
Hence the slices of a strict Segal simplicial set are strict Segal (`SSet.slice.isStrictSegal`).

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9 and Proposition 2.1.2.1.
-/

public section

universe u
open CategoryTheory Opposite Simplicial

namespace SSet
variable {X Y K C : SSet.{u}}

namespace slice
variable {p : K ⟶ C}

/-- Maps to a slice of a strict Segal simplicial set agree when they agree on vertices and after
the projection. -/
lemma hom_ext_of_isStrictSegal [C.IsStrictSegal] {a b : X ⟶ slice p} (h : a ≫ π p = b ≫ π p)
    (h₀ : ∀ x : X _⦋0⦌, a.app _ x = b.app _ x) : a = b := by
  refine hom_ext (join.hom_ext_of_edge (by rw [← comp_π, ← comp_π, h])
    (by rw [(homEquiv a).property, (homEquiv b).property]) fun x k ↦ ?_)
  have key (c : X ⟶ slice p) : join.map (const x : Δ[0] ⟶ X) (const k : Δ[0] ⟶ K) ≫
      (homEquiv c).val = join.map (𝟙 _) (const k) ≫ (homEquiv (const (c.app _ x))).val := by
    rw [← const_comp, homEquiv_comp_coe, ← join.map_comp_assoc, Category.id_comp,
      Category.comp_id]
  rw [key a, key b, h₀]

/-- Cones in a strict Segal simplicial set agree when their cone points and their legs do. -/
lemma ext_of_leg [C.IsStrictSegal] {c c' : (slice p) _⦋0⦌} (h : (π p).app _ c = (π p).app _ c')
    (he : ∀ k, (leg c k).edge = (leg c' k).edge) : c = c' := by
  rw [π_app, π_app] at h
  refine objEquiv.injective (Subtype.ext (join.hom_ext_of_edge (yonedaEquiv.injective h)
    (by rw [(objEquiv c).property, (objEquiv c').property]) fun x k ↦ ?_))
  have hx : (const x : Δ[0] ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have := he k
  rw [leg_edge, leg_edge, yonedaEquiv_symm_zero] at this
  have := (cancel_epi _).1 (yonedaEquiv.injective this)
  exact (congrArg (fun a ↦ join.map a (const k) ≫ (objEquiv c).val) hx).trans
    (this.trans (congrArg (fun a ↦ join.map a (const k) ≫ (objEquiv c').val) hx).symm)

/-- An edge of a slice of a strict Segal simplicial set is determined by its projection and its
target. -/
lemma eq_of_π_eq_of_δ_zero_eq [C.IsStrictSegal] {e e' : (slice p) _⦋1⦌}
    (h : (π p).app _ e = (π p).app _ e') (h₀ : (slice p).δ 0 e = (slice p).δ 0 e') : e = e' := by
  have h₁ : (slice p).δ 1 e = (slice p).δ 1 e' := by
    refine ext_of_leg ?_ fun k ↦ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, h]
    · exact (legCompStruct (Edge.mk' e) k).edge_eq_of_isStrictSegal
        (legCompStruct (Edge.mk' e') k) (by exact h) (by rw [h₀])
  refine yonedaEquiv.symm.injective (hom_ext_of_isStrictSegal ?_ fun x ↦ ?_)
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  · obtain ⟨g, rfl⟩ := yonedaEquiv.surjective x
    rw [← yonedaEquiv_comp, ← yonedaEquiv_comp]
    obtain ⟨i, rfl⟩ : ∃ i, g = stdSimplex.δ i := by
      refine ⟨(yonedaEquiv g 0).rev, ?_⟩
      rw [← stdSimplex.const_const_eq_δ_rev]
      refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ ?_)
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases i
    · exact congrArg (fun a ↦ yonedaEquiv (yonedaEquiv.symm a)) h₀
    · exact congrArg (fun a ↦ yonedaEquiv (yonedaEquiv.symm a)) h₁

/-- The slices of a strict Segal simplicial set are strict Segal. -/
instance isStrictSegal [C.IsStrictSegal] : (slice p).IsStrictSegal where
  segal n := by
    constructor
    · intro s s' h
      have hv (i : Fin (n + 1)) : (slice p).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s =
          (slice p).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s' := by
        rw [← spine_vertex, ← spine_vertex, h]
      have ha (i : Fin n) : (slice p).map (SimplexCategory.mkOfSucc i).op s =
          (slice p).map (SimplexCategory.mkOfSucc i).op s' := by
        rw [← spine_arrow, ← spine_arrow, h]
      have hπ : (π p).app _ s = (π p).app _ s' := by
        refine (IsStrictSegal.segal (X := C) n).injective
          (Path.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
        · rw [spine_vertex, spine_vertex, ← NatTrans.naturality_apply,
            ← NatTrans.naturality_apply, hv]
        · rw [spine_arrow, spine_arrow, ← NatTrans.naturality_apply,
            ← NatTrans.naturality_apply, ha]
      refine yonedaEquiv.symm.injective (hom_ext_of_isStrictSegal ?_ fun x ↦ ?_)
      · apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hπ]
      · obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
        obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero g
        exact hv i
    · intro P
      obtain ⟨s, hs⟩ := (IsStrictSegal.segal (X := C) n).surjective (P.map (π p))
      obtain ⟨t, ht, ht'⟩ := RightFibration.exists_lift_last (π p) s (P.vertex (Fin.last n)) (by
        rw [← spine_vertex, hs, Path.map_vertex])
      have hπ (i : Fin n) : (π p).app _ (((slice p).spine n t).arrow i) =
          (π p).app _ (P.arrow i) := by
        rw [spine_arrow, NatTrans.naturality_apply, ht, ← spine_arrow, hs, Path.map_arrow]
      have hv (i : Fin (n + 1)) : ((slice p).spine n t).vertex i = P.vertex i := by
        induction i using Fin.reverseInduction with
        | last => rw [spine_vertex, ht']
        | cast i hi =>
          have := eq_of_π_eq_of_δ_zero_eq (hπ i) (by rw [Path.arrow_tgt, Path.arrow_tgt, hi])
          rw [← Path.arrow_src, ← Path.arrow_src, this]
      exact ⟨t, Path.ext (funext hv) (funext fun i ↦
        eq_of_π_eq_of_δ_zero_eq (hπ i) (by rw [Path.arrow_tgt, Path.arrow_tgt, hv]))⟩

end slice
end SSet
