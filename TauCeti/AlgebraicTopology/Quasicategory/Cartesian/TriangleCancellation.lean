/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Cancellation of Cartesian edges in a triangle

For a triangle in the source of an inner fibration over a quasicategory, if the
second and long edges are Cartesian, so is the first edge. Dually, if the first
and long edges are coCartesian, so is the second.

To test a Cartesian edge, fix a simplex in the source and consider the relative
coslice map restricting cocones on it to its boundary. The Cartesian property
is precisely the lifting of edges with prescribed target for every such test,
by transposing the defining lifting property on relative slices. More generally
the test map lifts last horns whose final edge projects to a Cartesian edge,
since joining a last horn with a boundary gives a last horn.

Extend the test for the first edge across the triangle. Starting at the prescribed
vertex over the middle vertex, lift the second edge forwards and the long edge
backwards. The resulting last horn lifts by the Cartesian property of the second
edge. Its missing face is the desired lift.

## Main results

* `SSet.Edge.isCartesian_iff_hasLift_coslice`: the relative coslice test for Cartesian edges.
* `SSet.Edge.IsCartesian.of_compStruct_of_isCartesian`: cancellation of Cartesian edges.
* `SSet.Edge.IsCoCartesian.of_compStruct_of_isCoCartesian`: the dual cancellation theorem.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ S}

namespace Edge

variable {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}

private lemma yonedaEquiv_symm_lastEdge_two :
    yonedaEquiv.symm (stdSimplex.edge 2 (Fin.last 1).castSucc
      (Fin.last 2) (Fin.le_last _)) = stdSimplex.{u}.δ 0 := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext j
  fin_cases j <;> rfl

/-- Relative coslices under a simplex, restricted to its boundary, lift last horns
whose final edge projects to a Cartesian edge. For dimension one the projected edge
is read on the bottom map of the square. -/
theorem IsCartesian.hasLift_horn_last_coslice (hf : f.IsCartesian p) {n m : ℕ}
    (τ : Δ[n] ⟶ X) {a b} (sq : CommSq a Λ[m + 1, Fin.last (m + 1)].ι
      (coslice.restrictionMap ∂Δ[n].ι p τ) b)
    (he : yonedaEquiv.symm (stdSimplex.edge (m + 1) (Fin.last m).castSucc (Fin.last _)
      (Fin.le_last _)) ≫ b ≫ pullback.fst _ _ ≫ coslice.π _ = yonedaEquiv.symm f.edge) :
    sq.HasLift := by
  refine coslice.hasLift_restrictionMap_of_isPushout (Subcomplex.unionJoin.isPushout _ _)
    (Subcomplex.unionJoin.ι₁_ι _ _) (Subcomplex.unionJoin.ι₂_ι _ _) sq fun {t d} w h ↦ ?_
  let e := join.unionJoinBoundaryHornLastIso.{u} n m
  let r := join.stdSimplexIso.{u} n (m + 1)
  have he' : e.hom ≫ Λ[n + m + 2, Fin.last _].ι =
      (Subcomplex.unionJoin ∂Δ[n] Λ[m + 1, Fin.last _]).ι ≫ r.hom :=
    join.unionJoinBoundaryHornLastIso_hom_ι _ _
  obtain ⟨l, hl, hlp⟩ := hf.exists_lift_horn_last (e.inv ≫ t) (by
      rw [← join.yonedaEquiv_inr_comp_unionJoinBoundaryHornLastIso_hom, ← yonedaEquiv_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, h, he, Equiv.apply_symm_apply, e])
    (r.inv ≫ d) (by
      rw [Category.assoc, w.w, ← cancel_epi e.hom, Iso.hom_inv_id_assoc,
        reassoc_of% he', Iso.hom_inv_id_assoc])
  exact ⟨⟨⟨r.hom ≫ l, by rw [← Category.assoc, ← he', Category.assoc, hl,
    Iso.hom_inv_id_assoc], by rw [Category.assoc, hlp, Iso.hom_inv_id_assoc]⟩⟩⟩

/-- Testing an edge on the relative coslices of all simplices restricted to their
boundaries detects Cartesian edges. Each test only asks for lifts with prescribed target. -/
theorem isCartesian_iff_hasLift_coslice (f : Edge x y) (p : X ⟶ S) :
    f.IsCartesian p ↔ ∀ ⦃n : ℕ⦄ (τ : Δ[n] ⟶ X) ⦃a b⦄
      (sq : CommSq a (stdSimplex.δ 0) (coslice.restrictionMap ∂Δ[n].ι p τ) b),
      b ≫ pullback.fst _ _ ≫ coslice.π _ = yonedaEquiv.symm f.edge → sq.HasLift := by
  constructor
  · intro hf n τ a b sq hb
    let e : Δ[0] ⟶ (Λ[1, 1] : SSet.{u}) := horn.ι 1 0 (by decide)
    have : IsIso e := horn.isIso_ι_one 1 0 (by decide)
    have h : e ≫ Λ[1, 1].ι = stdSimplex.δ 0 := horn.ι_ι _ _ _
    have w : CommSq (inv e ≫ a) Λ[1, 1].ι (coslice.restrictionMap ∂Δ[n].ι p τ) b :=
      ⟨by rw [Category.assoc, sq.w, ← h, Category.assoc, IsIso.inv_hom_id_assoc]⟩
    have := hf.hasLift_horn_last_coslice (m := 0) τ w (by
      rw [join.yonedaEquiv_symm_lastEdge_one, Category.id_comp, hb])
    exact ⟨⟨⟨w.lift, by rw [← h, Category.assoc, w.fac_left, IsIso.hom_inv_id_assoc],
      w.fac_right⟩⟩⟩
  · intro H
    rw [isCartesian_iff, rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact slice.hasLiftingProperty_restrictionMap_of_coslice _ _ _ _ (@H n)

end Edge

namespace Edge

variable [Quasicategory S] [InnerFibration p] {x y z : X _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z}

/-- In a composition triangle over a quasicategory, cancel a Cartesian second edge
from a Cartesian long edge (HTT Proposition 2.4.1.7). -/
theorem IsCartesian.of_compStruct_of_isCartesian (hg : g.IsCartesian p)
    (hh : h.IsCartesian p) (c : CompStruct f g h) : f.IsCartesian p := by
  refine (isCartesian_iff_hasLift_coslice _ _).mpr fun {n} τ {a b} sq hb ↦ ?_
  have := quasicategory_of_innerFibration p
  let q := coslice.restrictionMap ∂Δ[n].ι p τ
  let r := coslice.map (𝟙 _) p (p := ∂Δ[n].ι ≫ τ) (q := ∂Δ[n].ι ≫ τ ≫ p) (by simp)
  let s := coslice.map ∂Δ[n].ι (𝟙 S) (p := τ ≫ p) (q := ∂Δ[n].ι ≫ τ ≫ p) (by simp)
  let π := pullback.fst r s ≫ coslice.π _
  have : LeftFibration (pullback.fst r s) :=
    LeftFibration.of_isPullback (IsPullback.of_hasPullback r s).flip
  have := leftAnodyneExtensions.δ_two_two.hasLiftingProperty π
  -- Extend the test over the whole triangle, then lift its second edge out of the given target.
  have tri : CommSq b (stdSimplex.δ 2) π (yonedaEquiv.symm c.simplex) :=
    ⟨by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂]
      exact hb⟩
  have := leftAnodyneExtensions.δ_one_one.hasLiftingProperty q
  have w : CommSq a (stdSimplex.δ 1) q (stdSimplex.δ 0 ≫ tri.lift) := ⟨by
    rw [sq.w, ← dsimp% stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := 1) (by decide),
      tri.fac_left]⟩
  -- Lift the long edge into that target, then fill the resulting last horn.
  have v : CommSq (stdSimplex.δ 0 ≫ w.lift) (stdSimplex.δ 0) q (stdSimplex.δ 1 ≫ tri.lift) :=
    ⟨by rw [Category.assoc, w.fac_right, dsimp% stdSimplex.δ_comp_δ_self_assoc
      (i := (0 : Fin 2))]⟩
  have := (isCartesian_iff_hasLift_coslice _ _).mp hh τ v (by
    rw [Category.assoc, tri.fac_right, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁])
  let hornMap := horn₂₂.isPushout.desc _ _ v.fac_left
  have u : CommSq hornMap Λ[2, 2].ι q tri.lift := ⟨horn₂₂.isPushout.hom_ext
    (by rw [IsPushout.inl_desc_assoc, v.fac_right, horn.ι_ι_assoc])
    (by rw [IsPushout.inr_desc_assoc, w.fac_right, horn.ι_ι_assoc])⟩
  have := hg.hasLift_horn_last_coslice (m := 1) τ u (by
    rw [yonedaEquiv_symm_lastEdge_two, tri.fac_right, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀])
  refine ⟨⟨⟨stdSimplex.δ 2 ≫ u.lift, ?_, by rw [Category.assoc, u.fac_right, tri.fac_left]⟩⟩⟩
  rw [dsimp% stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := 1) (by decide),
    ← horn.ι_ι_assoc (n := 1) 2 0 (by decide), u.fac_left, IsPushout.inr_desc, w.fac_left]

/-- Dually, cancel a coCartesian first edge from a coCartesian long edge. -/
theorem IsCoCartesian.of_compStruct_of_isCoCartesian (hf : f.IsCoCartesian p)
    (hh : h.IsCoCartesian p) (c : CompStruct f g h) : g.IsCoCartesian p := by
  rw [isCoCartesian_iff_isCartesian_opEquiv] at hf hh ⊢
  exact hf.of_compStruct_of_isCartesian hh (CompStruct.opEquiv c)

end Edge

end SSet
