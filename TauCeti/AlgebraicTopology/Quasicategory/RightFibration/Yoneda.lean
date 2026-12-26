/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice.Model
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.OneSided
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Maps out of a slice into a right fibration

For a vertex `y` of a simplicial set `X`, the slice cone model `X_{/y} = SSet.sliceModel X y`
contracts onto the identity edge of `y` (`SSet.sliceModelContraction`). This file proves the
uniqueness half of the Yoneda lemma for right fibrations in this form: two maps `a, b` from
`X_{/y}` to a right fibration `p : E ⟶ B`, lying over the same map `u : X_{/y} ⟶ B`, are homotopic
over `u` as soon as their values at the identity of `y` are joined by an edge of the fibre of `p`.
Every map from `X_{/y}` to `E` over `u` is moreover determined, up to such a homotopy, by a vertex
of the fibre of `p` over the image of the identity of `y`, and every vertex of that fibre is joined
by a fibre edge to the value at the identity of some map over `u`.

Both statements come from the contraction: precomposed with `a`, it is a homotopy from `a` to the
constant map at the value of `a` at the identity, lying over the contraction precomposed with `u`.
So `a` and `b` are lifts with homotopic final endpoints of one edge of the right fibration
`Fun(X_{/y}, E) ⟶ Fun(X_{/y}, B)`, and lifts of an edge with homotopic final endpoints have
homotopic initial endpoints (`SSet.Edge.exists_edge_of_hasLiftingProperty_horn₂₂`).

## Main results

* `SSet.sliceModel.exists_homotopy_of_edge`: maps from `X_{/y}` over the same map are homotopic
  over it when their values at the identity of `y` are joined in the fibre.
* `SSet.sliceModel.exists_comp_eq_of_mem_fiber`: every vertex of the fibre over the image of the
  identity of `y` is joined in the fibre to the value at the identity of a map over a given map.

For a right fibration over the base of the slice, evaluation at the identity is a trivial
Kan fibration onto the fibre, over any simplicial set.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.4.4.5 and §2.1.1 (the slice `X_{/y}` has a
  terminal object, and maps out of it into a right fibration are determined by its image).
* J. Lurie, *Kerodon*, §8.3.3 (the Yoneda lemma for right fibrations).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {E B : SSet.{u}}

namespace sliceModel

variable {X : SSet.{u}} {y : X _⦋0⦌} (p : E ⟶ B) [RightFibration p]

/-- The contraction of `X_{/y}` onto the identity of `y`, precomposed with a map `a`, is a homotopy
from `a` to the constant map at its value at the identity. -/
private noncomputable def contractionHomotopy (a : (sliceModel X y : SSet.{u}) ⟶ E) :
    Homotopy a (const (a.app _ (sliceModelVertex y))) :=
  Homotopy.mk' (sliceModelContraction y ≫ a) (by rw [ι₀_sliceModelContraction_assoc])
    (by rw [ι₁_sliceModelContraction_assoc, const_comp])

/-- **Maps out of a slice into a right fibration are determined by their value at the identity.**
Two maps `a, b : X_{/y} ⟶ E` over the same map `u : X_{/y} ⟶ B`, whose values at the identity of
`y` are joined by an edge lying over a degenerate edge, are homotopic over `u`. -/
theorem exists_homotopy_of_edge {u : (sliceModel X y : SSet.{u}) ⟶ B}
    {a b : (sliceModel X y : SSet.{u}) ⟶ E} (ha : a ≫ p = u) (hb : b ≫ p = u)
    (e : Edge (a.app _ (sliceModelVertex y)) (b.app _ (sliceModelVertex y)))
    (he : p.app _ e.edge = B.σ 0 (u.app _ (sliceModelVertex y))) :
    ∃ H : Homotopy a b, H.h ≫ p = fst _ _ ≫ u := by
  have : HasLiftingProperty Λ[2, 2].ι ((ihom (sliceModel X y : SSet.{u})).map p) :=
    (rightFibration_iff_hasLiftingProperty _).1 inferInstance (2 : Fin 3) (by decide)
  have hv (φ : (sliceModel X y : SSet.{u}) ⟶ E) :
      ((ihom (sliceModel X y : SSet.{u})).map p).app _ ((ihomObj₀Equiv _ _).symm φ) =
        (ihomObj₀Equiv _ _).symm (φ ≫ p) := by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]
  have hu : p.app _ (a.app _ (sliceModelVertex y)) = u.app _ (sliceModelVertex y) := by
    rw [← ha, NatTrans.comp_app_apply]
  -- The edge `e`, as a homotopy between constant maps.
  let He : Homotopy (const (a.app _ (sliceModelVertex y)) : (sliceModel X y : SSet.{u}) ⟶ E)
      (const (b.app _ (sliceModelVertex y))) :=
    Homotopy.mk' (snd _ Δ[1] ≫ yonedaEquiv.symm e.edge)
      e.ι₀_snd_yonedaEquiv_symm_edge
      e.ι₁_snd_yonedaEquiv_symm_edge
  have hHe : He.h ≫ p = fst _ Δ[1] ≫ const (u.app _ (sliceModelVertex y)) := by
    simp only [He, Homotopy.mk'_h, Category.assoc, yonedaEquiv_symm_comp, he,
      σ_zero_eq_yonedaEquiv_const, Equiv.symm_apply_apply, comp_const]
  obtain ⟨e', he'⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₂₂
    ((ihom (sliceModel X y : SSet.{u})).map p) ((ihomEdgeEquiv _ _).symm (contractionHomotopy a))
    ((ihomEdgeEquiv _ _).symm (contractionHomotopy b)) ((ihomEdgeEquiv _ _).symm He)
    (by
      rw [ihom_map_app_ihomEdgeEquiv_symm_edge, ihom_map_app_ihomEdgeEquiv_symm_edge]
      simp only [contractionHomotopy, Homotopy.mk'_h, Category.assoc, ha, hb])
    (by rw [ihom_map_app_ihomEdgeEquiv_symm_edge, hHe, hv, σ_zero_ihomObj₀Equiv_symm,
      const_comp, hu])
  refine ⟨ihomEdgeEquiv a b e', ?_⟩
  rw [ihomEdgeEquiv_apply_h, ← uncurry_natural_right, yonedaEquiv_symm_comp, he', hv,
    σ_zero_ihomObj₀Equiv_symm, Equiv.symm_apply_apply, uncurry_curry, ha]

/-- **Every vertex of the fibre over the image of the identity is joined in the fibre to a value
of a map out of the slice.** For a map `u : X_{/y} ⟶ B` and a vertex `z` of `E` over the image
under `u` of the identity of `y`, there is a map `a : X_{/y} ⟶ E` over `u` whose value at the
identity is joined to `z` by an edge lying over a degenerate edge. -/
theorem exists_comp_eq_of_mem_fiber (u : (sliceModel X y : SSet.{u}) ⟶ B) (z : E _⦋0⦌)
    (hz : p.app _ z = u.app _ (sliceModelVertex y)) :
    ∃ (a : (sliceModel X y : SSet.{u}) ⟶ E) (e : Edge (a.app _ (sliceModelVertex y)) z),
      a ≫ p = u ∧ p.app _ e.edge = B.σ 0 (u.app _ (sliceModelVertex y)) := by
  obtain ⟨a, h, hh⟩ := RightFibration.exists_homotopy_comp_eq p (sliceModelContraction y ≫ u)
    (const z) (by rw [const_comp, hz, ι₁_sliceModelContraction_assoc, const_comp])
  have h₀ : ι₀ ≫ h.h = a := h.h₀
  have hv : (sliceModelContraction y).app _ (verticalEdge (sliceModelVertex y)) =
      (sliceModel X y : SSet.{u}).σ 0 (sliceModelVertex y) := by
    rw [← yonedaEquiv_lift_const_id, ← yonedaEquiv_comp,
      lift_const_sliceModelVertex_sliceModelContraction, σ_zero_eq_yonedaEquiv_const]
  have hpe : p.app _ (h.h.app _ (verticalEdge (sliceModelVertex y))) =
      B.σ 0 (u.app _ (sliceModelVertex y)) := by
    rw [← NatTrans.comp_app_apply, hh, NatTrans.comp_app_apply, hv]
    exact NatTrans.naturality_apply u _ _
  have hc : (const z : (sliceModel X y : SSet.{u}) ⟶ E).app _ (sliceModelVertex y) = z := by simp
  -- The component of `h` at the identity, with its target identified with `z`.
  obtain ⟨e, he⟩ : ∃ e : Edge (a.app _ (sliceModelVertex y)) z,
      e.edge = (h.component (sliceModelVertex y)).edge := ⟨_, Edge.ofEq_edge _ rfl hc⟩
  refine ⟨a, e, ?_, ?_⟩
  · rw [← h₀, Category.assoc, hh, ι₀_sliceModelContraction_assoc]
  · rw [he, Homotopy.component_edge, yonedaEquiv_comp, yonedaEquiv_lift_const_id, hpe]

end sliceModel

namespace ihomOver

open MorphismProperty

variable {S : SSet.{u}}

/-- **The right-fibration Yoneda lemma.** Evaluation on the identity of `s` is a
trivial Kan fibration from the maps over `S` out of the slice to the fibre over `s`
(cf. Kerodon Proposition 4.2.5.4 and Corollary 4.7.3.22). -/
theorem rlp_evalAt_sliceModelVertex (p : E ⟶ S) [RightFibration p] (s : S _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp
      (evalAt p (sliceModelπ S s) (sliceModelVertex s) (sliceModelπ_app_sliceModelVertex s)) := by
  apply rlp_evalAt_of_rightAnodyneExtensions
  rw [yonedaEquiv_symm_zero]
  exact rightAnodyneExtensions_const_sliceModelVertex s
end ihomOver

end SSet
