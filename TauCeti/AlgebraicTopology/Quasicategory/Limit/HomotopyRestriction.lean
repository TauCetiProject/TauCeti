/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension

/-!
# Natural transformations to a limit cone

Let `C` be a quasicategory. A natural transformation between maps `K ⟶ C` is a homotopy, and two of
them have the same class when they define the same morphism in the homotopy category of `Fun(K, C)`.
This file shows that the class of a natural transformation whose target is a limit cone is
determined by the class of its restriction to the diagram: restriction has the right lifting
property against `∂Δ[2] ⟶ Δ[2]`, for triangles with the given endpoints, and so an equality of
classes lifts (`SSet.HomotopyCategory.homMk_eq_of_lift`).

## Main results

* `SSet.slice.IsLimit.toHom_eq_of_precomp_inr`: transformations to a limit cone.

## References

* J. Lurie, *Higher Topos Theory*, Definition 1.2.13.4 (limits).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet

open HomotopyCategory Subcomplex

variable {K C : SSet.{u}}

/-- **The class of a natural transformation to a limit cone is determined by the class of its
restriction to the diagram.** -/
theorem slice.IsLimit.toHom_eq_of_precomp_inr [Quasicategory C] {q : K ⟶ C} {d : (slice q) _⦋0⦌}
    (hd : slice.IsLimit q d) {f g : join Δ[0] K ⟶ C} (hg : (slice.objEquiv d).val = g)
    {H H' : Homotopy f g}
    (h : (H.precomp (join.inr _ _)).toHom = (H'.precomp (join.inr _ _)).toHom) :
    H.toHom = H'.toHom := by
  subst hg
  let R := range (join.map ∂Δ[0].ι (𝟙 K))
  have := join.isIso_inr (L := K) (not_nonempty_boundary_zero.{u})
  let e : K ⟶ R := join.inr ∂Δ[0] K ≫ toRange (join.map ∂Δ[0].ι (𝟙 K))
  have he : e ≫ R.ι = join.inr _ _ := by simp [e, R]
  have hR : (pre (join.inr Δ[0] K)).app C ≫ (pre (inv e)).app C = (pre R.ι).app C := by
    rw [← NatTrans.comp_app, ← pre_map, ← he, IsIso.inv_hom_id_assoc]
  rw [Homotopy.toHom_eq_homMk, Homotopy.toHom_eq_homMk]
  refine homMk_eq_of_lift ((pre R.ι).app C) (fun t s hts _ hb ↦ ?_) ?_
  · refine exists_lift_pre_of_exists_extension_unionProd R ∂Δ[2] t s hts fun g hg _ ↦
      hd.exists_extension_unionProd (Or.inr two_ne_zero) g ?_
    have h0 : const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (Fin.last 0)) = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [join.prism.corner_succ_right, Category.assoc, hg, h0, join.map_id, ← ihomObj₀Equiv_app]
    exact ((Equiv.eq_symm_apply _).1 hb).symm
  · rw [← hR, Edge.map_comp, Edge.map_comp]
    rw [Homotopy.toHom_precomp_eq_iff, Homotopy.toHom_eq_homMk, Homotopy.toHom_eq_homMk] at h
    exact congrArg (mapHomotopyCategory ((pre (inv e)).app C)).map h

end SSet
