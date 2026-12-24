/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension

/-!
# Natural transformations out of initial vertices

A natural transformation between maps `K ⟶ C` of simplicial sets is a homotopy, and two of them have
the same class when they define the same morphism in the homotopy category of `Fun(K, C)`. For a
quasicategory `C`, this file shows that the class of a natural transformation is determined by the
class of its restriction to a subcomplex if its source sends the first vertex of every other simplex
to an initial vertex: restriction has the right lifting property against `∂Δ[2] ⟶ Δ[2]`, for
triangles with the given endpoints, and so an equality of classes lifts
(`SSet.HomotopyCategory.homMk_eq_of_lift`).

## Main results

* `SSet.Homotopy.toHom_eq_of_precomp_ι`: restriction to a subcomplex.
* `SSet.Homotopy.toHom_eq_of_isTerminal`: natural transformations between maps out of a point.
* `SSet.Homotopy.toHom_eq_of_homMk_component_eq`: restriction to a vertex.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.2.15 (restriction of functors which are Kan
  extended).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet

open HomotopyCategory Subcomplex

variable {K C : SSet.{u}}

/-- The class of a natural transformation `f ⟶ g` of maps `K ⟶ C` is determined by the class of its
restriction to a subcomplex `S` of `K` when `f` sends the first vertex of every simplex outside `S`
to an initial vertex. -/
theorem Homotopy.toHom_eq_of_precomp_ι [Quasicategory C] (S : K.Subcomplex)
    {f g : K ⟶ C}
    (hS : ∀ ⦃n : ℕ⦄ (σ : K _⦋n⦌), σ ∉ S.obj _ →
      C.IsInitialVertex (f.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ)))
    {H H' : Homotopy f g}
    (h : (H.precomp S.ι).toHom = (H'.precomp S.ι).toHom) : H.toHom = H'.toHom := by
  rw [toHom_precomp_eq_iff] at h
  rw [toHom_eq_homMk, toHom_eq_homMk] at h ⊢
  refine homMk_eq_of_lift ((pre S.ι).app C) (fun t s hts ha _ ↦ ?_) h
  refine exists_lift_pre_of_exists_extension_unionProd S ∂Δ[2] t s hts fun g hg _ ↦
    exists_extension_of_boundary_at_vertex _ g (fun _ ↦ 0) C.IsInitialVertex
      (fun n σ₀ hσ₀ ↦ (isInitialVertex_iff _).1 hσ₀ σ₀ rfl) fun d c ↦ ?_
  have hc : c.simplex ∉ (unionProd S ∂Δ[2]).obj _ := fun h ↦ c.notMem ⟨⟨_, h⟩, rfl⟩
  rw [mem_unionProd_iff, not_or] at hc
  -- A simplex outside the boundary meets every vertex, so its first vertex is `0`.
  have hsurj : Function.Surjective c.simplex.2 := not_not.1 hc.1
  have h0 : c.simplex.2 0 = (0 : Fin 3) := by
    obtain ⟨i, hi⟩ := hsurj 0
    exact le_antisymm ((stdSimplex.monotone_apply c.simplex.2 (Fin.zero_le i)).trans hi.le)
      (Fin.zero_le _)
  refine ⟨(unionProd.ι₁ S ∂Δ[2]).app _
    (K.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op c.simplex.1, boundary.vertex 1 0), ?_, ?_⟩
  · refine Prod.ext rfl ?_
    refine (boundary.vertex_val 1 0).trans (stdSimplex.ext _ _ fun _ ↦ ?_)
    exact h0.symm
  · rw [← NatTrans.comp_app_apply, hg, ← ihomObj₀Equiv_app_vertex, ha, Equiv.apply_symm_apply]
    exact hS _ hc.2

/-- The class of a natural transformation between maps out of a point is determined by the class of
its component. -/
theorem Homotopy.toHom_eq_of_isTerminal (hK : Limits.IsTerminal K) (v : K _⦋0⦌) {f g : K ⟶ C}
    {H H' : Homotopy f g} (h : homMk (H.component v) = homMk (H'.component v)) :
    H.toHom = H'.toHom := by
  have := isIso_evalAt_of_isTerminal hK v C
  have hF : mapHomotopyCategory (evalAt v C) ⋙ mapHomotopyCategory (inv (evalAt v C)) = 𝟭 _ := by
    rw [← mapHomotopyCategory_comp, IsIso.hom_inv_id, mapHomotopyCategory_id]
  have : (mapHomotopyCategory (evalAt v C)).Faithful := Functor.Faithful.of_comp_eq hF
  exact (mapHomotopyCategory (evalAt v C)).map_injective ((homMk_component_eq_iff H H' v).1 h)

/-- The class of a natural transformation `f ⟶ g` of maps `K ⟶ C` is determined by the class of its
component at a vertex `v` when `f` sends the first vertex of every simplex, other than the
degenerate simplices at `v`, to an initial vertex. -/
theorem Homotopy.toHom_eq_of_homMk_component_eq [Quasicategory C] (v : K _⦋0⦌) {f g : K ⟶ C}
    (hv : ∀ ⦃n : ℕ⦄ (σ : K _⦋n⦌), σ ≠ K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v →
      C.IsInitialVertex (f.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ)))
    {H H' : Homotopy f g} (h : homMk (H.component v) = homMk (H'.component v)) :
    H.toHom = H'.toHom := by
  refine toHom_eq_of_precomp_ι (ofSimplex v)
    (fun n σ hσ ↦ hv σ fun e ↦ hσ ((mem_ofSimplex₀_obj_iff v σ).2 e)) ?_
  refine toHom_eq_of_isTerminal (isTerminalOfSimplex v) ⟨v, mem_ofSimplex_obj v⟩ ?_
  rw [component_precomp, component_precomp]
  exact h

end SSet
