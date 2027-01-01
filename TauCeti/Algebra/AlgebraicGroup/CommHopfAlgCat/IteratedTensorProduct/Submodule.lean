/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.WreathProduct
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.LinearAlgebra.TensorProduct.Finiteness

/-!
# Products of submodules of the factors of a finite tensor product

Let `G i`, for `i : ι`, be a finite family of affine groups over a commutative ring `R`, with
coordinate Hopf algebras `H i`. Submodules `S i` of the `H i` give a submodule of the coordinate
ring of the product of the `G i`: it is spanned by the functions `g ↦ ∏ i, x i (g i)` with `x i` in
`S i`. In this file it is written as the product `∏ᶠ i, (S i).map (includeFactor R H i)` of
submodules of an algebra.

## Main results

* `CommHopfAlgCat.exists_fg_le_finprod_map_includeFactor`: every finitely generated submodule lies
  in such a product with finitely generated `S i`.
* `CommHopfAlgCat.map_wreathTensorPower_finprod_le`: for a power `G ^ κ` and a single submodule `S`,
  the product is stable under the permutations of the factors, and under those automorphisms of the
  factors which preserve `S`.
-/

public section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace CommHopfAlgCat

universe u w

variable (R : Type u) [CommRing R]

variable {R} in
/-- The morphism out of `H ⊗ H'` given by `f` and `g` maps the image of `S ⊗ T` to the product of
the images of `S` and `T`. -/
theorem map_tensorProductDesc_range_mapIncl {H H' L : CommHopfAlgCat.{w} R} (f : H ⟶ L) (g : H' ⟶ L)
    (S : Submodule R H) (T : Submodule R H') :
    (LinearMap.range (TensorProduct.mapIncl S T)).map
        (tensorProductDesc f g).hom.toAlgHom.toLinearMap =
      S.map f.hom.toAlgHom.toLinearMap * T.map g.hom.toAlgHom.toLinearMap := by
  rw [TensorProduct.range_mapIncl, Submodule.map_map₂, Submodule.mul_eq_map₂,
    Submodule.map₂_map_map]
  congr 1
  ext x y
  exact tensorProductDesc_apply_tmul f g x y

variable {ι : Type*} [Finite ι] (H : ι → CommHopfAlgCat.{max u w} R)

/-- Every finitely generated submodule of the coordinate ring of the product of the `G i` lies in a
product of finitely generated submodules of the coordinate rings of the `G i`. -/
theorem exists_fg_le_finprod_map_includeFactor {N : Submodule R (iteratedTensorProduct R H)}
    (hN : N.FG) : ∃ M : ∀ i, Submodule R (H i), (∀ i, (M i).FG) ∧
      N ≤ ∏ᶠ i, (M i).map (includeFactor R H i).hom.toAlgHom.toLinearMap := by
  classical
  have key := iteratedTensorProductDesc_induction R H (includeFactor R H)
    (P := fun l X g ↦ ∀ N : Submodule R X, N.FG →
      ∃ M : ∀ i, Submodule R (H i), (∀ i, (M i).FG) ∧ N.map g.hom.toAlgHom.toLinearMap ≤
        (l.map fun i ↦ (M i).map (includeFactor R H i).hom.toAlgHom.toLinearMap).prod)
    (fun X g e N _ ↦ ⟨⊥, fun _ ↦ Submodule.fg_bot, ?_⟩) (fun i l Y g hi hY N hN ↦ ?_)
  · obtain ⟨l, hl, hl', key⟩ := key
    obtain ⟨M, hM, hNM⟩ := key N hN
    have hid : iteratedTensorProductDesc R H (includeFactor R H) = 𝟙 _ :=
      iteratedTensorProductDesc_includeFactor R H
    rw [hl.prod_map_eq_finprod hl', hid] at hNM
    exact ⟨M, hM, N.map_id.ge.trans hNM⟩
  · have he := (bijective_algebraMap_of_linearEquiv e.symm.toLinearEquiv).surjective
    have h₁ : (1 : Submodule R X) = ⊤ :=
      Submodule.one_eq_range.trans (LinearMap.range_eq_top.mpr he)
    exact (Submodule.map_mono (le_top.trans h₁.ge)).trans_eq (Submodule.map_one _)
  · obtain ⟨S, T, hS, hT, hST⟩ := hN.exists_fg_forall_le_range_map
    obtain ⟨M, hM, hTM⟩ := hY T hT
    refine ⟨Function.update M i S, (Function.forall_update_iff _ _).mpr ⟨hS, fun j _ ↦ hM j⟩, ?_⟩
    refine (Submodule.map_mono (hST S.subtype T.subtype S.range_subtype.ge
      T.range_subtype.ge)).trans ?_
    rw [← TensorProduct.mapIncl, map_tensorProductDesc_range_mapIncl, List.map_cons, List.prod_cons,
      Function.update_self]
    gcongr
    refine hTM.trans_eq (congrArg _ (List.map_congr_left fun j hj ↦ ?_))
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

variable {R H}

/-- The product of submodules of the coordinate rings of the `G i` is monotone. -/
theorem finprod_map_includeFactor_mono {S T : ∀ i, Submodule R (H i)} (h : ∀ i, S i ≤ T i) :
    ∏ᶠ i, (S i).map (includeFactor R H i).hom.toAlgHom.toLinearMap ≤
      ∏ᶠ i, (T i).map (includeFactor R H i).hom.toAlgHom.toLinearMap := by
  let := Fintype.ofFinite ι
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  exact Finset.prod_le_prod fun i _ ↦ Submodule.map_mono (h i)

variable {H : CommHopfAlgCat.{max u w} R} {κ : Type*} [Finite κ]

/-- Let `S` be a submodule of the coordinate ring of `G`, and let `(a, σ)` be an element of
`Aut H ≀ Sym(κ)` such that all `a k` preserve `S`. Then `(a, σ)` preserves the submodule of the
coordinate ring of `G ^ κ` which is the product of the copies of `S`. -/
theorem map_wreathTensorPower_finprod_le {S : Submodule R H} (a : WreathProduct (Aut H) κ)
    (h : ∀ k, S.map (a.left k).asIso.hom.hom.toAlgHom.toLinearMap ≤ S) :
    (∏ᶠ k, S.map (includeFactor R (fun _ : κ ↦ H) k).hom.toAlgHom.toLinearMap).map
        (wreathTensorPower R H κ a).asIso.hom.hom.toAlgHom.toLinearMap ≤
      ∏ᶠ k, S.map (includeFactor R (fun _ : κ ↦ H) k).hom.toAlgHom.toLinearMap := by
  let F := (Submodule.mapHom (wreathTensorPower R H κ a).asIso.hom.hom.toAlgHom).toMonoidHom
  have hF (k : κ) : F (S.map (includeFactor R (fun _ : κ ↦ H) k).hom.toAlgHom.toLinearMap) ≤
      S.map (includeFactor R (fun _ : κ ↦ H) (a.right k)).hom.toAlgHom.toLinearMap := by
    rintro - ⟨-, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, h (a.right k) ⟨x, hx, rfl⟩,
      congr(($(includeFactor_wreathTensorPower a k)).hom x).symm⟩
  let := Fintype.ofFinite κ
  rw [finprod_eq_prod_of_fintype]
  exact (map_prod F _ _).trans_le <| (Finset.prod_le_prod fun k _ ↦ hF k).trans_eq <|
    Equiv.prod_comp a.right fun k ↦ S.map (includeFactor R (fun _ ↦ H) k).hom.toAlgHom.toLinearMap

end CommHopfAlgCat
