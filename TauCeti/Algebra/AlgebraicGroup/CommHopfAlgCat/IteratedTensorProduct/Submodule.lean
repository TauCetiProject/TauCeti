/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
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
* `CommHopfAlgCat.finprod_map_includeFactor_mono`: the product is monotone in the `S i`.

For a power `G ^ κ` and copies of a single submodule, the stability of the product under the wreath
product is `CommHopfAlgCat.map_wreathTensorPower_finprod_le`.
-/

public section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace CommHopfAlgCat

universe u w

variable (R : Type u) [CommRing R] {ι : Type*} [Finite ι] (H : ι → CommHopfAlgCat.{max u w} R)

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
    rw [hl.prod_map_eq_finprod fun i _ ↦ hl' i, iteratedTensorProductDesc_includeFactor,
      TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.id_toAlgHom,
      AlgHom.toLinearMap_id, Submodule.map_id] at hNM
    exact ⟨M, hM, hNM⟩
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

end CommHopfAlgCat
