/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Homomorphism
import TauCeti.Algebra.AlgebraicGroup.Torus.Product

/-!
# Maximal tori of a finite product

Let an affine group `G` over a field be the product of affine groups `G i`, for `i` in a finite
type, and let `T i` be a maximal torus of `G i`. Then `∏ i, T i` is a maximal torus of `G`. The
product decomposition of `G` is given by the coordinate maps of the projections `G → G i`, which
need not be the standard ones. This applies to groups that become products only after an extension
of the base field, such as Weil restrictions.

## Main results

* `TauCeti.HopfIdeal.isMaximalTorus_kerOfSurjective_of_isIso`: a product of maximal tori is a
  maximal torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), §17.
-/

public section

open CategoryTheory CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u

/-- **A product of maximal tori is a maximal torus.** Let `G` be the product of the groups `G i`,
and `T` the product of the groups `T i`, through projections with coordinate maps `p i` and `q i`.
Let `T → G` be a homomorphism with surjective coordinate map `f` that is the product of the
homomorphisms `T i → G i` with coordinate maps `g i`. If every `T i` is a maximal torus of `G i`,
then `T` is a maximal torus of `G`. -/
theorem isMaximalTorus_kerOfSurjective_of_isIso {k : Type u} [Field k] {ι : Type*} [Finite ι]
    {H A : ι → _root_.CommHopfAlgCat.{u} k} {G S : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k G] [∀ i, Algebra.FiniteType k (H i)]
    (p : ∀ i, H i ⟶ G) [IsIso (iteratedTensorProductDesc k H p)]
    (q : ∀ i, A i ⟶ S) [IsIso (iteratedTensorProductDesc k A q)]
    {g : ∀ i, H i ⟶ A i} (hg : ∀ i, Function.Surjective (g i).hom)
    {f : G ⟶ S} (hf : Function.Surjective f.hom) (h : ∀ i, p i ≫ f = g i ≫ q i)
    (hI : ∀ i, IsMaximalTorus k (H i) (kerOfSurjective (g i).hom (hg i))) :
    IsMaximalTorus k G (kerOfSurjective f.hom hf) := by
  have hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient (.of k G)
      (kerOfSurjective f.hom hf)) := by
    have hA (i : ι) : torusCommHopfAlgProperty k ⟨A i, (finiteTypeCommHopfAlgProperty_iff _).2
        (.of_surjective (g i).hom.toAlgHom (hg i))⟩ :=
      (torusCommHopfAlgProperty k).prop_of_iso
        (ObjectProperty.isoMk _ (Hom.quotientKerOfSurjectiveIso (g i) (hg i))) (hI i).torus
    exact (torusCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _
      (eqToIso (FiniteTypeCommHopfAlgCat.iteratedTensorProduct_obj k _) ≪≫
        asIso (iteratedTensorProductDesc k A q) ≪≫ (Hom.quotientKerOfSurjectiveIso f hf).symm))
      (.iteratedTensorProduct hA)
  have hq (i : ι) : q i ≫ inv (iteratedTensorProductDesc k A q) = includeFactor k A i := by
    rw [IsIso.comp_inv_eq, includeFactor_iteratedTensorProductDesc]
  refine isMaximalTorus_of_comap_le_of_le_iSup_map p hI hT (fun i x hx ↦ ?_) ?_
  · -- The projection of `T` to `T i` has a section, so its coordinate map `q i` is injective.
    rw [mem_comap, mem_kerOfSurjective, ← CommHopfAlgCat.comp_apply, h] at hx
    have hx' := congrArg (inv (iteratedTensorProductDesc k A q) ≫ projectFactor k A i).hom hx
    rwa [← CommHopfAlgCat.comp_apply, Category.assoc, reassoc_of% hq,
      includeFactor_projectFactor_self, Category.comp_id, map_zero, ← mem_kerOfSurjective] at hx'
  · -- The quotient map of `G` by the supremum factors through `f`, because it does on every factor.
    let J : HopfIdeal k G := ⨆ i, (kerOfSurjective (g i).hom (hg i)).map (p i).hom
    have hle (i : ι) : (kerOfSurjective (g i).hom (hg i)).map (p i).hom ≤ J :=
      le_sSup (Set.mem_range_self i)
    let d (i : ι) : A i ⟶ quotient G J :=
      (Hom.quotientKerOfSurjectiveIso (g i) (hg i)).inv ≫
        TauCeti.CommHopfAlgCat.liftQuotient _ (p i ≫ mkQuotient G J) fun x hx ↦
          (mkQuotient_eq_zero_iff G J _).mpr (map_le_iff.mp (hle i) hx)
    have hd : f ≫ inv (iteratedTensorProductDesc k A q) ≫ iteratedTensorProductDesc k A d =
        mkQuotient G J := by
      rw [← cancel_epi (iteratedTensorProductDesc k H p)]
      refine iteratedTensorProduct_hom_ext k H fun i ↦ ?_
      rw [← Category.assoc, includeFactor_iteratedTensorProductDesc, reassoc_of% h,
        reassoc_of% hq, ← Category.assoc (includeFactor k H i),
        includeFactor_iteratedTensorProductDesc, includeFactor_iteratedTensorProductDesc,
        Hom.comp_quotientKerOfSurjectiveIso_inv_assoc]
      exact mkQuotient_comp_liftQuotient _ _ _
    intro x hx
    rw [mem_kerOfSurjective] at hx
    rw [← mkQuotient_eq_zero_iff, ← hd, CommHopfAlgCat.comp_apply, hx, map_zero]

end TauCeti.HopfIdeal
