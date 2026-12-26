/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.Product

/-!
# Direct sums and the group law of the K-groups

The direct sum functor `(X, Y) ↦ X ⊞ Y` of an exact category `E` is a conflation-exact functor
`E.prod E ⥤ E`. This file shows that under the identification of `K_n(E.prod E)` with
`K_n(E) × K_n(E)` it induces the multiplication of `K_n(E)`. Two consequences follow. The map
induced by a direct sum `F ⊞ G` of conflation-exact functors is the pointwise product of the maps
induced by `F` and by `G`. And every K-group is commutative, because its multiplication is a
homomorphism; for `K₀(E)`, a fundamental group, this is not automatic.

## Main results

* `TauCeti.ExactStructure.KGroup.map_fst_biprod_snd_prodEquiv_symm`: the direct sum functor sends
  the element of `K_n(E.prod E)` with components `a` and `b` to `a * b`.
* `TauCeti.ExactStructure.KGroup.map_biprod`: a direct sum of exact functors induces the product of
  the induced maps.
* `TauCeti.ExactStructure.isMulCommutative_kGroup`: the K-groups are commutative.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2, pp. 99--104.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV,
  Elementary properties 6.4, pp. IV.55--IV.56.
-/

public section

open CategoryTheory Limits ZeroObject

universe v u

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  {E : ExactStructure C} {E' : ExactStructure D}

variable (E) in
/-- The case of `KGroup.map_biprod` from which it is proved: the map of K-groups induced by the
direct sum functor `(X, Y) ↦ X ⊞ Y` is the product of the maps induced by the two projections. -/
private theorem KGroup.map_fst_biprod_snd (n : ℕ) (x : (E.prod E).KGroup n) :
    KGroup.map ((isConflationExact_fst_prod E E).biprod (isConflationExact_snd_prod E E)) n x =
      KGroup.map (isConflationExact_fst_prod E E) n x *
        KGroup.map (isConflationExact_snd_prod E E) n x := by
  -- The direct sum functor is isomorphic to the pointwise one, which restricts to `X ↦ X ⊞ 0` and
  -- to `X ↦ 0 ⊞ X` on the two factors, by definition.
  let b := pointwiseBinaryBicone (CategoryTheory.Prod.fst C C) (CategoryTheory.Prod.snd C C)
  let e := biprod.uniqueUpToIso _ _ (pointwiseBinaryBicone.isBilimit
    (CategoryTheory.Prod.fst C C) (CategoryTheory.Prod.snd C C))
  let l : 𝟭 C ≅ CategoryTheory.Prod.sectL C (0 : C) ⋙ b.pt :=
    NatIso.ofComponents (fun X ↦ isoBiprodZero (isZero_zero C))
      (fun f ↦ (biprod.inl_map f (𝟙 0)).symm)
  let r : 𝟭 C ≅ CategoryTheory.Prod.sectR (0 : C) C ⋙ b.pt :=
    NatIso.ofComponents (fun X ↦ isoZeroBiprod (isZero_zero C))
      (fun f ↦ (biprod.inr_map (𝟙 0) f).symm)
  rw [KGroup.map_eq_map_sectL_mul_map_sectR,
    ← KGroup.map_eq_of_iso .id _ (l ≪≫ Functor.isoWhiskerLeft _ e),
    ← KGroup.map_eq_of_iso .id _ (r ≪≫ Functor.isoWhiskerLeft _ e), KGroup.map_id,
    MonoidHom.id_apply, MonoidHom.id_apply]

/-- **Direct sums of exact functors.** The map of K-groups induced by the direct sum `F ⊞ G` of two
conflation-exact functors is the product of the maps induced by `F` and by `G`. -/
@[simp]
theorem KGroup.map_biprod {F G : C ⥤ D} [F.Additive] [G.Additive]
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (n : ℕ) (a : E.KGroup n) :
    KGroup.map (hF.biprod hG) n a = KGroup.map hF n a * KGroup.map hG n a := by
  -- Both `F ⊞ G` and `(F, G)` followed by the direct sum functor are the pointwise biproduct.
  let e : F ⊞ G ≅ F.prod' G ⋙
      (CategoryTheory.Prod.fst D D ⊞ CategoryTheory.Prod.snd D D) :=
    (biprod.uniqueUpToIso _ _ (pointwiseBinaryBicone.isBilimit F G)).symm ≪≫
      Functor.isoWhiskerLeft (F.prod' G) (biprod.uniqueUpToIso _ _
        (pointwiseBinaryBicone.isBilimit (CategoryTheory.Prod.fst D D)
          (CategoryTheory.Prod.snd D D)))
  have hsum := (isConflationExact_fst_prod E' E').biprod (isConflationExact_snd_prod E' E')
  rw [KGroup.map_eq_of_iso _ ((hF.prod' hG).comp hsum) e, KGroup.map_comp (hF.prod' hG) hsum,
    MonoidHom.comp_apply, KGroup.map_fst_biprod_snd]
  -- The composites of `(F, G)` with the two projections are `F` and `G` by definition.
  exact congrArg₂ (· * ·)
    (DFunLike.congr_fun (KGroup.map_comp (hF.prod' hG) (isConflationExact_fst_prod E' E') n).symm a)
    (DFunLike.congr_fun (KGroup.map_comp (hF.prod' hG) (isConflationExact_snd_prod E' E') n).symm a)

/-- **Direct sum induces the group law.** The direct sum functor sends the element of
`K_n(E.prod E)` with components `a` and `b` to their product `a * b`. -/
-- A `simp` lemma of its own, since `simp` can apply `KGroup.map_biprod` only when it is given that
-- the two functors are conflation-exact.
@[simp]
theorem KGroup.map_fst_biprod_snd_prodEquiv_symm (n : ℕ) (y : E.KGroup n × E.KGroup n) :
    KGroup.map ((isConflationExact_fst_prod E E).biprod (isConflationExact_snd_prod E E)) n
      ((KGroup.prodEquiv E E n).symm y) = y.1 * y.2 := by
  rw [KGroup.map_fst_biprod_snd, KGroup.map_fst_prodEquiv_symm, KGroup.map_snd_prodEquiv_symm]

/-- **The K-groups of an exact category are commutative**, in every degree `n ≥ 0`: the
multiplication is the homomorphism induced by the direct sum functor. -/
instance isMulCommutative_kGroup (n : ℕ) : IsMulCommutative (E.KGroup n) := ⟨⟨fun a b ↦ by
  -- `(a, 1)` and `(1, b)` commute, so their images `a` and `b` commute.
  have h := ((MonoidHom.commute_inl_inr a b).map (KGroup.prodEquiv E E n).symm).map
    (KGroup.map ((isConflationExact_fst_prod E E).biprod (isConflationExact_snd_prod E E)) n)
  simpa using h.eq⟩⟩

end TauCeti.ExactStructure
