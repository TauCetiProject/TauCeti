/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteFlat
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Map
public import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Augmentation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Lift
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# The additive group has no nontrivial diagonalizable subgroups

Over a field, the additive group `𝔾ₐ` is unipotent, so a diagonalizable closed subgroup of it is
trivial. Over an arbitrary commutative ring `R` we prove a stronger statement: a closed subgroup of
`𝔾ₐ` is trivial if its functions are spanned over `R` by their group-like elements, that is, by its
characters. The functions on a diagonalizable group `D(X)` are the group algebra `R[X]`, so this
applies to every diagonalizable closed subgroup. The converse fails: a group whose functions are
spanned by characters need not be diagonalizable, or even flat over `R`. For instance, the functions
on the closed subgroup of `μ₂` over `ℤ` which is trivial away from the prime `2` and is all of `μ₂`
at `2` are `ℤ[t]/(t² - 1, 2(t - 1))`, spanned by the characters `1` and `t`.

Consequently a closed subgroup `𝔾ₐ ⊆ G` of an affine group scheme meets every closed subgroup of
`G` whose functions are spanned by characters trivially, as a group scheme. An example is a root
group and a split maximal torus of a split reductive group over `ℤ`; no use is made of the roots.

The coordinate `a` of `𝔾ₐ`, restricted to a closed subgroup `N`, is a primitive function. Over a
field a primitive element of a coalgebra spanned by group-like elements is zero, so `a` vanishes in
every fibre of `N`
(`Bialgebra.IsPrimitiveElem.one_tmul_eq_zero_of_groupLikeSetSpan_eq_top`). The functions on `N`
which vanish at the identity are the multiples of `a`, and Nakayama's lemma gives `a = 0`
(`AlgHom.ker_eq_bot_of_forall_one_tmul_eq_zero`).

## Main results

* `TauCeti.HopfIdeal.eq_augmentation_of_groupLikeSetSpan_quotient_eq_top`: a closed subgroup of
  `𝔾ₐ` whose functions are spanned by characters is trivial.
* `TauCeti.HopfIdeal.map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top`: a closed subgroup
  `𝔾ₐ ⊆ G` meets every closed subgroup of `G` whose functions are spanned by characters trivially.
* `TauCeti.CommHopfAlgCat.surjective_coinvariantsι_comp_of_groupLikeSetSpan_quotient_eq_top`: a
  closed subgroup `𝔾ₐ ⊆ G` embeds in the quotient of `G` by a finite locally free normal subgroup
  whose functions are spanned by characters.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XVII, §2.
* J. S. Milne, *Algebraic Groups* (2017), Corollary 14.18.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

variable {R : Type*} [CommRing R]

/-- **A closed subgroup of `𝔾ₐ` whose functions are spanned by characters is trivial**, over any
commutative ring. In particular `𝔾ₐ` has no nontrivial diagonalizable closed subgroup. The subgroup
is not assumed to be flat over the base. -/
theorem eq_augmentation_of_groupLikeSetSpan_quotient_eq_top
    {K : HopfIdeal R (SymmetricAlgebra R R)}
    (hK : Subcoalgebra.groupLikeSetSpan (R := R) (C := SymmetricAlgebra R R ⧸ K.toIdeal)
      Set.univ = ⊤) : K = augmentation R (SymmetricAlgebra R R) := by
  let q : SymmetricAlgebra R R →ₐc[R] SymmetricAlgebra R R ⧸ K.toIdeal :=
    Bialgebra.Quotient.mkBialgHom K.toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective _
  have ha : Bialgebra.IsPrimitiveElem R (q (SymmetricAlgebra.ι R R 1)) := by
    simpa [Bialgebra.IsPrimitiveElem] using
      (SymmetricAlgebra.isPrimitiveElem_ι (R := R) (1 : R)).map q
  -- The functions on `N` which vanish at the identity are the multiples of the coordinate.
  have hker : Bialgebra.AugmentationIdeal R (SymmetricAlgebra R R ⧸ K.toIdeal) =
      Ideal.span {q (SymmetricAlgebra.ι R R 1)} := by
    have h : Bialgebra.AugmentationIdeal R (SymmetricAlgebra R R) =
        Ideal.span {SymmetricAlgebra.ι R R 1} := by
      rw [← SymmetricAlgebra.augmentation_toIdeal_eq_span_singleton_ι_one, augmentation_toIdeal]
    rw [← BialgHom.map_augmentationIdeal_of_surjective hq, h, Ideal.map_span, Set.image_singleton,
      RingHom.coe_coe]
  rw [← augmentation_quotient_eq_bot_iff, ← toIdeal_eq_bot_iff, augmentation_toIdeal]
  exact AlgHom.ker_eq_bot_of_forall_one_tmul_eq_zero _ (Set.finite_singleton _) hker
    fun p s hs ↦ hs ▸ ha.one_tmul_eq_zero_of_groupLikeSetSpan_eq_top hK _

/-- **A closed subgroup `𝔾ₐ ⊆ G` meets every closed subgroup of `G` whose functions are spanned by
characters trivially**, as group schemes over any commutative ring. Let `x` be the coordinate map of
a closed immersion `𝔾ₐ → G`, and let `I` define a closed subgroup of `G`, for instance a
diagonalizable one, whose functions are spanned by their group-like elements. Then the inverse image
of this subgroup under `x` is trivial. -/
theorem map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top {H : Type*} [Ring H]
    [HopfAlgebra R H] {x : H →ₐc[R] SymmetricAlgebra R R} (hx : Function.Surjective x)
    {I : HopfIdeal R H}
    (hI : Subcoalgebra.groupLikeSetSpan (R := R) (C := H ⧸ I.toIdeal) Set.univ = ⊤) :
    I.map x = augmentation R (SymmetricAlgebra R R) := by
  let g := (Bialgebra.Quotient.mkBialgHom (R := R) (I.map x).toIdeal).comp x
  have hg : I.toIdeal ≤ RingHom.ker g.toAlgHom.toRingHom := fun y hy ↦ by
    rw [BialgHom.mem_ker_toAlgHom_toRingHom, BialgHom.comp_apply,
      Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_map_of_mem x hy
  let f := Bialgebra.Quotient.liftBialgHom I.toIdeal g hg
  have hf : Function.Surjective f := by
    refine .of_comp (g := Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal) ?_
    rw [← BialgHom.coe_comp, Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom]
    exact (Bialgebra.Quotient.mkBialgHom_surjective (R := R) (I.map x).toIdeal).comp hx
  exact eq_augmentation_of_groupLikeSetSpan_quotient_eq_top
    (CoalgHom.groupLikeSetSpan_eq_top_of_surjective f.toCoalgHom hf hI)

end TauCeti.HopfIdeal

namespace TauCeti.CommHopfAlgCat

/-- **A closed subgroup `𝔾ₐ ⊆ G` embeds in the quotient by a subgroup spanned by characters.** Let
`N` be a finite locally free normal subgroup of a flat affine group `G`, with functions spanned by
its characters. If `x : 𝔾ₐ → G` is a closed immersion, then so is the composite
`𝔾ₐ → G → G ⧸ N`. -/
theorem surjective_coinvariantsι_comp_of_groupLikeSetSpan_quotient_eq_top {R : Type*} [CommRing R]
    {H : _root_.CommHopfAlgCat R} {I : HopfIdeal R H} [Module.Flat R H]
    [Module.Finite R (H ⧸ I.toIdeal)] [Module.Projective R (H ⧸ I.toIdeal)] (hI : I.IsNormal)
    {x : H ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R R)} (hx : Function.Surjective x.hom)
    (hN : Subcoalgebra.groupLikeSetSpan (R := R) (C := H ⧸ I.toIdeal) Set.univ = ⊤) :
    Function.Surjective (coinvariantsι hI ≫ x).hom :=
  (surjective_coinvariantsι_comp_iff_of_finite hI x
    (RingHom.Finite.of_surjective x.hom.toAlgHom.toRingHom hx)).mpr <|
      HopfIdeal.map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top hx hN

end TauCeti.CommHopfAlgCat
