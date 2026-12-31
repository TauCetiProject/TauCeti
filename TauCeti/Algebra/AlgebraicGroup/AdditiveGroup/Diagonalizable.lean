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
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Finite
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Lift
import TauCeti.RingTheory.FiniteType.EqualizerIdeal
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Vector groups have no nontrivial diagonalizable subgroups

Over a field, the additive group `𝔾ₐ` is unipotent, so a diagonalizable closed subgroup of it is
trivial. Over an arbitrary commutative ring `R` we prove a stronger statement. For an `R`-module `M`
let `𝕍(M)` be the affine group scheme with functions `SymmetricAlgebra R M`, whose points in an
`R`-algebra `A` are the linear maps `M → A`. The additive group is `𝕍(R)`, and `𝕍(Rⁿ)` is its `n`-th
power. A closed subgroup of finite type of `𝕍(M)` is trivial if its functions are spanned over `R`
by their group-like elements, that is, by its characters. When `M` is finite, every closed subgroup
of `𝕍(M)` is of finite type.

The functions on a diagonalizable group `D(X)` are the group algebra `R[X]`, so this applies to
every diagonalizable closed subgroup of finite type. The converse fails: a group whose functions are
spanned by characters need not be diagonalizable, or even flat over `R`. For instance, the functions
on the closed subgroup of `μ₂` over `ℤ` which is trivial away from the prime `2` and is all of `μ₂`
at `2` are `ℤ[t]/(t² - 1, 2(t - 1))`, spanned by the characters `1` and `t`.

Finite type cannot be omitted. Since `ℚ/ℤ ⊗ ℚ/ℤ = 0`, the symmetric algebra of `ℚ/ℤ` over `ℤ` is
the square-zero extension of `ℤ` by `ℚ/ℤ`, and it is spanned by the group-like elements `1 + ε` for
`ε` in `ℚ/ℤ`. So the functions on the nontrivial group `𝕍(ℚ/ℤ)` are spanned by characters.

Consequently a closed subgroup `𝕍(M) ⊆ G` of an affine group scheme, for `M` finite, meets every
closed subgroup of `G` whose functions are spanned by characters trivially, as a group scheme. An
example is a root group and a split maximal torus of a split reductive group over `ℤ`; no use is
made of the roots.

An element `m` of `M` gives a function on `𝕍(M)`, whose restriction to a closed subgroup `N` is
primitive. Over a field a primitive element of a coalgebra spanned by group-like elements is zero,
so this restriction vanishes in every fibre of `N`
(`Bialgebra.IsPrimitiveElem.one_tmul_eq_zero_of_groupLikeSetSpan_eq_top`). These restrictions
generate the ideal of the functions on `N` which vanish at the identity. It is finitely generated
when `N` is of finite type, and then it is zero by Nakayama's lemma
(`AlgHom.ker_eq_bot_of_forall_one_tmul_eq_zero`).

## Main results

* `TauCeti.HopfIdeal.eq_augmentation_of_groupLikeSetSpan_quotient_eq_top`: a closed subgroup of
  finite type of `𝕍(M)` whose functions are spanned by characters is trivial.
* `TauCeti.HopfIdeal.map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top`: a closed subgroup
  `𝕍(M) ⊆ G` meets a closed subgroup of `G` whose functions are spanned by characters trivially, if
  the intersection is of finite type, for instance if `M` is finite.
* `TauCeti.HopfIdeal.quotientPointsSubgroup_inf_range_mapDomain_eq_bot`: the same on points.
* `CommHopfAlgCat.Hom.comp_surjective_of_groupLikeSetSpan_eq_top`: a closed
  subgroup `𝕍(M) ⊆ G` embeds under every finite homomorphism `G → Q` whose kernel has functions
  spanned by characters.
* `TauCeti.CommHopfAlgCat.coinvariantsι_comp_surjective_of_groupLikeSetSpan_quotient_eq_top`: a
  closed subgroup `𝕍(M) ⊆ G` embeds in the quotient of `G` by a finite locally free normal subgroup
  whose functions are spanned by characters.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XVII, §2.
* J. S. Milne, *Algebraic Groups* (2017), Corollary 14.18.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- **A closed subgroup of finite type of `𝕍(M)` whose functions are spanned by characters is
trivial**, over any commutative ring. Here `𝕍(M)` is the group scheme with functions
`SymmetricAlgebra R M`; when `M` is finite, every closed subgroup of it is of finite type. In
particular `𝔾ₐ = 𝕍(R)` has no nontrivial diagonalizable closed subgroup. The subgroup is not assumed
to be flat over the base. -/
theorem eq_augmentation_of_groupLikeSetSpan_quotient_eq_top
    {K : HopfIdeal R (SymmetricAlgebra R M)}
    [Algebra.FiniteType R (SymmetricAlgebra R M ⧸ K.toIdeal)]
    (hK : Subcoalgebra.groupLikeSetSpan (R := R) (C := SymmetricAlgebra R M ⧸ K.toIdeal)
      Set.univ = ⊤) : K = augmentation R (SymmetricAlgebra R M) := by
  let q : SymmetricAlgebra R M →ₐc[R] SymmetricAlgebra R M ⧸ K.toIdeal :=
    Bialgebra.Quotient.mkBialgHom K.toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective _
  have ha (m : M) : Bialgebra.IsPrimitiveElem R (q (SymmetricAlgebra.ι R M m)) := by
    simpa [Bialgebra.IsPrimitiveElem] using
      (SymmetricAlgebra.isPrimitiveElem_ι (R := R) m).map q
  -- The functions on `N` which vanish at the identity are generated by the restrictions of the
  -- linear functions on `𝕍(M)`.
  have hker : Bialgebra.AugmentationIdeal R (SymmetricAlgebra R M ⧸ K.toIdeal) =
      Ideal.span (Set.range (q ∘ SymmetricAlgebra.ι R M)) := by
    have h : Bialgebra.AugmentationIdeal R (SymmetricAlgebra R M) =
        Ideal.span (Set.range (SymmetricAlgebra.ι R M)) := by
      rw [← SymmetricAlgebra.augmentation_toIdeal_eq_span_range_ι, augmentation_toIdeal]
    rw [← BialgHom.map_augmentationIdeal_of_surjective hq, h, Ideal.map_span, Set.range_comp,
      RingHom.coe_coe]
  rw [← augmentation_quotient_eq_bot_iff, ← toIdeal_eq_bot_iff, augmentation_toIdeal]
  exact AlgHom.ker_eq_bot_of_forall_one_tmul_eq_zero _ (AlgHom.fg_ker_of_finiteType _) hker
    fun p ↦ Set.forall_mem_range.mpr fun m ↦
      (ha m).one_tmul_eq_zero_of_groupLikeSetSpan_eq_top hK _

/-- **A closed subgroup `𝕍(M) ⊆ G` meets every closed subgroup of `G` whose functions are spanned by
characters trivially**, as group schemes over any commutative ring, if the intersection is of finite
type. This is automatic when `M` is finite, for instance for `𝔾ₐ = 𝕍(R)`. Let `x` be the coordinate
map of a closed immersion `𝕍(M) → G`, and let `I` define a closed subgroup of `G`, for instance a
diagonalizable one, whose functions are spanned by their group-like elements. Then the inverse image
of this subgroup under `x` is trivial. -/
theorem map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top {H : Type*} [Ring H]
    [HopfAlgebra R H] {x : H →ₐc[R] SymmetricAlgebra R M} (hx : Function.Surjective x)
    {I : HopfIdeal R H} [Algebra.FiniteType R (SymmetricAlgebra R M ⧸ (I.map x).toIdeal)]
    (hI : Subcoalgebra.groupLikeSetSpan (R := R) (C := H ⧸ I.toIdeal) Set.univ = ⊤) :
    I.map x = augmentation R (SymmetricAlgebra R M) := by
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

/-- **On points, a closed subgroup `𝕍(M) ⊆ G` meets every closed subgroup of `G` whose functions are
spanned by characters trivially**, if the intersection is of finite type, for instance if `M` is
finite. This is `map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top` for the points with values
in a commutative `R`-algebra `A`. -/
theorem quotientPointsSubgroup_inf_range_mapDomain_eq_bot {H : Type*} [CommRing H]
    [HopfAlgebra R H] {x : H →ₐc[R] SymmetricAlgebra R M} (hx : Function.Surjective x)
    {I : HopfIdeal R H} [Algebra.FiniteType R (SymmetricAlgebra R M ⧸ (I.map x).toIdeal)]
    (hI : Subcoalgebra.groupLikeSetSpan (R := R) (C := H ⧸ I.toIdeal) Set.univ = ⊤)
    (A : CommAlgCat R) :
    CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I A ⊓
      (x.mapDomain (A := A)).range = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨hz, a, rfl⟩
  have ha := (x.mem_quotientPointsSubgroup_map_iff I A a).mpr hz
  rw [map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top hx hI] at ha
  rw [CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation _ A ha, map_one]
  exact one_mem _

end TauCeti.HopfIdeal

namespace TauCeti.CommHopfAlgCat

/-- **A closed subgroup `𝕍(M) ⊆ G` embeds under a finite homomorphism whose kernel has functions
spanned by characters.** Let `f : G → Q` be a finite homomorphism of affine groups, for instance an
isogeny, such that the functions on its kernel are spanned by characters. Let `M` be any `R`-module,
for instance `M = R`, for which `𝕍(M) = 𝔾ₐ`. If `x : 𝕍(M) → G` is a closed immersion, then so is the
composite `𝕍(M) → G → Q`. -/
theorem _root_.CommHopfAlgCat.Hom.comp_surjective_of_groupLikeSetSpan_eq_top
    {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M] {Q H : _root_.CommHopfAlgCat R}
    (f : Q ⟶ H) (hf : f.hom.toAlgHom.Finite)
    (hker : Subcoalgebra.groupLikeSetSpan (R := R) (C := H ⧸ (kernelHopfIdeal f).toIdeal)
      Set.univ = ⊤)
    {x : H ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R M)} (hx : Function.Surjective x.hom) :
    Function.Surjective (f ≫ x).hom := by
  have hfin : (f ≫ x).hom.toAlgHom.Finite := by
    rw [_root_.CommHopfAlgCat.hom_comp]
    exact AlgHom.Finite.comp (.of_surjective x.hom.toAlgHom hx) hf
  -- The intersection of `𝕍(M)` with the kernel of `f` is the kernel of `f ∘ x`, so it is finite.
  have : Module.Finite R (SymmetricAlgebra R M ⧸ ((kernelHopfIdeal f).map x.hom).toIdeal) := by
    rw [← kernelHopfIdeal_comp]
    exact moduleFinite_quotient_kernelHopfIdeal hfin
  rw [(f ≫ x).surjective_iff_kernelHopfIdeal_eq_augmentation_of_finite hfin, kernelHopfIdeal_comp]
  exact HopfIdeal.map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top hx hker

/-- **A closed subgroup `𝕍(M) ⊆ G` embeds in the quotient by a subgroup whose functions are spanned
by characters.** Let `N` be a finite locally free normal subgroup of a flat affine group `G`, with
functions spanned by its characters. If `x : 𝕍(M) → G` is a closed immersion, then so is the
composite `𝕍(M) → G → G ⧸ N`. -/
theorem coinvariantsι_comp_surjective_of_groupLikeSetSpan_quotient_eq_top {R M : Type*} [CommRing R]
    [AddCommMonoid M] [Module R M] {H : _root_.CommHopfAlgCat R} {I : HopfIdeal R H}
    [Module.Flat R H] [Module.Finite R (H ⧸ I.toIdeal)] [Module.Projective R (H ⧸ I.toIdeal)]
    (hI : I.IsNormal)
    {x : H ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R M)} (hx : Function.Surjective x.hom)
    (hN : Subcoalgebra.groupLikeSetSpan (R := R) (C := H ⧸ I.toIdeal) Set.univ = ⊤) :
    Function.Surjective (coinvariantsι hI ≫ x).hom :=
  (coinvariantsι hI).comp_surjective_of_groupLikeSetSpan_eq_top
    (isIsogeny_coinvariantsι_of_finite hI).finite
    (by rwa [kernelHopfIdeal_coinvariantsι_of_finite]) hx

end TauCeti.CommHopfAlgCat
