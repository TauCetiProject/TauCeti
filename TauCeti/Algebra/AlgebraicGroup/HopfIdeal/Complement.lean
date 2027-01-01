/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Complements of a normal closed subgroup

Let `G = Spec H` be an affine group over a commutative ring `R` and `N ⊆ G` a normal closed
subgroup, cut out by a Hopf ideal `I`. A closed subgroup `L ⊆ G`, cut out by a Hopf ideal `J`, is
a *complement* of `N` when restriction to `L` is bijective on the functions on `G` invariant under
right translation by `N`, the coinvariants `H^N` of `I`:

```text
H^N → H → H ⧸ J    is bijective.
```

This is `TauCeti.HopfIdeal.IsComplement`. Over a field, `H^N` is the coordinate ring of the
quotient `G/N`, and the condition says that the composite `L → G → G/N` is an isomorphism. When
moreover `N` is the unipotent radical of `G`, the complements of `N` are the Levi subgroups of
`G`: the closed subgroups mapping isomorphically onto the quotient of `G` by its unipotent
radical.

## Conjugation

Rational points of `G` act on closed subgroups by conjugation, and a conjugate of a complement of
a normal subgroup is again a complement (`TauCeti.HopfIdeal.IsComplement.conjugate`). So the
group `N(R)` of rational points of `N` acts on the complements of `N`.

A complement meets `N` trivially (`TauCeti.HopfIdeal.IsComplement.sup_eq_augmentation`). For any
closed subgroup `L` meeting the normal subgroup `N` trivially, a rational point of `N` normalizing
`L` centralizes it (`TauCeti.HopfIdeal.IsNormal.mem_centralizerPoints_of_le_conjugate`). Hence the
stabilizer of `L` in `N(R)` is the group `C_N(L)(R)` of rational points of `N` centralizing `L`,
and the orbit of `L` under `N(R)` is in bijection with the cosets `N(R) / C_N(L)(R)`
(`TauCeti.HopfIdeal.IsNormal.orbitEquivQuotientCentralizerPoints`). A conjugating point is
therefore unique exactly up to `C_N(L)(R)`, which can be the whole of `N(R)`: for `G = L × N`
every point of `N` centralizes `L`. Whether two complements are conjugate at all is a separate
question, not addressed here.

## Main declarations

* `TauCeti.HopfIdeal.IsComplement`: complements of a normal closed subgroup.
* `TauCeti.HopfIdeal.isComplement_iff_isIso_coinvariantsι_comp_mkQuotient`: `L` is a complement of
  `N` exactly when `L → G → G/N` is an isomorphism.
* `TauCeti.HopfIdeal.isComplement_iff_bijective_coinvariantsι_comp_mkQuotient`: `L` is a complement
  if and only if `L → G → G ⧸ N` is bijective on coordinate algebras.
* `TauCeti.HopfIdeal.IsComplement.coinvariantsIso`: a complement of a normal closed subgroup `N` is
  isomorphic to `G ⧸ N`.
* `CommHopfAlgCat.Hom.isComplement_kernelHopfIdeal_of_leftInverse`: the image of a section of a
  homomorphism is a complement of its kernel.
* `CommHopfAlgCat.Hom.isComplement_kernelHopfIdeal_of_bijective`: a closed subgroup mapping
  isomorphically onto the target of a homomorphism is a complement of its kernel.
* `TauCeti.HopfIdeal.isComplement_augmentation_bot` and
  `TauCeti.HopfIdeal.isComplement_bot_augmentation`: the whole group is a complement of the
  trivial subgroup, and the trivial subgroup of the whole group.
* `TauCeti.HopfIdeal.IsComplement.sup_eq_augmentation`: a complement meets the subgroup trivially.
* `TauCeti.HopfIdeal.IsComplement.isComplement'_quotientPointsSubgroup`: when `N` is cut out by
  its invariant functions, every point of `G` is uniquely a product of a point of `L` and a point
  of `N`.
* `TauCeti.HopfIdeal.isComplement_of_isComplement'_quotientPointsSubgroup`: conversely, such a
  factorization of points, over every value algebra, makes `L` a complement.
* `TauCeti.HopfIdeal.IsComplement.conjugate`: conjugates of complements are complements.
* `TauCeti.HopfIdeal.IsNormal.mem_centralizerPoints_of_le_conjugate`: a rational point of `N`
  normalizing a closed subgroup that meets `N` trivially centralizes it.
* `TauCeti.HopfIdeal.IsNormal.stabilizer_quotientPointsSubgroup_eq`: the stabilizer in `N(R)` of
  such a subgroup is its centralizer in `N(R)`.
* `TauCeti.HopfIdeal.IsNormal.orbitEquivQuotientCentralizerPoints`: the orbit under `N(R)` is in
  bijection with `N(R) / C_N(L)(R)`.

## References

* B. Conrad, T. Feng, *Reductive groups over fields*, Definition H.1.1, p. 238, for Levi
  subgroups.
* G. J. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §3.1, for complements of the unipotent radical.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.HopfIdeal

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
  {I J : HopfIdeal R H}

/-- The closed subgroup `L` cut out by the Hopf ideal `J` is a **complement** of the closed
subgroup `N` cut out by the Hopf ideal `I`, meant to be normal: restriction to `L` maps the
functions invariant under right translation by `N` bijectively onto the functions on `L`. Over
a field, for normal `N`, these invariants are the functions on the quotient `G/N`, and the
condition says that `L → G → G/N` is an isomorphism. -/
def IsComplement (I J : HopfIdeal R H) : Prop :=
  Function.Bijective ((Ideal.Quotient.mkₐ R J.toIdeal).comp I.coinvariants.val)

/-- A closed subgroup is a complement exactly when restriction to it is bijective on the
invariant functions. -/
theorem isComplement_iff :
    I.IsComplement J ↔
      Function.Bijective ((Ideal.Quotient.mkₐ R J.toIdeal).comp I.coinvariants.val) :=
  Iff.rfl

/-- Let `N` be a normal closed subgroup of an affine group `G`, and suppose that the functions
invariant under `N` form a Hopf algebra by the flatness assumptions, for instance over a field; it
represents the quotient `G/N`. A closed subgroup `L` is a complement of `N` exactly when
`L → G → G/N` is an isomorphism. -/
theorem isComplement_iff_isIso_coinvariantsι_comp_mkQuotient {H : CommHopfAlgCat.{u} R}
    {I J : HopfIdeal R H} [Module.Flat R H] [Module.Flat R I.coinvariants]
    [Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants)] (hI : I.IsNormal) :
    I.IsComplement J ↔
      IsIso (CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient H J) := by
  rw [isComplement_iff, ConcreteCategory.isIso_iff_bijective]
  refine iff_of_eq (congrArg Function.Bijective (funext fun x ↦ ?_))
  simp [CommHopfAlgCat.hopfSubalgebraι_apply hI.isHopfSubalgebra_coinvariants]

section CoinvariantsIso

variable {H : _root_.CommHopfAlgCat.{v} R} {I J : HopfIdeal R H} [Module.Flat R H]
  [Module.Flat R I.coinvariants] [Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants)]

omit [Module.Flat R I.coinvariants] in
/-- A closed subgroup `L` of `G` is a complement of the normal closed subgroup `N` if and only if
the coordinate map of the composite `L → G → G ⧸ N` is bijective. -/
theorem isComplement_iff_bijective_coinvariantsι_comp_mkQuotient (hI : I.IsNormal) :
    I.IsComplement J ↔
      Function.Bijective (CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient H J).hom := by
  have heq : ⇑(CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient H J).hom =
      (Ideal.Quotient.mkₐ R J.toIdeal).comp I.coinvariants.val := funext fun x ↦ by
    rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
      CommHopfAlgCat.hopfSubalgebraι_apply, CommHopfAlgCat.mkQuotient_apply, AlgHom.comp_apply,
      Subalgebra.coe_val]
  rw [isComplement_iff, heq]

/-- **A complement is isomorphic to the quotient.** If `L` is a complement of the normal closed
subgroup `N` of `G`, then the composite `L → G → G ⧸ N` is an isomorphism of affine groups. This is
the isomorphism of coordinate Hopf algebras it induces. -/
noncomputable def IsComplement.coinvariantsIso (h : I.IsComplement J) (hI : I.IsNormal) :
    CommHopfAlgCat.coinvariants hI ≅ CommHopfAlgCat.quotient H J :=
  letI := hI.isHopfSubalgebra_coinvariants.hopfAlgebra
  _root_.CommHopfAlgCat.isoMk (BialgEquiv.ofBijective
    (CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient H J).hom
    ((isComplement_iff_bijective_coinvariantsι_comp_mkQuotient hI).mp h))

/-- The isomorphism `L ≅ G ⧸ N` is the composite `L → G → G ⧸ N`. -/
@[simp]
theorem IsComplement.coinvariantsIso_hom (h : I.IsComplement J) (hI : I.IsNormal) :
    (h.coinvariantsIso hI).hom =
      CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient H J := by
  let _ := hI.isHopfSubalgebra_coinvariants.hopfAlgebra
  rw [coinvariantsIso, _root_.CommHopfAlgCat.isoMk_hom]
  ext x
  exact congrFun (BialgEquiv.coe_ofBijective
    (CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient H J).hom
    ((isComplement_iff_bijective_coinvariantsι_comp_mkQuotient hI).mp h)) x

/-- The composite `G ⧸ N → L → G → G ⧸ N` is the identity: a complement gives a section of the
projection `G → G ⧸ N`. -/
@[reassoc (attr := simp)]
theorem IsComplement.coinvariantsι_comp_mkQuotient_comp_coinvariantsIso_inv
    (h : I.IsComplement J) (hI : I.IsNormal) :
    CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient H J ≫ (h.coinvariantsIso hI).inv =
      𝟙 _ := by
  rw [← Category.assoc, ← h.coinvariantsIso_hom hI, Iso.hom_inv_id]

/-- The composite `L → G → G ⧸ N → L` is the identity: a complement is a retract of `G`. -/
@[reassoc (attr := simp)]
theorem IsComplement.coinvariantsIso_inv_comp_coinvariantsι_comp_mkQuotient
    (h : I.IsComplement J) (hI : I.IsNormal) :
    (h.coinvariantsIso hI).inv ≫ CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient H J =
      𝟙 _ := by
  rw [← h.coinvariantsIso_hom hI, Iso.inv_hom_id]

end CoinvariantsIso

/-- The whole group is a complement of the trivial subgroup. -/
theorem isComplement_augmentation_bot : (augmentation R H).IsComplement ⊥ := by
  refine isComplement_iff.mpr ⟨fun x y hxy ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · rwa [AlgHom.comp_apply, AlgHom.comp_apply, mkₐ_eq_mkₐ_iff, mem_bot, sub_eq_zero] at hxy
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ y
    exact ⟨⟨x, (coinvariants_augmentation (H := _root_.CommHopfAlgCat.of R H)).ge
      Algebra.mem_top⟩, rfl⟩

/-- The trivial subgroup is a complement of the whole group. -/
theorem isComplement_bot_augmentation : (⊥ : HopfIdeal R H).IsComplement (augmentation R H) := by
  -- Two functions have the same class modulo the augmentation ideal when their counits agree.
  have hmk (x y : H) : Ideal.Quotient.mkₐ R (augmentation R H).toIdeal x =
      Ideal.Quotient.mkₐ R (augmentation R H).toIdeal y ↔
        Coalgebra.counit (R := R) x = Coalgebra.counit (R := R) y := by
    rw [mkₐ_eq_mkₐ_iff, mem_augmentation, map_sub, sub_eq_zero]
  refine isComplement_iff.mpr ⟨fun x y hxy ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · -- The invariants of the whole group are the constants, which the counit separates.
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp ((coinvariants_bot (R := R) (H := H)).le x.property)
    obtain ⟨b, hb⟩ := Algebra.mem_bot.mp ((coinvariants_bot (R := R) (H := H)).le y.property)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hmk, Subalgebra.coe_val, ← ha, ← hb,
      Bialgebra.counit_algebraMap, Bialgebra.counit_algebraMap] at hxy
    rw [← ha, ← hb, hxy]
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ y
    refine ⟨⟨algebraMap R H (Coalgebra.counit (R := R) x), ?_⟩, ?_⟩
    · rw [coinvariants_bot]
      exact Subalgebra.algebraMap_mem _ _
    · rw [AlgHom.comp_apply, hmk, Subalgebra.coe_val, Bialgebra.counit_algebraMap]

/-- If restriction to the closed subgroup `L` cut out by `J` is surjective on the functions
invariant under the closed subgroup `N` cut out by `I`, then `N` and `L` meet trivially: the Hopf
ideals `I` and `J` generate the augmentation ideal. -/
theorem sup_eq_augmentation_of_surjective_mkₐ_comp_val_coinvariants
    (h : Function.Surjective ((Ideal.Quotient.mkₐ R J.toIdeal).comp I.coinvariants.val)) :
    I ⊔ J = augmentation R H := by
  refine le_antisymm (sup_le (le_augmentation R H I) (le_augmentation R H J)) fun x hx ↦ ?_
  -- Write `x = b + (x - b)` with `b` invariant under `N` and `x - b` vanishing on `L`.
  obtain ⟨b, hb⟩ := h (Ideal.Quotient.mkₐ R J.toIdeal x)
  have hxb : (b : H) - x ∈ J := by
    rwa [AlgHom.comp_apply, Subalgebra.coe_val, mkₐ_eq_mkₐ_iff] at hb
  -- The invariant function `b` vanishes at the identity, so it vanishes on `N`.
  have hb0 : Coalgebra.counit (R := R) (b : H) = 0 := by
    have h0 := (mem_augmentation R H).mp (le_augmentation R H J hxb)
    rwa [map_sub, (mem_augmentation R H).mp hx, sub_zero] at h0
  have hbI : (b : H) ∈ I := by
    have h0 := sub_algebraMap_counit_mem_of_mem_coinvariants b.property
    rwa [hb0, map_zero, sub_zero] at h0
  refine mem_sup.mpr ⟨b, hbI, x - b, ?_, add_sub_cancel _ _⟩
  rw [← mem_toIdeal, ← neg_sub]
  exact neg_mem (mem_toIdeal.mpr hxb)

/-- A complement of a closed subgroup meets it trivially: the two Hopf ideals generate the
augmentation ideal. -/
theorem IsComplement.sup_eq_augmentation (h : I.IsComplement J) : I ⊔ J = augmentation R H :=
  sup_eq_augmentation_of_surjective_mkₐ_comp_val_coinvariants (isComplement_iff.mp h).surjective

/-- **Conjugates of complements are complements.** If `L` is a complement of the normal closed
subgroup `N`, so is `g L g⁻¹` for every rational point `g`. -/
theorem IsComplement.conjugate (h : I.IsComplement J) (hI : I.IsNormal)
    (g : WithConv (H →ₐ[R] R)) : I.IsComplement (J.conjugate g) := by
  -- Two functions agree on `g L g⁻¹` exactly when their conjugates by `g` agree on `L`.
  have hmk (x y : H) : Ideal.Quotient.mkₐ R (J.conjugate g).toIdeal x =
      Ideal.Quotient.mkₐ R (J.conjugate g).toIdeal y ↔
        Ideal.Quotient.mkₐ R J.toIdeal (HopfAlgebra.pointConjugationAlgHom g x) =
          Ideal.Quotient.mkₐ R J.toIdeal (HopfAlgebra.pointConjugationAlgHom g y) := by
    rw [mkₐ_eq_mkₐ_iff, mkₐ_eq_mkₐ_iff, ← map_sub, mem_conjugate]
  -- Conjugation preserves the functions invariant under the normal subgroup `N`.
  let c (k : WithConv (H →ₐ[R] R)) (b : I.coinvariants) : I.coinvariants :=
    ⟨HopfAlgebra.pointConjugationAlgHom k b,
      hI.pointConjugationAlgHom_mem_coinvariants k b.property⟩
  refine isComplement_iff.mpr ⟨fun a b hab ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.coe_val, hmk] at hab
    have hc : c g a = c g b := (isComplement_iff.mp h).injective hab
    -- Conjugation by `g` is injective on functions, with inverse conjugation by `g⁻¹`.
    exact Function.LeftInverse.injective
      (HopfAlgebra.pointConjugationAlgHom_inv_apply_pointConjugationAlgHom g)
      (congrArg Subtype.val hc)
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ y
    obtain ⟨b, hb⟩ := (isComplement_iff.mp h).surjective
      (Ideal.Quotient.mkₐ R J.toIdeal (HopfAlgebra.pointConjugationAlgHom g x))
    refine ⟨c g⁻¹ b, ?_⟩
    rw [AlgHom.comp_apply, Subalgebra.coe_val, hmk,
      HopfAlgebra.pointConjugationAlgHom_apply_pointConjugationAlgHom_inv]
    exact hb

/-- Being a complement of a normal closed subgroup is invariant under conjugation by rational
points. -/
theorem isComplement_conjugate_iff (hI : I.IsNormal) (g : WithConv (H →ₐ[R] R)) :
    I.IsComplement (J.conjugate g) ↔ I.IsComplement J :=
  ⟨fun h ↦ by simpa only [conjugate_inv_conjugate] using h.conjugate hI g⁻¹,
    fun h ↦ h.conjugate hI g⟩

/-- **A rational point of a normal subgroup normalizing a subgroup it meets trivially centralizes
it.** Let `N` be a normal closed subgroup and `L` a closed subgroup with `N ∩ L` trivial, cut out
by `I` and `J`. If a rational point `g` of `N` conjugates `L` into itself, then `g` centralizes
`L`. -/
theorem IsNormal.mem_centralizerPoints_of_le_conjugate (hI : I.IsNormal)
    (hIJ : I ⊔ J = augmentation R H) {g : WithConv (H →ₐ[R] R)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I
      (CommAlgCat.of R R))
    (hgJ : J ≤ J.conjugate g) : g ∈ J.centralizerPoints := by
  refine mem_centralizerPoints_iff_forall_commute.mpr fun A x hx ↦ ?_
  -- The commutator of `g` and `x` lies in `N(A)`, as `N` is normal, and in `L(A)`, as `g`
  -- normalizes `L`; the two subgroups meet trivially.
  have hgA : AlgHom.mapValue (H := H) (Algebra.ofId R A) g ∈
      CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I A :=
    CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup
      (_root_.CommHopfAlgCat.of R H) I (Algebra.ofId R A) hg
  have hy := CommHopfAlgCat.quotientPointsSubgroup_le_of_le (_root_.CommHopfAlgCat.of R H) hgJ A
    ((CommHopfAlgCat.pointConjugation_mem_conjugate_iff J g A x).mpr hx)
  have hN := (CommHopfAlgCat.quotientPointsSubgroup_normal (_root_.CommHopfAlgCat.of R H) I hI
    A).conj_mem _ (inv_mem hgA) x
  have hc : AlgHom.mapValue (H := H) (Algebra.ofId R A) g * x *
      (AlgHom.mapValue (H := H) (Algebra.ofId R A) g)⁻¹ * x⁻¹ ∈
        CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
          (augmentation R H) A := by
    rw [← hIJ, CommHopfAlgCat.quotientPointsSubgroup_sup]
    refine Subgroup.mem_inf.mpr ⟨?_, mul_mem hy (inv_mem hx)⟩
    simpa only [mul_assoc] using mul_mem hgA hN
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp
    (CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation
      (_root_.CommHopfAlgCat.of R H) A hc))

/-- **The points of a group with a complemented subgroup.** Let `G` be flat, and let `N` be a closed
subgroup of `G` that is cut out by the functions on `G` invariant under `N` and vanishing at the
identity. Over a field every normal closed subgroup has this property
(`TauCeti.HopfIdeal.IsNormal.toIdeal_eq_span_coinvariants_counit_eq_zero`). If `L` is a complement
of `N`, then for every commutative algebra `A` each point of `G(A)` is in a unique way a product
`l n` with `l` in `L(A)` and `n` in `N(A)`. -/
theorem IsComplement.isComplement'_quotientPointsSubgroup [Module.Flat R H]
    (h : I.IsComplement J)
    (hI : I.toIdeal = Ideal.span {h | h ∈ I.coinvariants ∧ Coalgebra.counit (R := R) h = 0})
    (A : CommAlgCat.{w} R) :
    Subgroup.IsComplement'
      (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) J A)
      (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I A) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ (Set.eq_univ_of_forall fun g ↦ ?_)
  · rw [disjoint_comm, disjoint_iff, ← CommHopfAlgCat.quotientPointsSubgroup_sup,
      h.sup_eq_augmentation]
    exact (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦
      CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation _ A hx
  · -- The point `l` of `L` which agrees with `g` on the functions invariant under `N`.
    let e := AlgEquiv.ofBijective _ (isComplement_iff.mp h)
    let q : H ⧸ J.toIdeal →ₐ[R] A := (g.ofConv.comp I.coinvariants.val).comp e.symm.toAlgHom
    have he : e.symm.toAlgHom.comp ((Ideal.Quotient.mkₐ R J.toIdeal).comp I.coinvariants.val) =
        AlgHom.id R I.coinvariants := AlgHom.ext e.symm_apply_apply
    have hq : (q.comp (Ideal.Quotient.mkₐ R J.toIdeal)).comp I.coinvariants.val =
        g.ofConv.comp I.coinvariants.val := by
      rw [AlgHom.comp_assoc, AlgHom.comp_assoc, he, AlgHom.comp_id]
    obtain ⟨l, hl, hgl⟩ :
        ∃ l ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) J A,
          l.ofConv.comp I.coinvariants.val = g.ofConv.comp I.coinvariants.val :=
      ⟨_, CommHopfAlgCat.toConv_comp_mkₐ_mem_quotientPointsSubgroup
        (_root_.CommHopfAlgCat.of R H) J A q, hq⟩
    -- So `l⁻¹ g` lies in `N`.
    exact ⟨l, hl, l⁻¹ * g, (inv_mul_mem_quotientPointsSubgroup_iff_comp_val_eq
      (H := _root_.CommHopfAlgCat.of R H)
      ((canonicalMap_injective_iff_toIdeal_eq_span_coinvariants_counit_eq_zero I).mpr hI) l g).mpr
        hgl, mul_inv_cancel_left l g⟩

/-- **Complements are detected on points.** If for every commutative algebra `A` each point of
`G(A)` is in a unique way a product `l n` with `l` in `L(A)` and `n` in `N(A)`, then the closed
subgroup `L` cut out by `J` is a complement of the closed subgroup `N` cut out by `I`. Here `N` need
not be normal, and the base ring is arbitrary. -/
theorem isComplement_of_isComplement'_quotientPointsSubgroup
    (h : ∀ A : CommAlgCat.{v} R, Subgroup.IsComplement'
      (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) J A)
      (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I A)) :
    I.IsComplement J := by
  let G := _root_.CommHopfAlgCat.of R H
  -- Write the universal point of `G` as `l * n`, with `l` in `L` and `n` in `N`.
  obtain ⟨⟨⟨l, hl⟩, n, hn⟩, hln : l * n = toConv (AlgHom.id R H)⟩ :=
    (h (CommAlgCat.of R H)).2 (toConv (AlgHom.id R H))
  -- The point `g` of `G` specializes `l` to its component in `L`.
  have hcomponent {A : CommAlgCat.{v} R} {a b : HopfAlgebra.points (R := R) (H := G) A}
      (ha : a ∈ CommHopfAlgCat.quotientPointsSubgroup G J A)
      (hb : b ∈ CommHopfAlgCat.quotientPointsSubgroup G I A) :
      AlgHom.mapValue (a * b).ofConv l = a := by
    have hspec : AlgHom.mapValue (a * b).ofConv l * AlgHom.mapValue (a * b).ofConv n = a * b := by
      rw [← map_mul, hln, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
    exact congrArg (fun p ↦ (p.1 : HopfAlgebra.points (R := R) (H := G) A)) <|
      (h A).1 (a₁ := (⟨_, CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup G J _ hl⟩,
        ⟨_, CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup G I _ hn⟩))
        (a₂ := (⟨a, ha⟩, ⟨b, hb⟩)) hspec
  have hmap {A : CommAlgCat.{v} R} (g : HopfAlgebra.points (R := R) (H := G) A) (x : H) :
      g.ofConv (l.ofConv x) = (AlgHom.mapValue g.ofConv l).ofConv x := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
  -- An invariant function `x` satisfies `l(x) = x`.
  have hfix {x : H} (hx : x ∈ I.coinvariants) : l.ofConv x = x := by
    rw [← ofConv_mul_apply_of_mem_coinvariants (H := G) hx l hn, hln, ofConv_toConv,
      AlgHom.id_apply]
  refine isComplement_iff.mpr ⟨fun x y hxy ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · -- `l` vanishes on `J`, so an invariant function is determined by its restriction to `L`.
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.coe_val, mkₐ_eq_mkₐ_iff] at hxy
    have h0 := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff G J _ l).mp hl _ hxy
    rwa [map_sub, hfix x.property, hfix y.property, sub_eq_zero] at h0
  · -- The function `l(x) : g ↦ x(l(g))` is invariant under `N` and restricts to `x` on `L`.
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ y
    refine ⟨⟨l.ofConv x, (mem_coinvariants_iff_forall_mul (H := G)).mpr fun A g m hm ↦ ?_⟩, ?_⟩
    · obtain ⟨⟨⟨a, ha⟩, b, hb⟩, rfl : a * b = g⟩ := (h A).2 g
      rw [hmap, hmap, hcomponent ha hb, mul_assoc, hcomponent ha (mul_mem hb hm)]
    · have hu := hcomponent (G.universalPoint_mem_quotientPointsSubgroup J) (one_mem _)
      rw [mul_one] at hu
      rw [AlgHom.comp_apply, Subalgebra.coe_val, mkₐ_eq_mkₐ_iff,
        ← G.universalPoint_apply_eq_zero_iff J, map_sub, hmap, hu, sub_self]

/-- **The stabilizer of a complement is its centralizer.** Let `N` be a normal closed subgroup
and `L` a closed subgroup with `N ∩ L` trivial, cut out by `I` and `J`. Under conjugation by the
rational points of `N`, the stabilizer of `L` is the group of rational points of `N` centralizing
`L`. -/
theorem IsNormal.stabilizer_quotientPointsSubgroup_eq (hI : I.IsNormal)
    (hIJ : I ⊔ J = augmentation R H) :
    MulAction.stabilizer
        (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I
          (CommAlgCat.of R R)) J =
      J.centralizerPoints.subgroupOf
        (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I
          (CommAlgCat.of R R)) := by
  rw [← MulAction.stabilizer_subgroupOf]
  ext u
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff,
    smul_eq_conjugate]
  exact ⟨fun h ↦ hI.mem_centralizerPoints_of_le_conjugate hIJ u.property h.ge,
    conjugate_eq_self_of_mem_centralizerPoints⟩

/-- **The conjugates of a complement by the normal subgroup.** Let `N` be a normal closed
subgroup and `L` a closed subgroup with `N ∩ L` trivial, cut out by `I` and `J`. The orbit of `L`
under conjugation by the rational points of `N` is in bijection with the cosets of the rational
points of `N` centralizing `L`. -/
noncomputable def IsNormal.orbitEquivQuotientCentralizerPoints (hI : I.IsNormal)
    (hIJ : I ⊔ J = augmentation R H) :
    MulAction.orbit
        (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I
          (CommAlgCat.of R R)) J ≃
      CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I (CommAlgCat.of R R) ⧸
        J.centralizerPoints.subgroupOf
          (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I
            (CommAlgCat.of R R)) :=
  (MulAction.orbitEquivQuotientStabilizer _ J).trans
    (Subgroup.quotientEquivOfEq (hI.stabilizer_quotientPointsSubgroup_eq hIJ))

/-- The coset of a rational point `u` of `N` corresponds to the conjugate `u L u⁻¹`. -/
@[simp]
theorem IsNormal.coe_orbitEquivQuotientCentralizerPoints_symm_mk (hI : I.IsNormal)
    (hIJ : I ⊔ J = augmentation R H)
    (u : CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I
      (CommAlgCat.of R R)) :
    ((hI.orbitEquivQuotientCentralizerPoints hIJ).symm (QuotientGroup.mk u) : HopfIdeal R H) =
      J.conjugate u := by
  rw [orbitEquivQuotientCentralizerPoints, Equiv.symm_trans_apply,
    (Equiv.symm_apply_eq _).mpr (Subgroup.quotientEquivOfEq_mk _ u).symm,
    MulAction.orbitEquivQuotientStabilizer_symm_apply, Subgroup.smul_def, smul_eq_conjugate]

/-- A conjugate of `L` in the orbit corresponds to the coset of a rational point `u` of `N`
exactly when it is `u L u⁻¹`. -/
theorem IsNormal.orbitEquivQuotientCentralizerPoints_eq_mk_iff (hI : I.IsNormal)
    (hIJ : I ⊔ J = augmentation R H)
    (K : MulAction.orbit
      (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I
        (CommAlgCat.of R R)) J)
    (u : CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I
      (CommAlgCat.of R R)) :
    hI.orbitEquivQuotientCentralizerPoints hIJ K = QuotientGroup.mk u ↔
      (K : HopfIdeal R H) = J.conjugate u := by
  rw [← Equiv.eq_symm_apply, Subtype.ext_iff,
    coe_orbitEquivQuotientCentralizerPoints_symm_mk]

end TauCeti.HopfIdeal

namespace CommHopfAlgCat.Hom

open TauCeti TauCeti.CommHopfAlgCat

universe u v

/-- **The image of a section is a complement of the kernel.** Let `f` be the coordinate map of a
homomorphism `G → Q` of affine groups and `s` a retraction of `f`, the coordinate map of a section
of `G → Q`. If the Hopf ideal `J` is the kernel of `s`, so that it cuts out the image of the
section, then that closed subgroup is a complement of the kernel of `G → Q`. This holds over every
commutative base ring. -/
theorem isComplement_kernelHopfIdeal_of_leftInverse {R : Type u} [CommRing R]
    {H K : CommHopfAlgCat.{v} R} (f : H ⟶ K) {J : HopfIdeal R K} (s : K →+* H)
    (hs : Function.LeftInverse s f.hom) (hker : RingHom.ker s = J.toIdeal) :
    (kernelHopfIdeal f).IsComplement J := by
  -- The two quotients of `K` are identified by an isomorphism fixing every class.
  have hbij := (Ideal.quotEquivOfEq hker).bijective.comp
    (bijective_mkₐ_comp_val_coinvariants_kernelHopfIdeal_of_leftInverse f s hs)
  refine HopfIdeal.isComplement_iff.mpr ?_
  convert hbij using 1
  funext x
  simp only [Function.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.quotEquivOfEq_mk]

/-- **A closed subgroup mapping isomorphically onto the target of a homomorphism is a complement
of its kernel.** Let `f` be the coordinate map of a homomorphism `G → Q` of affine groups and `L`
the closed subgroup of `G` cut out by `J`. If the coordinate map of `L → G → Q` is bijective, then
`L` is a complement of the kernel of `G → Q`. This holds over every commutative base ring. -/
theorem isComplement_kernelHopfIdeal_of_bijective {R : Type u} [CommRing R]
    {H K : CommHopfAlgCat.{v} R} (f : H ⟶ K) (J : HopfIdeal R K)
    (hf : Function.Bijective ((Ideal.Quotient.mkₐ R J.toIdeal).comp f.hom.toAlgHom)) :
    (kernelHopfIdeal f).IsComplement J := by
  -- The inverse of the bijection, after restriction to `L`, is a retraction of `f` with kernel `J`.
  obtain ⟨e, he⟩ : ∃ e : H ≃+* K ⧸ J.toIdeal,
      ∀ x, e x = Ideal.Quotient.mk J.toIdeal (f.hom x) :=
    ⟨RingEquiv.ofBijective ((Ideal.Quotient.mkₐ R J.toIdeal).comp f.hom.toAlgHom) hf, fun x ↦ by
      rw [RingEquiv.ofBijective_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        BialgHom.coe_toAlgHom]⟩
  let s : K →+* H := e.symm.toRingHom.comp (Ideal.Quotient.mk J.toIdeal)
  have hs : Function.LeftInverse s f.hom := fun x ↦ by
    rw [RingHom.comp_apply, ← he, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  have hker : RingHom.ker s = J.toIdeal := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply]
    exact (map_eq_zero_iff e.symm.toRingHom e.symm.injective).trans Ideal.Quotient.eq_zero_iff_mem
  exact isComplement_kernelHopfIdeal_of_leftInverse f s hs hker

end CommHopfAlgCat.Hom
