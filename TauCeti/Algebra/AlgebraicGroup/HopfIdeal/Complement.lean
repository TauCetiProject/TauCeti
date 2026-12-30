/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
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
every point of `N` centralizes `L`. Two complements need not be conjugate. If `N` is unipotent and
the complements are linearly reductive, over a field of characteristic zero, then they are
conjugate: see `TauCeti.HopfIdeal.IsComplement.exists_eq_conjugate`. That theorem reduces to
the conjugacy of homomorphisms by
`TauCeti.HopfIdeal.IsComplement.exists_conjugate_le_of_forall_exists_conj_eq`.

## Main declarations

* `TauCeti.HopfIdeal.IsComplement`: complements of a normal closed subgroup.
* `CommHopfAlgCat.Hom.isComplement_kernelHopfIdeal_of_leftInverse`: the image of a section of a
  homomorphism is a complement of its kernel.
* `CommHopfAlgCat.Hom.isComplement_kernelHopfIdeal_of_bijective`: a closed subgroup mapping
  isomorphically onto the target of a homomorphism is a complement of its kernel.
* `TauCeti.HopfIdeal.isComplement_augmentation_bot` and
  `TauCeti.HopfIdeal.isComplement_bot_augmentation`: the whole group is a complement of the
  trivial subgroup, and the trivial subgroup of the whole group.
* `TauCeti.HopfIdeal.IsComplement.sup_eq_augmentation`: a complement meets the subgroup trivially.
* `TauCeti.HopfIdeal.IsComplement.eq_of_le`: a complement contained in another one is equal to it.
* `TauCeti.HopfIdeal.isComplement_iff_isIso` and `TauCeti.HopfIdeal.IsComplement.quotientIso`: over
  a field, a complement is a closed subgroup mapping isomorphically onto the quotient `G ⧸ N`, and
  two complements are isomorphic.
* `TauCeti.HopfIdeal.IsComplement.exists_conjugate_le_of_forall_exists_conj_eq`: conjugacy of
  subgroups into a complement from conjugacy of homomorphisms.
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

universe u v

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

/-- **A complement contained in another one is equal to it.** The closed subgroups are cut out by
`J'` and `J`, so the inclusion of subgroups is `J ≤ J'`. -/
theorem IsComplement.eq_of_le {J' : HopfIdeal R H} (h : I.IsComplement J)
    (h' : I.IsComplement J') (hle : J ≤ J') : J = J' := by
  refine le_antisymm hle fun x hx ↦ ?_
  -- Some invariant function `b` agrees with `x` on the larger subgroup. It vanishes on the smaller
  -- one, so it is zero.
  obtain ⟨b, hb⟩ := (isComplement_iff.mp h).surjective (Ideal.Quotient.mkₐ R J.toIdeal x)
  rw [AlgHom.comp_apply, Subalgebra.coe_val, mkₐ_eq_mkₐ_iff] at hb
  have hbJ' : (b : H) ∈ J'.toIdeal := by
    simpa using add_mem (mem_toIdeal.mpr (hle hb)) (mem_toIdeal.mpr hx)
  have hb0 : b = 0 := (isComplement_iff.mp h').injective (by
    rw [map_zero, AlgHom.comp_apply, Subalgebra.coe_val, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hbJ')
  rw [hb0, ZeroMemClass.coe_zero, zero_sub, ← mem_toIdeal] at hb
  exact mem_toIdeal.mp (neg_mem_iff.mp hb)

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

section Field

variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} {I J J' : HopfIdeal k G}

/-- Over a field, a closed subgroup `L` is a complement of a normal closed subgroup `N` exactly when
the composite `L → G → G ⧸ N` is an isomorphism of affine groups. -/
theorem isComplement_iff_isIso (hI : I.IsNormal) :
    I.IsComplement J ↔
      IsIso (CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient G J) := by
  rw [isComplement_iff, ConcreteCategory.isIso_iff_bijective]
  exact iff_of_eq (congrArg Function.Bijective (funext fun _ ↦ rfl))

/-- **Two complements of a normal closed subgroup are isomorphic**, over a field: both map
isomorphically onto the quotient. -/
noncomputable def IsComplement.quotientIso (h : I.IsComplement J) (h' : I.IsComplement J')
    (hI : I.IsNormal) : CommHopfAlgCat.quotient G J ≅ CommHopfAlgCat.quotient G J' :=
  have := (isComplement_iff_isIso hI).mp h
  have := (isComplement_iff_isIso hI).mp h'
  (asIso (CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient G J)).symm ≪≫
    asIso (CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient G J')

/-- The isomorphism between two complements of `N` is compatible with their projections to
`G ⧸ N`. -/
@[reassoc (attr := simp)]
theorem IsComplement.coinvariantsι_comp_mkQuotient_comp_quotientIso_hom (h : I.IsComplement J)
    (h' : I.IsComplement J') (hI : I.IsNormal) :
    CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient G J ≫ (h.quotientIso h' hI).hom =
      CommHopfAlgCat.coinvariantsι hI ≫ CommHopfAlgCat.mkQuotient G J' := by
  have := (isComplement_iff_isIso hI).mp h
  rw [quotientIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, ← Category.assoc,
    IsIso.hom_inv_id_assoc]

/-- **Conjugacy of homomorphisms implies conjugacy of subgroups.** Let `L` and `L'` be closed
subgroups of `G`, cut out by `J` and `J'`, where `L` is a complement of the normal closed subgroup
`N`. Suppose that every homomorphism `s : L' → G` that agrees with the inclusion modulo `N` is
conjugate to the inclusion by a rational point of `N`. Then `L' ⊆ y L y⁻¹` for some rational point
`y` of `N`.

The hypothesis is applied to the homomorphism that sends a point of `L'` to the point of `L` with
the same image modulo `N`. -/
theorem IsComplement.exists_conjugate_le_of_forall_exists_conj_eq (h : I.IsComplement J)
    (hI : I.IsNormal)
    (hconj : ∀ s : G →ₐc[k] CommHopfAlgCat.quotient G J',
      toConv (CommHopfAlgCat.mkQuotient G J').hom.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
          CommHopfAlgCat.quotientPointsSubgroup G I
            (CommAlgCat.of k (CommHopfAlgCat.quotient G J')) →
        ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k),
          toConv (CommHopfAlgCat.mkQuotient G J').hom.toAlgHom =
            AlgHom.mapValue (Algebra.ofId k (CommHopfAlgCat.quotient G J')) y *
                toConv s.toAlgHom *
              (AlgHom.mapValue (Algebra.ofId k (CommHopfAlgCat.quotient G J')) y)⁻¹) :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G I (CommAlgCat.of k k), J.conjugate y ≤ J' := by
  let ι := CommHopfAlgCat.coinvariantsι hI
  let u := CommHopfAlgCat.mkQuotient G J'
  have : IsIso (ι ≫ CommHopfAlgCat.mkQuotient G J) := (isComplement_iff_isIso hI).mp h
  let s := CommHopfAlgCat.mkQuotient G J ≫ inv (ι ≫ CommHopfAlgCat.mkQuotient G J) ≫ ι ≫ u
  have hιs : ι ≫ s = ι ≫ u := by rw [← Category.assoc, IsIso.hom_inv_id_assoc]
  obtain ⟨y, hy, h⟩ := hconj s.hom (by
    rw [← CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hI]
    exact (CommHopfAlgCat.mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff ι).mpr
      (CommHopfAlgCat.mapDomain_eq_of_comp_eq ι hιs.symm))
  refine ⟨y, hy, fun x hx ↦ (CommHopfAlgCat.mkQuotient_eq_zero_iff G J' x).mp ?_⟩
  rw [← HopfAlgebra.comp_pointConjugationAlgHom] at h
  have hx0 := (CommHopfAlgCat.mkQuotient_eq_zero_iff G J _).mpr (HopfIdeal.mem_conjugate.mp hx)
  have hs (z : G) : s.hom z = (inv (ι ≫ CommHopfAlgCat.mkQuotient G J) ≫ ι ≫ u).hom
      ((CommHopfAlgCat.mkQuotient G J).hom z) := by
    rw [← BialgHom.comp_apply, ← _root_.CommHopfAlgCat.hom_comp]
  have hux := congr(($h).ofConv x)
  rw [ofConv_toConv, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
    BialgHom.coe_toAlgHom, hs, hx0, map_zero] at hux
  exact hux

end Field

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
