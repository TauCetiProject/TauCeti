/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.RingTheory.Flat.TensorProduct

/-!
# Central closed subgroup schemes

A closed subgroup of the affine group scheme `Spec H` is cut out by a Hopf ideal `I`, and it is
**central** when conjugating by its points does nothing. This file states that condition on `I`,
in the same coordinate style as normality: the coordinate morphism of conjugation agrees with the
second projection modulo `I ⊗ H`, the ideal of `V(I) × G`.

The condition is proved equivalent to the functorial one, that every point of `V(I)` is a central
point of `G` in the sense of `TauCeti.HopfAlgebra.IsCentralPoint`. As for normality, one value
algebra suffices to detect it, namely `(H ⧸ I) ⊗[R] H`, which carries the tautological point of
the subgroup together with the tautological point of the ambient group.

The main consequences record that the notion behaves as expected. Centrality is preserved by
pullback along a bijective bialgebra morphism, a central Hopf ideal is normal, its closed subgroup
has commutative point groups and cocommutative coordinate quotient, and the zero Hopf ideal — the
one cutting out the whole group — is central exactly when `H` is cocommutative, that is, exactly
when `G` is commutative.

Centrality is *upward* closed in the lattice of Hopf ideals, since a larger Hopf ideal cuts out a
smaller closed subgroup. It is not closed downwards, so this file does not construct a smallest
central Hopf ideal. `TauCeti.Algebra.AlgebraicGroup.Center.Basic` constructs the center `Z(G)` as
the centralizer of the identity homomorphism (`BialgHom.centralizerHopfIdeal`).

## Main declarations

* `TauCeti.HopfIdeal.IsCentral`: centrality of a Hopf ideal, that is, of the closed subgroup
  scheme it cuts out.

## Main results

* `TauCeti.CommHopfAlgCat.isCentral_iff_forall_isCentralPoint`: **a Hopf ideal is central exactly
  when the points it cuts out are central points over every value algebra.**
* `TauCeti.HopfIdeal.IsCentral.comapOfSurjective_of_bijective`: centrality is preserved by
  pullback along a bijective bialgebra morphism.
* `TauCeti.HopfIdeal.IsCentral.comap_of_injective`: over a commutative ring, the image of a central
  closed subgroup under a schematically dominant homomorphism is central in the target when
  the target coordinate algebra, source subgroup coordinate algebra, and image coordinate
  algebra are flat. The proof
  uses the conjugation-defect version of the tensor-kernel argument in
  `TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Image`.
* `TauCeti.HopfIdeal.IsCentral.map_of_surjective`: the intersection of a central closed subgroup
  with a closed subgroup `S` is central in `S`.
* `TauCeti.HopfIdeal.IsCentral.isNormal`: a central Hopf ideal is normal.
* `TauCeti.HopfIdeal.isNormal_of_isCocomm`: every Hopf ideal of a cocommutative Hopf algebra is
  normal.
* `TauCeti.HopfIdeal.isNormal_of_groupLikeSetSpan_eq_top`: every Hopf ideal of a commutative Hopf
  algebra spanned by its group-like elements is normal.
* `TauCeti.HopfIdeal.IsCentral.isCocomm_quotient`: the coordinate Hopf algebra of a central
  closed subgroup is cocommutative.
* `TauCeti.HopfIdeal.IsCentral.map_mkQuotient_comul_eq`: the quotient morphism by a central
  Hopf ideal is cocentral.
* `TauCeti.HopfIdeal.isCentral_bot_iff_isCocomm`: the whole group is central exactly when the
  coordinate Hopf algebra is cocommutative.
* `TauCeti.CommHopfAlgCat.isCentral_augmentation`: the trivial subgroup is central.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.k and §2.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.

The coordinate condition is the conjugation-triviality criterion for a central closed subgroup,
and mirrors the normality criterion of
`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic`. The center `Z(G)`, constructed in
`TauCeti.Algebra.AlgebraicGroup.Center.Basic`, is central in this sense.
-/

public section

open TensorProduct WithConv

namespace TauCeti

universe u v w

namespace HopfIdeal

variable {R : Type u} {H : Type v}
variable [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- A Hopf ideal is **central** when the coordinate morphism of conjugation agrees with the
inclusion of the acted-on variable modulo `I ⊗ H`.

The first tensor factor of `TauCeti.HopfAlgebra.conjugationAlgHom` is the conjugating variable,
so the left tensor ideal is the ideal of `V(I) × G`: the condition says that conjugating an
arbitrary point of `G` by a point of the closed subgroup `V(I)` leaves it unchanged. -/
def IsCentral (I : HopfIdeal R H) : Prop :=
  ∀ x : H, HopfAlgebra.conjugationAlgHom (R := R) (H := H) x -
      Algebra.TensorProduct.includeRight x ∈ Ideal.leftTensorIdeal (R := R) (B := H) I.toIdeal

/-- Centrality means that conjugation agrees with the second projection modulo the ideal
of the subgroup in the first tensor factor. -/
theorem isCentral_iff_conjugation_sub_mem (I : HopfIdeal R H) :
    I.IsCentral ↔ ∀ x : H, HopfAlgebra.conjugationAlgHom (R := R) (H := H) x -
      Algebra.TensorProduct.includeRight x ∈ Ideal.leftTensorIdeal (R := R) (B := H) I.toIdeal :=
  Iff.rfl

/-- Centrality passes to larger Hopf ideals, which cut out smaller closed subgroups. -/
theorem IsCentral.mono {I J : HopfIdeal R H} (hI : I.IsCentral) (hIJ : I ≤ J) : J.IsCentral :=
  fun x ↦ Ideal.leftTensorIdeal_mono R H (toIdeal_le_toIdeal.mpr hIJ) (hI x)

/-- A supremum of Hopf ideals is central as soon as one of them is; the closed subgroup it cuts
out is contained in the central one. -/
theorem isCentral_iSup_of_isCentral {ι : Sort*} {I : ι → HopfIdeal R H} {j : ι}
    (hj : (I j).IsCentral) : (⨆ i, I i).IsCentral :=
  hj.mono (le_sSup (Set.mem_range_self j))

/-- **The whole group is central exactly when its coordinate Hopf algebra is cocommutative.**
The zero Hopf ideal cuts out all of `Spec H`, so its centrality says that conjugation is trivial,
which for the convolution group of points is commutativity. -/
theorem isCentral_bot_iff_isCocomm :
    (⊥ : HopfIdeal R H).IsCentral ↔ _root_.Coalgebra.IsCocomm R H := by
  rw [IsCentral, ← HopfAlgebra.commute_includeLeft_includeRight_iff_isCocomm R H,
    commute_iff_eq]
  have hzero : Ideal.leftTensorIdeal (R := R) (B := H) (⊥ : HopfIdeal R H).toIdeal = ⊥ := by
    rw [bot_toIdeal, Ideal.leftTensorIdeal_def, Ideal.map_bot]
  have hiff : (∀ x : H, HopfAlgebra.conjugationAlgHom (R := R) (H := H) x -
        Algebra.TensorProduct.includeRight x ∈
          Ideal.leftTensorIdeal (R := R) (B := H) (⊥ : HopfIdeal R H).toIdeal) ↔
      HopfAlgebra.conjugationAlgHom (R := R) (H := H) =
        Algebra.TensorProduct.includeRight := by
    rw [hzero]
    refine ⟨fun hx ↦ AlgHom.ext fun x ↦ sub_eq_zero.mp (Ideal.mem_bot.mp (hx x)),
      fun he x ↦ ?_⟩
    rw [he]
    simp
  rw [hiff]
  have hconj :
      toConv (HopfAlgebra.conjugationAlgHom (R := R) (H := H)) =
        toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := H)) *
            toConv (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := H)) *
          (toConv
            (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := H)))⁻¹ := by
    simpa using HopfAlgebra.toConv_conjugationAlgHom (R := R) (H := H)
  constructor
  · intro he
    refine mul_inv_eq_iff_eq_mul.mp ?_
    rw [← hconj, he]
  · intro hc
    exact WithConv.toConv_injective
      (hconj.trans (mul_inv_eq_iff_eq_mul.mpr hc))

end HopfIdeal

namespace CommHopfAlgCat

open CategoryTheory

variable {R : Type u} [CommRing R]

/-- Every point cut out by a central Hopf ideal is a central point of the ambient group, over
every value algebra. -/
theorem isCentralPoint_of_mem_quotientPointsSubgroup (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (hI : I.IsCentral) (A : CommAlgCat.{w} R)
    {g : HopfAlgebra.points (R := R) (H := H) A} (hg : g ∈ quotientPointsSubgroup H I A) :
    HopfAlgebra.IsCentralPoint g := by
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ h
  set g' : WithConv (↥H →ₐ[R] B) := AlgHom.mapValue φ g with hg'
  have hker : Ideal.leftTensorIdeal (R := R) (B := ↥H) I.toIdeal ≤
      RingHom.ker (Algebra.TensorProduct.productMap g'.ofConv h.ofConv).toRingHom := by
    rw [Ideal.leftTensorIdeal_le_iff]
    intro y hy
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have hzero : g.ofConv y = 0 :=
      (mem_quotientPointsSubgroup_iff H I A g).mp hg y (HopfIdeal.mem_toIdeal.mp hy)
    simp [hg', hzero]
  have hconj : ∀ x : ↥H, (g' * h * g'⁻¹).ofConv x = h.ofConv x := by
    intro x
    have heval := AlgHom.congr_fun
      (HopfAlgebra.productMap_comp_conjugationAlgHom (R := R) (H := ↥H) g' h) x
    have hsub : Algebra.TensorProduct.productMap g'.ofConv h.ofConv
        (HopfAlgebra.conjugationAlgHom (R := R) (H := ↥H) x -
          Algebra.TensorProduct.includeRight x) = 0 :=
      RingHom.mem_ker.mp (hker (hI x))
    rw [map_sub, sub_eq_zero] at hsub
    rw [← heval, AlgHom.comp_apply, hsub, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.productMap_right_apply]
  have : g' * h * g'⁻¹ = h :=
    WithConv.ofConv_injective (AlgHom.ext hconj)
  exact (commute_iff_eq _ _).mpr (mul_inv_eq_iff_eq_mul.mp this)

/-- If the points cut out by a Hopf ideal are central over the value algebra `(H ⧸ I) ⊗ H`, the
Hopf ideal is central. That single test algebra suffices: it carries the tautological point of
the closed subgroup together with the tautological point of the ambient group. -/
private theorem isCentral_of_isCentralPoint (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H)
    (hcentral : ∀ g ∈ quotientPointsSubgroup H I
        (CommAlgCat.of R (TensorProduct R (↥H ⧸ I.toIdeal) ↥H)),
      HopfAlgebra.IsCentralPoint g) :
    I.IsCentral := by
  intro x
  set Q := ↥H ⧸ I.toIdeal
  set A : CommAlgCat.{v} R := CommAlgCat.of R (TensorProduct R Q ↥H)
  set g : HopfAlgebra.points (R := R) (H := ↥H) A :=
    quotientPointsHom H I A (toConv (Algebra.TensorProduct.includeLeft
      (R := R) (S := R) (A := Q) (B := ↥H)))
  set h : HopfAlgebra.points (R := R) (H := ↥H) A :=
    toConv (Algebra.TensorProduct.includeRight (R := R) (A := Q) (B := ↥H)) with hhdef
  have hgmem : g ∈ quotientPointsSubgroup H I A :=
    quotientPointsHom_mem_quotientPointsSubgroup H I A _
  have hcomm : g * h * g⁻¹ = h := by
    have hgh := ((hcentral g hgmem).commute h).eq
    rw [hgh, mul_assoc, mul_inv_cancel, mul_one]
  have hgof : g.ofConv =
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := Q) (B := ↥H)).comp
        (Ideal.Quotient.mkₐ R I.toIdeal) :=
    AlgHom.ext fun y ↦ quotientPointsHom_apply_apply H I A _ y
  have hhof : h.ofConv =
      (Algebra.TensorProduct.includeRight (R := R) (A := Q) (B := ↥H)) := by
    rw [hhdef, ofConv_toConv]
  have hproduct : Algebra.TensorProduct.productMap g.ofConv h.ofConv =
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal) (AlgHom.id R ↥H) := by
    rw [hgof, hhof]
    refine Algebra.TensorProduct.ext ?_ ?_
    · exact (Algebra.TensorProduct.productMap_left _ _).trans
        (Algebra.TensorProduct.map_comp_includeLeft _ _).symm
    · exact (Algebra.TensorProduct.productMap_right _ _).trans
        (((Algebra.TensorProduct.map_comp_includeRight _ _).trans (AlgHom.comp_id _)).symm)
  have heval := AlgHom.congr_fun
    (HopfAlgebra.productMap_comp_conjugationAlgHom (R := R) (H := ↥H) g h) x
  have hmem : HopfAlgebra.conjugationAlgHom (R := R) (H := ↥H) x -
      Algebra.TensorProduct.includeRight x ∈
      RingHom.ker (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal)
        (AlgHom.id R ↥H) : ↥H ⊗[R] ↥H →+* (↥H ⧸ I.toIdeal) ⊗[R] ↥H) := by
    rw [← hproduct, RingHom.mem_ker, RingHom.coe_coe, map_sub, sub_eq_zero,
      Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.productMap_right_apply, ← AlgHom.comp_apply, heval, hcomm]
  rwa [Ideal.ker_tensorProduct_map_quotient_id I.toIdeal] at hmem

/-- **A Hopf ideal is central exactly when it cuts out central points over every value
algebra.** -/
theorem isCentral_iff_forall_isCentralPoint (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) :
    I.IsCentral ↔
      ∀ (A : CommAlgCat.{v} R), ∀ g ∈ quotientPointsSubgroup H I A,
        HopfAlgebra.IsCentralPoint g :=
  ⟨fun hI A _ hg ↦ isCentralPoint_of_mem_quotientPointsSubgroup H I hI A hg,
    fun hcentral ↦ isCentral_of_isCentralPoint H I (hcentral _)⟩

/-- The points cut out by a central Hopf ideal lie in the center of the functor of points. -/
theorem quotientPointsSubgroup_le_center (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (hI : I.IsCentral) (A : CommAlgCat.{v} R) :
    quotientPointsSubgroup H I A ≤ HopfAlgebra.center R ↥H ↥A :=
  fun _ hg ↦ HopfAlgebra.mem_center.mpr
    (isCentralPoint_of_mem_quotientPointsSubgroup H I hI A hg)

/-- **The trivial subgroup is central.** -/
theorem isCentral_augmentation (H : _root_.CommHopfAlgCat.{v} R) :
    (HopfIdeal.augmentation R ↥H).IsCentral := by
  rw [isCentral_iff_forall_isCentralPoint]
  intro A g hg
  rw [eq_one_of_mem_quotientPointsSubgroup_augmentation H A hg]
  exact HopfAlgebra.isCentralPoint_one

end CommHopfAlgCat

namespace HopfIdeal

variable {R : Type u} [CommRing R]

/-- Pulling a central Hopf ideal back along a bijective bialgebra morphism preserves centrality.
Contravariantly, an isomorphism of affine group schemes carries central closed subgroup schemes
to central closed subgroup schemes. -/
theorem IsCentral.comapOfSurjective_of_bijective {H : Type v} {K : Type w}
    [CommRing H] [CommRing K] [HopfAlgebra R H] [HopfAlgebra R K]
    {I : HopfIdeal R K} (hI : I.IsCentral)
    (f : H →ₐc[R] K) (hinj : Function.Injective f) (hsurj : Function.Surjective f) :
    (I.comapOfSurjective f hsurj).IsCentral := by
  apply (CommHopfAlgCat.isCentral_iff_forall_isCentralPoint
    (_root_.CommHopfAlgCat.of R H) (I.comapOfSurjective f hsurj)).mpr
  intro A g hg
  let e := BialgEquiv.ofBijective f ⟨hinj, hsurj⟩
  let E := BialgEquiv.mapDomainMulEquiv (A := A) e
  have he : e.toBialgHom = f := by
    ext x
    exact congrFun (BialgEquiv.coe_ofBijective f ⟨hinj, hsurj⟩) x
  have hmem (x) : E x ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
      (I.comapOfSurjective f hsurj) A ↔
      x ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R K) I A := by
    rw [BialgEquiv.mapDomainMulEquiv_apply, he]
    exact f.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff hsurj I A x
  have hg' : E.symm g ∈ CommHopfAlgCat.quotientPointsSubgroup
      (_root_.CommHopfAlgCat.of R K) I A := by
    apply (hmem (E.symm g)).mp
    rw [E.apply_symm_apply]
    exact hg
  have hcentral := CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup
    (_root_.CommHopfAlgCat.of R K) I hI A hg'
  have htransport := hcentral.mapDomain_bialgEquiv e
  rw [← BialgEquiv.mapDomainMulEquiv_apply e, E.apply_symm_apply] at htransport
  exact htransport

/-- **A central Hopf ideal is normal.** Its points commute with every point of the ambient group
over the same value algebra, so they form a normal subgroup there, and normality of a Hopf ideal
is detected pointwise. -/
theorem IsCentral.isNormal {H : _root_.CommHopfAlgCat.{v} R} {I : HopfIdeal R H}
    (hI : I.IsCentral) : I.IsNormal := by
  rw [CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal]
  intro A
  refine ⟨fun n hn g ↦ ?_⟩
  have hcom :=
    (CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup H I hI A hn).commute g
  have : g * n * g⁻¹ = n := by
    rw [← hcom.eq, mul_assoc, mul_inv_cancel, mul_one]
  rwa [this]

/-- **Every Hopf ideal of a cocommutative commutative Hopf algebra is normal.** Contravariantly,
every closed subgroup of a commutative affine group is normal: the whole group is central, hence
so is each of its closed subgroups. -/
theorem isNormal_of_isCocomm {H : _root_.CommHopfAlgCat.{v} R} [_root_.Coalgebra.IsCocomm R H]
    (I : HopfIdeal R H) : I.IsNormal :=
  ((isCentral_bot_iff_isCocomm.mpr ‹_›).mono bot_le).isNormal

/-- Every Hopf ideal of a commutative Hopf algebra spanned by its group-like elements is normal.
Contravariantly, every closed subgroup of a diagonalizable group is normal. -/
theorem isNormal_of_groupLikeSetSpan_eq_top {H : _root_.CommHopfAlgCat.{v} R}
    (hH : Subcoalgebra.groupLikeSetSpan (R := R) (C := H) Set.univ = ⊤) (I : HopfIdeal R H) :
    I.IsNormal :=
  -- `H` is a quotient of the group algebra on its group-like elements, which is cocommutative.
  have : _root_.Coalgebra.IsCocomm R H :=
    Coalgebra.IsCocomm.of_surjective (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := H))
      ((GroupLike.liftGroupLikeBialgHom_surjective_iff_groupLikeSetSpan_eq_top R H).mpr hH)
  isNormal_of_isCocomm I

/-- The coordinate Hopf algebra of a central closed subgroup is cocommutative. Equivalently,
every central closed subgroup scheme is a commutative group scheme. -/
theorem IsCentral.isCocomm_quotient {H : _root_.CommHopfAlgCat.{v} R}
    {I : HopfIdeal R H} (hI : I.IsCentral) :
    _root_.Coalgebra.IsCocomm R (CommHopfAlgCat.quotient H I) := by
  rw [← HopfAlgebra.commute_includeLeft_includeRight_iff_isCocomm R
    (CommHopfAlgCat.quotient H I), commute_iff_eq]
  let A : CommAlgCat.{v} R := CommAlgCat.of R
    (TensorProduct R (CommHopfAlgCat.quotient H I) (CommHopfAlgCat.quotient H I))
  apply CommHopfAlgCat.quotientPointsHom_injective H I A
  simpa only [map_mul] using
    ((HopfAlgebra.mem_center.mp
      (CommHopfAlgCat.quotientPointsSubgroup_le_center H I hI A
        (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H I A _))).commute _).eq

/-- **The quotient morphism by a central Hopf ideal is cocentral.** Applying it to the first
tensor factor of a comultiplication gives the same result as applying it to the first tensor
factor of the flipped comultiplication.

Geometrically, `z * g = g * z` for the tautological point `z` of the central closed subgroup and
the tautological point `g` of the ambient group. -/
theorem IsCentral.map_mkQuotient_comul_eq {H : _root_.CommHopfAlgCat.{v} R}
    {I : HopfIdeal R H} (hI : I.IsCentral) (x : H) :
    TensorProduct.map (CommHopfAlgCat.mkQuotient H I).hom.toLinearMap LinearMap.id
        (Coalgebra.comul (R := R) x) =
      TensorProduct.map (CommHopfAlgCat.mkQuotient H I).hom.toLinearMap LinearMap.id
        (TensorProduct.comm R H H (Coalgebra.comul (R := R) x)) := by
  let A : CommAlgCat.{v} R := CommAlgCat.of R (CommHopfAlgCat.quotient H I)
  -- The quotient morphism is the tautological point of the closed subgroup cut out by `I`.
  let g : HopfAlgebra.points (R := R) (H := H) A :=
    toConv (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom
  have hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A g).mpr fun h hh ↦
      (CommHopfAlgCat.mkQuotient_eq_zero_iff H I h).mpr hh
  have hmap : (Algebra.TensorProduct.map g.ofConv (AlgHom.id R H)).toLinearMap =
      TensorProduct.map (CommHopfAlgCat.mkQuotient H I).hom.toLinearMap LinearMap.id :=
    TensorProduct.ext' fun a b ↦ by
      simp only [g, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
        TensorProduct.map_tmul, AlgHom.id_apply, LinearMap.id_apply, BialgHom.coe_toAlgHom,
        CoalgHom.coe_toLinearMap, BialgHom.coe_toCoalgHom]
  rw [← hmap, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]
  exact (HopfAlgebra.isCentralPoint_iff_forall_map_comul_eq g).mp
    (CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup H I hI A hg) x

end HopfIdeal

namespace HopfIdeal

variable {k : Type u} [CommRing k] {H : Type v} {K : Type w}
variable [CommRing H] [CommRing K] [HopfAlgebra k H] [HopfAlgebra k K]
variable [Module.Flat k H]

/-- The scheme-theoretic image of a central closed subgroup under a schematically dominant
affine-group homomorphism is central in the target. Coordinate morphisms run in the opposite
direction, so dominance is injectivity of the bialgebra map. The target coordinate algebra,
source subgroup coordinate algebra, and image coordinate algebra are assumed flat over the
base; over a field this is automatic. -/
theorem IsCentral.comap_of_injective {I : HopfIdeal k K} (hI : I.IsCentral)
    (f : H →ₐc[k] K) (hf : Function.Injective f) [Module.Flat k (K ⧸ I.toIdeal)]
    [Module.Flat k (H ⧸ Ideal.comap (f : H →+* K) I.toIdeal)] :
    (I.comap f).IsCentral := by
  let q : K →ₐ[k] K ⧸ I.toIdeal := Ideal.Quotient.mkₐ k I.toIdeal
  let g : H →ₐ[k] K ⧸ I.toIdeal := q.comp f.toAlgHom
  have hgker : RingHom.ker (g : H →+* K ⧸ I.toIdeal) = (I.comap f).toIdeal := by
    ext x
    simp [g, q, comap_toIdeal, Ideal.Quotient.eq_zero_iff_mem]
  have hmaps :
      (Algebra.TensorProduct.map q (AlgHom.id k K)).comp
          (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom) =
        Algebra.TensorProduct.map g f.toAlgHom := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  have : Module.Flat k (H ⧸ RingHom.ker (f.toAlgHom : H →+* K)) := by
    rw [(RingHom.injective_iff_ker_eq_bot (f.toAlgHom : H →+* K)).mp hf]
    exact Module.Flat.of_linearEquiv (AlgEquiv.quotientBot k H).toLinearEquiv
  have hker : RingHom.ker (Algebra.TensorProduct.map g f.toAlgHom :
      H ⊗[k] H →+* (K ⧸ I.toIdeal) ⊗[k] K) =
      Ideal.leftTensorIdeal (R := k) (B := H) (I.comap f).toIdeal := by
    rw [Algebra.TensorProduct.map_ker_of_flat_flat,
      (RingHom.injective_iff_ker_eq_bot (f.toAlgHom : H →+* K)).mp hf,
      Ideal.map_bot, sup_bot_eq, hgker, Ideal.leftTensorIdeal_def,
      AlgHom.toRingHom_eq_coe]
  rw [isCentral_iff_conjugation_sub_mem]
  intro x
  rw [← hker, RingHom.mem_ker, RingHom.coe_coe]
  have hzero : Algebra.TensorProduct.map q (AlgHom.id k K)
      (HopfAlgebra.conjugationAlgHom (R := k) (H := K) (f x) -
        Algebra.TensorProduct.includeRight (f x)) = 0 := by
    exact RingHom.mem_ker.mp ((Ideal.ker_tensorProduct_map_quotient_id I.toIdeal).ge (hI (f x)))
  -- Naturality transports the conjugation defect to the source subgroup's quotient.
  have hnatural := AlgHom.congr_fun (HopfAlgebra.tensorProduct_map_comp_conjugationAlgHom f) x
  simp only [AlgHom.comp_apply] at hnatural
  rw [← hmaps, AlgHom.comp_apply, map_sub, hnatural]
  simpa only [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
    map_one, BialgHom.coe_toAlgHom] using hzero

end HopfIdeal

namespace HopfIdeal

variable {R : Type u} [CommRing R] {H : Type v} {K : Type w}
variable [CommRing H] [CommRing K] [HopfAlgebra R H] [HopfAlgebra R K]

/-- The intersection of a central closed subgroup with a closed subgroup `S` is central in `S`.
In coordinates, a closed immersion `S → G` is a surjective morphism of coordinate Hopf algebras,
`N ∩ S` is cut out by the image of the Hopf ideal of `N`, and the image of a central Hopf ideal
along a surjective morphism of commutative Hopf algebras is central. -/
theorem IsCentral.map_of_surjective {I : HopfIdeal R H} (hI : I.IsCentral)
    (g : H →ₐc[R] K) (hg : Function.Surjective g) : (I.map g).IsCentral := by
  rw [isCentral_iff_conjugation_sub_mem] at hI ⊢
  intro y
  obtain ⟨x, rfl⟩ := hg y
  let φ := Algebra.TensorProduct.map g.toAlgHom g.toAlgHom
  -- Naturality of conjugation transports the defining congruence along `g ⊗ g`.
  have hφ : φ (HopfAlgebra.conjugationAlgHom (R := R) (H := H) x -
        Algebra.TensorProduct.includeRight x) =
      HopfAlgebra.conjugationAlgHom (R := R) (H := K) (g x) -
        Algebra.TensorProduct.includeRight (g x) := by
    rw [map_sub, ← AlgHom.comp_apply, HopfAlgebra.tensorProduct_map_comp_conjugationAlgHom]
    simp [φ]
  have hle : Ideal.map (φ : H ⊗[R] H →+* K ⊗[R] K)
        (Ideal.leftTensorIdeal (R := R) (B := H) I.toIdeal) ≤
      Ideal.leftTensorIdeal (R := R) (B := K) (I.map g).toIdeal := by
    rw [map_toIdeal]
    exact (AlgHom.map_tensor_leftTensorIdeal g.toAlgHom g.toAlgHom I.toIdeal).le
  have hmem := hle (Ideal.mem_map_of_mem (φ : H ⊗[R] H →+* K ⊗[R] K) (hI x))
  rwa [RingHom.coe_coe, hφ] at hmem

end HopfIdeal

end TauCeti
