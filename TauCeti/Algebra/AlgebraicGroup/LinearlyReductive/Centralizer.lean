/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Centralizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.LocallyNilpotent
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Center
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.Algebra.Lie.Reductive.Fixed

/-!
# Centralizers in linearly reductive groups

Let `J` be an affine group of finite type over an algebraically closed field `k` of characteristic
zero, and let `N` be a normal closed subgroup of `J` that is linearly reductive, equivalently whose
identity component is reductive. Let `Γ` be a subgroup of `J(k)` whose adjoint action on `Lie N` is
semisimple. Then the centralizer `C` of `Γ` in `N` is linearly reductive.

The hypothesis on `Γ` holds if `Γ` is the group of rational points of a linearly reductive closed
subgroup of `J`. In particular the centralizer of a linearly reductive closed subgroup in a linearly
reductive group is linearly reductive. The hypothesis cannot be omitted: in `GL₂` the centralizer of
a nontrivial unipotent matrix is the product of the scalar matrices and a copy of the additive
group. The hypothesis on `N` cannot be omitted either, since `Γ` may be trivial.

The proof is infinitesimal. Let `U` be the reduced connected centre of the unipotent radical of `C`.
It is a commutative normal subgroup of `C`, and it is trivial only if the unipotent radical is. The
Lie algebra of `C` consists of the vectors of `Lie N` fixed by `Γ`. An element `x` of `Lie U` is
`ad`-nilpotent and `⁅x, ⁅x, y⁆⁆ = 0` for all `y` in `Lie C`. Since `Γ` acts semisimply on the
reductive Lie algebra `Lie N`, it follows that `x` is central in `Lie N`
(`Representation.mem_center_of_mem_invariants_of_isNilpotent_ad`). So `U` is a unipotent subgroup of
the reductive group `N°` with central Lie algebra, and it is trivial.

The formation of centralizers commutes with extension of the base field, and linear reductivity can
be tested after such an extension. So over any field of characteristic zero the scheme-theoretic
centralizer of a homomorphism `L → G` between linearly reductive groups, with `G` of finite type, is
linearly reductive.

## Main results

* `TauCeti.HopfIdeal.linearlyReductive_quotient_sup_pointCentralizer`: the centralizer of `Γ` in `N`
  is linearly reductive.
* `TauCeti.HopfIdeal.linearlyReductive_quotient_sup_pointCentralizer_of_linearlyReductive`: the case
  where `Γ` consists of the rational points of a linearly reductive closed subgroup.
* `TauCeti.linearlyReductiveCommHopfAlgProperty.quotient_centralizerHopfIdeal`: over any field of
  characteristic zero, the centralizer of a homomorphism `L → G` of linearly reductive groups with
  `G` of finite type is linearly reductive. Here `L` need not be of finite type.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 19 and 22.
* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), §3, for the reductivity of centralizers of completely reducible subgroups.
-/

public section

open WithConv CategoryTheory

universe u

namespace TauCeti.HopfIdeal

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

omit [IsAlgClosed k] in
/-- Let `N` be a normal closed subgroup with reductive identity component, on whose Lie algebra `Γ`
acts semisimply, and let `U` be a commutative unipotent subgroup of the centralizer `C` of `Γ` in
`N`. If `Lie C` normalizes `Lie U`, then `Lie U` commutes with `Lie N`. -/
private theorem lie_eq_zero_of_isSemisimpleRepresentation {I : HopfIdeal k H} (hI : I.IsNormal)
    (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent
      (FiniteTypeCommHopfAlgCat.quotient H I))) {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (hΓ : Representation.IsSemisimpleRepresentation ((hI.adjointRepresentation k).comp Γ.subtype))
    {U : HopfIdeal k H} (hCU : I ⊔ pointCentralizer (Γ : Set (WithConv (H →ₐ[k] k))) ≤ U)
    [Coalgebra.IsCocomm k (H ⧸ U.toIdeal)]
    (hU : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H U))
    (hnorm : ∀ z ∈ (I ⊔ pointCentralizer (Γ : Set (WithConv (H →ₐ[k] k)))).lieSubalgebra (B := k),
      ∀ x ∈ U.lieSubalgebra (B := k), ⁅z, x⁆ ∈ U.lieSubalgebra (B := k))
    {x y : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hx : x ∈ U.lieSubalgebra (B := k))
    (hy : y ∈ I.lieSubalgebra (B := k)) : ⁅x, y⁆ = 0 := by
  obtain ⟨hxI, hxΓ⟩ := (mem_lieSubalgebra_sup_iff _ _ _).mp (lieSubalgebra_antitone (B := k) hCU hx)
  -- `Lie N` is the Lie algebra of the reductive group `N°`.
  have : LieAlgebra.HasCentralRadical k (I.lieSubalgebra (B := k)) :=
    have := (reductive_quotient_identityComponent_iff.mpr hred).hasCentralRadical_lieAlgebra
    LieAlgebra.hasCentralRadical_of_equiv ((I.identityComponent.quotientLieEquiv (B := k)).trans
      (LieEquiv.ofEq _ _ (congrArg _ I.lieSubalgebra_identityComponent)))
  have hnil : IsNilpotent (LieAlgebra.ad k _ x) := by
    have h := ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp hU).2
      |>.isNilpotent_ad_derivationComp (Bialgebra.Quotient.mkBialgHom (R := k) U.toIdeal)
        (U.quotientLieEquiv.symm ⟨x, hx⟩)
    rwa [← quotientLieHom_apply, quotientLieHom_quotientLieEquiv_symm] at h
  have hz : (⟨x, hxI⟩ : I.lieSubalgebra (B := k)) ∈ LieAlgebra.center k _ := by
    have : (hI.adjointRepresentation k).IsLieAction := ⟨fun g a b ↦ Subtype.ext <| by
      simp only [hI.coe_adjointRepresentation_apply, LieSubalgebra.coe_bracket,
        Derivation.adjointRepresentation_apply, Derivation.adDerivation_lie]⟩
    refine Representation.mem_center_of_mem_invariants_of_isNilpotent_ad
      ((hI.adjointRepresentation k).comp Γ.subtype)
      (hI.mem_invariants_adjointRepresentation_comp_iff.mpr hxΓ)
      (LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad _ hnil) fun z hz ↦ Subtype.ext ?_
    have h := hnorm z ((mem_lieSubalgebra_sup_iff _ _ _).mpr
      ⟨z.property, hI.mem_invariants_adjointRepresentation_comp_iff.mp hz⟩) x hx
    rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, ← lie_skew x z.val, lie_neg,
      lie_eq_zero_of_mem_lieSubalgebra hx h, neg_zero, ZeroMemClass.coe_zero]
  have h := (LieModule.mem_maxTrivSubmodule k _ _ _).mp hz ⟨y, hy⟩
  rw [← lie_skew, neg_eq_zero]
  exact congrArg Subtype.val h

/-- **Centralizers in linearly reductive normal subgroups are linearly reductive.** Over an
algebraically closed field of characteristic zero, let `N` be a linearly reductive normal closed
subgroup of the affine group `J`, and let `Γ` be a subgroup of `J(k)` whose adjoint action on
`Lie N` is semisimple. Then the centralizer of `Γ` in `N` is linearly reductive. -/
theorem linearlyReductive_quotient_sup_pointCentralizer {I : HopfIdeal k H} (hI : I.IsNormal)
    (hred : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I).obj)
    {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (hΓ : Representation.IsSemisimpleRepresentation
      ((hI.adjointRepresentation k).comp Γ.subtype)) :
    linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H
      (I ⊔ pointCentralizer (Γ : Set (WithConv (H →ₐ[k] k))))).obj := by
  rw [linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed] at hred ⊢
  set C := I ⊔ pointCentralizer (Γ : Set (WithConv (H →ₐ[k] k)))
  let Q := FiniteTypeCommHopfAlgCat.quotient H C
  have : IsReduced Q := HopfAlgebra.isReduced_of_charZero k _
  refine Q.reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation
    (Q.reducedConnectedCenter_unipotentRadicalDefiningIdeal_eq_augmentation_iff.mp ?_)
  -- Let `V` be the reduced connected centre of the unipotent radical, and `U` its image in `J`.
  set V := Q.unipotentRadicalDefiningIdeal.reducedConnectedCenter
  have hV : IsUnipotentRadicalCandidate Q V :=
    Q.isUnipotentRadicalCandidate_reducedConnectedCenter_unipotentRadicalDefiningIdeal
  let f := CommHopfAlgCat.mkQuotient H.obj C
  have hf : Function.Surjective f.hom := CommHopfAlgCat.mkQuotient_surjective _ _
  let U : HopfIdeal k H := V.comapOfSurjective f.hom hf
  let e := f.quotientIsoOfSurjective hf V
  have hCU : C ≤ U := CommHopfAlgCat.le_comapOfSurjective_mkQuotient V
  have hU : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H U) :=
    (smoothUnipotentCommHopfAlgProperty k).prop_of_iso (InducedCategory.isoMk e.symm)
      hV.smoothUnipotent
  have := isCocomm_reducedConnectedCenter Q.unipotentRadicalDefiningIdeal
  have : Coalgebra.IsCocomm k (H ⧸ U.toIdeal) :=
    TauCeti.Coalgebra.IsCocomm.of_surjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2
  have hker : kerOfSurjective f.hom hf = C := by
    simpa only [f, CommHopfAlgCat.hom_mkQuotient] using kerOfSurjective_mkBialgHom C
  have hUtriv : U = augmentation k H :=
    eq_augmentation_of_forall_lie_eq_zero hred (le_sup_left.trans hCU)
      hU fun x hx y hy ↦ lie_eq_zero_of_isSemisimpleRepresentation hI hred hΓ hCU hU
        (fun z hz x hx ↦ hV.isNormal.lie_mem_lieSubalgebra_comapOfSurjective f.hom hf
          (hker.symm ▸ hz) hx)
        hx hy
  exact (comapOfSurjective_eq_comapOfSurjective_iff f.hom hf).mp
    (hUtriv.trans (comapOfSurjective_augmentation f.hom hf).symm)

/-- **Centralizers of linearly reductive subgroups are linearly reductive.** Over an algebraically
closed field of characteristic zero, let `N` be a linearly reductive normal closed subgroup and `K`
a linearly reductive closed subgroup of an affine group. Then the centralizer in `N` of the rational
points of `K` is linearly reductive. -/
theorem linearlyReductive_quotient_sup_pointCentralizer_of_linearlyReductive {I K : HopfIdeal k H}
    (hI : I.IsNormal)
    (hred : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I).obj)
    (hK : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H K).obj) :
    linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H
      (I ⊔ pointCentralizer (CommHopfAlgCat.quotientPointsSubgroup H.obj K (CommAlgCat.of k k) :
        Set (WithConv (H →ₐ[k] k))))).obj :=
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H K) := HopfAlgebra.isReduced_of_charZero k _
  linearlyReductive_quotient_sup_pointCentralizer hI hred
    (hI.isSemisimpleRepresentation_adjointRepresentation_comp K hK)

end TauCeti.HopfIdeal

namespace TauCeti.linearlyReductiveCommHopfAlgProperty

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {C : Type u}
  [CommRing C] [HopfAlgebra k C]

/-- The case of an algebraically closed field of `quotient_centralizerHopfIdeal`. -/
private theorem quotient_centralizerHopfIdeal_of_isAlgClosed [IsAlgClosed k]
    (hH : linearlyReductiveCommHopfAlgProperty k H.obj)
    (hC : linearlyReductiveCommHopfAlgProperty k (.of k C)) (π : H →ₐc[k] C) :
    linearlyReductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (BialgHom.centralizerHopfIdeal π)).obj := by
  -- The centralizer of `L → G` is that of the image of `L`, which is a reduced closed subgroup.
  let f : H.obj ⟶ .of k C := _root_.CommHopfAlgCat.ofHom π
  have hι := CommHopfAlgCat.imageι_injective f
  have hcen : BialgHom.centralizerHopfIdeal π =
      BialgHom.centralizerHopfIdeal (CommHopfAlgCat.mkImage f).hom := by
    have h := BialgHom.centralizerHopfIdeal_comp_eq_of_isPure (CommHopfAlgCat.mkImage f).hom
      (CommHopfAlgCat.imageι f).hom (LinearMap.isPure_of_exact_of_flat hι
        (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _))
    rwa [← _root_.CommHopfAlgCat.hom_comp, CommHopfAlgCat.mkImage_comp_imageι] at h
  have : IsReduced (CommHopfAlgCat.image f) := HopfAlgebra.isReduced_of_charZero k _
  have hbot : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H ⊥).obj :=
    (linearlyReductiveCommHopfAlgProperty k).prop_of_iso
      ((ObjectProperty.ι _).mapIso (FiniteTypeCommHopfAlgCat.quotientBotIso H)).symm hH
  have h := HopfIdeal.linearlyReductive_quotient_sup_pointCentralizer_of_linearlyReductive
    HopfIdeal.isNormal_bot hbot (K := HopfIdeal.ker f.hom)
      (.of_injective (CommHopfAlgCat.imageι f) hι hC)
  rwa [bot_sup_eq, ← _root_.CommHopfAlgCat.range_mapDomain_mkQuotient,
    BialgHom.pointCentralizer_range_mapDomain, ← hcen] at h

/-- **The centralizer of a homomorphism of linearly reductive groups is linearly reductive.** Over a
field of characteristic zero, let `G` be a linearly reductive affine group of finite type and
`L → G` a homomorphism from a linearly reductive affine group, with coordinate map `π`. Then the
centralizer of `L → G` is linearly reductive. The field need not be algebraically closed and `L`
need not be of finite type. For instance `L` can be any diagonalizable group. -/
theorem quotient_centralizerHopfIdeal (hH : linearlyReductiveCommHopfAlgProperty k H.obj)
    (hC : linearlyReductiveCommHopfAlgProperty k (.of k C)) (π : H →ₐc[k] C) :
    linearlyReductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (BialgHom.centralizerHopfIdeal π)).obj := by
  let K := AlgebraicClosure k
  let i := FiniteTypeCommHopfAlgCat.quotientBaseChangeIsoOfEq (K := K) (H := H) _ _
    (BialgHom.baseChangeHopfIdeal_centralizerHopfIdeal π)
  refine .of_baseChange K ((linearlyReductiveCommHopfAlgProperty K).prop_of_iso
    ((ObjectProperty.ι _).mapIso i).symm ?_)
  exact quotient_centralizerHopfIdeal_of_isAlgClosed
    (H := FiniteTypeCommHopfAlgCat.baseChange (K := K) H) (hH.baseChange K) (hC.baseChange K) _

end TauCeti.linearlyReductiveCommHopfAlgProperty
