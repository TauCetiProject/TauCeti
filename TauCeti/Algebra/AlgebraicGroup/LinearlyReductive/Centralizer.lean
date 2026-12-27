/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Center.Lie
import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Connected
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
(`TauCeti.mem_center_of_mem_invariants_of_isNilpotent_ad`). So `U` is a unipotent subgroup of the
reductive group `N°` with central Lie algebra, and it is trivial.

## Main results

* `TauCeti.HopfIdeal.linearlyReductive_quotient_sup_pointCentralizer`: the centralizer of `Γ` in `N`
  is linearly reductive.
* `TauCeti.HopfIdeal.linearlyReductive_quotient_sup_pointCentralizer_of_linearlyReductive`: the case
  where `Γ` consists of the rational points of a linearly reductive closed subgroup.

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

/-- Let `N` be a closed subgroup with reductive identity component. A unipotent closed subgroup `U`
of `N` whose tangent vectors commute with those of `N` is trivial. -/
private theorem eq_augmentation_of_forall_lie_eq_zero {I U : HopfIdeal k H}
    (hI : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent
      (FiniteTypeCommHopfAlgCat.quotient H I))) (hIU : I ≤ U)
    (hU : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H U))
    (hlie : ∀ x ∈ U.lieSubalgebra (B := k), ∀ y ∈ I.lieSubalgebra (B := k), ⁅x, y⁆ = 0) :
    U = augmentation k H := by
  -- View `U` as a closed subgroup `V` of the identity component of `N`.
  have hle := identityComponent_le_of_le hIU hU.geometricallyConnected
  let f := CommHopfAlgCat.mkQuotient H.obj I.identityComponent
  have hf : Function.Surjective f.hom := CommHopfAlgCat.mkQuotient_surjective _ _
  let V : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient H I.identityComponent) := U.map f.hom
  have hV : V.comapOfSurjective f.hom hf = U := comapOfSurjective_map_mkBialgHom hle
  let e := f.quotientIsoOfSurjective hf V
  rw [hV] at e
  have hVtriv : V = augmentation k _ := by
    refine (reductive_quotient_identityComponent_iff.mpr hI)
      |>.eq_augmentation_of_lieSubalgebra_le_center
      ((smoothUnipotentCommHopfAlgProperty k).prop_of_iso (InducedCategory.isoMk e) hU)
      fun x hx ↦ (LieModule.mem_maxTrivSubmodule k _ _ _).mpr fun y ↦ ?_
    have hy : I.identityComponent.quotientLieHom y ∈ I.lieSubalgebra (B := k) := by
      rw [← I.lieSubalgebra_identityComponent, ← quotientLieEquiv_apply_coe]
      exact Subtype.property _
    have hx' : I.identityComponent.quotientLieHom x ∈ U.lieSubalgebra (B := k) := by
      rw [← hV, quotientLieHom_apply]
      exact (derivationComp_mem_lieSubalgebra_comapOfSurjective_iff V f.hom hf x).mpr hx
    apply (quotientLieEquiv (B := k) I.identityComponent).injective
    apply Subtype.ext
    refine (quotientLieEquiv_apply_coe _ _).trans ?_
    rw [_root_.map_zero, LieHom.map_lie, ← lie_skew, hlie _ hx' _ hy, neg_zero,
      ZeroMemClass.coe_zero]
  rw [← hV, hVtriv, comapOfSurjective_augmentation]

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
    obtain ⟨d, hd⟩ := (U.quotientLieEquiv (B := k)).surjective ⟨x, hx⟩
    have h := ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp hU).2
      |>.isNilpotent_ad_derivationComp (Bialgebra.Quotient.mkBialgHom (R := k) U.toIdeal) d
    have hd' : (U.quotientLieEquiv d : Derivation k H (Bialgebra.CounitAlgebra k H k)) = x :=
      congrArg Subtype.val hd
    rwa [← quotientLieHom_apply, ← quotientLieEquiv_apply_coe, hd'] at h
  have hz : (⟨x, hxI⟩ : I.lieSubalgebra (B := k)) ∈ LieAlgebra.center k _ := by
    refine mem_center_of_mem_invariants_of_isNilpotent_ad
      ((hI.adjointRepresentation k).comp Γ.subtype) (fun g a b ↦ Subtype.ext ?_)
      (hI.mem_invariants_adjointRepresentation_comp_iff.mpr hxΓ)
      (LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad _ hnil) fun z hz ↦ Subtype.ext ?_
    · simp only [MonoidHom.comp_apply, hI.coe_adjointRepresentation_apply,
        LieSubalgebra.coe_bracket, Derivation.adjointRepresentation_apply,
        Derivation.adDerivation_lie]
    · have h := hnorm z ((mem_lieSubalgebra_sup_iff _ _ _).mpr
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
  have hUtriv : U = augmentation k H :=
    eq_augmentation_of_forall_lie_eq_zero hred (le_sup_left.trans hCU)
      hU fun x hx y hy ↦ lie_eq_zero_of_isSemisimpleRepresentation hI hred hΓ hCU hU
        (fun z hz x hx ↦ hV.isNormal.lie_mem_lieSubalgebra_comapOfSurjective f.hom hf
          ((congrArg (z ∈ ·.lieSubalgebra (B := k)) (kerOfSurjective_mkBialgHom C)).mpr hz) hx)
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
