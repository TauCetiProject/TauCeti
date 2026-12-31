/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BorelTits
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Closure
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.Zero
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Complete reducibility in characteristic zero

Let `G` be an affine group of finite type over an algebraically closed field `k` of characteristic
zero, and suppose that its identity component is reductive. This file proves that a subgroup `Γ` of
`G(k)` is `G`-completely reducible if and only if its Zariski closure `K` is linearly reductive, or
equivalently if and only if the identity component of `K` is reductive.

The same criterion holds for a closed subgroup `K` of `G` over an arbitrary field `k` of
characteristic zero, if the parabolic subgroups `P(λ)` are tested over an algebraically closed
extension of `k`.

The hypothesis on the characteristic is necessary: in characteristic `p` the finite subgroup of
`SL₂` of the matrices `(1, a; 0, 1)` with `a ∈ 𝔽_p` has trivial identity component, but it lies in a
Borel subgroup and in no torus.

## Proof

The image of a linearly reductive group is completely reducible in every characteristic. Conversely
let `Γ` be completely reducible, with closure `K`. The Borel–Tits theorem gives a cocharacter `λ` of
`G` such that `R_u(K) ⊆ U(λ)`, and such that `P(λ)` contains the normalizer of `R_u(K)`, hence `Γ`.
By complete reducibility there is `p ∈ P(λ)` such that `Γ` lies in `Z(pλp⁻¹)`, and then so does `K`.
Since `U(λ) = U(pλp⁻¹)` meets `Z(pλp⁻¹)` trivially, `R_u(K)` is trivial.

## Main results

* `Subgroup.isGCompletelyReducible_quotientPointsSubgroup_vanishingIdeal_iff`: a subgroup of `G(k)`
  is completely reducible exactly when its Zariski closure is, over any field.
* `Subgroup.IsGCompletelyReducible.unipotentRadical_vanishingIdeal`: the closure of a completely
  reducible subgroup has trivial unipotent radical.
* `Subgroup.isGCompletelyReducible_iff_reductive_identityComponent` and
  `Subgroup.isGCompletelyReducible_iff_linearlyReductive`: the criteria for a subgroup of `G(k)`.
* `TauCeti.HopfIdeal.isGCompletelyReducible_baseChange_iff_reductive_identityComponent`: the
  criterion for a closed subgroup over a field which is not algebraically closed.

## References

* B. Lawrence, W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  Lemma 5.37.
* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), §2.4.
* A. Borel, J. Tits, *Éléments unipotents et sous-groupes paraboliques de groupes réductifs. I*,
  Invent. Math. 12 (1971), 95–104.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace Subgroup

universe u

section Closure

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A subgroup of `G(k)` is completely reducible exactly when the group of rational points of its
Zariski closure is: the subgroups `P(λ)` and `Z(λ)` are closed. -/
theorem isGCompletelyReducible_quotientPointsSubgroup_vanishingIdeal_iff
    (Γ : Subgroup (WithConv (H →ₐ[k] k))) :
    IsGCompletelyReducible (CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal Γ) (CommAlgCat.of k k)) ↔ IsGCompletelyReducible Γ := by
  have hle {J : HopfIdeal k H} {P : Subgroup (WithConv (H →ₐ[k] k))}
      (hJ : CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of k H) J (CommAlgCat.of k k) =
        P) : CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of k H)
          (HopfIdeal.vanishingIdeal Γ) (CommAlgCat.of k k) ≤ P ↔ Γ ≤ P := by
    subst hJ
    exact ⟨(HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal Γ).trans, fun h ↦
      CommHopfAlgCat.quotientPointsSubgroup_le_of_le _
        ((HopfIdeal.le_vanishingIdeal_iff Γ J).mpr h) _⟩
  rw [isGCompletelyReducible_iff, isGCompletelyReducible_iff]
  exact forall_congr' fun l ↦ imp_congr (hle (quotientPointsSubgroup_parabolicDefiningHopfIdeal l))
    (exists_congr fun p ↦ and_congr_right fun _ ↦
      hle (quotientPointsSubgroup_leviDefiningHopfIdeal (l.conjCocharacter p) (.of k k)))

end Closure

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The closure of a completely reducible subgroup has trivial unipotent radical**, in
characteristic zero, if the identity component of the ambient group is reductive. -/
theorem IsGCompletelyReducible.unipotentRadical_vanishingIdeal
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent H))
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} (hΓ : IsGCompletelyReducible Γ) :
    (HopfIdeal.vanishingIdeal Γ).unipotentRadical = HopfIdeal.augmentation k H := by
  let I : HopfIdeal k H := HopfIdeal.vanishingIdeal Γ
  have : Algebra.Smooth k H :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k H.obj)
  obtain ⟨l, hl, hlg⟩ := exists_unipotentDefiningHopfIdeal_le_forall_mem_parabolic hH
    I.smoothUnipotent_unipotentRadical
  obtain ⟨p, hp, hpΓ⟩ := isGCompletelyReducible_iff.mp hΓ l fun g hg ↦ hlg g <| by
    rw [← HopfIdeal.unipotentRadical_conjugate,
      HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup]
    exact HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal Γ hg
  -- The unipotent radical lies in `U(pλp⁻¹)` and in `Z(pλp⁻¹)`.
  rw [← BialgHom.unipotentDefiningHopfIdeal_conjCocharacter_of_mem_parabolic l hp] at hl
  have hlevi : leviDefiningHopfIdeal (l.conjCocharacter p) ≤ I.unipotentRadical := by
    rw [← BialgHom.vanishingIdeal_levi]
    exact (HopfIdeal.vanishingIdeal_antitone hpΓ).trans I.le_unipotentRadical
  refine (HopfIdeal.lieSubalgebra_eq_bot_iff_of_geometricallyConnected _
    I.geometricallyConnected_unipotentRadical).mp ?_
  refine LieSubalgebra.toSubmodule_injective (Submodule.eq_bot_iff _ |>.mpr fun x hx ↦ ?_)
  exact Submodule.disjoint_def.mp (BialgHom.disjoint_lieSubalgebra_unipotent_levi _) x
    (HopfIdeal.lieSubalgebra_antitone hl hx) (HopfIdeal.lieSubalgebra_antitone hlevi hx)

/-- **Complete reducibility in characteristic zero.** Let the identity component of `G` be
reductive. A subgroup of `G(k)` is `G`-completely reducible if and only if the identity component of
its Zariski closure is reductive. -/
theorem isGCompletelyReducible_iff_reductive_identityComponent
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent H))
    (Γ : Subgroup (WithConv (H →ₐ[k] k))) :
    IsGCompletelyReducible Γ ↔ reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.identityComponent
        (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal Γ))) := by
  let Q := FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal Γ)
  have : IsReduced Q := HopfAlgebra.isReduced_of_charZero k Q
  constructor
  · intro hΓ
    refine Q.reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation ?_
    have h := hΓ.unipotentRadical_vanishingIdeal hH
    rw [HopfIdeal.unipotentRadical_def, ← HopfIdeal.comapOfSurjective_augmentation
      (CommHopfAlgCat.mkQuotient H.obj (HopfIdeal.vanishingIdeal Γ)).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _)] at h
    simpa only [HopfIdeal.map_comapOfSurjective] using congrArg (HopfIdeal.map ·
      (CommHopfAlgCat.mkQuotient H.obj (HopfIdeal.vanishingIdeal Γ)).hom) h
  · intro h
    have hQ := (linearlyReductiveCommHopfAlgProperty_iff k Q.obj).mp
      ((linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed
        Q).mpr h)
    rw [← isGCompletelyReducible_quotientPointsSubgroup_vanishingIdeal_iff]
    exact isGCompletelyReducible_range_mapDomain_of_isLinearlyReductive hQ
      (CommHopfAlgCat.mkQuotient H.obj (HopfIdeal.vanishingIdeal Γ)).hom

/-- Let the identity component of `G` be reductive. A subgroup of `G(k)` is `G`-completely reducible
if and only if its Zariski closure is linearly reductive. -/
theorem isGCompletelyReducible_iff_linearlyReductive
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent H))
    (Γ : Subgroup (WithConv (H →ₐ[k] k))) :
    IsGCompletelyReducible Γ ↔ linearlyReductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.vanishingIdeal Γ)).obj := by
  rw [isGCompletelyReducible_iff_reductive_identityComponent hH,
    linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed]

end Subgroup

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]

/-- **Complete reducibility over a field of characteristic zero.** Let `G` be an affine group of
finite type over a field `k` of characteristic zero, with reductive identity component, and let `K'`
be the closed subgroup cut out by `I`. Over an algebraically closed extension `K` of `k`, the group
`K'(K)` is a `G_K`-completely reducible subgroup of `G(K)` if and only if the identity component of
`K'` is reductive. -/
theorem isGCompletelyReducible_baseChange_iff_reductive_identityComponent
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent H))
    (I : HopfIdeal k H) :
    (CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.baseChange (K := K) H.obj)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I)
        (CommAlgCat.of K K)).IsGCompletelyReducible ↔
      reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent
        (FiniteTypeCommHopfAlgCat.quotient H I)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let H' := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  let I' : HopfIdeal K H' := CommHopfAlgCat.baseChangeHopfIdeal (K := K) I
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H' I') :=
    HopfAlgebra.isReduced_of_charZero K _
  rw [Subgroup.isGCompletelyReducible_iff_linearlyReductive (H := H')
    ((FiniteTypeCommHopfAlgCat.reductive_identityComponent_baseChange_iff H).mpr hH),
    vanishingIdeal_quotientPointsSubgroup (A := H') I',
    ← FiniteTypeCommHopfAlgCat.reductive_identityComponent_baseChange_iff (K := K),
    ← linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent_of_isAlgClosed]
  exact (linearlyReductiveCommHopfAlgProperty K).prop_iff_of_iso
    (CommHopfAlgCat.quotientBaseChangeIso (K := K) I)

end TauCeti.HopfIdeal
