/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Product.Properties
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.RationalPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import TauCeti.Algebra.AlgebraicGroup.Solvable.NormalProduct
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.BaseChange

/-!
# The radical is contained in every Borel subgroup

Let `H` be the coordinate Hopf algebra of a finite-type affine group over a field. A Borel
candidate is a smooth, geometrically connected, geometrically solvable closed subgroup. A maximal
Borel candidate is a Borel subgroup over an algebraically closed field; over an arbitrary field,
a Borel subgroup is one whose base change to an algebraic closure is such a subgroup. This file
proves that every *normal* Borel candidate is contained in every maximal one; in particular the
solvable radical `R(G)`, and hence the unipotent radical `R_u(G)`, lies inside every Borel subgroup.
Over an algebraically closed field `R(G)` is the greatest smooth connected subgroup with this
property: every smooth connected closed subgroup contained in all the Borel subgroups lies in it.

The argument is the standard one and reuses the product machinery that built the two radicals.
Let `B` be a Borel candidate and let `N` be a geometrically connected normal smooth geometrically
solvable closed subgroup.
Since `N` is normal, multiplication is a homomorphism from the conjugation semidirect product of
`N` and `B` into the ambient group, and its scheme-theoretic image `N · B` contains both factors.
That image is again smooth, geometrically connected and geometrically solvable, so it is a Borel
candidate containing `B`. Maximality of `B` forces `N · B = B`, so `N` is contained in `B`.
Normality of `N` is what makes `N · B` a subgroup at all; no hypothesis is needed on `B` beyond
being a Borel candidate, and nothing here needs the ground field to be algebraically closed.

Contravariance is the only thing to keep in mind when reading the statements: Hopf ideals order
oppositely to the closed subgroups they cut out, so `J ≤ I` says that the subgroup defined by `I`
sits inside the subgroup defined by `J`.

Two consequences are recorded. If the radical is the whole group — that is, if the group is
itself smooth, geometrically connected and geometrically solvable — then its unique maximal Borel
candidate is the whole group, and the same conclusion holds for every Borel subgroup over the
ground field. Conversely, a smooth geometrically connected group with a trivial geometric Borel
subgroup is semisimple, since its geometric solvable radical is squeezed between the trivial Borel
and the identity subgroup.

## Main declarations

* `TauCeti.HopfIdeal.IsBorelCandidate.productOfNormal`: the multiplication image of a
  geometrically connected normal smooth geometrically solvable closed subgroup with a Borel
  candidate is a Borel candidate.
* `TauCeti.HopfIdeal.IsBorelCandidate.isSolvableRadicalCandidate_of_isNormal`: a normal Borel
  candidate is a solvable-radical candidate.
* `TauCeti.HopfIdeal.IsSolvableRadicalCandidate.le_of_minimal_isBorelCandidate`: **every
  geometrically connected normal smooth geometrically solvable closed subgroup is contained in
  every maximal Borel candidate.**
* `TauCeti.FiniteTypeCommHopfAlgCat.le_solvableRadicalDefiningIdeal_of_minimal_isBorelCandidate`:
  **the solvable radical is contained in every maximal Borel candidate.**
* `TauCeti.FiniteTypeCommHopfAlgCat.le_unipotentRadicalDefiningIdeal_of_minimal_isBorelCandidate`:
  the unipotent radical is contained in every maximal Borel candidate.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.le_solvableRadicalDefiningIdeal` and
  `TauCeti.HopfIdeal.IsBorelOverAlgClosed.le_unipotentRadicalDefiningIdeal`: the same two
  containments for the Borel-subgroup predicate over an algebraically closed field.
* `TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le_of_forall_isBorelOverAlgClosed`:
  over an algebraically closed field, a smooth connected closed subgroup contained in every Borel
  subgroup is contained in the solvable radical.
* `TauCeti.HopfIdeal.isBorelOverAlgClosed_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot`:
  over an algebraically closed field, if the solvable radical is the whole group, the whole group
  is its only Borel subgroup.
* `TauCeti.HopfIdeal.IsBorel.baseChangeHopfIdeal_le_solvableRadicalDefiningIdeal` and
  `TauCeti.HopfIdeal.IsBorel.baseChangeHopfIdeal_le_unipotentRadicalDefiningIdeal`: over an
  arbitrary field, the base change of a Borel subgroup contains the two geometric radicals.
* `TauCeti.HopfIdeal.IsBorel.le_solvableRadicalDefiningIdeal` and
  `TauCeti.HopfIdeal.IsBorel.le_unipotentRadicalDefiningIdeal`: **over an arbitrary field, the
  solvable radical, and hence the unipotent radical, is contained in every Borel subgroup.**
* `TauCeti.HopfIdeal.IsBorel.eq_solvableRadicalDefiningIdeal_of_isNormal`: a normal Borel subgroup
  over an arbitrary field is exactly the solvable radical.
* `TauCeti.HopfIdeal.IsBorel.eq_bot_of_solvableRadicalDefiningIdeal_eq_bot`: if the solvable
  radical is the whole group, every Borel subgroup over the ground field is the whole group.
* `TauCeti.semisimpleCommHopfAlgProperty_of_isBorelOverAlgClosed_eq_augmentation`: a smooth
  geometrically connected affine group with a trivial geometric Borel subgroup is semisimple.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§17.a and 19.b.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.21.
* T. A. Springer, *Linear Algebraic Groups*, §6.2.

The product-image bookkeeping follows the formal organization of
`TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Product`, where the same three closure
properties are proved for two normal factors.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

noncomputable section

namespace HopfIdeal

variable {k : Type u} [Field k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I J : HopfIdeal k H}

/-- The scheme-theoretic multiplication image of a geometrically connected normal smooth
geometrically solvable closed subgroup with a Borel candidate is again a Borel candidate.

Normality of the solvable factor is what makes multiplication a homomorphism out of the
conjugation semidirect product; the other factor is an arbitrary Borel candidate. -/
theorem IsBorelCandidate.productOfNormal
    (hJ : IsBorelCandidate k H J) (hI : IsSolvableRadicalCandidate H I) :
    IsBorelCandidate k H
      (HopfIdeal.ker (CommHopfAlgCat.productMapOfNormal H.obj I J hI.isNormal).hom) := by
  refine IsBorelCandidate.mk ?_ ?_ ?_
  · exact smoothCommHopfAlgProperty.productOfNormal H.obj I J hI.isNormal
      ((smoothCommHopfAlgProperty_iff _).mpr hI.smooth) hJ.smooth
  · exact geometricallyConnectedCommHopfAlgProperty.productOfNormal H.obj I J hI.isNormal
      hI.geometricallyConnected hJ.geometricallyConnected
  · exact geometricallySolvablePointsCommHopfAlgProperty.productOfNormal H.obj I J hI.isNormal
      ((smoothCommHopfAlgProperty_iff _).mpr hI.smooth) hJ.smooth
      hI.geometricallySolvable hJ.geometricallySolvable

/-- **Every geometrically connected normal smooth geometrically solvable closed subgroup is
contained in every maximal Borel candidate.**

In the contravariant Hopf-ideal order, `J ≤ I` says that the subgroup cut out by `I` is contained
in the maximal Borel candidate cut out by `J`. -/
theorem IsSolvableRadicalCandidate.le_of_minimal_isBorelCandidate
    (hI : IsSolvableRadicalCandidate H I) (hJ : Minimal (IsBorelCandidate k H) J) :
    J ≤ I :=
  (hJ.2 (hJ.1.productOfNormal hI)
      (CommHopfAlgCat.ker_productMapOfNormal_le_right H.obj I J hI.isNormal)).trans
    (CommHopfAlgCat.ker_productMapOfNormal_le_left H.obj I J hI.isNormal)

/-- A normal Borel candidate is a solvable-radical candidate: normality is the only condition
separating the two notions. -/
theorem IsBorelCandidate.isSolvableRadicalCandidate_of_isNormal
    (hJ : IsBorelCandidate k H J) (hnormal : J.IsNormal) :
    IsSolvableRadicalCandidate H J :=
  IsSolvableRadicalCandidate.mk hnormal hJ.geometricallyConnected
    ((smoothCommHopfAlgProperty_iff _).mp hJ.smooth) hJ.geometricallySolvable

end HopfIdeal

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k]

/-- **The solvable radical is contained in every maximal Borel candidate.** -/
theorem le_solvableRadicalDefiningIdeal_of_minimal_isBorelCandidate
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) {J : HopfIdeal k H}
    (hJ : Minimal (HopfIdeal.IsBorelCandidate k H) J) :
    J ≤ solvableRadicalDefiningIdeal H :=
  (isSolvableRadicalCandidate_solvableRadicalDefiningIdeal H).le_of_minimal_isBorelCandidate hJ

/-- The unipotent radical is contained in every maximal Borel candidate, since it is contained in
the solvable radical. -/
theorem le_unipotentRadicalDefiningIdeal_of_minimal_isBorelCandidate
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) {J : HopfIdeal k H}
    (hJ : Minimal (HopfIdeal.IsBorelCandidate k H) J) :
    J ≤ unipotentRadicalDefiningIdeal H :=
  (le_solvableRadicalDefiningIdeal_of_minimal_isBorelCandidate H hJ).trans
    (solvableRadicalDefiningIdeal_le_unipotentRadicalDefiningIdeal H)

/-- **A normal maximal Borel candidate is exactly the solvable radical.**

One containment is maximality of the Borel candidate, the other is the universal property of the
radical applied to the candidate, which is a solvable-radical candidate once it is normal. -/
theorem eq_solvableRadicalDefiningIdeal_of_isNormal_of_minimal_isBorelCandidate
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) {J : HopfIdeal k H}
    (hnormal : J.IsNormal) (hJ : Minimal (HopfIdeal.IsBorelCandidate k H) J) :
    J = solvableRadicalDefiningIdeal H :=
  le_antisymm (le_solvableRadicalDefiningIdeal_of_minimal_isBorelCandidate H hJ)
    (solvableRadicalDefiningIdeal_le H J
      (hJ.1.isSolvableRadicalCandidate_of_isNormal hnormal))

/-- **A smooth geometrically connected and geometrically solvable affine group is its own unique
maximal Borel candidate.**

The hypothesis says that the solvable radical is the whole group, the closed subgroup cut out by
the zero Hopf ideal. -/
theorem eq_bot_of_solvableRadicalDefiningIdeal_eq_bot_of_minimal_isBorelCandidate
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) {J : HopfIdeal k H}
    (hH : solvableRadicalDefiningIdeal H = ⊥)
    (hJ : Minimal (HopfIdeal.IsBorelCandidate k H) J) :
    J = ⊥ :=
  le_antisymm (hH ▸ le_solvableRadicalDefiningIdeal_of_minimal_isBorelCandidate H hJ) bot_le

end FiniteTypeCommHopfAlgCat

namespace HopfIdeal.IsBorelOverAlgClosed

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}

/-- Over an algebraically closed field, the solvable radical is contained in every Borel
subgroup. -/
theorem le_solvableRadicalDefiningIdeal (hI : IsBorelOverAlgClosed k H I) :
    I ≤ FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H :=
  FiniteTypeCommHopfAlgCat.le_solvableRadicalDefiningIdeal_of_minimal_isBorelCandidate H
    ((isBorelOverAlgClosed_iff k H I).mp hI).2

/-- Over an algebraically closed field, the unipotent radical is contained in every Borel
subgroup. -/
theorem le_unipotentRadicalDefiningIdeal (hI : IsBorelOverAlgClosed k H I) :
    I ≤ FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H :=
  FiniteTypeCommHopfAlgCat.le_unipotentRadicalDefiningIdeal_of_minimal_isBorelCandidate H
    ((isBorelOverAlgClosed_iff k H I).mp hI).2

/-- Over an algebraically closed field, a normal Borel subgroup is exactly the solvable
radical. -/
theorem eq_solvableRadicalDefiningIdeal_of_isNormal
    (hI : IsBorelOverAlgClosed k H I) (hnormal : I.IsNormal) :
    I = FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H :=
  FiniteTypeCommHopfAlgCat.eq_solvableRadicalDefiningIdeal_of_isNormal_of_minimal_isBorelCandidate
    H hnormal ((isBorelOverAlgClosed_iff k H I).mp hI).2

/-- Over an algebraically closed field, if the solvable radical is the whole group, every Borel
subgroup is the whole group. -/
theorem eq_bot_of_solvableRadicalDefiningIdeal_eq_bot
    (hI : IsBorelOverAlgClosed k H I)
    (hH : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H = ⊥) :
    I = ⊥ :=
  FiniteTypeCommHopfAlgCat.eq_bot_of_solvableRadicalDefiningIdeal_eq_bot_of_minimal_isBorelCandidate
    H hH ((isBorelOverAlgClosed_iff k H I).mp hI).2

end HopfIdeal.IsBorelOverAlgClosed

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **The radical is the greatest smooth connected subgroup contained in every Borel subgroup.**
Over an algebraically closed field, a smooth connected closed subgroup lying in every Borel
subgroup of a reduced group lies in the solvable radical. -/
theorem solvableRadicalDefiningIdeal_le_of_forall_isBorelOverAlgClosed
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced H] {I : HopfIdeal k H}
    [IsReduced (quotient H I)]
    (hconn : geometricallyConnectedCommHopfAlgProperty k (quotient H I).obj)
    (hI : ∀ B : HopfIdeal k H, HopfIdeal.IsBorelOverAlgClosed k H B → B ≤ I) :
    solvableRadicalDefiningIdeal H ≤ I := by
  -- Let `N` be the closure of the group `Γ` of rational points lying in every Borel subgroup.
  let Γ : Subgroup (WithConv (H →ₐ[k] k)) :=
    ⨅ (B : HopfIdeal k H) (_ : HopfIdeal.IsBorelOverAlgClosed k H B),
      CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k)
  let N := HopfIdeal.vanishingIdeal Γ
  have hN : IsReduced (quotient H N) := HopfIdeal.isReduced_quotient_vanishingIdeal Γ
  have hΓ : Γ.Normal := ⟨fun x hx g ↦ by
    simp only [Γ, Subgroup.mem_iInf] at hx ⊢
    intro B hB
    have h := (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff (B.conjugate g⁻¹) g x).mpr
      (hx _ (hB.conjugate g⁻¹))
    rwa [HopfIdeal.conjugate_conjugate_inv] at h⟩
  have hnormal : N.IsNormal := HopfIdeal.isNormal_of_forall_le_conjugate N fun g ↦
    (HopfIdeal.conjugate_vanishingIdeal_eq_self_of_mem_normalizer
      (Γ.normalizer_eq_top ▸ Subgroup.mem_top g)).ge
  obtain ⟨B, hBmin⟩ := HopfIdeal.exists_minimal_isBorelCandidate H
  have hB := (HopfIdeal.isBorelOverAlgClosed_iff k H B).mpr ⟨inferInstance, hBmin⟩
  have hBN : B ≤ N := (HopfIdeal.le_vanishingIdeal_iff _ _).mpr (iInf₂_le B hB)
  have hNI : N ≤ I := HopfIdeal.le_of_quotientPointsSubgroup_le (H := H.obj) (K := k)
    ((le_iInf₂ fun B hB ↦ CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj (hI B hB) _).trans
      (HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal Γ))
  -- The identity component of `N` is smooth, connected, normal and, inside a Borel, solvable.
  have : Algebra.Smooth k (quotient H N) := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _)
  refine (solvableRadicalDefiningIdeal_le H N.identityComponent
    (HopfIdeal.IsSolvableRadicalCandidate.mk hnormal.identityComponent
      N.geometricallyConnected_identityComponent N.smooth_identityComponent ?_)).trans
    (HopfIdeal.identityComponent_le_of_le hNI hconn)
  exact geometricallySolvablePointsCommHopfAlgProperty_of_surjective k
    (CommHopfAlgCat.quotientMapOfLe H.obj (hBN.trans N.le_identityComponent))
    (CommHopfAlgCat.quotientMapOfLe_surjective _ _)
    hBmin.1.geometricallySolvable

end FiniteTypeCommHopfAlgCat

namespace HopfIdeal

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}

/-- Over an algebraically closed field, if the solvable radical is the whole group, the whole group
is its unique Borel subgroup. The whole group is cut out by the zero Hopf ideal. -/
theorem isBorelOverAlgClosed_iff_eq_bot_of_solvableRadicalDefiningIdeal_eq_bot
    (hH : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H = ⊥) :
    IsBorelOverAlgClosed k H I ↔ IsAlgClosed k ∧ I = ⊥ := by
  refine ⟨fun hI ↦ ⟨((isBorelOverAlgClosed_iff k H I).mp hI).1,
    hI.eq_bot_of_solvableRadicalDefiningIdeal_eq_bot hH⟩, ?_⟩
  rintro ⟨hk, rfl⟩
  have hbot := FiniteTypeCommHopfAlgCat.isSolvableRadicalCandidate_solvableRadicalDefiningIdeal H
  rw [hH] at hbot
  exact (isBorelOverAlgClosed_iff k H ⊥).mpr ⟨hk, hbot.isBorelCandidate, fun _ _ _ ↦ bot_le⟩

end HopfIdeal

namespace HopfIdeal.IsBorel

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
variable {I : HopfIdeal k H}

/-- Over an arbitrary field, the base change of a Borel subgroup contains the geometric solvable
radical. -/
theorem baseChangeHopfIdeal_le_solvableRadicalDefiningIdeal (hI : IsBorel k H I) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) I ≤
      FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k)
          ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩) :=
  IsBorelOverAlgClosed.le_solvableRadicalDefiningIdeal
    ((isBorel_iff_isBorelOverAlgClosed_baseChange k H I).mp hI)

/-- Over an arbitrary field, the base change of a Borel subgroup contains the geometric unipotent
radical. -/
theorem baseChangeHopfIdeal_le_unipotentRadicalDefiningIdeal (hI : IsBorel k H I) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) I ≤
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k)
          ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩) :=
  IsBorelOverAlgClosed.le_unipotentRadicalDefiningIdeal
    ((isBorel_iff_isBorelOverAlgClosed_baseChange k H I).mp hI)

/-- **Over an arbitrary field, the solvable radical is contained in every Borel subgroup.**

The containment is checked after base change to an algebraic closure, where it is the geometric
statement, and descends because the base change of a Hopf ideal is faithfully flat. -/
theorem le_solvableRadicalDefiningIdeal (hI : IsBorel k H I) :
    I ≤ FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal
      ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ := by
  apply (CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat
    (K := AlgebraicClosure k) I _).mp
  exact hI.baseChangeHopfIdeal_le_solvableRadicalDefiningIdeal.trans
    (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_baseChange_le _)

/-- Over an arbitrary field, the unipotent radical is contained in every Borel subgroup, since it
is contained in the solvable radical. -/
theorem le_unipotentRadicalDefiningIdeal (hI : IsBorel k H I) :
    I ≤ FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ :=
  hI.le_solvableRadicalDefiningIdeal.trans
    (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le_unipotentRadicalDefiningIdeal _)

/-- Over an arbitrary field, a normal Borel subgroup is exactly the solvable radical. -/
theorem eq_solvableRadicalDefiningIdeal_of_isNormal
    (hI : IsBorel k H I) (hnormal : I.IsNormal) :
    I = FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal
      ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ :=
  le_antisymm hI.le_solvableRadicalDefiningIdeal
    (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le
      ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ I
      (hI.isBorelCandidate.isSolvableRadicalCandidate_of_isNormal hnormal))

/-- Over an arbitrary field, if the solvable radical is the whole group, every Borel subgroup is
the whole group. -/
theorem eq_bot_of_solvableRadicalDefiningIdeal_eq_bot
    (hI : IsBorel k H I)
    (hH : FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal
      ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ = ⊥) :
    I = ⊥ :=
  le_antisymm (hH ▸ hI.le_solvableRadicalDefiningIdeal) bot_le

end HopfIdeal.IsBorel

variable {k : Type u} [Field k]

/-- **A smooth geometrically connected affine group with a trivial geometric Borel subgroup is
semisimple.**

The Borel subgroup is taken on the geometric fibre, and triviality means that its defining Hopf
ideal is the augmentation ideal. The geometric solvable radical is then contained in the identity
subgroup, hence equal to it. -/
theorem semisimpleCommHopfAlgProperty_of_isBorelOverAlgClosed_eq_augmentation
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hsmooth : Algebra.Smooth k H)
    (hconnected : geometricallyConnectedCommHopfAlgProperty k H.obj)
    {J : HopfIdeal (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)}
    (hJ : HopfIdeal.IsBorelOverAlgClosed (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) J)
    (hJtrivial : J = HopfIdeal.augmentation (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)) :
    semisimpleCommHopfAlgProperty k H := by
  rw [semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_baseChange_eq_augmentation]
  refine ⟨hsmooth, hconnected, le_antisymm (HopfIdeal.le_augmentation _ _ _) ?_⟩
  exact hJtrivial ▸ hJ.le_solvableRadicalDefiningIdeal

end

end TauCeti
