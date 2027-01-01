/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Borel.Normalizer
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.Parabolic.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange

/-!
# Rational parabolic subgroups in Galois-stable conjugacy classes

Let `G` be a connected affine group of finite type over a field `k`, and let `L` be an algebraically
closed extension of `k` such that `k` is the fixed field of `Aut(L/k)`. This holds for every
algebraically closed extension of a perfect field (`TauCeti.IsAlgClosed.isGaloisGroup`), in
particular for an algebraic closure. The automorphisms of `L` over `k` act on the conjugacy classes
of parabolic subgroups of `G_L` under `G(L)`. This file compares the classes that they fix with the
parabolic subgroups of `G` over `k`.

Assume that `G` has a Borel subgroup `B` over `k`; for reductive `G` this means that `G` is
quasi-split. Then every stable class contains a parabolic subgroup that is defined over `k`, and it
contains exactly one that in addition contains `B`. For the proof, let `Q` be the unique member of
the class that contains `B_L`. For `σ ∈ Aut(L/k)` the subgroup `σ(Q)` contains `σ(B_L) = B_L`, and
it is in the class because the class is stable. So `σ(Q) = Q`, and `Q` descends to `k`.

The assumption on `G` is necessary: all Borel subgroups of `G_L` are conjugate, so their class is
stable, and a member of it that is defined over `k` is a Borel subgroup of `G`. For example, over a
field of characteristic zero the unit group of a quaternion division algebra is an inner form of
`GL₂` without a Borel subgroup over the base field (`TauCeti.UnitGroup.not_isBorel_quaternion`).

Now let `G'` be another affine group over `k` and let `ψ : G_L ≃ G'_L` be an inner twist. If `P` is
a parabolic subgroup of `G'` over `k`, then the class of `ψ⁻¹(P_L)` is stable. So `P` corresponds to
exactly one parabolic subgroup of `G` over `k` that contains `B`. Two parabolic subgroups `P₁` and
`P₂` of `G'` over `k` correspond to the same subgroup of `G` if and only if they are conjugate under
`G'(L)`
(`TauCeti.CommHopfAlgCat.exists_conjugate_comapOfSurjective_inv_eq_iff_of_conjugate_eq`).

Hopf ideals reverse inclusion: `Q ≤ B` means that the subgroup cut out by `Q` contains the one cut
out by `B`.

## Main definitions

* `TauCeti.HopfIdeal.IsBorelOver.stableParabolicConjugacyClassEquiv`: the parabolic subgroups of `G`
  over `k` that contain `B` correspond to the stable conjugacy classes of parabolic subgroups of
  `G_L`.

## Main results

* `TauCeti.HopfIdeal.IsParabolicOver.existsUnique_conjugate_eq_baseChangeHopfIdeal`: a stable
  conjugacy class of parabolic subgroups contains exactly one parabolic subgroup that is defined
  over `k` and contains `B`.
* `TauCeti.HopfIdeal.IsParabolicOver.existsUnique_conjugate_comapOfSurjective_inv_eq`: the parabolic
  subgroup of `G` containing `B` that corresponds to a parabolic subgroup of an inner form.

## References

* A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §6.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16 and Corollary 17.49.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {B Q : HopfIdeal k H} {C P : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)}

/-- A closed subgroup of `G` that contains a Borel subgroup over `k` is parabolic exactly when its
base change to an extension field `L` is. -/
theorem IsBorelOver.isParabolicOver_baseChangeHopfIdeal_iff (hB : IsBorelOver k H B)
    (hQB : Q ≤ B) :
    IsParabolicOver L (CommHopfAlgCat.baseChange (K := L) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q) ↔ IsParabolicOver k H Q := by
  refine ⟨fun hQ ↦ hB.isParabolicOver.of_le hQB ?_, fun hQ ↦ hQ.baseChange L⟩
  exact (smoothCommHopfAlgProperty_iff _).mp ((smoothCommHopfAlgProperty_quotient_baseChange_iff
    (K := L) Q).mp ((smoothCommHopfAlgProperty_iff _).mpr hQ.smooth))

variable [IsAlgClosed L]

section Descent

variable [ConnectedSpace (PrimeSpectrum H)]

/-- Let `B` be a Borel subgroup of `G` over `k`. A closed subgroup of `G_L` that contains a Borel
subgroup is conjugate to exactly one closed subgroup containing `B_L`. -/
private theorem IsBorelOver.existsUnique_le_baseChangeHopfIdeal (hB : IsBorelOver k H B)
    (hC : IsBorelOver L (CommHopfAlgCat.baseChange (K := L) H) C) (hPC : P ≤ C) :
    ∃! Q : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H),
      Q ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := L) B ∧
        ∃ g : WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L), P.conjugate g = Q := by
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := L) H)) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange k L H).mp
      (.of_connectedSpace k H)
  have hB' := isBorelOver_iff_isBorelOverAlgClosed.mp (hB.baseChange L)
  exact hB'.existsUnique_le_and_exists_conjugate_eq
    (fun _ ↦ hB'.conjugate_eq_self_iff_of_connectedSpace.mp)
    (isBorelOver_iff_isBorelOverAlgClosed.mp hC) hPC

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- **Descent of closed subgroups containing a Borel subgroup.** Let `B` be a Borel subgroup of `G`
over `k`, and let `P` be a closed subgroup of `G_L` that contains a Borel subgroup. If the conjugacy
class of `P` is stable, then it contains exactly one subgroup that is defined over `k` and contains
`B`. The subgroup `P` need not be smooth. -/
theorem IsBorelOver.existsUnique_conjugate_eq_baseChangeHopfIdeal (hB : IsBorelOver k H B)
    (hC : IsBorelOver L (CommHopfAlgCat.baseChange (K := L) H) C) (hPC : P ≤ C)
    (hP : P.HasStableConjugacyClass) :
    ∃! Q : HopfIdeal k H, Q ≤ B ∧
      ∃ g : WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L),
        P.conjugate g = CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q := by
  obtain ⟨Q, ⟨hQB, g, rfl⟩, huniq⟩ := hB.existsUnique_le_baseChangeHopfIdeal hC hPC
  -- `σ(Q)` contains `σ(B_L) = B_L` and is conjugate to `P`, so it is equal to `Q`.
  have hσ : ∀ σ : L ≃ₐ[k] L,
      CommHopfAlgCat.mapBaseChangeHopfIdeal σ (P.conjugate g) = P.conjugate g := by
    intro σ
    refine huniq _ ⟨?_, ?_⟩
    · simpa only [CommHopfAlgCat.mapBaseChangeHopfIdeal_baseChangeHopfIdeal] using
        CommHopfAlgCat.mapBaseChangeHopfIdeal_mono σ hQB
    · exact MulAction.mem_orbit_iff.mp
        (hasStableConjugacyClass_iff_forall_mem_orbit.mp hP σ _ (MulAction.mem_orbit P g))
  obtain ⟨Q, hQ, -⟩ := (CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff _).mpr hσ
  rw [← hQ] at hQB
  refine ⟨Q, ⟨(CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat Q B).mp hQB, g,
    hQ.symm⟩, ?_⟩
  rintro Q' ⟨hQ'B, g', hg'⟩
  refine CommHopfAlgCat.baseChangeHopfIdeal_injective (K := L) ?_
  rw [hQ]
  exact huniq _ ⟨CommHopfAlgCat.baseChangeHopfIdeal_mono hQ'B, g', hg'⟩

/-- **Descent of parabolic subgroups.** Let `B` be a Borel subgroup of `G` over `k`. If the
conjugacy class of a parabolic subgroup `P` of `G_L` is stable, then it contains exactly one
subgroup that is the base change of a parabolic subgroup of `G` over `k` containing `B`. -/
theorem IsParabolicOver.existsUnique_conjugate_eq_baseChangeHopfIdeal
    (hP : IsParabolicOver L (CommHopfAlgCat.baseChange (K := L) H) P)
    (hP' : P.HasStableConjugacyClass) (hB : IsBorelOver k H B) :
    ∃! Q : HopfIdeal k H, (IsParabolicOver k H Q ∧ Q ≤ B) ∧
      ∃ g : WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L),
        P.conjugate g = CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q := by
  obtain ⟨C, hC, hPC⟩ :=
    (isParabolicOver_iff_isParabolicOverAlgClosed.mp hP).exists_le_isBorelOverAlgClosed
  obtain ⟨Q, ⟨hQB, g, hg⟩, huniq⟩ := hB.existsUnique_conjugate_eq_baseChangeHopfIdeal
    (isBorelOver_iff_isBorelOverAlgClosed.mpr hC) hPC hP'
  exact ⟨Q, ⟨⟨(hB.isParabolicOver_baseChangeHopfIdeal_iff hQB).mp (hg ▸ hP.conjugate g), hQB⟩, g,
    hg⟩, fun Q' h ↦ huniq Q' ⟨h.1.2, h.2⟩⟩

variable (L) in
/-- **Rational parabolic subgroups and stable conjugacy classes.** Let `B` be a Borel subgroup of
`G` over `k`. Sending a parabolic subgroup `Q` of `G` over `k` that contains `B` to the conjugacy
class of `Q_L` is a bijection onto the stable conjugacy classes of parabolic subgroups of `G_L`. -/
noncomputable def IsBorelOver.stableParabolicConjugacyClassEquiv (hB : IsBorelOver k H B) :
    {Q : HopfIdeal k H // IsParabolicOver k H Q ∧ Q ≤ B} ≃
      {O : MulAction.orbitRel.Quotient (WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L))
          (HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)) //
        ∀ I ∈ O.orbit, IsParabolicOver L (CommHopfAlgCat.baseChange (K := L) H) I ∧
          I.HasStableConjugacyClass} :=
  Equiv.ofBijective
    (fun Q ↦ ⟨Quotient.mk'' (CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q.val), by
      rintro _ ⟨g, rfl⟩
      exact ⟨(Q.property.1.baseChange L).conjugate g,
        (hasStableConjugacyClass_baseChangeHopfIdeal Q.val).conjugate g⟩⟩)
    ⟨fun Q Q' hQQ' ↦ by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp (Quotient.exact' (congrArg Subtype.val hQQ')))
      rw [smul_eq_conjugate] at hg
      exact Subtype.ext (((Q'.property.1.baseChange L).existsUnique_conjugate_eq_baseChangeHopfIdeal
        (hasStableConjugacyClass_baseChangeHopfIdeal Q'.val) hB).unique
          ⟨Q.property, g, hg⟩ ⟨Q'.property, 1, conjugate_one _⟩),
    fun ⟨O, hO⟩ ↦ by
      induction O using Quotient.inductionOn with | h I => ?_
      obtain ⟨hI, hI'⟩ := hO I (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
      obtain ⟨Q, ⟨hQ, g, hg⟩, -⟩ := hI.existsUnique_conjugate_eq_baseChangeHopfIdeal hI' hB
      exact ⟨⟨Q, hQ⟩, Subtype.ext (Quotient.sound' (MulAction.orbitRel_apply.mpr
        (MulAction.mem_orbit_iff.mpr ⟨g, hg⟩)))⟩⟩

/-- The class attached to a parabolic subgroup `Q` of `G` containing `B` is the conjugacy class of
`Q_L`. -/
@[simp]
theorem IsBorelOver.coe_stableParabolicConjugacyClassEquiv_apply (hB : IsBorelOver k H B)
    (Q : {Q : HopfIdeal k H // IsParabolicOver k H Q ∧ Q ≤ B}) :
    (hB.stableParabolicConjugacyClassEquiv L Q : MulAction.orbitRel.Quotient
        (WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L))
        (HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H))) =
      Quotient.mk'' (CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q.val) := by
  unfold stableParabolicConjugacyClassEquiv
  rfl

/-- The parabolic subgroup attached to a stable conjugacy class `O` is the unique closed subgroup of
`G` over `k` that contains `B` and whose base change to `L` is in `O`. -/
theorem IsBorelOver.coe_stableParabolicConjugacyClassEquiv_symm_apply_eq_iff
    (hB : IsBorelOver k H B)
    (O : {O : MulAction.orbitRel.Quotient
          (WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L))
          (HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)) //
        ∀ I ∈ O.orbit, IsParabolicOver L (CommHopfAlgCat.baseChange (K := L) H) I ∧
          I.HasStableConjugacyClass}) :
    ((hB.stableParabolicConjugacyClassEquiv L).symm O).val = Q ↔
      Q ≤ B ∧ CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q ∈ O.val.orbit := by
  constructor
  · rintro rfl
    exact ⟨((hB.stableParabolicConjugacyClassEquiv L).symm O).property.2,
      MulAction.orbitRel.Quotient.mem_orbit.mpr
        ((hB.coe_stableParabolicConjugacyClassEquiv_apply _).symm.trans
          (congrArg Subtype.val ((hB.stableParabolicConjugacyClassEquiv L).apply_symm_apply O)))⟩
  · rintro ⟨hQB, hQO⟩
    have hQ := (hB.isParabolicOver_baseChangeHopfIdeal_iff hQB).mp (O.property _ hQO).1
    have h : hB.stableParabolicConjugacyClassEquiv L ⟨Q, hQ, hQB⟩ = O :=
      Subtype.ext ((hB.coe_stableParabolicConjugacyClassEquiv_apply _).trans
        (MulAction.orbitRel.Quotient.mem_orbit.mp hQO))
    rw [← h, Equiv.symm_apply_apply]

/-- **Parabolic subgroups of an inner form.** Let `B` be a Borel subgroup of `G` over `k`, let
`ψ : G_L ≃ G'_L` be an inner twist and let `P` be a parabolic subgroup of `G'` over `k`. There is
exactly one parabolic subgroup `Q` of `G` over `k` that contains `B` and for which `Q_L` is
conjugate to `ψ⁻¹(P_L)`. In coordinates, `ψ` is the isomorphism `e`. -/
theorem IsParabolicOver.existsUnique_conjugate_comapOfSurjective_inv_eq
    {H' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
    {e : CommHopfAlgCat.baseChange (K := L) H' ≅ CommHopfAlgCat.baseChange (K := L) H}
    {P : HopfIdeal k H'} (hP : IsParabolicOver k H' P) (he : GaloisPoints.IsInnerTwist e)
    (hB : IsBorelOver k H B) :
    ∃! Q : HopfIdeal k H, (IsParabolicOver k H Q ∧ Q ≤ B) ∧
      ∃ g : WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L),
        ((CommHopfAlgCat.baseChangeHopfIdeal (K := L) P).comapOfSurjective e.inv.hom
          (ConcreteCategory.bijective_of_isIso e.inv).2).conjugate g =
            CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q :=
  ((hP.baseChange L).comapOfIso e.symm).existsUnique_conjugate_eq_baseChangeHopfIdeal
    ((he.hasStableConjugacyClass_comapOfSurjective_inv_iff _).mpr
      (hasStableConjugacyClass_baseChangeHopfIdeal P)) hB

end Descent

end TauCeti.HopfIdeal
