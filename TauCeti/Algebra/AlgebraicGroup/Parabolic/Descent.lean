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
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.Parabolic.FieldExtension
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Representatives

/-!
# Rational parabolic subgroups in Galois-stable conjugacy classes

Let `G` be a smooth connected affine group over a field `k`, and let `L` be an algebraically closed
extension of `k` such that `k` is the fixed field of `Aut(L/k)`. This holds for every
algebraically closed extension of a perfect field (`TauCeti.IsAlgClosed.isGaloisGroup`), in
particular for an algebraic closure. The automorphisms of `L` over `k` act on the conjugacy classes
of parabolic subgroups of `G_L` under `G(L)`. This file compares the classes that they fix with the
parabolic subgroups of `G` over `k`.

Assume that `G` has a Borel subgroup `B` over `k`; for reductive `G` this means that `G` is
quasi-split. Then every Galois-stable class contains a parabolic subgroup that is defined over `k`,
and it contains exactly one that in addition contains `B`. For the proof, let `Q` be the unique
member of the class that contains `B_L`. For `σ ∈ Aut(L/k)` the subgroup `σ(Q)` contains
`σ(B_L) = B_L`, and it is in the class because the class is Galois-stable. So `σ(Q) = Q`, and `Q`
descends to `k`.

The assumption on `G` is necessary: all Borel subgroups of `G_L` are conjugate, so their class is
Galois-stable, and a member of it that is defined over `k` is a Borel subgroup of `G`. For example,
over a field of characteristic zero the unit group of a quaternion division algebra is an inner form
of `GL₂` without a Borel subgroup over the base field (`TauCeti.UnitGroup.not_isBorel_quaternion`).

Now let `G'` be another affine group over `k` and let `ψ : G_L ≃ G'_L` be an inner twist. If `P` is
a parabolic subgroup of `G'` over `k`, then the class of `ψ⁻¹(P_L)` is Galois-stable. So `P`
corresponds to exactly one parabolic subgroup of `G` over `k` that contains `B`. Two parabolic
subgroups `P₁` and `P₂` of `G'` over `k` correspond to the same subgroup of `G` if and only if they
are conjugate under `G'(L)`
(`TauCeti.HopfIdeal.exists_conjugate_comapOfSurjective_inv_eq_iff_of_conjugate_eq`).

Hopf ideals reverse inclusion: `Q ≤ B` means that the subgroup cut out by `Q` contains the one cut
out by `B`.

## Main definitions

* `TauCeti.HopfIdeal.IsBorelOver.galoisStableParabolicConjugacyClassEquiv`: the parabolic
  subgroups of `G` over `k` that contain `B` correspond to the Galois-stable conjugacy classes of
  parabolic subgroups of `G_L`.

## Main results

* `TauCeti.HopfIdeal.IsParabolicOver.existsUnique_le_and_exists_conjugate_eq_baseChangeHopfIdeal`:
  a Galois-stable conjugacy class of parabolic subgroups contains exactly one parabolic subgroup
  that is defined over `k` and contains `B`.
* `TauCeti.HopfIdeal.IsParabolicOver.existsUnique_le_and_exists_conjugate_comapOfSurjective_inv_eq`:
  the parabolic subgroup of `G` containing `B` that corresponds to a parabolic subgroup of an inner
  form.

## References

* A. Borel, J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §6.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16 and Corollary 17.49.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.Smooth k H]
  {B Q : HopfIdeal k H} {C P : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)} [IsAlgClosed L]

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
    (fun _ ↦ hB'.conjugate_eq_self_iff_of_smooth_of_connectedSpace.mp)
    (isBorelOver_iff_isBorelOverAlgClosed.mp hC) hPC

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- **Descent of closed subgroups containing a Borel subgroup.** Let `B` be a Borel subgroup of `G`
over `k`, and let `P` be a closed subgroup of `G_L` that contains a Borel subgroup. If the conjugacy
class of `P` is Galois-stable, then it contains exactly one subgroup that is defined over `k` and
contains `B`. The subgroup `P` need not be smooth. -/
theorem IsBorelOver.existsUnique_le_and_exists_conjugate_eq_baseChangeHopfIdeal
    (hB : IsBorelOver k H B)
    (hC : IsBorelOver L (CommHopfAlgCat.baseChange (K := L) H) C) (hPC : P ≤ C)
    (hP : P.HasGaloisStableConjugacyClass) :
    ∃! Q : HopfIdeal k H, Q ≤ B ∧
      ∃ g : WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L),
        P.conjugate g = CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q := by
  obtain ⟨Q, ⟨hQB, g, rfl⟩, huniq⟩ := hB.existsUnique_le_baseChangeHopfIdeal hC hPC
  -- `σ(Q)` contains `σ(B_L) = B_L` and is conjugate to `P`, so it is equal to `Q`.
  have hσ : ∀ σ : L ≃ₐ[k] L,
      CommHopfAlgCat.mapScalarsHopfIdeal (σ : L →ₐ[k] L) (P.conjugate g) = P.conjugate g := by
    intro σ
    refine huniq _ ⟨?_, ?_⟩
    · simpa only [CommHopfAlgCat.mapScalarsHopfIdeal_baseChangeHopfIdeal] using
        CommHopfAlgCat.mapScalarsHopfIdeal_mono (σ : L →ₐ[k] L) hQB
    · exact mem_orbit_iff_exists_conjugate_eq.mp
        (hasGaloisStableConjugacyClass_iff_forall_mem_orbit.mp hP σ _
          (mem_orbit_iff_exists_conjugate_eq.mpr ⟨g, rfl⟩))
  obtain ⟨Q, hQ, -⟩ := (CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff _).mpr hσ
  rw [← hQ] at hQB
  refine ⟨Q, ⟨(CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat Q B).mp hQB, g,
    hQ.symm⟩, ?_⟩
  rintro Q' ⟨hQ'B, g', hg'⟩
  refine CommHopfAlgCat.baseChangeHopfIdeal_injective (K := L) ?_
  rw [hQ]
  exact huniq _ ⟨CommHopfAlgCat.baseChangeHopfIdeal_mono hQ'B, g', hg'⟩

/-- **Descent of parabolic subgroups.** Let `B` be a Borel subgroup of `G` over `k`. If the
conjugacy class of a parabolic subgroup `P` of `G_L` is Galois-stable, then it contains exactly one
subgroup that is the base change of a parabolic subgroup of `G` over `k` containing `B`. -/
theorem IsParabolicOver.existsUnique_le_and_exists_conjugate_eq_baseChangeHopfIdeal
    (hP : IsParabolicOver L (CommHopfAlgCat.baseChange (K := L) H) P)
    (hP' : P.HasGaloisStableConjugacyClass) (hB : IsBorelOver k H B) :
    ∃! Q : HopfIdeal k H, (IsParabolicOver k H Q ∧ Q ≤ B) ∧
      ∃ g : WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L),
        P.conjugate g = CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q := by
  obtain ⟨C, hC, hPC⟩ :=
    (isParabolicOver_iff_isParabolicOverAlgClosed.mp hP).exists_le_isBorelOverAlgClosed
  obtain ⟨Q, ⟨hQB, g, hg⟩, huniq⟩ := hB.existsUnique_le_and_exists_conjugate_eq_baseChangeHopfIdeal
    (isBorelOver_iff_isBorelOverAlgClosed.mpr hC) hPC hP'
  have hQ := (hB.isParabolicOver.isParabolicOver_baseChangeHopfIdeal_iff hQB).mp
    (hg ▸ hP.conjugate g)
  exact ⟨Q, ⟨⟨hQ, hQB⟩, g, hg⟩, fun Q' h ↦ huniq Q' ⟨h.1.2, h.2⟩⟩

variable (L) in
/-- **Rational parabolic subgroups and Galois-stable conjugacy classes.** Let `B` be a Borel
subgroup of `G` over `k`. Sending a parabolic subgroup `Q` of `G` over `k` that contains `B` to the
conjugacy class of `Q_L` is a bijection onto the Galois-stable conjugacy classes of parabolic
subgroups of `G_L`. -/
noncomputable def IsBorelOver.galoisStableParabolicConjugacyClassEquiv (hB : IsBorelOver k H B) :
    {Q : HopfIdeal k H // IsParabolicOver k H Q ∧ Q ≤ B} ≃
      {O : MulAction.orbitRel.Quotient (WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L))
          (HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)) //
        ∀ I ∈ O.orbit, IsParabolicOver L (CommHopfAlgCat.baseChange (K := L) H) I ∧
          I.HasGaloisStableConjugacyClass} :=
  MulAction.equivSubtypeOrbitRelQuotient
    (f := fun Q ↦ CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q.val)
    (fun Q I hI ↦ by
      obtain ⟨g, rfl⟩ := mem_orbit_iff_exists_conjugate_eq.mp hI
      exact ⟨(Q.property.1.baseChange L).conjugate g,
        (hasGaloisStableConjugacyClass_baseChangeHopfIdeal Q.val).conjugate g⟩)
    fun I ⟨hI, hI'⟩ ↦ by
      obtain ⟨Q, ⟨hQ, hg⟩, huniq⟩ :=
        hI.existsUnique_le_and_exists_conjugate_eq_baseChangeHopfIdeal hI' hB
      exact ⟨⟨Q, hQ⟩, mem_orbit_iff_exists_conjugate_eq.mpr hg, fun Q' hQ' ↦
        Subtype.ext (huniq _ ⟨Q'.property, mem_orbit_iff_exists_conjugate_eq.mp hQ'⟩)⟩

/-- The class attached to a parabolic subgroup `Q` of `G` containing `B` is the conjugacy class of
`Q_L`. -/
@[simp]
theorem IsBorelOver.coe_galoisStableParabolicConjugacyClassEquiv_apply (hB : IsBorelOver k H B)
    (Q : {Q : HopfIdeal k H // IsParabolicOver k H Q ∧ Q ≤ B}) :
    (hB.galoisStableParabolicConjugacyClassEquiv L Q : MulAction.orbitRel.Quotient
        (WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L))
        (HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H))) =
      Quotient.mk'' (CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q.val) := by
  unfold galoisStableParabolicConjugacyClassEquiv
  exact MulAction.coe_equivSubtypeOrbitRelQuotient_apply _ _ _

/-- The parabolic subgroup attached to the conjugacy class of `Q_L`, for a parabolic subgroup `Q` of
`G` containing `B`, is `Q`. -/
@[simp]
theorem IsBorelOver.galoisStableParabolicConjugacyClassEquiv_symm_apply_mk (hB : IsBorelOver k H B)
    (Q : {Q : HopfIdeal k H // IsParabolicOver k H Q ∧ Q ≤ B})
    (h : ∀ I ∈ MulAction.orbitRel.Quotient.orbit
        (G := WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L))
        (Quotient.mk'' (CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q.val)),
      IsParabolicOver L (CommHopfAlgCat.baseChange (K := L) H) I ∧
        I.HasGaloisStableConjugacyClass) :
    (hB.galoisStableParabolicConjugacyClassEquiv L).symm
      ⟨Quotient.mk'' (CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q.val), h⟩ = Q :=
  (Equiv.symm_apply_eq _).mpr
    (Subtype.ext (hB.coe_galoisStableParabolicConjugacyClassEquiv_apply Q).symm)

/-- The parabolic subgroup attached to a Galois-stable conjugacy class `O` is the unique closed
subgroup of `G` over `k` that contains `B` and whose base change to `L` is in `O`. -/
theorem IsBorelOver.coe_galoisStableParabolicConjugacyClassEquiv_symm_apply_eq_iff
    (hB : IsBorelOver k H B)
    (O : {O : MulAction.orbitRel.Quotient
          (WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L))
          (HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)) //
        ∀ I ∈ O.orbit, IsParabolicOver L (CommHopfAlgCat.baseChange (K := L) H) I ∧
          I.HasGaloisStableConjugacyClass}) :
    ((hB.galoisStableParabolicConjugacyClassEquiv L).symm O).val = Q ↔
      Q ≤ B ∧ CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q ∈ O.val.orbit := by
  have h {Q'} : (hB.galoisStableParabolicConjugacyClassEquiv L).symm O = Q' ↔
      CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q'.val ∈ O.val.orbit := by
    unfold galoisStableParabolicConjugacyClassEquiv
    exact MulAction.equivSubtypeOrbitRelQuotient_symm_apply_eq_iff _ _
  constructor
  · rintro rfl
    exact ⟨((hB.galoisStableParabolicConjugacyClassEquiv L).symm O).property.2, h.mp rfl⟩
  · rintro ⟨hQB, hQO⟩
    have hQ := (hB.isParabolicOver.isParabolicOver_baseChangeHopfIdeal_iff hQB).mp
      (O.property _ hQO).1
    exact congrArg Subtype.val ((h (Q' := ⟨Q, hQ, hQB⟩)).mpr hQO)

/-- **Parabolic subgroups of an inner form.** Let `B` be a Borel subgroup of `G` over `k`, let
`ψ : G_L ≃ G'_L` be an inner twist and let `P` be a parabolic subgroup of `G'` over `k`. There is
exactly one parabolic subgroup `Q` of `G` over `k` that contains `B` and for which `Q_L` is
conjugate to `ψ⁻¹(P_L)`. In coordinates, `ψ` is the isomorphism `e`. -/
theorem IsParabolicOver.existsUnique_le_and_exists_conjugate_comapOfSurjective_inv_eq
    {H' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
    {e : CommHopfAlgCat.baseChange (K := L) H' ≅ CommHopfAlgCat.baseChange (K := L) H}
    {P : HopfIdeal k H'} (hP : IsParabolicOver k H' P) (he : GaloisPoints.IsInnerTwist e)
    (hB : IsBorelOver k H B) :
    ∃! Q : HopfIdeal k H, (IsParabolicOver k H Q ∧ Q ≤ B) ∧
      ∃ g : WithConv (CommHopfAlgCat.baseChange (K := L) H →ₐ[L] L),
        ((CommHopfAlgCat.baseChangeHopfIdeal (K := L) P).comapOfSurjective e.inv.hom
          (ConcreteCategory.bijective_of_isIso e.inv).2).conjugate g =
            CommHopfAlgCat.baseChangeHopfIdeal (K := L) Q :=
  ((hP.baseChange L).comapOfIso e.symm).existsUnique_le_and_exists_conjugate_eq_baseChangeHopfIdeal
    ((he.hasGaloisStableConjugacyClass_comapOfSurjective_inv_iff _).mpr
      (hasGaloisStableConjugacyClass_baseChangeHopfIdeal P)) hB

end Descent

end TauCeti.HopfIdeal
