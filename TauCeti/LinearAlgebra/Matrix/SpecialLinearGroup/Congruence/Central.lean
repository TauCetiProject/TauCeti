/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Kernel
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Basic
public import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Transition
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Centrality and prime-order characters of the congruence kernel of SL₂

Let `A` be a commutative ring with finite quotients and `Γ = SL₂(A)`. Let `C` be the kernel
of the map from the profinite completion of `Γ` to its congruence completion. Write `Γ(I)` for
the principal congruence subgroup at level `I`, and `Eˢ(I)` for the normal closure in `Γ` of the
upper transvections of level `I`.

The images of `C` and `Γ(I)` coincide in any finite quotient killing `Eˢ(I)` for a nonzero
ideal `I`. If `A` is infinite, it is a domain, and
`FiniteIndexNormalSubgroup.map_congruenceKernel_coordinateHom` identifies the image of `C`
with the intersection of the images of all nonzero levels. Serre's transition formula
`Ideal.serreElementarySubgroup_sup_ker_map_quotientMk` shows that these images stabilize.
If `A` is finite, descent to the zero ideal gives `Γ(I) = Eˢ(I)`.

Every finite quotient kills some `Eˢ(I)` of nonzero level in characteristic zero
by `Subgroup.exists_serreElementarySubgroup_le`, or given a unit of infinite order by
`Subgroup.exists_serreElementarySubgroup_le_of_not_isOfFinOrder`. Thus the commutator bound
`⁅Γ, Γ(I)⁆ ≤ Eˢ(I)` at every nonzero level implies centrality of `C`. For localizations of `ℤ`, see
`Ideal.commutator_top_ker_map_quotientMk_le_serreElementarySubgroup_of_isLocalization_int`.

In characteristic zero, suppose the natural number `p` is invertible in `A` and the image of
`C` in every finite quotient is solvable, as happens when `C` is central. We test the
congruence subgroup property by prime-order characters at levels prime to `p`.
`Subgroup.exists_serreElementarySubgroup_le_of_isUnit_natCast` obtains these levels from
`Subgroup.exists_normalClosure_transvection_span_le_of_isUnit_natCast`. A nontrivial
solvable image of `C` yields a character by `Group.IsSolvable.exists_normal_index_prime`.
Conversely, `Ideal.ker_map_quotientMk_le_serreElementarySubgroup_sup` forces these characters
to vanish when every finite-index subgroup contains a principal subgroup of the prescribed kind.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour SL₂*, Ann. of Math. (2) 92 (1970),
  489–527, §2, in particular Propositions 4 and 5.
-/

public section

namespace TauCeti.SpecialLinearGroup

open scoped commutatorElement
open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup ProfiniteCompletion

variable {A : Type*} [CommRing A] [Ring.HasFiniteQuotients A]

/-- In any finite quotient of `SL₂(A)` killing Serre's elementary subgroup at a nonzero level,
the image of that principal congruence subgroup is exactly the image of the congruence kernel. -/
theorem _root_.Ne.map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le
    {H : FiniteIndexNormalSubgroup (SpecialLinearGroup (Fin 2) A)}
    {I : Ideal A} (hI : I ≠ ⊥) (hH : I.serreElementarySubgroup ≤ H.toSubgroup) :
    (congruenceKernel (Fin 2) A).map (coordinateHom _ H) =
      (map (Ideal.Quotient.mk I)).ker.map (QuotientGroup.mk' H.toSubgroup) := by
  have hker : congruenceKernel (Fin 2) A ≤
      (coordinateHom _ (principalCongruenceSubgroup (Fin 2) A hI)).ker :=
    fun _ hx ↦ MonoidHom.mem_ker.mpr (mem_congruenceKernel_iff.mp hx I hI)
  refine le_antisymm ((Subgroup.map_mono hker).trans ?_) ?_
  · rw [FiniteIndexNormalSubgroup.map_ker_coordinateHom, toSubgroup_principalCongruenceSubgroup]
  have hbot : I.serreElementarySubgroup.map (QuotientGroup.mk' H.toSubgroup) = ⊥ := by
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rcases finite_or_infinite A with hfin | hinf
  · have hle := Ideal.ker_map_quotientMk_le_serreElementarySubgroup_sup (I := I)
      (hasStableRangeLE_one_of_finite_maximalSpectrum (A ⧸ (⊥ : Ideal A)))
    rw [ker_map_quotientMk_bot, sup_bot_eq] at hle
    exact (Subgroup.map_mono hle).trans (hbot.le.trans bot_le)
  have := Ring.HasFiniteQuotients.isDomain_of_infinite A
  rw [H.map_congruenceKernel_coordinateHom]
  refine le_iInf₂ fun J hJ ↦ ?_
  rw [← Ideal.serreElementarySubgroup_sup_ker_map_quotientMk (mul_ne_zero hI hJ)
    Ideal.mul_le_left, Subgroup.map_sup, hbot, bot_sup_eq]
  exact Subgroup.map_mono (ker_map_quotientMk_mono Ideal.mul_le_right)

/-- **Centrality of the congruence kernel** for `SL₂` over a ring with finite quotients.
Suppose every finite quotient kills Serre's elementary subgroup at some nonzero level and
the principal subgroup at each nonzero level is central modulo its elementary subgroup.
Then the congruence kernel is central in the profinite completion. -/
theorem congruenceKernel_le_center_of_commutator_le_serreElementarySubgroup
    (hlevel : ∀ H : FiniteIndexNormalSubgroup (SpecialLinearGroup (Fin 2) A),
      ∃ I : Ideal A, I ≠ ⊥ ∧ I.serreElementarySubgroup ≤ H.toSubgroup)
    (h : ∀ I : Ideal A, I ≠ ⊥ → ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (map (Ideal.Quotient.mk I)).ker⁆ ≤ I.serreElementarySubgroup) :
    congruenceKernel (Fin 2) A ≤ Subgroup.center _ := by
  refine le_center_iff_map_coordinateHom.2 fun H ↦ ?_
  obtain ⟨I, hI, hH⟩ := hlevel H
  rw [hI.map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le hH,
    Subgroup.map_mk'_le_center_iff]
  exact (h I hI).trans hH

/-- Suppose a finite quotient kills Serre's elementary subgroup at a nonzero level `I`.
If the image of the congruence kernel is nontrivial and solvable (in particular, if it is
nontrivial and central), then the principal subgroup of level `I` has a surjective prime-order
character killing that elementary subgroup. -/
theorem _root_.Ne.exists_surjective_character_of_map_congruenceKernel_ne_bot
    {H : FiniteIndexNormalSubgroup (SpecialLinearGroup (Fin 2) A)}
    [Group.IsSolvable ((congruenceKernel (Fin 2) A).map (coordinateHom _ H))]
    {I : Ideal A} (hI : I ≠ ⊥) (hH : I.serreElementarySubgroup ≤ H.toSubgroup)
    (hne : (congruenceKernel (Fin 2) A).map (coordinateHom _ H) ≠ ⊥) :
    ∃ q : ℕ, q.Prime ∧ ∃ χ : (map (n := Fin 2) (Ideal.Quotient.mk I)).ker →*
      Multiplicative (ZMod q), Function.Surjective χ ∧
        I.serreElementarySubgroup.subgroupOf _ ≤ χ.ker := by
  let Γ := (map (n := Fin 2) (Ideal.Quotient.mk I)).ker
  let f := (QuotientGroup.mk' H.toSubgroup).domRestrict Γ
  have hf : f.range = (congruenceKernel (Fin 2) A).map (coordinateHom _ H) := by
    rw [hI.map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le hH]
    exact MonoidHom.domRestrict_range _ _
  have : Group.IsSolvable f.range := by rw [hf]; infer_instance
  have : Nontrivial f.range := (Subgroup.nontrivial_iff_ne_bot _).2 (by rwa [hf])
  obtain ⟨N, hN, hq⟩ := Group.IsSolvable.exists_normal_index_prime f.range
  have : Fact N.index.Prime := ⟨hq⟩
  let e : (f.range ⧸ N) ≃* Multiplicative (ZMod N.index) :=
    mulEquivOfPrimeCardEq N.index_eq_card.symm (by simp)
  let ψ := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hψ : Function.Surjective ψ := e.surjective.comp (QuotientGroup.mk'_surjective N)
  refine ⟨_, hq, ψ.comp f.rangeRestrict, hψ.comp f.rangeRestrict_surjective, fun g hg ↦ ?_⟩
  have hker : I.serreElementarySubgroup.subgroupOf Γ ≤ f.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.ker_domRestrict, QuotientGroup.ker_mk']
    exact Subgroup.subgroupOf_mono Γ hH
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (hker hg), map_one]

/-- **Prime character criterion for the congruence subgroup property of SL₂.**
Suppose `A` has characteristic zero and finite quotients, the natural number `p` is a unit in
`A`, and the congruence kernel has solvable image in every finite quotient of `SL₂(A)`.
Every finite-index subgroup contains a principal subgroup of positive integer level prime to
`p` exactly when every prime-order character of such a principal subgroup killing Serre's
elementary subgroup at the same level is trivial.
The coefficient prime `q` may divide `p`, including `q = p` when `p` is prime. -/
theorem _root_.IsUnit.forall_finiteIndex_exists_ker_map_le_iff_forall_character_eq_one [CharZero A]
    {p : ℕ} (hu : IsUnit (p : A))
    (hsolv : ∀ H : FiniteIndexNormalSubgroup (SpecialLinearGroup (Fin 2) A),
      Group.IsSolvable ((congruenceKernel (Fin 2) A).map (coordinateHom _ H))) :
    (∀ H : Subgroup (SpecialLinearGroup (Fin 2) A), H.FiniteIndex →
      ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧ (map (Ideal.Quotient.mk (Ideal.span {(m : A)}))).ker ≤ H) ↔
    ∀ m : ℕ, 0 < m → m.Coprime p → ∀ q : ℕ, q.Prime →
      ∀ χ : (map (n := Fin 2) (Ideal.Quotient.mk (Ideal.span {(m : A)}))).ker →*
        Multiplicative (ZMod q),
        (Ideal.span {(m : A)}).serreElementarySubgroup.subgroupOf _ ≤ χ.ker → χ = 1 := by
  have := Ring.HasFiniteQuotients.isDomain_of_infinite A
  have hlevel (m : ℕ) (hm : 0 < m) : Ideal.span {(m : A)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hm.ne'
  constructor
  · -- The character kernel contains both a principal level and Eˢ(m), hence all of Γ(m).
    intro h m hm _ q hq χ hχ
    have : Fact q.Prime := ⟨hq⟩
    have := Ring.HasFiniteQuotients.finiteQuotient (hlevel m hm)
    let Γ := (map (n := Fin 2) (Ideal.Quotient.mk (Ideal.span {(m : A)}))).ker
    have hker : (χ.ker.map Γ.subtype).subgroupOf Γ = χ.ker := by
      rw [← Subgroup.comap_subtype, Subgroup.comap_map_eq_self_of_injective Γ.subtype_injective]
    have : ((χ.ker.map Γ.subtype).subgroupOf Γ).FiniteIndex := by rw [hker]; infer_instance
    obtain ⟨n, hn, _, hsub⟩ := h _
      (Subgroup.finiteIndex_of_finiteIndex_subgroupOf (χ.ker.map Γ.subtype) Γ)
    have hE : (Ideal.span {(m : A)}).serreElementarySubgroup ≤ χ.ker.map Γ.subtype := by
      rw [← Subgroup.map_subgroupOf_eq_of_le (K := Γ) Ideal.serreElementarySubgroup_le_ker_map]
      exact Subgroup.map_mono hχ
    have := Ideal.krullDimLE_zero_quotient_of_ne_bot _ (hlevel n hn)
    have hΓ : Γ ≤ χ.ker.map Γ.subtype :=
      (Ideal.ker_map_quotientMk_le_serreElementarySubgroup_sup
        (hasStableRangeLE_one_of_krullDimLE_zero _)).trans (sup_le hE hsub)
    exact MonoidHom.ker_eq_top_iff.mp (hker.symm.trans (Subgroup.subgroupOf_eq_top.mpr hΓ))
  · -- In the quotient by the normal core, vanishing forces the principal level to die.
    intro h H _
    let K := FiniteIndexNormalSubgroup.ofSubgroup H.normalCore
    obtain ⟨m, hm, hmp, hK⟩ :=
      K.toSubgroup.exists_serreElementarySubgroup_le_of_isUnit_natCast hu
    refine ⟨m, hm, hmp, le_trans ?_ H.normalCore_le⟩
    suffices hbot : (congruenceKernel (Fin 2) A).map (coordinateHom _ K) = ⊥ by
      rw [(hlevel m hm).map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le hK,
        Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
      exact hbot
    by_contra hne
    have := hsolv K
    obtain ⟨q, hq, χ, hsurj, hχ⟩ :=
      (hlevel m hm).exists_surjective_character_of_map_congruenceKernel_ne_bot hK hne
    have : Fact q.Prime := ⟨hq⟩
    have hrange := χ.range_eq_top_of_surjective hsurj
    rw [h m hm hmp q hq χ hχ, MonoidHom.range_one] at hrange
    exact bot_ne_top hrange

end TauCeti.SpecialLinearGroup
