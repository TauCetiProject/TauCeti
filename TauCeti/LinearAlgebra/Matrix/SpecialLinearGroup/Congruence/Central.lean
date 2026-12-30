/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Kernel
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Basic
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Index.Prime.Quotient
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Transition
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Centrality and prime-order characters of the congruence kernel of SL₂

Let `A` be a domain with finite quotients and `Γ = SL₂(A)`. Let `C` be the kernel of the map
from the profinite completion of `Γ` to its congruence completion. Write `Γ(I)` for the
principal congruence subgroup at level `I`, and
`Eˢ(I)` for the normal closure in `Γ` of the upper transvections of level `I`.

In a finite quotient killing `Eˢ(I)` for a nonzero ideal `I`, the image of `C` equals that of
`Γ(I)`. Indeed, `FiniteIndexNormalSubgroup.map_congruenceKernel_coordinateHom` identifies the
image with the intersection of the images of all nonzero levels. Serre's transition formula
`Ideal.serreElementarySubgroup_sup_ker_map_quotientMk` shows that these images stabilize.

Given a unit of infinite order, `Subgroup.exists_serreElementarySubgroup_le_of_not_isOfFinOrder`
provides such a level in every finite quotient. Thus the commutator bound
`⁅Γ, Γ(I)⁆ ≤ Eˢ(I)` at every nonzero level implies centrality of `C`. For localizations of `ℤ`, see
`Ideal.commutator_top_ker_map_quotientMk_le_serreElementarySubgroup_of_isLocalization_int`.

In characteristic zero, when `C` is central and the natural number `p` is invertible in `A`,
we test the congruence subgroup property by prime-order characters at levels prime to `p`.
`Subgroup.exists_serreElementarySubgroup_le_of_isUnit_natCast` obtains these levels from
`Subgroup.exists_normalClosure_transvection_span_le`. A nontrivial finite image of `C` yields
a character by `TauCeti.exists_surjective_hom_zmod_of_prime_dvd_card`. Conversely,
`Ideal.ker_map_quotientMk_le_serreElementarySubgroup_sup` forces such characters to vanish
when every finite-index subgroup contains a principal subgroup of the prescribed kind.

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
theorem map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le [IsDomain A]
    {H : FiniteIndexNormalSubgroup (SpecialLinearGroup (Fin 2) A)}
    {I : Ideal A} (hI : I ≠ ⊥) (hH : I.serreElementarySubgroup ≤ H.toSubgroup) :
    (congruenceKernel (Fin 2) A).map (coordinateHom _ H) =
      (map (Ideal.Quotient.mk I)).ker.map (QuotientGroup.mk' H.toSubgroup) := by
  rw [H.map_congruenceKernel_coordinateHom]
  refine le_antisymm (iInf₂_le I hI) (le_iInf₂ fun J hJ ↦ ?_)
  have hbot : I.serreElementarySubgroup.map (QuotientGroup.mk' H.toSubgroup) = ⊥ := by
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [← Ideal.serreElementarySubgroup_sup_ker_map_quotientMk (mul_ne_zero hI hJ)
    Ideal.mul_le_left, Subgroup.map_sup, hbot, bot_sup_eq]
  exact Subgroup.map_mono (ker_map_quotientMk_mono Ideal.mul_le_right)

/-- **Centrality of the congruence kernel** for `SL₂` over a ring with finite quotients and
a unit of infinite order, assuming the principal subgroup at each nonzero level is central
modulo Serre's elementary subgroup at that level. -/
theorem congruenceKernel_le_center_of_commutator_le_serreElementarySubgroup
    {u : Aˣ} (hu : ¬ IsOfFinOrder u)
    (h : ∀ I : Ideal A, I ≠ ⊥ → ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (map (Ideal.Quotient.mk I)).ker⁆ ≤ I.serreElementarySubgroup) :
    congruenceKernel (Fin 2) A ≤ Subgroup.center _ := by
  have : Infinite A := not_finite_iff_infinite.mp fun _ ↦ hu (isOfFinOrder_of_finite u)
  have := Ring.HasFiniteQuotients.isDomain_of_infinite A
  refine le_center_iff_map_coordinateHom.2 fun H ↦ ?_
  obtain ⟨I, hI, hH⟩ := H.toSubgroup.exists_serreElementarySubgroup_le_of_not_isOfFinOrder hu
  rw [map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le hI hH,
    Subgroup.map_mk'_le_center_iff]
  exact (h I hI).trans hH

/-- Suppose a finite quotient kills Serre's elementary subgroup at a nonzero level `I`.
If the image of the congruence kernel is nontrivial and nilpotent (in particular, if it is
nontrivial and central), then the principal subgroup of level `I` has a surjective prime-order
character killing that elementary subgroup. -/
theorem exists_surjective_character_of_map_congruenceKernel_ne_bot [IsDomain A]
    {H : FiniteIndexNormalSubgroup (SpecialLinearGroup (Fin 2) A)}
    [Group.IsNilpotent ((congruenceKernel (Fin 2) A).map (coordinateHom _ H))]
    {I : Ideal A} (hI : I ≠ ⊥) (hH : I.serreElementarySubgroup ≤ H.toSubgroup)
    (hne : (congruenceKernel (Fin 2) A).map (coordinateHom _ H) ≠ ⊥) :
    ∃ q : ℕ, q.Prime ∧ ∃ χ : (map (n := Fin 2) (Ideal.Quotient.mk I)).ker →*
      Multiplicative (ZMod q), Function.Surjective χ ∧
        I.serreElementarySubgroup.subgroupOf _ ≤ χ.ker := by
  let Γ := (map (n := Fin 2) (Ideal.Quotient.mk I)).ker
  let f := (QuotientGroup.mk' H.toSubgroup).domRestrict Γ
  have hf : f.range = (congruenceKernel (Fin 2) A).map (coordinateHom _ H) := by
    rw [map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le hI hH]
    exact MonoidHom.domRestrict_range _ _
  have : Group.IsNilpotent f.range := by rw [hf]; infer_instance
  have : Nontrivial f.range := (Subgroup.nontrivial_iff_ne_bot _).2 (by rwa [hf])
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := f.range)).ne'
  obtain ⟨ψ, hψ⟩ := exists_surjective_hom_zmod_of_prime_dvd_card hq hdvd
  refine ⟨q, hq, ψ.comp f.rangeRestrict, hψ.comp f.rangeRestrict_surjective, fun g hg ↦ ?_⟩
  have hker : I.serreElementarySubgroup.subgroupOf Γ ≤ f.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.ker_domRestrict, QuotientGroup.ker_mk']
    exact Subgroup.subgroupOf_mono Γ hH
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (hker hg), map_one]

/-- **Prime character criterion for the congruence subgroup property of SL₂.**
Suppose `A` has characteristic zero and finite quotients, the congruence kernel is central,
and the natural number `p` is a unit in `A`. Every finite-index subgroup contains a principal
subgroup of positive integer level prime to `p` exactly when every prime-order character of
such a principal subgroup killing Serre's elementary subgroup at the same level is trivial.
The coefficient prime `q` may divide `p`, including `q = p` when `p` is prime. -/
theorem forall_finiteIndex_exists_ker_map_le_iff_forall_character_eq_one [CharZero A]
    {p : ℕ} (hu : IsUnit (p : A)) (hc : congruenceKernel (Fin 2) A ≤ Subgroup.center _) :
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
  · -- Pass to the normal core so that the finite image of the congruence kernel detects
    -- whether the elementary level can be replaced by the full principal level.
    intro h H _
    let K := FiniteIndexNormalSubgroup.ofSubgroup H.normalCore
    obtain ⟨m, hm, hmp, hK⟩ :=
      K.toSubgroup.exists_serreElementarySubgroup_le_of_isUnit_natCast hu
    refine ⟨m, hm, hmp, le_trans ?_ H.normalCore_le⟩
    suffices hbot : (congruenceKernel (Fin 2) A).map (coordinateHom _ K) = ⊥ by
      rw [map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le (hlevel m hm) hK,
        Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
      exact hbot
    by_contra hne
    have : IsMulCommutative ((congruenceKernel (Fin 2) A).map (coordinateHom _ K)) :=
      isMulCommutative_anti (le_center_iff_map_coordinateHom.1 hc K)
    obtain ⟨q, hq, χ, hsurj, hχ⟩ :=
      exists_surjective_character_of_map_congruenceKernel_ne_bot (hlevel m hm) hK hne
    have : Fact q.Prime := ⟨hq⟩
    have hrange := χ.range_eq_top_of_surjective hsurj
    rw [h m hm hmp q hq χ hχ, MonoidHom.range_one] at hrange
    exact bot_ne_top hrange

end TauCeti.SpecialLinearGroup
