/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Kernel
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Basic
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Index.Prime.Quotient
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Index
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.IntLocalization
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Transition
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.Localization.Int
import TauCeti.RingTheory.StableRange.Commutative
import TauCeti.Topology.Algebra.Group.Profinite.Completion.Coordinate

/-!
# Centrality of the congruence kernel of SL₂ over localizations of the integers

Let `A` be a domain with finite quotients and `Γ = SL₂(A)`. Let `C` be the kernel of the map
from the profinite completion of `Γ` to its congruence completion. Write `Γ(I)` for the
principal congruence subgroup at level `I`, and
`Eˢ(I)` for the normal closure in `Γ` of the upper transvections of level `I`.

For each finite quotient `Γ/H`, as soon as `Eˢ(I) ≤ H` for some nonzero ideal `I`, the image
of `C` is exactly the image of `Γ(I)`. Indeed, compactness identifies the projection of `C`
with the intersection of the images of the principal congruence subgroups. Serre's transition
formula `Γ(I) = Eˢ(I) Γ(J)` for nonzero `J ≤ I` shows that these images stabilize.

For a localization of `ℤ` with a unit of infinite order, in particular `ℤ[1/p]` for prime `p`,
Serre's commutator bound then puts `C` in the center of the profinite completion. As a result,
any nontrivial finite image of `C` has a quotient of prime order. Over `ℤ[1/p]` this gives the
following criterion. The congruence subgroup property holds if and only if, for each positive
integer `m` prime to `p`, every homomorphism from `Γ(m)` to a group of prime order that kills
`Eˢ(m)` is trivial.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour SL₂*, Ann. of Math. (2) 92 (1970),
  489–527, §2, in particular Proposition 4.
-/

public section

namespace TauCeti.SpecialLinearGroup

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup ProfiniteCompletion

variable {A : Type*} [CommRing A] [Ring.HasFiniteQuotients A]

/-- The projection of the congruence kernel to a finite quotient is the intersection of
the images of all the nonzero principal congruence levels. -/
theorem map_congruenceKernel_coordinateHom [IsDomain A] {n : Type*} [Fintype n] [DecidableEq n]
    (H : FiniteIndexNormalSubgroup (SpecialLinearGroup n A)) :
    (congruenceKernel n A).map (coordinateHom _ H) = ⨅ (I : Ideal A) (_ : I ≠ ⊥),
      (map (n := n) (Ideal.Quotient.mk I)).ker.map (QuotientGroup.mk' H.toSubgroup) := by
  have heq : congruenceKernel n A = familyKernel _
      (Set.range fun I : {I : Ideal A // I ≠ ⊥} ↦ principalCongruenceSubgroup n A I.property) := by
    ext
    simp only [mem_congruenceKernel_iff, mem_familyKernel_iff, Set.forall_mem_range, Subtype.forall]
  rw [heq, map_familyKernel_coordinateHom
    ⟨_, Set.mem_range_self (⟨⊤, top_ne_bot⟩ : {I : Ideal A // I ≠ ⊥})⟩ ?_]
  · simp only [iInf_range, iInf_subtype, toSubgroup_principalCongruenceSubgroup]
  · rintro _ ⟨⟨I, hI⟩, rfl⟩ _ ⟨⟨J, hJ⟩, rfl⟩
    refine ⟨_, ⟨⟨I * J, mul_ne_zero hI hJ⟩, rfl⟩, ?_, ?_⟩
    all_goals
      intro g hg
      rw [mem_principalCongruenceSubgroup_iff] at hg ⊢
    · exact ker_map_quotientMk_mono Ideal.mul_le_left hg
    · exact ker_map_quotientMk_mono Ideal.mul_le_right hg

/-- In any finite quotient of `SL₂(A)` killing Serre's elementary subgroup at a nonzero level,
the image of that principal congruence subgroup is exactly the image of the congruence kernel. -/
theorem map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le [IsDomain A]
    {H : FiniteIndexNormalSubgroup (SpecialLinearGroup (Fin 2) A)}
    {I : Ideal A} (hI : I ≠ ⊥) (hH : I.serreElementarySubgroup ≤ H.toSubgroup) :
    (congruenceKernel (Fin 2) A).map (coordinateHom _ H) =
      (map (Ideal.Quotient.mk I)).ker.map (QuotientGroup.mk' H.toSubgroup) := by
  rw [map_congruenceKernel_coordinateHom]
  refine le_antisymm (iInf₂_le I hI) (le_iInf₂ fun J hJ ↦ ?_)
  have hbot : I.serreElementarySubgroup.map (QuotientGroup.mk' H.toSubgroup) = ⊥ := by
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [← Ideal.serreElementarySubgroup_sup_ker_map_quotientMk (mul_ne_zero hI hJ)
    Ideal.mul_le_left, Subgroup.map_sup, hbot, bot_sup_eq]
  exact Subgroup.map_mono (ker_map_quotientMk_mono Ideal.mul_le_right)

/-- **Centrality of the congruence kernel** for `SL₂` over any localization of the integers
with a unit of infinite order. -/
theorem congruenceKernel_le_center_of_isLocalization_int (M : Submonoid ℤ) [IsLocalization M A]
    {u : Aˣ} (hu : ¬ IsOfFinOrder u) :
    congruenceKernel (Fin 2) A ≤ Subgroup.center _ := by
  have : Infinite Aˣ := not_finite_iff_infinite.mp fun _ ↦ hu (isOfFinOrder_of_finite u)
  have : Infinite A := Infinite.of_injective _ Units.val_injective
  have := Ring.HasFiniteQuotients.isDomain_of_infinite A
  refine le_center_iff_map_coordinateHom.2 fun H ↦ ?_
  obtain ⟨I, hI, hH⟩ := H.toSubgroup.exists_serreElementarySubgroup_le_of_not_isOfFinOrder hu
  rw [map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le hI hH,
    Subgroup.map_mk'_le_center_iff]
  exact (Ideal.commutator_top_ker_map_quotientMk_le_serreElementarySubgroup_of_isLocalization_int
    M hu I).trans hH

/-- Over `ℤ[1/p]`, the congruence kernel of `SL₂` is central in its profinite completion. -/
theorem congruenceKernel_le_center_of_isLocalization_away {p : ℕ} (hp : 2 ≤ p)
    [IsLocalization.Away (p : ℤ) A] :
    congruenceKernel (Fin 2) A ≤ Subgroup.center _ := by
  have := charZero_localizationAway (Δ := (p : ℤ)) (by omega) A
  have hu : IsUnit (p : A) := by
    simpa using (IsLocalization.Away.algebraMap_isUnit (p : ℤ) (S := A))
  refine congruenceKernel_le_center_of_isLocalization_int (Submonoid.powers (p : ℤ))
    (u := hu.unit) (not_isOfFinOrder_of_injective_pow fun i j hij ↦ ?_)
  apply Nat.pow_right_injective hp
  apply Nat.cast_injective (R := A)
  simpa using congrArg Units.val hij

omit [Ring.HasFiniteQuotients A] in
/-- When a prime `p` is invertible, a finite-index subgroup of `SL₂` contains Serre's
elementary subgroup at a positive integer level prime to `p`. -/
theorem _root_.Subgroup.exists_serreElementarySubgroup_le_of_isUnit_natCast
    (H : Subgroup (SpecialLinearGroup (Fin 2) A)) [H.FiniteIndex] {p : ℕ}
    (hp : p.Prime) (hu : IsUnit (p : A)) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧ (Ideal.span {(m : A)}).serreElementarySubgroup ≤ H := by
  obtain ⟨n, hn, hH⟩ := H.exists_normalClosure_transvection_span_le zero_ne_one
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨m, Nat.pos_of_ne_zero (right_ne_zero_of_mul hn), (hp.coprime_iff_not_dvd.2 hm).symm, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, Ideal.span_singleton_mul_left_unit (hu.pow k)] at hH
  rwa [Ideal.serreElementarySubgroup_def]

/-- A nontrivial image of the congruence kernel in a finite quotient gives a surjective
prime-order character of the principal level killing the corresponding elementary subgroup. -/
theorem exists_surjective_character_of_map_congruenceKernel_ne_bot [IsDomain A]
    (hc : congruenceKernel (Fin 2) A ≤ Subgroup.center _)
    {H : FiniteIndexNormalSubgroup (SpecialLinearGroup (Fin 2) A)}
    {I : Ideal A} (hI : I ≠ ⊥) (hH : I.serreElementarySubgroup ≤ H.toSubgroup)
    (hne : (congruenceKernel (Fin 2) A).map (coordinateHom _ H) ≠ ⊥) :
    ∃ q : ℕ, q.Prime ∧ ∃ χ : (map (n := Fin 2) (Ideal.Quotient.mk I)).ker →*
      Multiplicative (ZMod q), Function.Surjective χ ∧
        I.serreElementarySubgroup.subgroupOf _ ≤ χ.ker := by
  let Γ := (map (n := Fin 2) (Ideal.Quotient.mk I)).ker
  let f := (QuotientGroup.mk' H.toSubgroup).comp Γ.subtype
  have hf : f.range = (congruenceKernel (Fin 2) A).map (coordinateHom _ H) := by
    rw [map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le hI hH]
    exact (MonoidHom.range_comp _ _).trans (by rw [Subgroup.range_subtype])
  have hcent : f.range ≤ Subgroup.center _ := hf.le.trans
    (le_center_iff_map_coordinateHom.1 hc H)
  have : IsMulCommutative f.range :=
    .of_setLike_mul_comm fun _ hx _ hy ↦ setLike_mul_comm (hcent hx) (hcent hy)
  have : Nontrivial f.range := (Subgroup.nontrivial_iff_ne_bot _).2 (by rwa [hf])
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := f.range)).ne'
  obtain ⟨ψ, hψ⟩ := exists_surjective_hom_zmod_of_prime_dvd_card hq hdvd
  refine ⟨q, hq, ψ.comp f.rangeRestrict, hψ.comp f.rangeRestrict_surjective, fun g hg ↦ ?_⟩
  have hg' : g ∈ f.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    exact hH hg
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg', map_one]

omit [Ring.HasFiniteQuotients A] in
/-- **Prime character criterion for the congruence subgroup property of SL₂ over ℤ[1/p].**
It suffices, and is necessary, to rule out prime-order quotients of the principal subgroups
of positive level prime to `p` that kill Serre's relative elementary subgroup at the same level.
The coefficient prime `q` is unrestricted. -/
theorem forall_finiteIndex_exists_ker_map_le_iff_forall_character_eq_one
    {p : ℕ} (hp : p.Prime) [IsLocalization.Away (p : ℤ) A] :
    (∀ H : Subgroup (SpecialLinearGroup (Fin 2) A), H.FiniteIndex →
      ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧ (map (Ideal.Quotient.mk (Ideal.span {(m : A)}))).ker ≤ H) ↔
    ∀ m : ℕ, 0 < m → m.Coprime p → ∀ q : ℕ, q.Prime →
      ∀ χ : (map (n := Fin 2) (Ideal.Quotient.mk (Ideal.span {(m : A)}))).ker →*
        Multiplicative (ZMod q),
        (Ideal.span {(m : A)}).serreElementarySubgroup.subgroupOf _ ≤ χ.ker → χ = 1 := by
  have := charZero_localizationAway (Δ := (p : ℤ)) (by exact_mod_cast hp.ne_zero) A
  have := Ring.HasFiniteQuotients.of_isLocalization A (Submonoid.powers (p : ℤ))
  have := Ring.HasFiniteQuotients.isDomain_of_infinite A
  have hlevel (m : ℕ) (hm : 0 < m) : Ideal.span {(m : A)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hm.ne'
  constructor
  · -- The character kernel contains both a principal level and Eˢ(m), hence all of Γ(m).
    intro h m hm _ q hq χ hχ
    have : Fact q.Prime := ⟨hq⟩
    have := Ring.HasFiniteQuotients.finiteQuotient (hlevel m hm)
    let Γ := (map (n := Fin 2) (Ideal.Quotient.mk (Ideal.span {(m : A)}))).ker
    have hfin : (χ.ker.map Γ.subtype).FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
      exact mul_ne_zero χ.ker.index_ne_zero Γ.index_ne_zero
    obtain ⟨n, hn, _, hsub⟩ := h _ hfin
    have hE : (Ideal.span {(m : A)}).serreElementarySubgroup ≤ χ.ker.map Γ.subtype := by
      rw [← Subgroup.map_subgroupOf_eq_of_le (K := Γ) Ideal.serreElementarySubgroup_le_ker_map]
      exact Subgroup.map_mono hχ
    have := Ideal.krullDimLE_zero_quotient_of_ne_bot _ (hlevel n hn)
    have hΓ : Γ ≤ χ.ker.map Γ.subtype :=
      (Ideal.ker_map_quotientMk_le_serreElementarySubgroup_sup
        (hasStableRangeLE_one_of_krullDimLE_zero _)).trans (sup_le hE hsub)
    rw [← MonoidHom.ker_eq_top_iff, ← Subgroup.map_subtype_inj, Subgroup.map_top,
      Subgroup.range_subtype]
    exact le_antisymm (Subgroup.map_subtype_le _) hΓ
  · -- Pass to the normal core so that the finite image of the congruence kernel detects
    -- whether the elementary level can be replaced by the full principal level.
    intro h H _
    have hu : IsUnit (p : A) := by
      simpa using (IsLocalization.Away.algebraMap_isUnit (p : ℤ) (S := A))
    let K := FiniteIndexNormalSubgroup.ofSubgroup H.normalCore
    obtain ⟨m, hm, hmp, hK⟩ :=
      K.toSubgroup.exists_serreElementarySubgroup_le_of_isUnit_natCast hp hu
    refine ⟨m, hm, hmp, le_trans ?_ H.normalCore_le⟩
    suffices hbot : (congruenceKernel (Fin 2) A).map (coordinateHom _ K) = ⊥ by
      rw [map_congruenceKernel_coordinateHom_of_serreElementarySubgroup_le (hlevel m hm) hK,
        Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
      exact hbot
    by_contra hne
    obtain ⟨q, hq, χ, hsurj, hχ⟩ := exists_surjective_character_of_map_congruenceKernel_ne_bot
      (congruenceKernel_le_center_of_isLocalization_away hp.two_le) (hlevel m hm) hK hne
    have : Fact q.Prime := ⟨hq⟩
    have hrange := χ.range_eq_top_of_surjective hsurj
    rw [h m hm hmp q hq χ hχ, MonoidHom.range_one] at hrange
    exact bot_ne_top hrange

end TauCeti.SpecialLinearGroup
