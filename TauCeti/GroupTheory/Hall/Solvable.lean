/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.GroupTheory.Hall
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.Algebra.Group.Subgroup.Finite
import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Complement.Conjugacy
import TauCeti.GroupTheory.Complement.Local
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Hall's theorem: conjugacy, containment, and Hall's converse

In a finite solvable group, Hall's existence theorem (`TauCeti.exists_isHallFor_of_isSolvable`)
produces a Hall `π`-subgroup for every set of primes `π`. This file proves the two companion parts
of Hall's theorem for solvable groups — containment of arbitrary `π`-subgroups and conjugacy of
Hall `π`-subgroups — together with Hall's converse characterizing finite solvable groups by the
existence of `p`-complements.

## Containment and conjugacy

For a solvable group `G`, any `π`-subgroup `K` lies in a conjugate of any Hall `π`-subgroup `H`
(`TauCeti.IsHallFor.exists_le_conj_smul_of_isSolvable`), and any two Hall `π`-subgroups are
conjugate (`TauCeti.IsHallFor.exists_conj_smul_eq_of_isSolvable`). No explicit finiteness
assumption is needed: when `G` is infinite, `IsHallFor π H` forces `H = ⊥` or `H = ⊤`, where both
statements are immediate. For finite `G`, induction on `Nat.card G` passes to `G ⧸ N` for a
minimal normal subgroup `N` (an elementary abelian `p`-group). If `p ∈ π`, maximality of the Hall
`π`-subgroup absorbs `N`; if `p ∉ π`, `K` and `g H g⁻¹ ∩ (N ⊔ K)` are coprime complements of the
solvable normal subgroup `N` in `N ⊔ K`, hence conjugate by
`Subgroup.IsComplement'.exists_mem_conj_smul_eq_of_isSolvable`.

## Hall's converse

A group having a `p`-complement (a Hall `{p}ᶜ`-subgroup) for every prime `p` is necessarily finite
and solvable (`TauCeti.isSolvable_of_forall_exists_isHallFor_compl`). Combined with Hall's
existence theorem, a finite group is solvable if and only if it has a `p`-complement for every
prime `p` (`TauCeti.isSolvable_iff_forall_exists_isHallFor_compl`).

The proof follows Wielandt's argument by induction on `Nat.card G`. If `Nat.card G` has at most two
prime divisors, Burnside's `pᵃqᵇ` theorem (`TauCeti.isSolvable_of_card_primeFactors_le_two`)
applies directly. Otherwise three distinct prime divisors yield three proper `p`-complements
`H₁, H₂, H₃`, each inheriting `q`-complements by intersecting with the others (using
`TauCeti.IsHallFor.subgroupOf_of_coprime_index` and `Subgroup.mul_eq_univ_of_coprime_index`),
hence solvable by induction. A nontrivial `q`-subgroup `Q ≤ H₁` normalized by `H₁` lies in a
conjugate `H'` of `H₂` or `H₃` with `q ∤ [G : H']`. Since `G = H' H₁`, the normal closure of `Q`
lies in `H'` (`Subgroup.normalClosure_le_of_mul_eq_univ`), providing a nontrivial solvable normal
subgroup modulo which the induction closes.

## Main results

* `TauCeti.IsHallFor.exists_le_conj_smul_of_isSolvable`: in a solvable group, every `π`-subgroup is
  contained in a conjugate of any Hall `π`-subgroup.
* `TauCeti.IsHallFor.exists_conj_smul_eq_of_isSolvable`: in a solvable group, any two Hall
  `π`-subgroups are conjugate.
* `TauCeti.isSolvable_of_forall_exists_isHallFor_compl`: **Hall's converse**, a group with a
  `p`-complement for every prime `p` is solvable.
* `TauCeti.isSolvable_iff_forall_exists_isHallFor_compl`: a finite group is solvable iff it has a
  `p`-complement for every prime `p`.

## References

* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer, 1996, Section 9.1.
-/

public section

open Subgroup
open scoped Pointwise

namespace TauCeti

universe u

variable {G : Type*} [Group G] {π : Set ℕ} {H K : Subgroup G}

/-! ### Containment and conjugacy of Hall subgroups in solvable groups -/

/-- **Hall's containment theorem.** In a solvable group, every `π`-subgroup is contained in a
conjugate of any Hall `π`-subgroup. No finiteness assumption on `G` is needed. -/
theorem IsHallFor.exists_le_conj_smul_of_isSolvable {G : Type u} [Group G] [Group.IsSolvable G]
    {π : Set ℕ} {H K : Subgroup G} (hH : IsHallFor π H) (hK : IsPiGroup π K) :
    ∃ g : G, K ≤ MulAut.conj g • H := by
  rcases finite_or_eq_bot_or_eq_top_of_coprime (hH.coprime_card_index hH.isPiGroup) with
    hfin | rfl | rfl
  · induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
    | _ n ih =>
    cases subsingleton_or_nontrivial G with
    | inl _ => exact ⟨1, fun x _ ↦ by rw [Subsingleton.elim x 1]; exact one_mem _⟩
    | inr _ =>
      obtain ⟨N, hN, -⟩ := exists_isMinimalNormal_le (M := (⊤ : Subgroup G)) top_ne_bot
      have := hN.normal
      have hf := QuotientGroup.mk'_surjective N
      obtain ⟨x, hx⟩ := ih _ (hn ▸ N.card_quotient_lt_card_of_ne_bot hN.ne_bot)
        (hH.map hf) (hK.map (QuotientGroup.mk' N)) inferInstance rfl
      obtain ⟨g, rfl⟩ := hf x
      set H₁ := MulAut.conj g • H
      have hH₁ : IsHallFor π H₁ := hH.smul (MulAut.conj g)
      have hKsup : K ≤ H₁ ⊔ N := by
        rw [← map_conj_eq_conj_smul, ← MulEquiv.toMonoidHom_eq_coe, ← map_map_conj,
          MulEquiv.toMonoidHom_eq_coe, map_conj_eq_conj_smul] at hx
        exact le_sup_left.trans <| by
          simpa only [comap_map_eq, QuotientGroup.ker_mk'] using
            comap_mono (f := QuotientGroup.mk' N) hx
      have hP : IsPiGroup {Monoid.exponent N} N := (isPiGroup_singleton_iff hN.prime_exponent).mpr
        (IsPGroup.of_exponent_dvd_pow (n := 1) (pow_one _).symm.dvd)
      by_cases hp : Monoid.exponent N ∈ π
      · exact ⟨g, hKsup.trans_eq (hH₁.eq_of_le (hH₁.isPiGroup.to_sup_of_normal_right
          (hP.mono (Set.singleton_subset_iff.mpr hp))) le_sup_left).symm⟩
      · have hNπc : IsPiGroup πᶜ N := hP.mono (Set.singleton_subset_iff.mpr hp)
        have hdisj {A : Subgroup G} (hA : IsPiGroup π A) : N ⊓ A = ⊥ :=
          (disjoint_of_coprime_natCard (hNπc.coprime_card hA disjoint_compl_left)).eq_bot
        have hL : N.IsLocalComplement H₁ (N ⊔ H₁) := ⟨hdisj hH₁.isPiGroup, rfl⟩
        have hcK : (N.subgroupOf (N ⊔ K)).IsComplement' (K.subgroupOf (N ⊔ K)) :=
          IsLocalComplement.isComplement'_subgroupOf ⟨hdisj hK, rfl⟩
        have hcH := (hL.restrict le_sup_left (sup_le le_sup_left
          (hKsup.trans_eq (sup_comm H₁ N)))).isComplement'_subgroupOf
        have hcop : Nat.Coprime (Nat.card (N.subgroupOf (N ⊔ K))) (N.subgroupOf (N ⊔ K)).index := by
          rw [Nat.card_congr (subgroupOfEquivOfLe le_sup_left).toEquiv, hcK.symm.index_eq_card,
            Nat.card_congr (subgroupOfEquivOfLe le_sup_right).toEquiv]
          exact hNπc.coprime_card hK disjoint_compl_left
        obtain ⟨y, -, hy⟩ := hcH.exists_mem_conj_smul_eq_of_isSolvable hcop hcK
        have hyG := conj_smul_eq_of_conj_smul_subgroupOf_eq inf_le_right le_sup_right y hy
        exact ⟨y * g, by
          rw [map_mul, mul_smul]
          exact hyG.symm.trans_le (pointwise_smul_le_pointwise_smul_iff.mpr inf_le_left)⟩
  · have hKbot := Subgroup.card_eq_one.mp (Nat.eq_one_of_dvd_one (by simpa using hH.card_dvd hK))
    exact ⟨1, by simp [hKbot]⟩
  · exact ⟨1, by simp⟩

/-- **Hall's conjugacy theorem.** In a solvable group, any two Hall `π`-subgroups are conjugate.
No finiteness assumption on `G` is needed. -/
theorem IsHallFor.exists_conj_smul_eq_of_isSolvable [Group.IsSolvable G]
    (hH : IsHallFor π H) (hK : IsHallFor π K) : ∃ g : G, MulAut.conj g • H = K := by
  obtain ⟨g, hle⟩ := hH.exists_le_conj_smul_of_isSolvable hK.isPiGroup
  exact ⟨g, (hK.eq_of_le (hH.smul (MulAut.conj g)).isPiGroup hle).symm⟩

/-! ### Hall's converse -/

/-- A `p`-complement `H` has a `q`-complement whenever `q = p` or the ambient group has one. -/
private theorem exists_isHallFor_compl_subgroupOf {p q : ℕ} (hH : IsHallFor {p}ᶜ H)
    (hK : q ≠ p → ∃ K : Subgroup G, IsHallFor {q}ᶜ K) :
    ∃ K : Subgroup H, IsHallFor {q}ᶜ K := by
  by_cases hqp : q = p
  · subst hqp
    exact ⟨⊤, isHallFor_top_iff.mpr hH.isPiGroup⟩
  · obtain ⟨K, hK⟩ := hK hqp
    have hcov : ∀ r : ℕ, r.Prime → r ∈ ({p}ᶜ : Set ℕ) ∨ r ∈ ({q}ᶜ : Set ℕ) := by
      intro r _
      by_cases hrp : r = p
      · exact Or.inr fun hrq ↦ hqp (hrq.symm.trans hrp)
      · exact Or.inl hrp
    exact ⟨K.subgroupOf H, hK.subgroupOf_of_coprime_index (hH.coprime_index hK hcov)⟩

/-- Wielandt's step: from a `p₁`-complement `H₁` and a solvable `p'`-complement `H'` (with
`p' ≠ p₁`) whose index is not divisible by the prime `q` of an `H₁`-normalized `q`-subgroup `Q`,
produce a nontrivial solvable normal subgroup of `G`. -/
private theorem exists_normal_solvable_ne_bot {p₁ p' q : ℕ}
    {H₁ H' Q : Subgroup G} [Group.IsSolvable H'] (hp : p₁ ≠ p') (hq : q.Prime) (hqp' : q ≠ p')
    (hH₁ : IsHallFor {p₁}ᶜ H₁) (hH' : IsHallFor {p'}ᶜ H')
    (hQp : IsPGroup q Q) (hQne : Q ≠ ⊥) (hH₁Q : H₁ ≤ normalizer (Q : Set G)) :
    ∃ M : Subgroup G, M.Normal ∧ Group.IsSolvable M ∧ M ≠ ⊥ := by
  have : Fact q.Prime := ⟨hq⟩
  have hqidx : ¬ q ∣ H'.index := fun hd ↦ hH'.notMem_of_dvd_index q hq hd hqp'
  obtain ⟨x, hx⟩ := hQp.exists_le_map_conj_of_not_dvd_index H' hqidx
  rw [MulEquiv.toMonoidHom_eq_coe, map_conj_eq_conj_smul] at hx
  set H'' := MulAut.conj x • H'
  have hH'' : IsHallFor {p'}ᶜ H'' := hH'.smul (MulAut.conj x)
  have hcop : Nat.Coprime H''.index H₁.index := hH''.coprime_index hH₁ fun r _ ↦ by
    by_cases hr : r = p'
    · exact Or.inr fun hr₁ ↦ hp (hr₁.symm.trans hr)
    · exact Or.inl hr
  have hMle : normalClosure (Q : Set G) ≤ H'' :=
    normalClosure_le_of_mul_eq_univ (mul_eq_univ_of_coprime_index hcop) hx hH₁Q
  have hSolvH'' : Group.IsSolvable H'' :=
    Group.isSolvable_of_surjective (f := (Subgroup.equivSMul (MulAut.conj x) H').toMonoidHom)
      (Subgroup.equivSMul (MulAut.conj x) H').surjective
  refine ⟨normalClosure (Q : Set G), normalClosure_normal,
    Group.isSolvable_of_isSolvable_injective (inclusion_injective hMle), fun hbot ↦ hQne ?_⟩
  exact eq_bot_iff.mpr (hbot ▸ subset_normalClosure)

/-- **Hall's converse.** A group that has a `p`-complement (a Hall `{p}ᶜ`-subgroup) for every prime
`p` is solvable. Finiteness is deduced automatically from the existence of a `2`-complement. -/
theorem isSolvable_of_forall_exists_isHallFor_compl {G : Type u} [Group G]
    (h : ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsHallFor {p}ᶜ H) : Group.IsSolvable G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  obtain ⟨H₂, hH₂⟩ := h 2 Nat.prime_two
  have : Finite G := hH₂.finite Nat.prime_three (by decide) Nat.prime_two (by decide)
  by_cases hcard : (Nat.card G).primeFactors.card ≤ 2
  · exact isSolvable_of_card_primeFactors_le_two hcard
  obtain ⟨p₁, hp₁m, p₂, hp₂m, p₃, hp₃m, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (Nat.lt_of_not_ge hcard)
  have hp₁ := Nat.prime_of_mem_primeFactors hp₁m
  have hp₂ := Nat.prime_of_mem_primeFactors hp₂m
  obtain ⟨H₁, hH₁⟩ := h p₁ hp₁
  have hH₁lt : Nat.card H₁ < n := hn ▸ H₁.card_lt_card_of_ne_top fun htop ↦ by
    have htop' : IsHallFor {p₁}ᶜ (⊤ : Subgroup G) := htop ▸ hH₁
    exact isPiGroup_iff.mp (isHallFor_top_iff.mp htop') p₁ hp₁
      (Nat.dvd_of_mem_primeFactors hp₁m) rfl
  have hSolv₁ : Group.IsSolvable H₁ :=
    ih _ hH₁lt (fun q hq ↦ exists_isHallFor_compl_subgroupOf hH₁ fun _ ↦ h q hq) rfl
  have hH₁ne : H₁ ≠ ⊥ := fun hbot ↦ by
    have hbot' : IsHallFor {p₁}ᶜ (⊥ : Subgroup G) := hbot ▸ hH₁
    exact isPiGroup_iff.mp (isHallFor_bot_iff.mp hbot') p₂ hp₂
      (Nat.dvd_of_mem_primeFactors hp₂m) (by simpa using h12.symm)
  obtain ⟨q, hq, Q, hQp, hQne, -, hH₁Q⟩ := Subgroup.exists_isPGroup_le_le_normalizer hH₁ne
  obtain ⟨p', hp'm, h1p', hqp'⟩ : ∃ p' ∈ (Nat.card G).primeFactors, p₁ ≠ p' ∧ q ≠ p' := by
    by_cases hq2 : q = p₂
    · exact ⟨p₃, hp₃m, h13, hq2 ▸ h23⟩
    · exact ⟨p₂, hp₂m, h12, hq2⟩
  have hp' := Nat.prime_of_mem_primeFactors hp'm
  obtain ⟨H', hH'⟩ := h p' hp'
  have hH'lt : Nat.card H' < n := hn ▸ H'.card_lt_card_of_ne_top fun htop ↦ by
    have htop' : IsHallFor {p'}ᶜ (⊤ : Subgroup G) := htop ▸ hH'
    exact isPiGroup_iff.mp (isHallFor_top_iff.mp htop') p' hp'
      (Nat.dvd_of_mem_primeFactors hp'm) rfl
  have hSolv' : Group.IsSolvable H' :=
    ih _ hH'lt (fun q hq ↦ exists_isHallFor_compl_subgroupOf hH' fun _ ↦ h q hq) rfl
  obtain ⟨M, hMn, hMsolv, hMne⟩ :=
    exists_normal_solvable_ne_bot h1p' hq hqp' hH₁ hH' hQp hQne hH₁Q
  have hQsolv : Group.IsSolvable (G ⧸ M) := by
    refine ih _ (hn ▸ M.card_quotient_lt_card_of_ne_bot hMne) (fun p hp ↦ ?_) rfl
    obtain ⟨K, hK⟩ := h p hp
    exact ⟨K.map (QuotientGroup.mk' M), hK.map (QuotientGroup.mk'_surjective M)⟩
  exact (Group.isSolvable_iff_subgroup_quotient M).mpr ⟨hMsolv, hQsolv⟩

/-- **Hall's solvability criterion.** A finite group is solvable if and only if it has a
`p`-complement for every prime `p`. -/
theorem isSolvable_iff_forall_exists_isHallFor_compl [Finite G] :
    Group.IsSolvable G ↔ ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsHallFor {p}ᶜ H :=
  ⟨fun _ p _ ↦ exists_isHallFor_of_isSolvable G {p}ᶜ, isSolvable_of_forall_exists_isHallFor_compl⟩

/-! ### Examples and sharpness checks -/

section Examples

/-- The alternating group `A₅` has order `60`. -/
private theorem card_alternatingGroup_fin_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  rfl

/-- Every subgroup of `A₅` of index at most `4` is the whole group, by simplicity of `A₅`. -/
private theorem eq_top_of_index_le_four_alternatingGroup_fin_five
    {H : Subgroup (alternatingGroup (Fin 5))} (hidx : H.index ≤ 4) : H = ⊤ := by
  have := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  rcases H.normalCore_normal.eq_bot_or_eq_top with hbot | htop
  · exfalso
    have hdvd := H.index_normalCore_dvd_factorial_index
    rw [hbot, index_bot, card_alternatingGroup_fin_five] at hdvd
    interval_cases H.index <;> exact absurd hdvd (by decide)
  · exact eq_top_iff.mpr (htop ▸ H.normalCore_le)

/-- The point stabilizer of `4 : Fin 5` in `A₅` has index `5`. -/
private theorem index_stabilizer_fin_five :
    (MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)).index = 5 := by
  have := alternatingGroup.isPretransitive_of_three_le_card (Fin 5) (by simp)
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_fin]

/-- The point stabilizer of `4 : Fin 5` in `A₅` has order `12`. -/
private theorem card_stabilizer_fin_five :
    Nat.card (MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)) = 12 := by
  have hmul := (MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)).card_mul_index
  rw [index_stabilizer_fin_five, card_alternatingGroup_fin_five] at hmul
  omega

/-- Definitional compatibility of `{p}ᶜ` with `{q | q ≠ p}` in Hall's converse. -/
example (h : ∀ p : ℕ, p.Prime → ∃ H : Subgroup G, IsHallFor {q | q ≠ p} H) :
    Group.IsSolvable G :=
  isSolvable_of_forall_exists_isHallFor_compl h

/-- In the trivial group, `⊥` and `⊤` are Hall `π`-subgroups for every `π`. -/
example (π : Set ℕ) :
    IsHallFor π (⊥ : Subgroup (Equiv.Perm (Fin 1))) ∧
      IsHallFor π (⊤ : Subgroup (Equiv.Perm (Fin 1))) :=
  ⟨isHallFor_bot_iff.mpr IsPiGroup.of_subsingleton,
    isHallFor_top_iff.mpr IsPiGroup.of_subsingleton⟩

/-- In `S₃`, `A₃` is a Hall `{3}`-subgroup. -/
example : IsHallFor {3} (alternatingGroup (Fin 3)) := by
  have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    rfl
  rw [isHallFor_iff, hcard, alternatingGroup.index_eq_two]
  exact ⟨fun p hp hd ↦ (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd,
    fun p hp hd h3 ↦ by
      have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
      exact absurd (hp2.symm.trans h3) (by decide)⟩

/-- In `S₃`, `⟨(0 1)⟩` is a Hall `{2}`-subgroup. -/
example : IsHallFor {2} (zpowers (Equiv.swap (0 : Fin 3) 1)) := by
  have hord : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
    orderOf_eq_prime (by rw [sq, Equiv.swap_mul_self])
      (fun h ↦ absurd (Equiv.ext_iff.mp h 0) (by decide))
  have hcard : Nat.card (zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
    rw [Nat.card_zpowers, hord]
  have hidx : (zpowers (Equiv.swap (0 : Fin 3) 1)).index = 3 := by
    have hmul := (zpowers (Equiv.swap (0 : Fin 3) 1)).card_mul_index
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
    rw [hcard, h6] at hmul
    omega
  rw [isHallFor_iff, hcard, hidx]
  exact ⟨fun p hp hd ↦ (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd,
    fun p hp hd h2 ↦ by
      have hp3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
      exact absurd (hp3.symm.trans h2) (by decide)⟩

/-- In `S₃`, `⊥` is a Hall `π`-subgroup iff neither `2` nor `3` lies in `π`. -/
example (π : Set ℕ) : IsHallFor π (⊥ : Subgroup (Equiv.Perm (Fin 3))) ↔ 2 ∉ π ∧ 3 ∉ π := by
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  rw [isHallFor_bot_iff, isPiGroup_iff, h6]
  refine ⟨fun h ↦ ⟨h 2 Nat.prime_two (by decide), h 3 Nat.prime_three (by decide)⟩, ?_⟩
  rintro ⟨h2, h3⟩ p hp hd
  have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd
  interval_cases p
  all_goals first | exact h2 | exact h3 | exact absurd hp (by decide) | exact absurd hd (by decide)

/-- `S₄` is solvable and has a `2`-complement of order `3` and a `3`-complement of order `8`. -/
example : Group.IsSolvable (Equiv.Perm (Fin 4)) ∧
    (∃ H : Subgroup (Equiv.Perm (Fin 4)), IsHallFor {2}ᶜ H ∧ Nat.card H = 3) ∧
    (∃ H : Subgroup (Equiv.Perm (Fin 4)), IsHallFor {3}ᶜ H ∧ Nat.card H = 8) := by
  have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hsolv : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable (by simp)
  refine ⟨hsolv, ?_, ?_⟩
  · obtain ⟨H, hH⟩ := exists_isHallFor_of_isSolvable (Equiv.Perm (Fin 4)) {2}ᶜ
    refine ⟨H, hH, ?_⟩
    have hmul : Nat.card H * H.index = 24 := H.card_mul_index.trans h24
    have h2 : ¬ 2 ∣ Nat.card H := fun hd ↦ isPiGroup_iff.mp hH.isPiGroup 2 Nat.prime_two hd rfl
    have h3 : ¬ 3 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 3 Nat.prime_three hd (by decide)
    have hle : Nat.card H ≤ 24 := Nat.le_of_dvd (by decide) ⟨H.index, hmul.symm⟩
    interval_cases Nat.card H <;> omega
  · obtain ⟨H, hH⟩ := exists_isHallFor_of_isSolvable (Equiv.Perm (Fin 4)) {3}ᶜ
    refine ⟨H, hH, ?_⟩
    have hmul : Nat.card H * H.index = 24 := H.card_mul_index.trans h24
    have h3 : ¬ 3 ∣ Nat.card H := fun hd ↦ isPiGroup_iff.mp hH.isPiGroup 3 Nat.prime_three hd rfl
    have h2 : ¬ 2 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 2 Nat.prime_two hd (by decide)
    have hle : Nat.card H ≤ 24 := Nat.le_of_dvd (by decide) ⟨H.index, hmul.symm⟩
    interval_cases Nat.card H <;> omega

/-- `A₄` is solvable and has a `2`-complement of order `3` and a `3`-complement of order `4`. -/
example : Group.IsSolvable (alternatingGroup (Fin 4)) ∧
    (∃ H : Subgroup (alternatingGroup (Fin 4)), IsHallFor {2}ᶜ H ∧ Nat.card H = 3) ∧
    (∃ H : Subgroup (alternatingGroup (Fin 4)), IsHallFor {3}ᶜ H ∧ Nat.card H = 4) := by
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    rfl
  have hsolv : Group.IsSolvable (alternatingGroup (Fin 4)) := alternatingGroup.isSolvable (by simp)
  refine ⟨hsolv, ?_, ?_⟩
  · obtain ⟨H, hH⟩ := exists_isHallFor_of_isSolvable (alternatingGroup (Fin 4)) {2}ᶜ
    refine ⟨H, hH, ?_⟩
    have hmul : Nat.card H * H.index = 12 := H.card_mul_index.trans h12
    have h2 : ¬ 2 ∣ Nat.card H := fun hd ↦ isPiGroup_iff.mp hH.isPiGroup 2 Nat.prime_two hd rfl
    have h3 : ¬ 3 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 3 Nat.prime_three hd (by decide)
    have hle : Nat.card H ≤ 12 := Nat.le_of_dvd (by decide) ⟨H.index, hmul.symm⟩
    interval_cases Nat.card H <;> omega
  · obtain ⟨H, hH⟩ := exists_isHallFor_of_isSolvable (alternatingGroup (Fin 4)) {3}ᶜ
    refine ⟨H, hH, ?_⟩
    have hmul : Nat.card H * H.index = 12 := H.card_mul_index.trans h12
    have h3 : ¬ 3 ∣ Nat.card H := fun hd ↦ isPiGroup_iff.mp hH.isPiGroup 3 Nat.prime_three hd rfl
    have h2 : ¬ 2 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 2 Nat.prime_two hd (by decide)
    have hle : Nat.card H ≤ 12 := Nat.le_of_dvd (by decide) ⟨H.index, hmul.symm⟩
    interval_cases Nat.card H <;> omega

/-- `A₅` has no `3`-complement. -/
private theorem not_exists_isHallFor_compl_three_alternatingGroup_fin_five :
    ¬ ∃ H : Subgroup (alternatingGroup (Fin 5)), IsHallFor {3}ᶜ H := by
  rintro ⟨H, hH⟩
  have hmul : Nat.card H * H.index = 60 := H.card_mul_index.trans card_alternatingGroup_fin_five
  have h3 : ¬ 3 ∣ Nat.card H := fun hd ↦ isPiGroup_iff.mp hH.isPiGroup 3 Nat.prime_three hd rfl
  have h2 : ¬ 2 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 2 Nat.prime_two hd (by decide)
  have h5 : ¬ 5 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 5 Nat.prime_five hd (by decide)
  have hle : H.index ≤ 60 := Nat.le_of_dvd (by decide) ⟨Nat.card H, by linarith⟩
  have hidx : H.index ≤ 4 := by interval_cases H.index <;> omega
  have htop : H = ⊤ := eq_top_of_index_le_four_alternatingGroup_fin_five hidx
  rw [htop, card_top, card_alternatingGroup_fin_five] at h3
  exact h3 (by decide)

/-- Sharpness of solvability in Hall's existence theorem: `A₅` has neither a Hall `{3, 5}`-subgroup
(which would have index `4`) nor a `3`-complement (which would have index `3`). -/
example : (¬ ∃ H : Subgroup (alternatingGroup (Fin 5)), IsHallFor {3, 5} H) ∧
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 5)), IsHallFor {3}ᶜ H) := by
  refine ⟨?_, not_exists_isHallFor_compl_three_alternatingGroup_fin_five⟩
  rintro ⟨H, hH⟩
  have hmul : Nat.card H * H.index = 60 := H.card_mul_index.trans card_alternatingGroup_fin_five
  have h2 : ¬ 2 ∣ Nat.card H := fun hd ↦ by
    have := isPiGroup_iff.mp hH.isPiGroup 2 Nat.prime_two hd; simp at this
  have h3 : ¬ 3 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 3 Nat.prime_three hd (by simp)
  have h5 : ¬ 5 ∣ H.index := fun hd ↦ hH.notMem_of_dvd_index 5 Nat.prime_five hd (by simp)
  have hle : H.index ≤ 60 := Nat.le_of_dvd (by decide) ⟨Nat.card H, by linarith⟩
  have hidx : H.index ≤ 4 := by interval_cases H.index <;> omega
  have htop : H = ⊤ := eq_top_of_index_le_four_alternatingGroup_fin_five hidx
  rw [htop, card_top, card_alternatingGroup_fin_five] at h2
  exact h2 (by decide)

/-- Sharpness of requiring *all* primes in Hall's converse: `A₅` is not solvable, yet it does have
a `5`-complement (the point stabilizer of `4 : Fin 5`, of order `12` and index `5`). -/
example : (∃ H : Subgroup (alternatingGroup (Fin 5)), IsHallFor {5}ᶜ H ∧ Nat.card H = 12) ∧
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  refine ⟨⟨MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5), ?_,
      card_stabilizer_fin_five⟩,
    fun _ ↦ not_exists_isHallFor_compl_three_alternatingGroup_fin_five
      (exists_isHallFor_of_isSolvable (alternatingGroup (Fin 5)) {3}ᶜ)⟩
  rw [isHallFor_iff, card_stabilizer_fin_five, index_stabilizer_fin_five]
  exact ⟨fun p _ hd hp5 ↦ absurd (hp5 ▸ hd) (by decide),
    fun p hp hd hp5 ↦ hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hd)⟩

/-- If `σ ^ 3 = 1`, `τ ^ 2 = 1`, and `τ * σ * τ⁻¹ = σ⁻¹`, then `⟨σ⟩ ⊔ ⟨τ⟩` is a `{2, 3}`-group. -/
private theorem isPiGroup_sup_zpowers_of_pow_three_pow_two {σ τ : G}
    (hσ3 : σ ^ 3 = 1) (hτ2 : τ ^ 2 = 1) (hconj : τ * σ * τ⁻¹ = σ⁻¹) :
    IsPiGroup {2, 3} ↥(zpowers σ ⊔ zpowers τ) := by
  have hσpi : IsPiGroup {2, 3} (zpowers σ) := by
    rw [isPiGroup_iff, Nat.card_zpowers]
    intro p hp hd
    have h3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hd.trans (orderOf_dvd_of_pow_eq_one hσ3))
    simp [h3]
  have hτpi : IsPiGroup {2, 3} (zpowers τ) := by
    rw [isPiGroup_iff, Nat.card_zpowers]
    intro p hp hd
    have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hd.trans (orderOf_dvd_of_pow_eq_one hτ2))
    simp [h2]
  have hnorm : zpowers τ ≤ normalizer (zpowers σ : Set G) := by
    rw [zpowers_le, mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers, MonoidHom.coe_ofClass,
      MulAut.conj_apply, hconj, zpowers_inv]
  set K := zpowers σ ⊔ zpowers τ
  have : ((zpowers σ).subgroupOf K).Normal :=
    (normal_subgroupOf_iff_le_normalizer le_sup_left).mpr (sup_le (zpowers σ).le_normalizer hnorm)
  have htop : (zpowers σ).subgroupOf K ⊔ (zpowers τ).subgroupOf K = ⊤ := by
    rw [← subgroupOf_sup le_sup_left le_sup_right, subgroupOf_self]
  have hσK : IsPiGroup {2, 3} ((zpowers σ).subgroupOf K) :=
    hσpi.of_equiv (subgroupOfEquivOfLe le_sup_left).symm
  have hτK : IsPiGroup {2, 3} ((zpowers τ).subgroupOf K) :=
    hτpi.of_equiv (subgroupOfEquivOfLe le_sup_right).symm
  exact isPiGroup_top_iff.mp (htop ▸ hσK.to_sup_of_normal_left hτK)

/-- The `3`-cycle `(0 1 2)` and double transposition `(0 1)(3 4)` in `A₅` generate a
`{2, 3}`-subgroup that fixes no point of `Fin 5`. -/
private theorem exists_isPiGroup_no_fixed_point_fin_five :
    ∃ K : Subgroup (alternatingGroup (Fin 5)), IsPiGroup {2, 3} K ∧
      ∀ i : Fin 5, ∃ k ∈ K, k • i ≠ i := by
  let s₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  let s₂ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 3 4
  let σ : alternatingGroup (Fin 5) := ⟨s₁, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨0, 1, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩⟩
  let τ : alternatingGroup (Fin 5) := ⟨s₂, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨0, 1, by decide, rfl⟩ ⟨3, 4, by decide, rfl⟩⟩
  have hσ3 : σ ^ 3 = 1 := Subtype.ext <| Equiv.ext fun i ↦ by
    rw [SubmonoidClass.coe_pow, Subgroup.coe_one]
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_one,
      Function.comp_apply, id_eq, σ, s₁]
    fin_cases i <;> decide
  have hτ2 : τ ^ 2 = 1 := Subtype.ext <| Equiv.ext fun i ↦ by
    rw [SubmonoidClass.coe_pow, Subgroup.coe_one]
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_one,
      Function.comp_apply, id_eq, τ, s₂]
    fin_cases i <;> decide
  have hconj : τ * σ * τ⁻¹ = σ⁻¹ := Subtype.ext <| Equiv.ext fun i ↦ by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv, InvMemClass.coe_inv]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, mul_inv_rev, Equiv.swap_inv, σ, τ, s₁, s₂]
    fin_cases i <;> decide
  refine ⟨zpowers σ ⊔ zpowers τ,
    isPiGroup_sup_zpowers_of_pow_three_pow_two hσ3 hτ2 hconj, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨σ, mem_sup_left (mem_zpowers σ), by decide⟩
  · exact ⟨σ, mem_sup_left (mem_zpowers σ), by decide⟩
  · exact ⟨σ, mem_sup_left (mem_zpowers σ), by decide⟩
  · exact ⟨τ, mem_sup_right (mem_zpowers τ), by decide⟩
  · exact ⟨τ, mem_sup_right (mem_zpowers τ), by decide⟩

/-- Sharpness of solvability in Hall's containment theorem: in `A₅`, the `{2, 3}`-subgroup
`⟨(0 1 2)⟩ ⊔ ⟨(0 1)(3 4)⟩ ≅ S₃` has no fixed point on `Fin 5`, hence lies in no conjugate of the
Hall `{2, 3}`-subgroup `stabilizer A₅ 4 ≅ A₄`. -/
example : ∃ H K : Subgroup (alternatingGroup (Fin 5)),
    IsHallFor {2, 3} H ∧ IsPiGroup {2, 3} K ∧
      ¬ ∃ g : alternatingGroup (Fin 5), K ≤ MulAut.conj g • H := by
  let H := MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)
  obtain ⟨K, hKpi, hKnofix⟩ := exists_isPiGroup_no_fixed_point_fin_five
  refine ⟨H, K, ?_, hKpi, ?_⟩
  · rw [isHallFor_iff, card_stabilizer_fin_five, index_stabilizer_fin_five]
    refine ⟨fun p hp hd ↦ ?_, fun p hp hd hp23 ↦ ?_⟩
    · have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hd
      interval_cases p
      all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide) |
        exact absurd hd (by decide)
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hd
      simp [hp5] at hp23
  · rintro ⟨g, hg⟩
    obtain ⟨k, hkK, hkfix⟩ := hKnofix (g • (4 : Fin 5))
    have hkH : g⁻¹ * k * g ∈ H := (mem_conj_smul g H k).mp (hg hkK)
    have h1 : (g⁻¹ * k * g) • (4 : Fin 5) = 4 := MulAction.mem_stabilizer_iff.mp hkH
    refine hkfix ?_
    calc k • (g • (4 : Fin 5)) = g • ((g⁻¹ * k * g) • (4 : Fin 5)) := by simp [mul_smul]
      _ = g • (4 : Fin 5) := by rw [h1]

/-- Sharpness of `[Finite G]` in Hall's existence theorem and solvability equivalence:
`Multiplicative ℤ` is abelian (hence solvable) yet has no Hall `{2}`-subgroup and no
`p`-complement for any prime `p`. -/
example : Group.IsSolvable (Multiplicative ℤ) ∧
    (¬ ∃ H : Subgroup (Multiplicative ℤ), IsHallFor {2} H) ∧
    ∀ p : ℕ, p.Prime → ¬ ∃ H : Subgroup (Multiplicative ℤ), IsHallFor {p}ᶜ H := by
  refine ⟨inferInstance, fun ⟨H, hH⟩ ↦ ?_, fun p hp ⟨H, hH⟩ ↦ ?_⟩
  · have : Finite (Multiplicative ℤ) :=
      hH.finite Nat.prime_two rfl Nat.prime_three (by decide)
    exact not_finite (Multiplicative ℤ)
  · by_cases hp2 : p = 2
    · subst hp2
      have : Finite (Multiplicative ℤ) :=
        hH.finite Nat.prime_three (by decide) Nat.prime_two (by simp)
      exact not_finite (Multiplicative ℤ)
    · have : Finite (Multiplicative ℤ) :=
        hH.finite Nat.prime_two (by simpa [eq_comm] using hp2) hp (by simp)
      exact not_finite (Multiplicative ℤ)

end Examples

end TauCeti
