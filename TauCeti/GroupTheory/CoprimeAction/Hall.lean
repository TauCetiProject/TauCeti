/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Hall
public import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Complement.Conjugacy
import TauCeti.GroupTheory.Complement.Local
import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.CoprimeAction.FixedPoints
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal

/-!
# Hall's theorem for a coprime action

Let a group `A` act by automorphisms on a solvable group `G`, with `|A|` and `|G|` coprime, and let
`π` be a set of primes. Hall's theorem on the Hall `π`-subgroups of `G` holds `A`-equivariantly:
the `A`-invariant Hall `π`-subgroups of `G` exist, contain all `A`-invariant `π`-subgroups of `G`,
and are permuted transitively by the fixed points `C_G(A)`. For `A = 1` this is Hall's theorem
itself. No solvability is asked of `A`.

A subgroup `H` is `A`-invariant if `a • H = H` for all `a : A`, for the pointwise action.

The core of the proof is that an `A`-invariant `π`-subgroup `U` lies in a conjugate of a given
`A`-invariant Hall `π`-subgroup `H` by an element of `C_G(A)`. By induction on `|G|` this holds
modulo a nontrivial normal `p`-subgroup `N`, the `p`-core for a suitable prime `p`, since the fixed
points of `G ⧸ N` are the images of those of `G`; so `U ≤ H N` after replacing `H` by a conjugate.
If `p ∈ π`, then `N ≤ H`. Otherwise `U` and `H ⊓ N U` are `A`-invariant complements of `N` in
`N U`, so they are conjugate in `N`, hence by a fixed point in `N`.

## Main results

* `TauCeti.exists_isHallFor_forall_smul_eq_of_coprime`: an `A`-invariant Hall `π`-subgroup exists.
* `TauCeti.IsPiGroup.exists_isHallFor_le_forall_smul_eq_of_coprime`: an `A`-invariant `π`-subgroup
  lies in an `A`-invariant Hall `π`-subgroup.
* `TauCeti.IsHallFor.exists_mem_fixedPoints_le_conj_smul_of_coprime`: an `A`-invariant `π`-subgroup
  lies in a conjugate of any given `A`-invariant Hall `π`-subgroup by an element of `C_G(A)`.
* `TauCeti.IsHallFor.exists_mem_fixedPoints_conj_smul_eq_of_coprime`: `A`-invariant Hall
  `π`-subgroups are conjugate by an element of `C_G(A)`.

The companion statement on the fixed points of quotients is
`TauCeti.map_mk'_fixedPoints_subgroup_of_coprime`.

## References

* H. Bender and G. Glauberman, *Local Analysis for the Odd Order Theorem*, London Mathematical
  Society Lecture Note Series 188, Cambridge University Press, 1994, Chapter I, Proposition 1.5.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, 2008, Chapter 3.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {A G : Type*} [Group A] [Group G] [MulDistribMulAction A G] {π : Set ℕ}

/-- The conjugate of an `A`-invariant subgroup by a fixed point of `A` is `A`-invariant. -/
private theorem smul_conj_smul_eq_of_mem_fixedPoints {H : Subgroup G} (hH : ∀ a : A, a • H = H)
    {c : G} (hc : c ∈ FixedPoints.subgroup A G) (a : A) :
    a • MulAut.conj c • H = MulAut.conj c • H := by
  rw [Subgroup.smul_conj_smul, hH, (FixedPoints.mem_subgroup A G c).1 hc a]

/-- The image in `G ⧸ N` of an `A`-invariant subgroup is `A`-invariant. -/
private theorem smul_map_mk'_eq {N : Subgroup G} [N.Normal] [MulAction.QuotientAction A N]
    {H : Subgroup G} (hH : ∀ a : A, a • H = H) (a : A) :
    a • H.map (QuotientGroup.mk' N) = H.map (QuotientGroup.mk' N) := by
  conv_rhs => rw [← hH a]
  exact (Subgroup.map_map _ _ _).trans
    (Subgroup.map_map H (QuotientGroup.mk' N) (MulDistribMulAction.toMonoidEnd A G a)).symm

/-- The last step of the induction for `IsHallFor.exists_mem_fixedPoints_le_conj_smul_of_coprime`:
an `A`-invariant `π`-subgroup `U` in `H N`, for an `A`-invariant `π`-subgroup `H` and an
`A`-invariant solvable normal `πᶜ`-subgroup `N`, lies in a conjugate of `H` by an element of
`C_G(A)`. -/
private theorem IsPiGroup.exists_mem_fixedPoints_le_conj_smul_of_le_sup
    (hcop : Nat.Coprime (Nat.card A) (Nat.card G)) {H U N : Subgroup G} [N.Normal]
    [Group.IsSolvable N] (hH : IsPiGroup π H) (hU : IsPiGroup π U) (hN : IsPiGroup πᶜ N)
    (hHA : ∀ a : A, a • H = H) (hUA : ∀ a : A, a • U = U) (hNA : ∀ a : A, a • N = N)
    (hle : U ≤ H ⊔ N) : ∃ c ∈ FixedPoints.subgroup A G, U ≤ MulAut.conj c • H := by
  have hcopN {K : Subgroup G} (hK : IsPiGroup π K) : Nat.Coprime (Nat.card N) (Nat.card K) :=
    Nat.coprime_of_dvd fun p hp hd hd' => isPiGroup_iff.1 hN p hp hd (isPiGroup_iff.1 hK p hp hd')
  have hNH : Disjoint N H := Subgroup.disjoint_of_coprime_natCard (hcopN hH)
  -- `U` and `V = H ⊓ N U` are complements of `N` in `N U`, hence conjugate in `N`.
  have hV : N.IsLocalComplement (H ⊓ (N ⊔ U)) (N ⊔ U) :=
    Subgroup.IsLocalComplement.restrict (H := N ⊔ H) ⟨hNH.eq_bot, rfl⟩ le_sup_left
      (sup_le le_sup_left (sup_comm H N ▸ hle))
  have hconj := hV.exists_mem_conj_smul_eq_of_coprime
    (hcopN (hH.to_le inf_le_left)) (.inl inferInstance)
    ⟨(Subgroup.disjoint_of_coprime_natCard (hcopN hU)).eq_bot, rfl⟩
  -- Both are `A`-invariant, so a fixed point in `N` conjugates one to the other.
  obtain ⟨c, hc, hcU⟩ := exists_mem_inf_fixedPoints_subgroup_conj_smul_eq_of_coprime
    (hcop.coprime_dvd_right N.card_subgroup_dvd_card) (.inr ‹_›) hNA
    (fun a => by rw [Subgroup.smul_inf, Subgroup.smul_sup, hHA, hNA, hUA]) hUA hconj
  exact ⟨c, hc.2, hcU ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.2 inf_le_left⟩

/-- The case of a finite group `G` of `IsHallFor.exists_mem_fixedPoints_le_conj_smul_of_coprime`. -/
private theorem IsHallFor.exists_mem_fixedPoints_le_conj_smul_of_coprime_of_finite {n : ℕ}
    {G : Type*} [Group G] [MulDistribMulAction A G] [Finite G] [Group.IsSolvable G]
    (hn : Nat.card G = n) (hcop : Nat.Coprime (Nat.card A) (Nat.card G)) {H U : Subgroup G}
    (hH : IsHallFor π H) (hU : IsPiGroup π U) (hHA : ∀ a : A, a • H = H)
    (hUA : ∀ a : A, a • U = U) :
    ∃ c ∈ FixedPoints.subgroup A G, U ≤ MulAut.conj c • H := by
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  cases subsingleton_or_nontrivial G with
  | inl _ => exact ⟨1, one_mem _, fun x _ => by rw [Subsingleton.elim x 1]; exact one_mem _⟩
  | inr _ =>
    -- A minimal normal subgroup is a `p`-group, so the `p`-core `N` is not trivial.
    obtain ⟨M, hM, -⟩ := Subgroup.exists_isMinimalNormal_le (M := (⊤ : Subgroup G)) top_ne_bot
    have := hM.normal
    have hMp : IsPiGroup {Monoid.exponent M} M := (isPiGroup_singleton_iff hM.prime_exponent).2
      (IsPGroup.of_exponent_dvd_pow (n := 1) (by rw [pow_one]))
    let N : Subgroup G := piCore {Monoid.exponent M} G
    have hN : IsPiGroup {Monoid.exponent M} N := isPiGroup_piCore _ G
    have hNbot : N ≠ ⊥ := ne_bot_of_le_ne_bot hM.ne_bot (le_piCore hMp)
    have hNA (a : A) : a • N = N :=
      Subgroup.characteristic_iff_map_eq.1 inferInstance (MulDistribMulAction.toMulEquiv G a)
    have : MulAction.QuotientAction A N := MulAction.quotientAction_of_smul_mem fun a b hb =>
      hNA a ▸ Subgroup.smul_mem_pointwise_smul b a N hb
    have hcopN := hcop.coprime_dvd_right N.card_subgroup_dvd_card
    -- By induction, `U` lies in `H N` after conjugating `H` by a fixed point `c`.
    obtain ⟨c', hc', hle⟩ := ih _ (hn ▸ N.card_quotient_lt_card_of_ne_bot hNbot) (G := G ⧸ N) rfl
      (hcop.coprime_dvd_right N.card_quotient_dvd_card)
      (hH.map (QuotientGroup.mk'_surjective N)) (hU.map (QuotientGroup.mk' N))
      (smul_map_mk'_eq hHA) (smul_map_mk'_eq hUA)
    rw [← map_mk'_fixedPoints_subgroup_of_coprime N hcopN (.inr inferInstance)] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    replace hle := Subgroup.map_le_map_iff.1
      (hle.trans_eq (Subgroup.map_map_conj H (QuotientGroup.mk' N) c).symm)
    rw [QuotientGroup.ker_mk'] at hle
    have hHc : IsHallFor π (MulAut.conj c • H) := hH.map (MulAut.conj c).surjective
    by_cases hp : Monoid.exponent M ∈ π
    · -- `N` is a `π`-group, so it lies in the conjugate of `H`.
      have hNπ := hN.mono (Set.singleton_subset_iff.2 hp)
      exact ⟨c, hc, hle.trans (hHc.eq_of_le (hHc.isPiGroup.to_sup_of_normal_right hNπ)
        le_sup_left).ge⟩
    · obtain ⟨d, hd, hdU⟩ := hHc.isPiGroup.exists_mem_fixedPoints_le_conj_smul_of_le_sup hcop hU
        (hN.mono (Set.singleton_subset_iff.2 hp)) (smul_conj_smul_eq_of_mem_fixedPoints hHA hc)
        hUA hNA hle
      exact ⟨d * c, mul_mem hd hc, by rwa [map_mul, mul_smul]⟩

/-- **An `A`-invariant `π`-subgroup lies in a conjugate of any `A`-invariant Hall `π`-subgroup by an
element of `C_G(A)`**, for an action of `A` on a solvable group `G` of coprime order. This contains
both the statement that `A`-invariant `π`-subgroups lie in `A`-invariant Hall `π`-subgroups and the
conjugacy of the latter under `C_G(A)`. -/
theorem IsHallFor.exists_mem_fixedPoints_le_conj_smul_of_coprime [Group.IsSolvable G]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card G)) {H U : Subgroup G} (hH : IsHallFor π H)
    (hU : IsPiGroup π U) (hHA : ∀ a : A, a • H = H) (hUA : ∀ a : A, a • U = U) :
    ∃ c ∈ FixedPoints.subgroup A G, U ≤ MulAut.conj c • H := by
  obtain hG | rfl | rfl := Subgroup.finite_or_eq_bot_or_eq_top_of_coprime
    (hH.coprime_card_index hH.isPiGroup)
  · exact hH.exists_mem_fixedPoints_le_conj_smul_of_coprime_of_finite rfl hcop hU hHA hUA
  · exact ⟨1, one_mem _, by rw [← hH.eq_of_le hU bot_le]; exact bot_le⟩
  · exact ⟨1, one_mem _, by simp⟩

/-- **`A`-invariant Hall `π`-subgroups are conjugate by an element of `C_G(A)`**, for an action of
`A` on a solvable group `G` of coprime order. -/
theorem IsHallFor.exists_mem_fixedPoints_conj_smul_eq_of_coprime [Group.IsSolvable G]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card G)) {H K : Subgroup G} (hH : IsHallFor π H)
    (hK : IsHallFor π K) (hHA : ∀ a : A, a • H = H) (hKA : ∀ a : A, a • K = K) :
    ∃ c ∈ FixedPoints.subgroup A G, MulAut.conj c • H = K := by
  obtain ⟨c, hc, hle⟩ :=
    hH.exists_mem_fixedPoints_le_conj_smul_of_coprime hcop hK.isPiGroup hHA hKA
  exact ⟨c, hc, (hK.eq_of_le (hH.map (MulAut.conj c).surjective).isPiGroup hle).symm⟩

variable (A G π) in
/-- **An `A`-invariant Hall `π`-subgroup exists**, for an action of `A` on a finite solvable group
`G` of coprime order. -/
theorem exists_isHallFor_forall_smul_eq_of_coprime [Finite G] [Group.IsSolvable G]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card G)) :
    ∃ H : Subgroup G, IsHallFor π H ∧ ∀ a : A, a • H = H := by
  obtain ⟨H, hH⟩ := exists_isHallFor_of_isSolvable G π
  -- For the trivial group of operators, any two Hall `π`-subgroups are conjugate.
  obtain ⟨x, hx⟩ := exists_forall_smul_conj_smul_eq_of_coprime hcop (.inr ‹_›) (H := H) fun a => by
    obtain ⟨x, -, hx⟩ := hH.exists_mem_fixedPoints_conj_smul_eq_of_coprime
      (A := (⊥ : Subgroup (MulAut G))) (by simp)
      (hH.map (MulDistribMulAction.toMulEquiv G a).surjective)
      (fun b => Subsingleton.elim b 1 ▸ one_smul _ _)
      fun b => Subsingleton.elim b 1 ▸ one_smul _ _
    exact ⟨x, hx.symm⟩
  exact ⟨MulAut.conj x • H, hH.map (MulAut.conj x).surjective, hx⟩

/-- **An `A`-invariant `π`-subgroup lies in an `A`-invariant Hall `π`-subgroup**, for an action of
`A` on a finite solvable group `G` of coprime order. -/
theorem IsPiGroup.exists_isHallFor_le_forall_smul_eq_of_coprime [Finite G] [Group.IsSolvable G]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card G)) {U : Subgroup G} (hU : IsPiGroup π U)
    (hUA : ∀ a : A, a • U = U) :
    ∃ H : Subgroup G, IsHallFor π H ∧ U ≤ H ∧ ∀ a : A, a • H = H := by
  obtain ⟨H, hH, hHA⟩ := exists_isHallFor_forall_smul_eq_of_coprime A G π hcop
  obtain ⟨c, hc, hle⟩ := hH.exists_mem_fixedPoints_le_conj_smul_of_coprime hcop hU hHA hUA
  exact ⟨MulAut.conj c • H, hH.map (MulAut.conj c).surjective, hle,
    smul_conj_smul_eq_of_mem_fixedPoints hHA hc⟩

end TauCeti
