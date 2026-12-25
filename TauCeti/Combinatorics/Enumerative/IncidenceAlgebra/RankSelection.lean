/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.WithBotTop
public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.Order.Grade.FlagVector
import Mathlib.Order.DiscreteOrder
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MobiusChains
import TauCeti.Combinatorics.Enumerative.PPartition.LowerSet
import TauCeti.Order.Chain
import TauCeti.Order.Interval.Finset.Basic
import TauCeti.Order.UpperLower

/-!
# Rank-selected Möbius functions and the Boolean lattice

For an `ℕ`-graded poset `P` and a finite set `S : Finset ℕ` of grades, let `P_S = RankSelect P S`
be the rank-selected subposet `{t : P // grade ℕ t ∈ S}` and let `WithBotTop P_S` be `P_S` with a
new least element `⊥` and a new greatest element `⊤` adjoined. Applying Philip Hall's theorem
(`TauCeti.altChains_eq_mu`) to `WithBotTop P_S` expresses `μ(⊥, ⊤)` as an alternating sum over the
chains of `P_S`, which group by their grade sets `T ⊆ S` into the flag f-vector values
`flagF P T`. This yields Stanley's identity

`flagH P S = -(-1)^#S * μ_{WithBotTop P_S}(⊥, ⊤)`

(`TauCeti.flagH_eq_neg_one_pow_mul_mu`) and its inverted form for `μ(⊥, ⊤)` over any ring
(`TauCeti.mu_withBotTop_rankSelect`).

For the Boolean lattice `Finset (Fin n)`, graded by cardinality, viewing `Finset (Fin n)` as the
lattice of lower sets of the `n`-element antichain (`LowerSet.orderIsoFinset`) transfers Stanley's
theorem on the flag h-vector of a lattice of lower sets
(`TauCeti.flagH_lowerSet_eq_natCard_linearExtension`) to `Finset (Fin n)`: for every `S` with all
elements at most `n`, `flagF (Finset (Fin n)) S` counts the permutations of `Fin n` with shifted
descent set contained in `S` (`TauCeti.flagF_finset`), `flagH (Finset (Fin n)) S` counts those with
shifted descent set equal to `S` (`TauCeti.flagH_finset`), and the Möbius value `μ(⊥, ⊤)` in the
rank-selected Boolean lattice with new bounds adjoined is `-(-1)^#S` times that count
(`TauCeti.mu_withBotTop_rankSelect_finset`).

## Main results

* `TauCeti.flagH_eq_neg_one_pow_mul_mu`: `flagH P S = -(-1)^#S * μ(⊥, ⊤)` in
  `WithBotTop (RankSelect P S)` [Stanley, EC1 (3.54)].
* `TauCeti.mu_withBotTop_rankSelect`: `μ(⊥, ⊤) = -(-1)^#S * flagH P S` over any ring.
* `TauCeti.flagF_finset`, `TauCeti.flagH_finset`: the flag f- and h-vectors of `Finset (Fin n)`
  in terms of permutations counted by their shifted descent sets [Stanley, EC1 Cor. 3.13.2].
* `TauCeti.mu_withBotTop_rankSelect_finset`: `μ(⊥, ⊤)` in
  `WithBotTop (RankSelect (Finset (Fin n)) S)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.13, (3.54) and
  Corollary 3.13.2.
* M. L. Wachs, *Poset topology: tools and applications*, §3.4 and Example 3.4.3.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra

section RankSelection

/-- Grouping the chains of `RankSelect P S` by their sets of grades expresses `μ(⊥, ⊤)` in
`WithBotTop (RankSelect P S)` as `∑_{T ⊆ S} (-1)^(#T + 1) * flagF P T`. -/
private theorem mu_withBotTop_rankSelect_eq_sum_flagF (P : Type*) [PartialOrder P]
    [GradeOrder ℕ P] (S : Finset ℕ) [LocallyFiniteOrder (WithBotTop (RankSelect P S))]
    [DecidableEq (WithBotTop (RankSelect P S))] :
    mu ℤ (⊥ : WithBotTop (RankSelect P S)) ⊤ =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (T.card + 1) * (flagF P T : ℤ) := by
  classical
  let Q := RankSelect P S
  have : Finite (WithBotTop Q) := Finite.of_locallyFiniteOrder_of_boundedOrder
  have : Finite Q := Finite.of_injective WithBotTop.coe WithBotTop.coe_injective
  have : Fintype Q := Fintype.ofFinite Q
  rw [mu_withBotTop_eq_sum_chains, ← sum_fiberwise_of_maps_to
    (g := fun C : Finset Q => C.image (fun x : Q => grade ℕ (x : P))) (t := S.powerset)
    (fun C _ => mem_powerset.2 fun k hk => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hk; exact x.property)]
  refine sum_congr rfl fun T hT => ?_
  have hcard : ∀ C ∈ ((univ : Finset Q).powerset.filter
      (fun C : Finset Q => IsChain (· ≤ ·) (C : Set Q))).filter
      (fun C => C.image (fun x : Q => grade ℕ (x : P)) = T),
      (-1 : ℤ) ^ (#C + 1) = (-1 : ℤ) ^ (T.card + 1) := by
    intro C hC
    obtain ⟨hC1, hCT⟩ := mem_filter.1 hC
    have hch : IsChain (· ≤ ·) (C : Set Q) := (mem_filter.1 hC1).2
    have hinj : (C : Set Q).InjOn (fun x : Q => grade ℕ (x : P)) :=
      hch.injOn_of_strictMonoOn
        (((grade_strictMono : StrictMono (grade ℕ : P → ℕ)).comp
          (Subtype.val_strictMono _)).strictMonoOn _)
    rw [← hCT, card_image_of_injOn hinj]
  rw [sum_congr rfl hcard, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  rw [flagF_eq_natCard_subtype P (p := fun x => grade ℕ x ∈ S)
    (fun _ hx => mem_powerset.1 hT hx), Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext C
  simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_univ]
  rfl

/-- **Stanley's rank-selection Möbius formula** [EC1, (3.54)]: for an `ℕ`-graded poset `P` and any
finite set `S` of grades such that `WithBotTop (RankSelect P S)` is locally finite,
`flagH P S = -(-1)^#S * μ(⊥, ⊤)` in `WithBotTop (RankSelect P S)`. -/
theorem flagH_eq_neg_one_pow_mul_mu (P : Type*) [PartialOrder P] [GradeOrder ℕ P] (S : Finset ℕ)
    [LocallyFiniteOrder (WithBotTop (RankSelect P S))]
    [DecidableEq (WithBotTop (RankSelect P S))] :
    flagH P S = -(-1 : ℤ) ^ S.card * mu ℤ (⊥ : WithBotTop (RankSelect P S)) ⊤ := by
  rw [mu_withBotTop_rankSelect_eq_sum_flagF, flagH_def, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hTS : T ⊆ S := mem_powerset.1 hT
  have h1 : (-1 : ℤ) ^ T.card * (-1) ^ T.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsign : -(-1 : ℤ) ^ S.card * (-1 : ℤ) ^ (T.card + 1) = (-1 : ℤ) ^ (S \ T).card := by
    rw [card_sdiff_of_subset hTS]
    have hadd : S.card - T.card + T.card = S.card := Nat.sub_add_cancel (card_le_card hTS)
    calc -(-1 : ℤ) ^ S.card * (-1 : ℤ) ^ (T.card + 1)
        = (-1 : ℤ) ^ (S.card - T.card + T.card) * (-1 : ℤ) ^ T.card := by
            rw [hadd, pow_succ]; ring
      _ = (-1 : ℤ) ^ (S.card - T.card) * ((-1 : ℤ) ^ T.card * (-1 : ℤ) ^ T.card) := by
            rw [pow_add, mul_assoc]
      _ = (-1 : ℤ) ^ (S.card - T.card) := by rw [h1, mul_one]
  rw [← mul_assoc, hsign]

/-- **Möbius function of a rank-selected poset with new bounds adjoined** [Stanley, EC1 (3.54)]:
over any ring `𝕜`, `μ(⊥, ⊤) = -(-1)^#S * flagH P S` in `WithBotTop (RankSelect P S)`. -/
theorem mu_withBotTop_rankSelect {𝕜 : Type*} [Ring 𝕜] (P : Type*) [PartialOrder P]
    [GradeOrder ℕ P] (S : Finset ℕ) [LocallyFiniteOrder (WithBotTop (RankSelect P S))]
    [DecidableEq (WithBotTop (RankSelect P S))] :
    mu 𝕜 (⊥ : WithBotTop (RankSelect P S)) ⊤ = -(-1 : 𝕜) ^ S.card * (flagH P S : 𝕜) := by
  have hint : mu ℤ (⊥ : WithBotTop (RankSelect P S)) ⊤ = -(-1 : ℤ) ^ S.card * flagH P S := by
    have h := congrArg (-(-1 : ℤ) ^ S.card * ·) (flagH_eq_neg_one_pow_mul_mu P S)
    have h1 : (-1 : ℤ) ^ S.card * (-1) ^ S.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc mu ℤ (⊥ : WithBotTop (RankSelect P S)) ⊤
        = (-(-1 : ℤ) ^ S.card * (-(-1 : ℤ) ^ S.card)) *
            mu ℤ (⊥ : WithBotTop (RankSelect P S)) ⊤ := by
          have : -(-1 : ℤ) ^ S.card * -(-1 : ℤ) ^ S.card = 1 := by
            rw [neg_mul_neg, h1]
          rw [this, one_mul]
      _ = -(-1 : ℤ) ^ S.card * flagH P S := by rw [mul_assoc, ← h]
  simpa only [map_neg, map_mul, map_pow, map_one, map_intCast, eq_intCast] using
    (map_mu (Int.castRingHom 𝕜) (map_one _) (⊥ : WithBotTop (RankSelect P S)) ⊤).symm.trans
      (congrArg (Int.castRingHom 𝕜) hint)

end RankSelection

section BooleanLattice

/-- A copy of `Fin n` carrying the discrete partial order, so that its lower sets are all subsets
and its linear extensions are all permutations of `Fin n`. -/
private structure AntichainFin (n : ℕ) where
  val : Fin n

private instance (n : ℕ) : PartialOrder (AntichainFin n) := ⊥

private instance (n : ℕ) : IsDiscreteOrder (AntichainFin n) := isDiscreteOrder_bot

private def antichainFinEquiv (n : ℕ) : AntichainFin n ≃ Fin n where
  toFun := AntichainFin.val
  invFun := AntichainFin.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance (n : ℕ) : Fintype (AntichainFin n) :=
  Fintype.ofEquiv (Fin n) (antichainFinEquiv n).symm

/-- Order isomorphism between the lower sets of the `n`-element antichain and `Finset (Fin n)`. -/
private noncomputable def lowerSetAntichainEquiv (n : ℕ) :
    LowerSet (AntichainFin n) ≃o Finset (Fin n) :=
  (LowerSet.orderIsoFinset (AntichainFin n)).trans
    { toEquiv := (antichainFinEquiv n).finsetCongr
      map_rel_iff' := Finset.map_subset_map }

private theorem antichainFin_strictMono {n : ℕ} {β : Type*} [Preorder β] (f : AntichainFin n → β) :
    StrictMono f := fun _ _ hab =>
  absurd (IsDiscreteOrder.eq_of_le hab.le) hab.ne

private theorem card_antichainFin (n : ℕ) : Fintype.card (AntichainFin n) = n := by
  rw [Fintype.card_congr (antichainFinEquiv n), Fintype.card_fin]

/-- Linear extensions of the `n`-element antichain correspond to permutations of `Fin n`,
preserving the shifted descent set of the label word. -/
private theorem natCard_antichainFin_eq_card_perm (n : ℕ) (p : Finset ℕ → Prop)
    [DecidablePred p] :
    Nat.card {w : Fin (Fintype.card (AntichainFin n)) ≃ AntichainFin n //
        StrictMono w.symm ∧ p (descentSubset (AntichainFin.val ∘ w))} =
      #{π : Equiv.Perm (Fin n) | p (descentSubset ⇑π)} := by
  let e : (Fin (Fintype.card (AntichainFin n)) ≃ AntichainFin n) ≃ Equiv.Perm (Fin n) :=
    Equiv.equivCongr (finCongr (card_antichainFin n)) (antichainFinEquiv n)
  have hcomp (w : Fin (Fintype.card (AntichainFin n)) ≃ AntichainFin n) :
      descentSubset (AntichainFin.val ∘ w) = descentSubset ⇑(e w) := by
    have hfun : AntichainFin.val ∘ w = ⇑(e w) ∘ finCongr (card_antichainFin n) := by
      ext i; simp [e, antichainFinEquiv]
    ext s
    simp only [hfun, mem_descentSubset, mem_descentSet, Function.comp_apply, finCongr_apply,
      Fin.cast_mk]
    exact exists_congr fun i => and_congr_left' <|
      ⟨fun ⟨hi, hlt⟩ => ⟨by have := card_antichainFin n; omega, hlt⟩,
        fun ⟨hi, hlt⟩ => ⟨by have := card_antichainFin n; omega, hlt⟩⟩
  rw [Nat.card_congr (e.subtypeEquiv (q := fun π : Equiv.Perm (Fin n) => p (descentSubset ⇑π))
    fun w => by simp [antichainFin_strictMono, hcomp]), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- **The flag f-vector of the Boolean lattice**: for `S` with all elements at most `n`, the number
of chains of subsets of `Fin n` whose cardinalities are `S` is the number of permutations of
`Fin n` whose shifted descent set (`TauCeti.descentSubset`) is contained in `S`. -/
theorem flagF_finset (n : ℕ) {S : Finset ℕ} (hS : ∀ a ∈ S, a ≤ n) :
    flagF (Finset (Fin n)) S = #{π : Equiv.Perm (Fin n) | descentSubset ⇑π ⊆ S} := by
  rw [← (lowerSetAntichainEquiv n).flagF_eq S, flagF_eq_natCard,
    natCard_lowerSet_chain_eq_natCard_linearExtension (ω := AntichainFin.val)
      (antichainFinEquiv n).injective (antichainFin_strictMono _)
      (by simpa only [card_antichainFin] using hS)]
  exact natCard_antichainFin_eq_card_perm n (· ⊆ S)

/-- **The flag h-vector of the Boolean lattice** [Stanley, EC1 Cor. 3.13.2]: for `S` with all
elements at most `n`, `flagH (Finset (Fin n)) S` is the number of permutations of `Fin n` whose
shifted descent set (`TauCeti.descentSubset`) is equal to `S`. -/
theorem flagH_finset (n : ℕ) {S : Finset ℕ} (hS : ∀ a ∈ S, a ≤ n) :
    flagH (Finset (Fin n)) S = #{π : Equiv.Perm (Fin n) | descentSubset ⇑π = S} := by
  rw [← (lowerSetAntichainEquiv n).flagH_eq S,
    flagH_lowerSet_eq_natCard_linearExtension (ω := AntichainFin.val)
      (antichainFinEquiv n).injective (antichainFin_strictMono _)
      (by simpa only [card_antichainFin] using hS),
    natCard_antichainFin_eq_card_perm n (· = S)]

/-- **Möbius function of the rank-selected Boolean lattice** [Stanley, EC1 Cor. 3.13.2]: for `S`
with all elements at most `n`, the Möbius value `μ(⊥, ⊤)` in
`WithBotTop (RankSelect (Finset (Fin n)) S)` is `-(-1)^#S` times the number of permutations of
`Fin n` with shifted descent set `S`. -/
theorem mu_withBotTop_rankSelect_finset {𝕜 : Type*} [Ring 𝕜] (n : ℕ) {S : Finset ℕ}
    (hS : ∀ a ∈ S, a ≤ n)
    [LocallyFiniteOrder (WithBotTop (RankSelect (Finset (Fin n)) S))]
    [DecidableEq (WithBotTop (RankSelect (Finset (Fin n)) S))] :
    mu 𝕜 (⊥ : WithBotTop (RankSelect (Finset (Fin n)) S)) ⊤ =
      -(-1 : 𝕜) ^ S.card * (#{π : Equiv.Perm (Fin n) | descentSubset ⇑π = S} : 𝕜) := by
  rw [mu_withBotTop_rankSelect, flagH_finset n hS, Int.cast_natCast]

end BooleanLattice

end TauCeti
