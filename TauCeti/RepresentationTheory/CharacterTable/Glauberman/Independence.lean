/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import TauCeti.GroupTheory.CompositionSeries.Diamond
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Transport
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.PGroup
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Step
import TauCeti.RepresentationTheory.CharacterTable.ModPrime

/-!
# Independence of Glauberman's construction from the composition series

Let a finite solvable group `S` act on a finite group `Γ` with coprime orders. Glauberman's
character `Λ(θ)` of `Γ`, for an irreducible character `θ` of `C_Γ(S)`, is defined along a
composition series of `S` (`TauCeti.GroupCompositionSeries.glaubermanLift`). This file proves that
it does not depend on the series, and that for cyclic `S` it is the inverse of the cyclic
correspondence (Glauberman 1968, Theorem 4 (b), (c), p. 1478).

For cyclic `S` this follows from the composition of two steps inside a cyclic factor
(`TauCeti.glaubermanStep_glaubermanStep`). For solvable `S`, two series with different first terms
`U₁`, `U₂` are compared through `U₁ ⊓ U₂`: if `|S : U₁|` and `|S : U₂|` are different primes,
`S ⧸ (U₁ ⊓ U₂)` is cyclic and both routes from `S` to `U₁ ⊓ U₂` are the step of that cyclic factor;
if they are the same prime `p`, both routes restrict to `± θ` modulo `p`, which determines `θ`.

## Main results

* `TauCeti.GroupCompositionSeries.glaubermanLift_eq_glaubermanLift`: the character `Λ(θ)` is the
  same for any two composition series of a solvable group.
* `TauCeti.GroupCompositionSeries.glaubermanLift_eq_cyclicCorrespondentInv`: for cyclic `S`, `Λ(θ)`
  is the inverse cyclic correspondent of `θ`, for every composition series.
* `TauCeti.GroupCompositionSeries.glaubermanLift_apply_of_smul_eq`: for the trivial action,
  `Λ(θ) = θ`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 4 (b), (c), p. 1478.
-/

public section

open Subgroup

namespace TauCeti

section Group

variable {S : Type*} [Group S]

/-- A composition factor of a solvable group is cyclic of prime order. -/
private theorem isCyclic_and_prime_of_isCompositionStep [Group.IsSolvable S] {U T : Subgroup S}
    [hN : (U.subgroupOf T).Normal] (h : U.IsCompositionStep T) :
    IsCyclic (T ⧸ U.subgroupOf T) ∧ (U.relIndex T).Prime := by
  have hsimple : IsSimpleGroup (T ⧸ U.subgroupOf T) := h.isSimpleGroup_quotient
  let : CommGroup (T ⧸ U.subgroupOf T) :=
    { mul_comm := IsSimpleGroup.comm_iff_isSolvable.2 inferInstance }
  refine ⟨IsSimpleGroup.isCyclic, ?_⟩
  rw [relIndex, index_eq_card]
  exact IsSimpleGroup.prime_card

/-- A solvable group with a composition series is finite. -/
private theorem finite_of_groupCompositionSeries [Group.IsSolvable S]
    (s : GroupCompositionSeries S) : Finite S := by
  have key (i : Fin (s.length + 1)) : Finite (s i) := by
    induction i using Fin.induction with
    | zero => rw [s.apply_zero]; infer_instance
    | succ i ih =>
      refine Nat.finite_of_card_ne_zero ?_
      rw [← relIndex_bot_left, ← relIndex_mul_relIndex ⊥ (s i.castSucc) _ bot_le (s.step i).lt.le,
        relIndex_bot_left]
      exact mul_ne_zero Nat.card_pos.ne'
        (isCyclic_and_prime_of_isCompositionStep (s.step i)).2.ne_zero
  have h := key (Fin.last _)
  rw [s.apply_last] at h
  exact .of_equiv _ (topEquiv (G := S)).toEquiv

/-- If `T ⧸ U₁` and `T ⧸ U₂` are cyclic of coprime orders, `T ⧸ (U₁ ⊓ U₂)` is cyclic. -/
private theorem isCyclic_quotient_inf {U₁ U₂ T : Subgroup S}
    [(U₁.subgroupOf T).Normal] [(U₂.subgroupOf T).Normal] [((U₁ ⊓ U₂).subgroupOf T).Normal]
    [IsCyclic (T ⧸ U₁.subgroupOf T)] [IsCyclic (T ⧸ U₂.subgroupOf T)]
    (hcop : (U₁.relIndex T).Coprime (U₂.relIndex T)) :
    IsCyclic (T ⧸ (U₁ ⊓ U₂).subgroupOf T) := by
  have : IsCyclic ((T ⧸ U₁.subgroupOf T) × (T ⧸ U₂.subgroupOf T)) :=
    Group.isCyclic_prod_iff.2 ⟨inferInstance, inferInstance, by
      rwa [← index_eq_card, ← index_eq_card]⟩
  let F : T ⧸ (U₁ ⊓ U₂).subgroupOf T →* (T ⧸ U₁.subgroupOf T) × (T ⧸ U₂.subgroupOf T) :=
    QuotientGroup.lift _ ((QuotientGroup.mk' _).prod (QuotientGroup.mk' _)) fun t ht ↦
      Prod.ext ((QuotientGroup.eq_one_iff _).2 ht.1) ((QuotientGroup.eq_one_iff _).2 ht.2)
  refine isCyclic_of_injective F ((injective_iff_map_eq_one _).2 fun q hq ↦ ?_)
  induction q using QuotientGroup.induction_on with
  | H t =>
    have h₁ : t ∈ U₁.subgroupOf T := (QuotientGroup.eq_one_iff t).1 (congrArg Prod.fst hq)
    have h₂ : t ∈ U₂.subgroupOf T := (QuotientGroup.eq_one_iff t).1 (congrArg Prod.snd hq)
    exact (QuotientGroup.eq_one_iff t).2 ⟨h₁, h₂⟩

end Group

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ]

/-- Two steps with factors of `p`-power order restrict to the input modulo `p`, up to one sign. -/
private theorem exists_map_glaubermanStep_glaubermanStep_eq {F : Type*} [Field F]
    (φ : integralClosure ℤ k →+* F) {p : ℕ} [Fact p.Prime] [CharP F p] {V U T : Subgroup S}
    [Finite T] [(U.subgroupOf T).Normal] [(V.subgroupOf U).Normal] [IsCyclic (T ⧸ U.subgroupOf T)]
    [IsCyclic (U ⧸ V.subgroupOf U)] (hUT : U ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) (hTU : IsPGroup p (T ⧸ U.subgroupOf T))
    (hUV : IsPGroup p (U ⧸ V.subgroupOf U)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    ∃ ε : ℤˣ, ∀ x : FixedPoints.subgroup T Γ, ∀ u v : integralClosure ℤ k,
      (u : k) = glaubermanStep V U (glaubermanStep U T μ) x → (v : k) = μ x →
        φ u = ((ε : ℤ) : F) * φ v := by
  have : Finite U := .of_injective _ (inclusion_injective hUT)
  have hη := glaubermanStep_mem_irreducibleCharacters hUT hcop hμ
  obtain ⟨ε₁, W₁, h₁⟩ := glaubermanStep_exists_sub_smul_eq_nsmul_character hTU hcop hμ
  obtain ⟨ε₂, W₂, h₂⟩ := glaubermanStep_exists_sub_smul_eq_nsmul_character hUV
    (hcop.coprime_dvd_right (card_dvd_of_le hUT)) hη
  refine ⟨ε₂ * ε₁, fun x u v hu hv ↦ ?_⟩
  have hxU := fixedPoints_subgroup_antitone S Γ hUT x.property
  let w : integralClosure ℤ k :=
    ⟨glaubermanStep U T μ x, isIntegral_apply_of_mem_irreducibleCharacters hη ⟨x, hxU⟩⟩
  rw [map_eq_sign_mul_of_sub_smul_eq_nsmul_character φ h₂ (g := ⟨x, hxU⟩) (y := w) hu rfl,
    map_eq_sign_mul_of_sub_smul_eq_nsmul_character φ h₁ (g := x) (x := w) rfl hv, Units.val_mul,
    Int.cast_mul, mul_assoc]

section Diamond

variable {U₁ U₂ T : Subgroup S} [Finite T] [(U₁.subgroupOf T).Normal] [(U₂.subgroupOf T).Normal]
  [((U₁ ⊓ U₂).subgroupOf U₁).Normal] [((U₁ ⊓ U₂).subgroupOf U₂).Normal]
  [IsCyclic (T ⧸ U₁.subgroupOf T)] [IsCyclic (T ⧸ U₂.subgroupOf T)]
  [IsCyclic (U₁ ⧸ (U₁ ⊓ U₂).subgroupOf U₁)] [IsCyclic (U₂ ⧸ (U₁ ⊓ U₂).subgroupOf U₂)]

/-- The composite of the steps from `T` to `U₁` and to `U₁ ⊓ U₂`, applied to `μ`, is the composite
of the steps from `T` to `U₂` and to `U₁ ⊓ U₂`, applied to some `μ'`. -/
private theorem exists_glaubermanStep_inf_eq (hle₁ : U₁ ≤ T) (hle₂ : U₂ ≤ T)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    ∃ μ' : Γ → k, (fun x : FixedPoints.subgroup T Γ ↦ μ' x) ∈
        irreducibleCharacters k (FixedPoints.subgroup T Γ) ∧
      glaubermanStep (U₁ ⊓ U₂) U₂ (glaubermanStep U₂ T μ') =
        glaubermanStep (U₁ ⊓ U₂) U₁ (glaubermanStep U₁ T μ) := by
  have : Finite U₁ := .of_injective _ (inclusion_injective hle₁)
  have : Finite U₂ := .of_injective _ (inclusion_injective hle₂)
  have hcop₁ := hcop.coprime_dvd_right (card_dvd_of_le hle₁)
  have hcop₂ := hcop.coprime_dvd_right (card_dvd_of_le hle₂)
  have hT₁ : T ≤ normalizer U₁ := (normal_subgroupOf_iff_le_normalizer hle₁).1 inferInstance
  have hT₂ : T ≤ normalizer U₂ := (normal_subgroupOf_iff_le_normalizer hle₂).1 inferInstance
  have hTI : T ≤ normalizer (U₁ ⊓ U₂ : Subgroup S) :=
    (normal_subgroupOf_iff_le_normalizer (inf_le_left.trans hle₁)).1 <| by
      rw [show (U₁ ⊓ U₂).subgroupOf T = U₁.subgroupOf T ⊓ U₂.subgroupOf T from comap_inf _ _ _]
      infer_instance
  have hη := glaubermanStep_mem_irreducibleCharacters hle₁ hcop hμ
  have hνT : ∀ t ∈ T, ∀ x, glaubermanStep (U₁ ⊓ U₂) U₁ (glaubermanStep U₁ T μ) (t • x) =
      glaubermanStep (U₁ ⊓ U₂) U₁ (glaubermanStep U₁ T μ) x := fun t ht ↦
    glaubermanStep_smul_of_mem_normalizer inf_le_left hcop₁ hη (hTI ht) (hT₁ ht)
      fun x _ ↦ glaubermanStep_smul_of_mem hle₁ hcop hμ ht x
  obtain ⟨η', hη', hη0, hην⟩ := exists_glaubermanStep_eq (inf_le_right : U₁ ⊓ U₂ ≤ U₂) hcop₂
    (glaubermanStep_mem_irreducibleCharacters inf_le_left hcop₁ hη)
    (fun t ht x _ ↦ hνT t (hle₂ ht) x)
    fun x ↦ glaubermanStep_apply_of_notMem_fixedPoints inf_le_left _
  obtain ⟨μ', hμ', -, hμη⟩ := exists_glaubermanStep_eq hle₂ hcop hη'
    (fun t ht x hx ↦ smul_eq_of_glaubermanStep_smul inf_le_right hcop₂ hη' (hTI ht) (hT₂ ht)
      (fun y _ ↦ by rw [hην]; exact hνT t ht y) hx) hη0
  exact ⟨μ', hμ', by rw [hμη, hην]⟩

/-- The diamond when both indices are the same prime `p`: modulo `p` and up to sign, both
composites restrict to their inputs on `C_Γ(T)`. -/
private theorem glaubermanStep_inf_eq_of_relIndex_eq {p : ℕ} [Fact p.Prime] (hle₁ : U₁ ≤ T)
    (hle₂ : U₂ ≤ T) (hsup : U₁ ⊔ U₂ = T) (h₁ : U₁.relIndex T = p) (h₂ : U₂.relIndex T = p)
    (hcop : (Nat.card Γ).Coprime (Nat.card T)) {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    glaubermanStep (U₁ ⊓ U₂) U₁ (glaubermanStep U₁ T μ) =
      glaubermanStep (U₁ ⊓ U₂) U₂ (glaubermanStep U₂ T μ) := by
  obtain ⟨μ', hμ', heq⟩ := exists_glaubermanStep_inf_eq (U₂ := U₂) hle₁ hle₂ hcop hμ
  suffices h : (fun x : FixedPoints.subgroup T Γ ↦ μ x) = fun x : FixedPoints.subgroup T Γ ↦ μ' x by
    rw [← heq, glaubermanStep_congr (U := U₂) (ν := μ') fun x hx ↦ congrFun h ⟨x, hx⟩]
  obtain ⟨F, _, _, ⟨φ⟩⟩ := exists_ringHom_integralClosure_charP k p
  have hcard {U V : Subgroup S} [(U.subgroupOf V).Normal] (h : U.relIndex V = p) :
      IsPGroup p (V ⧸ U.subgroupOf V) :=
    IsPGroup.of_card (n := 1) (by rw [← index_eq_card, pow_one]; exact h)
  have hT₁ : T ≤ normalizer U₁ := (normal_subgroupOf_iff_le_normalizer hle₁).1 inferInstance
  have hT₂ : T ≤ normalizer U₂ := (normal_subgroupOf_iff_le_normalizer hle₂).1 inferInstance
  have hI₁ : (U₁ ⊓ U₂).relIndex U₁ = p := by
    rw [inf_relIndex_left, ← relIndex_sup_of_right_le_normalizer (hle₁.trans hT₂), sup_comm, hsup,
      h₂]
  have hI₂ : (U₁ ⊓ U₂).relIndex U₂ = p := by
    rw [inf_relIndex_right, ← relIndex_sup_of_right_le_normalizer (hle₂.trans hT₁), hsup, h₁]
  obtain ⟨ε, hε⟩ := exists_map_glaubermanStep_glaubermanStep_eq φ hle₁ hcop (hcard h₁)
    (hcard hI₁) hμ
  obtain ⟨ε', hε'⟩ := exists_map_glaubermanStep_glaubermanStep_eq φ hle₂ hcop (hcard h₂)
    (hcard hI₂) hμ'
  rw [heq] at hε'
  have : Finite U₁ := .of_injective _ (inclusion_injective hle₁)
  have hν := glaubermanStep_mem_irreducibleCharacters (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
    (hcop.coprime_dvd_right (card_dvd_of_le hle₁))
    (glaubermanStep_mem_irreducibleCharacters hle₁ hcop hμ)
  refine eq_of_map_eq_sign_mul_of_mem_irreducibleCharacters φ
    (not_dvd_natCard_fixedPoints hcop (h₁ ▸ (U₁.subgroupOf T).index_dvd_card)) hμ hμ' (ε * ε')
    fun x u u' hu hu' ↦ ?_
  have key := (hε x ⟨_, isIntegral_apply_of_mem_irreducibleCharacters hν
    ⟨x, fixedPoints_subgroup_antitone S Γ (inf_le_left.trans hle₁) x.property⟩⟩ u rfl hu).symm.trans
      (hε' x _ u' rfl hu')
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa [neg_eq_iff_eq_neg] using key

end Diamond

/-- **The diamond**: for two distinct composition steps from `T` to `U₁` and `U₂`, the two
composites of steps from `T` to `U₁ ⊓ U₂` agree. -/
private theorem glaubermanStep_inf_eq [Group.IsSolvable S] {U₁ U₂ T : Subgroup S} [Finite T]
    [(U₁.subgroupOf T).Normal] [(U₂.subgroupOf T).Normal] [((U₁ ⊓ U₂).subgroupOf U₁).Normal]
    [((U₁ ⊓ U₂).subgroupOf U₂).Normal] (h₁ : U₁.IsCompositionStep T)
    (h₂ : U₂.IsCompositionStep T) (hne : U₁ ≠ U₂) (hcop : (Nat.card Γ).Coprime (Nat.card T))
    {μ : Γ → k} (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    glaubermanStep (U₁ ⊓ U₂) U₁ (glaubermanStep U₁ T μ) =
      glaubermanStep (U₁ ⊓ U₂) U₂ (glaubermanStep U₂ T μ) := by
  obtain ⟨hs₁, hs₂⟩ := isCompositionStep_inf_of_ne h₁ h₂ hne
  obtain ⟨hc₁, hp₁⟩ := isCyclic_and_prime_of_isCompositionStep h₁
  obtain ⟨hc₂, hp₂⟩ := isCyclic_and_prime_of_isCompositionStep h₂
  have := (isCyclic_and_prime_of_isCompositionStep hs₁).1
  have := (isCyclic_and_prime_of_isCompositionStep hs₂).1
  have := Fact.mk hp₁
  have := Fact.mk hp₂
  by_cases hpq : U₁.relIndex T = U₂.relIndex T
  · exact glaubermanStep_inf_eq_of_relIndex_eq h₁.lt.le h₂.lt.le
      (sup_eq_of_isCompositionStep_of_ne h₁ h₂ hne) rfl hpq.symm hcop hμ
  · -- Different primes: `T ⧸ (U₁ ⊓ U₂)` is cyclic.
    have : ((U₁ ⊓ U₂).subgroupOf T).Normal := by
      rw [show (U₁ ⊓ U₂).subgroupOf T = U₁.subgroupOf T ⊓ U₂.subgroupOf T from comap_inf _ _ _]
      infer_instance
    have := isCyclic_quotient_inf ((Nat.coprime_primes hp₁ hp₂).2 hpq)
    rw [glaubermanStep_glaubermanStep inf_le_left h₁.lt.le hcop (pow_one _).symm hμ,
      glaubermanStep_glaubermanStep inf_le_right h₂.lt.le hcop (pow_one _).symm hμ]

/-- `GlaubermanChain T μ ν` says that `ν` is obtained from `μ` by successive steps along some chain
of composition steps from `T` down to the trivial subgroup. -/
private inductive GlaubermanChain : Subgroup S → (Γ → k) → (Γ → k) → Prop
  | bot (μ : Γ → k) : GlaubermanChain ⊥ μ μ
  | step {U T : Subgroup S} (h : U.IsCompositionStep T) {μ ν : Γ → k}
      (hν : GlaubermanChain U (@glaubermanStep k Γ S _ _ _ _ U T h.normal μ) ν) :
      GlaubermanChain T μ ν

omit [IsAlgClosed k] [CharZero k] [Finite Γ] in
/-- Every term of a series of composition steps starting at `⊥` has a chain. -/
private theorem exists_glaubermanChain
    (s : RelSeries {p : Subgroup S × Subgroup S | p.1.IsCompositionStep p.2}) (h0 : s.head = ⊥)
    (i : Fin (s.length + 1)) (μ : Γ → k) : ∃ ν, GlaubermanChain (s i) μ ν := by
  induction i using Fin.induction generalizing μ with
  | zero => exact ⟨μ, by rw [show s 0 = ⊥ from h0]; exact .bot μ⟩
  | succ i ih =>
    obtain ⟨ν, hν⟩ := ih (@glaubermanStep k Γ S _ _ _ _ _ _ (s.step i).normal μ)
    exact ⟨ν, .step (s.step i) hν⟩

/-- The end of a chain is determined by its start. -/
private theorem GlaubermanChain.eq [Finite S] [Group.IsSolvable S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {T : Subgroup S} {μ ν ν' : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (h : GlaubermanChain T μ ν) (h' : GlaubermanChain T μ ν') : ν = ν' := by
  induction hn : Nat.card T using Nat.strong_induction_on generalizing T μ ν ν' with
  | ind n ih =>
    subst hn
    have hcopT (T : Subgroup S) : (Nat.card Γ).Coprime (Nat.card T) :=
      hcop.coprime_dvd_right T.card_subgroup_dvd_card
    have hcard {U V : Subgroup S} (h : U < V) : Nat.card U < Nat.card V :=
      Set.Finite.card_lt_card (Set.toFinite _) h
    cases h with
    | bot =>
      cases h' with
      | bot => rfl
      | step h₂ => exact absurd h₂.lt not_lt_bot
    | @step U₁ _ h₁ _ _ hν =>
      cases h' with
      | bot => exact absurd h₁.lt not_lt_bot
      | @step U₂ _ h₂ _ _ hν' =>
        have := h₁.normal
        have := h₂.normal
        have := (isCyclic_and_prime_of_isCompositionStep h₁).1
        have := (isCyclic_and_prime_of_isCompositionStep h₂).1
        have hη₁ := glaubermanStep_mem_irreducibleCharacters h₁.lt.le (hcopT T) hμ
        have hη₂ := glaubermanStep_mem_irreducibleCharacters h₂.lt.le (hcopT T) hμ
        by_cases hne : U₁ = U₂
        · subst hne
          exact ih _ (hcard h₁.lt) hη₁ hν hν' rfl
        -- Compare both chains with a chain through `U₁ ⊓ U₂`.
        obtain ⟨hs₁, hs₂⟩ := isCompositionStep_inf_of_ne h₁ h₂ hne
        have := hs₁.normal
        have := hs₂.normal
        obtain ⟨s, hs0, hsl⟩ := exists_relSeries_isCompositionStep_between
          (bot_le : (⊥ : Subgroup S) ≤ U₁ ⊓ U₂) inferInstance
        obtain ⟨ν'', hν''⟩ := exists_glaubermanChain s hs0 (Fin.last _)
          (glaubermanStep (U₁ ⊓ U₂) U₁ (glaubermanStep U₁ T μ))
        rw [show s (Fin.last _) = U₁ ⊓ U₂ from hsl] at hν''
        rw [ih _ (hcard h₁.lt) hη₁ hν (.step hs₁ hν'') rfl]
        rw [glaubermanStep_inf_eq h₁ h₂ hne (hcopT T) hμ] at hν''
        exact (ih _ (hcard h₂.lt) hη₂ hν' (.step hs₂ hν'') rfl).symm

/-- For a cyclic group the end of a chain from `T` is the step from `T` to the trivial
subgroup. -/
private theorem GlaubermanChain.eq_glaubermanStep_bot [Finite S] [IsCyclic S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {T : Subgroup S} {μ ν : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (h : GlaubermanChain T μ ν) : ν = glaubermanStep ⊥ T μ := by
  have : Group.IsSolvable S := inferInstance
  have hcopT (T : Subgroup S) : (Nat.card Γ).Coprime (Nat.card T) :=
    hcop.coprime_dvd_right T.card_subgroup_dvd_card
  have hcyc (T : Subgroup S) : IsCyclic (T ⧸ (⊥ : Subgroup S).subgroupOf T) :=
    isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  induction h with
  | bot μ =>
    funext x
    exact (glaubermanStep_apply_of_le le_rfl (hcopT ⊥) le_rfl hμ (by simp)).symm
  | @step U T h μ ν _ ih =>
    have := h.normal
    obtain ⟨hc, hp⟩ := isCyclic_and_prime_of_isCompositionStep h
    have := Fact.mk hp
    rw [ih (glaubermanStep_mem_irreducibleCharacters h.lt.le (hcopT T) hμ),
      glaubermanStep_glaubermanStep bot_le h.lt.le (hcopT T) (pow_one _).symm hμ]

namespace GroupCompositionSeries

omit [IsAlgClosed k] [CharZero k] [Finite Γ] in
/-- The stages of Glauberman's construction form a chain ending at `Λ(θ)`. -/
private theorem glaubermanChain (s : GroupCompositionSeries S)
    (θ : FixedPoints.subgroup S Γ → k) (i : Fin (s.length + 1)) :
    GlaubermanChain (s i) (s.glaubermanStage θ i) (s.glaubermanLift θ) := by
  induction i using Fin.induction with
  | zero => rw [glaubermanStage_zero, s.apply_zero]; exact .bot _
  | succ i ih => exact .step (s.step i) (by rwa [glaubermanStage_castSucc] at ih)

omit [IsAlgClosed k] [CharZero k] [Finite Γ] in
/-- The chain of a series of `S`, from the top. -/
private theorem glaubermanChain_top (s : GroupCompositionSeries S)
    (θ : FixedPoints.subgroup S Γ → k) :
    GlaubermanChain (⊤ : Subgroup S)
      (Function.extend (fun x : FixedPoints.subgroup S Γ ↦ (x : Γ)) θ 0) (s.glaubermanLift θ) := by
  have h := s.glaubermanChain θ (Fin.last _)
  rwa [s.apply_last, glaubermanStage_last] at h

omit [IsAlgClosed k] [CharZero k] [Finite Γ] in
/-- The extension by zero of an irreducible character of `C_Γ(S)`, restricted to the fixed points
of `⊤`, is irreducible. -/
private theorem extend_mem_irreducibleCharacters {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    (fun x : FixedPoints.subgroup (⊤ : Subgroup S) Γ ↦
      Function.extend (fun x : FixedPoints.subgroup S Γ ↦ (x : Γ)) θ 0 x) ∈
        irreducibleCharacters k (FixedPoints.subgroup (⊤ : Subgroup S) Γ) := by
  rw [restrict_mem_irreducibleCharacters_congr (FixedPoints.subgroup_top S Γ)]
  simpa only [Subtype.val_injective.extend_apply] using hθ

/-- **Glauberman's character does not depend on the composition series** (Glauberman 1968,
Theorem 4 (c), p. 1478): for a solvable group `S` acting on `Γ` with coprime orders and an
irreducible character `θ` of `C_Γ(S)`, the characters `Λ(θ)` built along any two composition series
of `S` are equal. -/
theorem glaubermanLift_eq_glaubermanLift [Group.IsSolvable S] (s t : GroupCompositionSeries S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    s.glaubermanLift θ = t.glaubermanLift θ :=
  have := finite_of_groupCompositionSeries s
  (s.glaubermanChain_top θ).eq hcop (extend_mem_irreducibleCharacters hθ) (t.glaubermanChain_top θ)

/-- **Glauberman's character for a cyclic group** (Glauberman 1968, Theorem 4 (b), p. 1478): for a
cyclic group `S` acting on `Γ` with coprime orders and any composition series of `S`, `Λ` is
the inverse of the cyclic correspondence. -/
theorem glaubermanLift_eq_cyclicCorrespondentInv [IsCyclic S] (s : GroupCompositionSeries S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    s.glaubermanLift θ = cyclicCorrespondentInv S θ := by
  have := finite_of_groupCompositionSeries s
  have hθ' := extend_mem_irreducibleCharacters hθ
  rw [(s.glaubermanChain_top θ).eq_glaubermanStep_bot hcop hθ']
  -- Identify `⊤ ⧸ ⊥` acting on `C_Γ(⊥)` with `S` acting on `Γ`.
  have heq : FixedPoints.subgroup ((⊥ : Subgroup S).subgroupOf ⊤) Γ = ⊤ := by
    rw [FixedPoints.subgroup_subgroupOf bot_le, FixedPoints.subgroup_bot]
  let f : Γ ≃* FixedPoints.subgroup ((⊥ : Subgroup S).subgroupOf ⊤) Γ :=
    topEquiv.symm.trans (MulEquiv.subgroupCongr heq.symm)
  let φ : S →* (⊤ : Subgroup S) ⧸ (⊥ : Subgroup S).subgroupOf ⊤ :=
    (QuotientGroup.mk' _).comp topEquiv.symm.toMonoidHom
  have hφ : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective _).comp topEquiv.symm.surjective
  rw [cyclicCorrespondentInv_comp_mulEquiv (f := f) (φ := φ) hcop hφ (fun s g ↦ rfl)
    (restrict_quotientFixedPoints_mem_irreducibleCharacters ⊥ ⊤ hθ')
    fun x x' hx ↦ by
      rw [← hx]
      exact (Subtype.val_injective.extend_apply θ 0 x).symm]
  funext g
  exact glaubermanStep_apply_coe ⊥ ⊤ _ (f g)

/-- **The trivial action**: if `S` is solvable and acts trivially on `Γ`, then `Λ(θ) = θ` for every
composition series of `S`. -/
theorem glaubermanLift_apply_of_smul_eq [Group.IsSolvable S] (s : GroupCompositionSeries S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (h : ∀ (a : S) (g : Γ), a • g = g)
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) (x : FixedPoints.subgroup S Γ) :
    s.glaubermanLift θ x = θ x := by
  have := finite_of_groupCompositionSeries s
  rw [← glaubermanStage_zero]
  have key (i : Fin (s.length + 1)) : s.glaubermanStage θ i x = θ x := by
    induction i using Fin.reverseInduction with
    | last => exact s.glaubermanStage_last_apply θ x
    | cast i ih =>
      have := s.isCyclic_quotient i
      have hmem (T : Subgroup S) (g : Γ) : g ∈ FixedPoints.subgroup T Γ :=
        (FixedPoints.mem_subgroup T Γ g).2 fun a ↦ h a g
      rw [glaubermanStage_castSucc, glaubermanStep_apply_of_le (s.step i).lt.le
        (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card) (fun g _ ↦ hmem _ g)
        (s.glaubermanStage_mem_irreducibleCharacters hcop hθ i.succ) (hmem _ _), ih]
  exact key 0

end GroupCompositionSeries

end TauCeti
