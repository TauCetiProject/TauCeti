/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.CompositionSeries.Diamond
import TauCeti.GroupTheory.CoprimeAction.FixedPoints
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Quotient.Inf
import TauCeti.Logic.Function.Extend
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Transport
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.PGroup
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Step
import TauCeti.RepresentationTheory.CharacterTable.ModPrime
import TauCeti.RingTheory.IntegralClosure.ModPrime

/-!
# Independence of Glauberman's construction from the composition series, and its consequences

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

Independence has the consequences of Glauberman 1968, Corollaries 7–9, pp. 1479–1480. An
isomorphism of actions carries a series to a series, so `Λ` is compatible with isomorphisms;
conjugation by `b ∈ S` fixes `C_Γ(S)`, so `Λ(θ)` is `S`-invariant. Going up a series, each
`S_{i+1}`-invariant irreducible character of `C_Γ(S_i)` is reached by one cyclic step, so `Λ` maps
the irreducible characters of `C_Γ(S)` onto the `S`-invariant irreducible characters of `Γ`.

## Main results

* `TauCeti.GroupCompositionSeries.glaubermanLift_eq_glaubermanLift`: the character `Λ(θ)` is the
  same for any two composition series of a solvable group.
* `TauCeti.GroupCompositionSeries.glaubermanLift_eq_cyclicCorrespondentInv`: for cyclic `S`, `Λ(θ)`
  is the inverse cyclic correspondent of `θ`, for every composition series.
* `TauCeti.GroupCompositionSeries.glaubermanLift_apply_of_smul_eq`: for the trivial action,
  `Λ(θ) = θ`.
* `TauCeti.GroupCompositionSeries.glaubermanLift_comp_mulEquiv`: `Λ` is compatible with
  isomorphisms `e : S' ≃* S` and `f : Γ' ≃* Γ` satisfying `f (s • g) = e s • f g`.
* `TauCeti.GroupCompositionSeries.glaubermanLift_mem_invariantIrreducibleCharacters`: `Λ(θ)` is an
  `S`-invariant irreducible character of `Γ`.
* `TauCeti.GroupCompositionSeries.glaubermanLift_bijOn`: `Λ` maps the irreducible characters of
  `C_Γ(S)` bijectively onto the `S`-invariant irreducible characters of `Γ`.
* `TauCeti.natCard_invariantIrreducibleCharacters_eq_natCard_irreducibleCharacters` and
  `TauCeti.natCard_invariantIrreducibleCharacters_eq_natCard_invariant_conjClasses`: `S` fixes as
  many irreducible characters of `Γ` as `C_Γ(S)` has irreducible characters, and as `S` fixes
  conjugacy classes of `Γ`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 4 (b), (c), p. 1478, and Corollaries 7–9,
  pp. 1479–1480.
-/

public section

open Subgroup

namespace TauCeti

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
  rw [map_eq_mul_of_sub_smul_eq_nsmul_character φ h₂ (g := ⟨x, hxU⟩) (y := w) hu rfl,
    map_eq_mul_of_sub_smul_eq_nsmul_character φ h₁ (g := x) (x := w) rfl hv, Units.val_mul,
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
  have hcop₁ := hcop.coprime_dvd_right (card_dvd_of_le hle₁)
  have hT₁ : T ≤ normalizer U₁ := (normal_subgroupOf_iff_le_normalizer hle₁).1 inferInstance
  have : ((U₁ ⊓ U₂).subgroupOf T).Normal := by
    rw [inf_subgroupOf]
    infer_instance
  have hTI : T ≤ normalizer (U₁ ⊓ U₂ : Subgroup S) :=
    (normal_subgroupOf_iff_le_normalizer (inf_le_left.trans hle₁)).1 inferInstance
  have hη := glaubermanStep_mem_irreducibleCharacters hle₁ hcop hμ
  exact exists_glaubermanStep_glaubermanStep_eq inf_le_right hle₂ hcop
    (glaubermanStep_mem_irreducibleCharacters inf_le_left hcop₁ hη)
    (fun t ht x _ ↦ glaubermanStep_smul_of_mem_normalizer inf_le_left hcop₁ hη (hTI ht) (hT₁ ht)
      (fun x _ ↦ glaubermanStep_smul_of_mem hle₁ hcop hμ ht x) x)
    fun x ↦ glaubermanStep_apply_of_notMem_fixedPoints inf_le_left _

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
  -- Both composites are `± μ` and `± μ'` modulo `p`; invert the first sign.
  have hsq : ((ε : ℤ) : F) * ((ε : ℤ) : F) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  exact restrict_eq_of_map_eq_mul_of_map_eq_mul φ (Fact.out : p.Prime).ne_one hcop
    (h₁ ▸ (U₁.subgroupOf T).index_dvd_card) hμ hμ'
    (fun x ↦ isIntegral_apply_of_mem_irreducibleCharacters hν
      ⟨x, fixedPoints_subgroup_antitone S Γ (inf_le_left.trans hle₁) x.property⟩) _ _
    (fun x u v hu hv ↦ by rw [hε x v u hv hu, ← mul_assoc, hsq, one_mul]) hε'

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
  have := h₁.isCyclic_quotient
  have := h₂.isCyclic_quotient
  have := hs₁.isCyclic_quotient
  have := hs₂.isCyclic_quotient
  have hp₁ := h₁.prime_relIndex
  have hp₂ := h₂.prime_relIndex
  have := Fact.mk hp₁
  have := Fact.mk hp₂
  by_cases hpq : U₁.relIndex T = U₂.relIndex T
  · exact glaubermanStep_inf_eq_of_relIndex_eq h₁.lt.le h₂.lt.le
      (sup_eq_of_isCompositionStep_of_ne h₁ h₂ hne) rfl hpq.symm hcop hμ
  · -- Different primes: `T ⧸ (U₁ ⊓ U₂)` is cyclic.
    have hinf := inf_subgroupOf U₁ U₂ T
    have : ((U₁ ⊓ U₂).subgroupOf T).Normal := by rw [hinf]; infer_instance
    have := isCyclic_quotient_inf ((Nat.coprime_primes hp₁ hp₂).2 hpq)
    have : IsCyclic (T ⧸ (U₁ ⊓ U₂).subgroupOf T) :=
      isCyclic_of_surjective _ (QuotientGroup.quotientMulEquivOfEq hinf).symm.surjective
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
  | zero =>
    rw [RelSeries.head] at h0
    exact ⟨μ, by rw [h0]; exact .bot μ⟩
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
        have := h₁.isCyclic_quotient
        have := h₂.isCyclic_quotient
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
        rw [RelSeries.last] at hsl
        rw [hsl] at hν''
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
    exact (glaubermanStep_apply_of_fixedPoints_le le_rfl (hcopT ⊥) le_rfl hμ (by simp)).symm
  | @step U T h μ ν _ ih =>
    have := h.normal
    have := h.isCyclic_quotient
    have := Fact.mk h.prime_relIndex
    rw [ih (glaubermanStep_mem_irreducibleCharacters h.lt.le (hcopT T) hμ),
      glaubermanStep_glaubermanStep bot_le h.lt.le (hcopT T) (pow_one _).symm hμ]

/-- A chain transports along isomorphisms `e : S' ≃* S` and `f : Γ' ≃* Γ` with
`f (s • g) = e s • f g`. -/
private theorem GlaubermanChain.comp_mulEquiv [Finite S] [Group.IsSolvable S]
    {S' Γ' : Type*} [Group S'] [Group Γ'] [MulDistribMulAction S' Γ']
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {e : S' ≃* S} {f : Γ' ≃* Γ}
    (hf : ∀ (s : S') (g : Γ'), f (s • g) = e s • f g) {T : Subgroup S} {μ ν : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (h : GlaubermanChain T μ ν) :
    GlaubermanChain (T.comap e.toMonoidHom) (μ ∘ f) (ν ∘ f) := by
  induction h with
  | bot μ =>
    rw [MonoidHom.comap_bot, (MonoidHom.ker_eq_bot_iff _).2 e.injective]
    exact .bot _
  | @step U T h μ ν _ ih =>
    have := h.normal
    have := h.isCyclic_quotient
    have h' := h.comap e.toMonoidHom e.surjective
    have hcopT := hcop.coprime_dvd_right T.card_subgroup_dvd_card
    refine .step h' ?_
    rw [glaubermanStep_comp_mulEquiv h.lt.le hcopT e.surjective hf hμ]
    exact ih (glaubermanStep_mem_irreducibleCharacters h.lt.le hcopT hμ)

/-- Two chains from `T` with the same end start with characters agreeing on `C_Γ(T)`. -/
private theorem GlaubermanChain.eqOn [Finite S] [Group.IsSolvable S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {T : Subgroup S} {μ μ' ν : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (hμ' : (fun x : FixedPoints.subgroup T Γ ↦ μ' x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (h : GlaubermanChain T μ ν) (h' : GlaubermanChain T μ' ν) :
    Set.EqOn μ μ' (FixedPoints.subgroup T Γ) := by
  induction h generalizing μ' with
  | bot μ =>
    cases h' with
    | bot => exact fun _ _ ↦ rfl
    | step h₂ => exact absurd h₂.lt not_lt_bot
  | @step U T h μ ν _ ih =>
    have := h.normal
    have := h.isCyclic_quotient
    have hcopT := hcop.coprime_dvd_right T.card_subgroup_dvd_card
    -- Continue the step of `μ'` along some chain from `U`; its end is that of `h'`.
    obtain ⟨s, hs0, hsl⟩ := exists_relSeries_isCompositionStep_between
      (bot_le : (⊥ : Subgroup S) ≤ U) inferInstance
    obtain ⟨ν', hν'⟩ := exists_glaubermanChain s hs0 (Fin.last _) (glaubermanStep U T μ')
    rw [RelSeries.last] at hsl
    rw [hsl] at hν'
    rw [(GlaubermanChain.step h hν').eq hcop hμ' h'] at hν'
    exact eqOn_of_eqOn_glaubermanStep h.lt.le hcopT hμ hμ'
      (ih (glaubermanStep_mem_irreducibleCharacters h.lt.le hcopT hμ)
        (glaubermanStep_mem_irreducibleCharacters h.lt.le hcopT hμ') hν')

/-- **Every invariant character ends a chain from each term of a series.** An irreducible
character `ν` of `Γ` invariant under the term `S_i` of a composition series is the end of a chain
from `S_i` starting at a function vanishing off `C_Γ(S_i)` and irreducible there. -/
private theorem exists_glaubermanChain_of_smul_eq [Finite S] [Group.IsSolvable S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (s : GroupCompositionSeries S)
    (i : Fin (s.length + 1)) {ν : Γ → k} (hν : ν ∈ irreducibleCharacters k Γ)
    (hinv : ∀ t ∈ s i, ∀ x, ν (t • x) = ν x) :
    ∃ μ : Γ → k, (fun x : FixedPoints.subgroup (s i) Γ ↦ μ x) ∈
        irreducibleCharacters k (FixedPoints.subgroup (s i) Γ) ∧
      (∀ x ∉ FixedPoints.subgroup (s i) Γ, μ x = 0) ∧ GlaubermanChain (s i) μ ν := by
  induction i using Fin.induction with
  | zero =>
    have h0 : FixedPoints.subgroup (s 0) Γ = ⊤ := by rw [s.apply_zero, FixedPoints.subgroup_bot]
    refine ⟨ν, ?_, fun x hx ↦ (hx (h0 ▸ mem_top x)).elim, s.apply_zero ▸ .bot ν⟩
    rw [restrict_mem_irreducibleCharacters_congr h0]
    exact (topEquiv (G := Γ)).comp_mem_irreducibleCharacters_iff.2 hν
  | succ i ih =>
    have := s.isCyclic_quotient i
    have hle := (s.step i).lt.le
    have hcopT := hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card
    obtain ⟨μ, hμ, hμ0, hch⟩ := ih fun t ht ↦ hinv t (hle ht)
    -- `μ` is invariant under `S_{i+1}`: twisting the chain by `t ∈ S_{i+1}` keeps its end.
    have hμinv (t : S) (ht : t ∈ s i.succ) (x : Γ)
        (hx : x ∈ FixedPoints.subgroup (s i.castSucc) Γ) : μ (t • x) = μ x := by
      have htn : t ∈ normalizer (s i.castSucc) :=
        (normal_subgroupOf_iff_le_normalizer hle).1 inferInstance ht
      have hc := hch.comp_mulEquiv hcop (e := MulAut.conj t)
        (f := MulDistribMulAction.toMulEquiv Γ t) (fun s g ↦ by simp [← mul_smul]) hμ
      rw [mem_normalizer_iff_comap_conj_eq.1 htn,
        show ν ∘ MulDistribMulAction.toMulEquiv Γ t = ν from funext fun x ↦ hinv t ht x] at hc
      exact hc.eqOn hcop (comp_smul_mem_irreducibleCharacters htn hμ) hμ hch hx
    obtain ⟨μ', hμ', hμ'0, hμ'μ⟩ := exists_glaubermanStep_eq hle hcopT hμ hμinv hμ0
    exact ⟨μ', hμ', hμ'0, .step (s.step i) (by rw [hμ'μ]; exact hch)⟩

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
  have := s.finite
  (s.glaubermanChain_top θ).eq hcop (extend_mem_irreducibleCharacters hθ) (t.glaubermanChain_top θ)

/-- **Glauberman's character for a cyclic group** (Glauberman 1968, Theorem 4 (b), p. 1478): for a
cyclic group `S` acting on `Γ` with coprime orders and any composition series of `S`, `Λ` is
the inverse of the cyclic correspondence. -/
theorem glaubermanLift_eq_cyclicCorrespondentInv [IsCyclic S] (s : GroupCompositionSeries S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    s.glaubermanLift θ = cyclicCorrespondentInv S θ := by
  have := s.finite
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
  have hf (s : S) (g : Γ) : f (s • g) = φ s • f g := Subtype.ext <| by
    simp [f, φ, Subgroup.smul_def]
  rw [cyclicCorrespondentInv_comp_mulEquiv (f := f) (φ := φ) hcop hφ hf
    (restrict_quotientFixedPoints_mem_irreducibleCharacters ⊥ ⊤ hθ')
    fun x x' hx ↦ by
      rw [← hx]
      exact (Subtype.val_injective.extend_apply θ 0 x).symm]
  funext g
  have hfg : ((f g : FixedPoints.subgroup ((⊥ : Subgroup S).subgroupOf ⊤) Γ) : Γ) = g := by
    simp [f]
  rw [Function.comp_apply, ← glaubermanStep_apply_coe ⊥ ⊤ _ (f g), hfg]

/-- **The trivial action**: if `S` is solvable and acts trivially on `Γ`, then `Λ(θ) = θ` for every
composition series of `S`. -/
theorem glaubermanLift_apply_of_smul_eq [Group.IsSolvable S] (s : GroupCompositionSeries S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (h : ∀ (a : S) (g : Γ), a • g = g)
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) (x : FixedPoints.subgroup S Γ) :
    s.glaubermanLift θ x = θ x := by
  have := s.finite
  rw [← glaubermanStage_zero]
  have key (i : Fin (s.length + 1)) : s.glaubermanStage θ i x = θ x := by
    induction i using Fin.reverseInduction with
    | last => exact s.glaubermanStage_last_apply θ x
    | cast i ih =>
      have := s.isCyclic_quotient i
      have hmem (T : Subgroup S) (g : Γ) : g ∈ FixedPoints.subgroup T Γ :=
        (FixedPoints.mem_subgroup T Γ g).2 fun a ↦ h a g
      rw [glaubermanStage_castSucc, glaubermanStep_apply_of_fixedPoints_le (s.step i).lt.le
        (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card) (fun g _ ↦ hmem _ g)
        (s.glaubermanStage_mem_irreducibleCharacters hcop hθ i.succ) (hmem _ _), ih]
  exact key 0

/-- **Glauberman's character is compatible with isomorphisms of actions** (Glauberman 1968,
Corollary 7, p. 1479, for automorphisms): let isomorphisms `e : S' ≃* S` and `f : Γ' ≃* Γ` satisfy
`f (s • g) = e s • f g`, so that `f` maps `C_Γ'(S')` onto `C_Γ(S)`. If the irreducible characters
`θ'` of `C_Γ'(S')` and `θ` of `C_Γ(S)` correspond under `f`, then `Λ(θ') = Λ(θ) ∘ f`, for any
composition series of `S'` and `S`. -/
theorem glaubermanLift_comp_mulEquiv [Group.IsSolvable S] {S' Γ' : Type*} [Group S'] [Group Γ']
    [MulDistribMulAction S' Γ'] (s' : GroupCompositionSeries S') (s : GroupCompositionSeries S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {e : S' ≃* S} {f : Γ' ≃* Γ}
    (hf : ∀ (s : S') (g : Γ'), f (s • g) = e s • f g) {θ : FixedPoints.subgroup S Γ → k}
    {θ' : FixedPoints.subgroup S' Γ' → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ))
    (h : ∀ (x : FixedPoints.subgroup S' Γ') (x' : FixedPoints.subgroup S Γ),
      f x = x' → θ' x = θ x') :
    s'.glaubermanLift θ' = s.glaubermanLift θ ∘ f := by
  have := s.finite
  have : Finite S' := .of_equiv S e.symm.toEquiv
  have : Finite Γ' := .of_equiv Γ f.symm.toEquiv
  have : Group.IsSolvable S' :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hcop' : (Nat.card Γ').Coprime (Nat.card S') := by
    rwa [Nat.card_congr f.toEquiv, Nat.card_congr e.toEquiv]
  have hmem (x : Γ') := FixedPoints.apply_mem_subgroup_iff (φ := e.toMonoidHom) e.surjective hf x
  have hθ' : θ' ∈ irreducibleCharacters k (FixedPoints.subgroup S' Γ') := by
    convert (Subgroup.congrOfMapEq f (FixedPoints.map_subgroup (φ := e.toMonoidHom)
      e.surjective hf)).comp_mem_irreducibleCharacters_iff.2 hθ using 1
    funext x
    exact h x _ (Subgroup.coe_congrOfMapEq_apply _ _ x).symm
  -- Transport the chain of `θ` along `(e, f)`; its start is the extension by zero of `θ'`.
  have hc := (s.glaubermanChain_top θ).comp_mulEquiv hcop hf (extend_mem_irreducibleCharacters hθ)
  rw [comap_top] at hc
  have hext : Function.extend (fun x : FixedPoints.subgroup S Γ ↦ (x : Γ)) θ 0 ∘ f =
      Function.extend (fun x : FixedPoints.subgroup S' Γ' ↦ (x : Γ')) θ' 0 := by
    symm
    have hrestrict : θ' = (Function.extend
        (fun x : FixedPoints.subgroup S Γ ↦ (x : Γ)) θ 0 ∘ f) ∘ Subtype.val := by
      funext x
      rw [Function.comp_apply, Function.comp_apply,
        Subtype.val_injective.extend_apply θ 0 ⟨f x, (hmem x).2 x.property⟩]
      exact h x _ rfl
    rw [hrestrict]
    apply Function.extend_comp_eq_of_forall_notMem_range
    intro x hx
    rw [Function.comp_apply, Function.extend_apply' _ _ _
      (fun ⟨y, hy⟩ ↦ hx ⟨⟨x, (hmem x).1 (hy ▸ y.property)⟩, rfl⟩)]
    rfl
  rw [hext] at hc
  exact (s'.glaubermanChain_top θ').eq hcop' (extend_mem_irreducibleCharacters hθ') hc

/-- **Glauberman's character is invariant** (Glauberman 1968, Corollary 8, p. 1479): for `S`
solvable of order coprime to `|Γ|`, `Λ(θ)` is `S`-invariant for every composition series of `S`. -/
theorem glaubermanLift_smul [Group.IsSolvable S] (s : GroupCompositionSeries S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) (b : S) (x : Γ) :
    s.glaubermanLift θ (b • x) = s.glaubermanLift θ x := by
  refine (congrFun (s.glaubermanLift_comp_mulEquiv s hcop (e := MulAut.conj b)
    (f := MulDistribMulAction.toMulEquiv Γ b) (fun s g ↦ by simp [← mul_smul]) hθ
    fun y y' hy ↦ ?_) x).symm
  rw [show y' = y from
    Subtype.ext (hy.symm.trans ((FixedPoints.mem_subgroup S Γ _).1 y.property b))]

/-- **Glauberman's character is an invariant irreducible character** (Glauberman 1968,
Corollary 8, p. 1479), for every composition series of a solvable `S` of order coprime to
`|Γ|`. -/
theorem glaubermanLift_mem_invariantIrreducibleCharacters [Group.IsSolvable S]
    (s : GroupCompositionSeries S) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    s.glaubermanLift θ ∈ invariantIrreducibleCharacters k S Γ :=
  have := s.finite
  mem_invariantIrreducibleCharacters_iff.2
    ⟨s.glaubermanLift_mem_irreducibleCharacters hcop hθ, s.glaubermanLift_smul hcop hθ⟩

/-- **Glauberman's construction is onto the invariant characters** (Glauberman 1968,
Corollary 8, p. 1479): for `S` solvable of order coprime to `|Γ|` and any composition series of
`S`, every `S`-invariant irreducible character of `Γ` is `Λ(θ)` for an irreducible character `θ`
of `C_Γ(S)`. -/
theorem glaubermanLift_surjOn [Group.IsSolvable S] (s : GroupCompositionSeries S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.SurjOn (s.glaubermanLift (k := k) (Γ := Γ))
      (irreducibleCharacters k (FixedPoints.subgroup S Γ))
      (invariantIrreducibleCharacters k S Γ) := by
  intro χ hχ
  have := s.finite
  obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
  obtain ⟨μ, hμ, hμ0, hch⟩ := exists_glaubermanChain_of_smul_eq hcop s (Fin.last _) hχirr
    fun t _ x ↦ hχinv t x
  rw [s.apply_last] at hμ hμ0 hch
  rw [FixedPoints.subgroup_top] at hμ0
  have hθ := (restrict_mem_irreducibleCharacters_congr (FixedPoints.subgroup_top S Γ)).1 hμ
  refine ⟨_, hθ, ?_⟩
  -- The extension by zero of `μ` restricted to `C_Γ(S)` is `μ`.
  have hext : Function.extend (fun x : FixedPoints.subgroup S Γ ↦ (x : Γ))
      (fun x : FixedPoints.subgroup S Γ ↦ μ x) 0 = μ := by
    apply Function.extend_comp_eq_of_forall_notMem_range
    intro x hx
    exact hμ0 x fun hmem ↦ hx ⟨⟨x, hmem⟩, rfl⟩
  have h := s.glaubermanChain_top fun x : FixedPoints.subgroup S Γ ↦ μ x
  rw [hext] at h
  exact h.eq hcop hμ hch

/-- **Glauberman's construction is a bijection** (Glauberman 1968, Corollary 8, p. 1479): for `S`
solvable of order coprime to `|Γ|` and any composition series of `S`, `θ ↦ Λ(θ)` maps the
irreducible characters of `C_Γ(S)` bijectively onto the `S`-invariant irreducible characters of
`Γ`. -/
theorem glaubermanLift_bijOn [Group.IsSolvable S] (s : GroupCompositionSeries S)
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.BijOn (s.glaubermanLift (k := k) (Γ := Γ))
      (irreducibleCharacters k (FixedPoints.subgroup S Γ))
      (invariantIrreducibleCharacters k S Γ) :=
  have := s.finite
  ⟨fun _ hθ ↦ s.glaubermanLift_mem_invariantIrreducibleCharacters hcop hθ,
    s.glaubermanLift_injOn hcop, s.glaubermanLift_surjOn hcop⟩

end GroupCompositionSeries

variable [Finite S] [Group.IsSolvable S]

/-- **Invariant characters are counted by `C_Γ(S)`** (Glauberman 1968, Corollary 9, p. 1480): a
solvable group `S` acting on `Γ` with coprime orders fixes as many irreducible characters of `Γ`
as `C_Γ(S)` has irreducible characters. -/
theorem natCard_invariantIrreducibleCharacters_eq_natCard_irreducibleCharacters
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Nat.card (invariantIrreducibleCharacters k S Γ) =
      Nat.card (irreducibleCharacters k (FixedPoints.subgroup S Γ)) :=
  have s := (nonempty_groupCompositionSeries (G := S)).some
  (Nat.card_congr ((s.glaubermanLift_bijOn hcop).equiv _)).symm

/-- **Brauer's permutation lemma for a coprime solvable action** (Glauberman 1968, Corollary 9,
p. 1480): a solvable group `S` acting on `Γ` with coprime orders fixes as many irreducible
characters of `Γ` as conjugacy classes of `Γ`. -/
theorem natCard_invariantIrreducibleCharacters_eq_natCard_invariant_conjClasses
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Nat.card (invariantIrreducibleCharacters k S Γ) =
      Nat.card {K : ConjClasses Γ // ∀ s : S, MulDistribMulAction.toMulAut S Γ s • K = K} := by
  let _ : Invertible (Nat.card (FixedPoints.subgroup S Γ) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  rw [natCard_invariantIrreducibleCharacters_eq_natCard_irreducibleCharacters hcop,
    card_irreducibleCharacters,
    natCard_conjClasses_fixedPoints_subgroup_eq_natCard_invariant_conjClasses_of_coprime
      hcop.symm (Or.inl inferInstance)]

end TauCeti
