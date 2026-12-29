/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot

/-!
# Positive roots are sums of simple roots

Let `G` be a reductive group over a domain `R` of characteristic zero, `T` a split maximal
torus of `G` and `B` a Borel subgroup containing `T`. The positive roots
(`TauCeti.SplitMaximalTorus.IsPositiveRoot`) are the roots whose root space lies in `Lie B`, and the
simple roots (`TauCeti.SplitMaximalTorus.IsSimpleRoot`) are the positive roots which are not sums of
two positive roots. This file shows that these definitions have the properties expected from a
system of positive roots.

Over an algebraic closure of the fraction field, `B` is the subgroup `P(ψ)` attracted by a regular
cocharacter `ψ` of `T`, so the positive roots are the roots `α` with `⟨α, ψ⟩ > 0`. Roots and
positive roots do not change under base change along an injective map, so the same `ψ` describes the
positive roots over `R`. A positive root which is not simple is a sum of two positive roots, at
which `ψ` takes smaller positive values. Hence every positive root is reached from the simple roots
by adding positive roots.

## Main declarations

* `TauCeti.SplitMaximalTorus.exists_isPositiveRoot_iff_pos`: an additive function on the characters,
  nonzero at every root, is positive exactly at the positive roots.
* `TauCeti.SplitMaximalTorus.isPositiveRoot_neg_iff`: of two opposite roots exactly one is positive.
* `TauCeti.SplitMaximalTorus.IsPositiveRoot.induction`: induction on positive roots, starting from
  the simple roots.
* `TauCeti.SplitMaximalTorus.IsPositiveRoot.mem_closure_isSimpleRoot`: a positive root is a sum of
  simple roots.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.d.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §10.1.
-/

public section

open Module

namespace TauCeti.SplitMaximalTorus

universe u

private theorem exists_isPositiveRoot_iff_pos_of_isAlgClosed {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H} (hB : B.IsBorelOver k H)
    (hBT : B ≤ T.definingIdeal) :
    ∃ ht : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ, ∀ α : ULift.{u} (Fin r) →₀ ℤ,
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom →
        ht α ≠ 0 ∧ (T.IsPositiveRoot B α ↔ 0 < ht α) := by
  obtain ⟨ψ, hψ, rfl⟩ :=
    HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal_cocharacter
      ((HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed ..).mp hB) hH T hBT
  refine ⟨AddMonoidHom.toMultiplicative.symm ψ, fun α hα ↦ ?_⟩
  have h : AddMonoidHom.toMultiplicative.symm ψ α =
      DiagonalizableGroup.pairing (Multiplicative.ofAdd α) ψ :=
    (DiagonalizableGroup.pairing_def (M := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) _ _).symm
  rw [h]
  refine ⟨hψ _ hα, ?_⟩
  rw [T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff, and_iff_right hα]
  exact (lt_iff_le_and_ne.trans (and_iff_left (hψ _ hα).symm)).symm

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ}

/-- **Positive roots are the roots on one side of a hyperplane.** For a Borel subgroup `B`
containing a split maximal torus of a reductive group over a domain of characteristic zero, there is
an additive function on the character lattice which vanishes at no root and is positive exactly at
the positive roots. -/
theorem exists_isPositiveRoot_iff_pos
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    (T : SplitMaximalTorus R H r) {B : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) :
    ∃ ht : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ, ∀ α : ULift.{u} (Fin r) →₀ ℤ,
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom →
        ht α ≠ 0 ∧ (T.IsPositiveRoot B α ↔ 0 < ht α) := by
  have : Algebra.Smooth R H := hH.smooth
  let K := AlgebraicClosure (FractionRing R)
  have : FaithfulSMul R K := FaithfulSMul.trans R (FractionRing R) K
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R K)
  obtain ⟨ht, h⟩ := (T.baseChange K).exists_isPositiveRoot_iff_pos_of_isAlgClosed
    (hH.baseChange K).reductiveCommHopfAlgProperty (hB.baseChange K) (by
      rw [definingIdeal_baseChange]
      exact CommHopfAlgCat.baseChangeHopfIdeal_mono hBT)
  refine ⟨ht, fun α hα ↦ ?_⟩
  have h' := h α (by rwa [nontrivialAdjointWeights_baseChange])
  rwa [isPositiveRoot_baseChange_iff] at h'

/-- The negative of a root is a root, for a split maximal torus of a reductive group over a domain
of characteristic zero. Over a field this is `ofAdd_neg_mem_nontrivialAdjointWeights_iff`. -/
theorem ofAdd_neg_mem_nontrivialAdjointWeights_iff_of_isDomain
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    (T : SplitMaximalTorus R H r) {α : ULift.{u} (Fin r) →₀ ℤ} :
    Multiplicative.ofAdd (-α) ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom ↔
      Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  have : Algebra.Smooth R H := hH.smooth
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R K)
  rw [← nontrivialAdjointWeights_baseChange K T]
  exact (T.baseChange K).ofAdd_neg_mem_nontrivialAdjointWeights_iff
    (hH.baseChange K).reductiveCommHopfAlgProperty

/-- **Of two opposite roots exactly one is positive**, for a Borel subgroup containing a split
maximal torus of a reductive group over a domain of characteristic zero. -/
theorem isPositiveRoot_neg_iff
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    (T : SplitMaximalTorus R H r) {B : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    T.IsPositiveRoot B (-α) ↔ ¬ T.IsPositiveRoot B α := by
  obtain ⟨ht, h⟩ := T.exists_isPositiveRoot_iff_pos hH hB hBT
  have hα' := (T.ofAdd_neg_mem_nontrivialAdjointWeights_iff_of_isDomain hH).mpr hα
  rw [(h α hα).2, (h _ hα').2, map_neg]
  have := (h α hα).1
  omega

/-- **Induction on positive roots.** Let `B` be a Borel subgroup containing a split maximal torus of
a reductive group over a domain of characteristic zero. A property of positive roots holds for all
of them if it holds for the simple roots and passes from positive roots `β` and `γ` to `β + γ`
whenever `β + γ` is a positive root. -/
theorem IsPositiveRoot.induction
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    {T : SplitMaximalTorus R H r} {B : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) {p : ∀ α, T.IsPositiveRoot B α → Prop}
    (simple : ∀ α (hα : T.IsSimpleRoot B α), p α ((T.isSimpleRoot_iff B α).mp hα).1)
    (add : ∀ β γ (hβ : T.IsPositiveRoot B β) (hγ : T.IsPositiveRoot B γ)
      (hβγ : T.IsPositiveRoot B (β + γ)), p β hβ → p γ hγ → p (β + γ) hβγ)
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) : p α hα := by
  obtain ⟨ht, h⟩ := T.exists_isPositiveRoot_iff_pos hH hB hBT
  have hpos {β} (hβ : T.IsPositiveRoot B β) : 0 < ht β :=
    (h β ((T.isPositiveRoot_iff B β).mp hβ).1).2.mp hβ
  induction hn : (ht α).toNat using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    by_cases hs : T.IsSimpleRoot B α
    · exact simple α hs
    · rw [isSimpleRoot_iff] at hs
      push Not at hs
      obtain ⟨β, γ, hβ, hγ, rfl⟩ := hs hα
      have h₁ := hpos hβ
      have h₂ := hpos hγ
      rw [map_add] at hn
      exact add β γ hβ hγ hα (ih _ (by omega) hβ rfl) (ih _ (by omega) hγ rfl)

/-- **A positive root is a sum of simple roots**, for a Borel subgroup containing a split maximal
torus of a reductive group over a domain of characteristic zero. -/
theorem IsPositiveRoot.mem_closure_isSimpleRoot
    (hH : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
    {T : SplitMaximalTorus R H r} {B : HopfIdeal R H} (hB : B.IsBorelOver R H)
    (hBT : B ≤ T.definingIdeal) {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsPositiveRoot B α) :
    α ∈ AddSubmonoid.closure {β | T.IsSimpleRoot B β} :=
  hα.induction hH hB hBT (p := fun α _ ↦ α ∈ AddSubmonoid.closure {β | T.IsSimpleRoot B β})
    (fun _ h ↦ AddSubmonoid.subset_closure h) fun _ _ _ _ _ ↦ add_mem

end TauCeti.SplitMaximalTorus
