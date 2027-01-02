/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.BaseChange
public import TauCeti.RingTheory.Huber.Adic
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.WittVector.Ramified.Perfect

/-!
# Integral period chart rings

Let `W = W_O(A)` be the ramified Witt vectors with the `(π, [ϖ])`-adic topology. The period chart
of exponent `n` is the rational localisation of `W` on the subset `|π|ⁿ ≤ |[ϖ]| ≠ 0`. Its ring of
definition is `Cₙ = W⟨πⁿ/[ϖ]⟩`, its ring is `Bₙ = Cₙ[1/[ϖ]]`, and its plus ring is the integral
closure of `Cₙ` in `Bₙ`. On this chart `[ϖ]` is a pseudouniformiser, whereas `π` may vanish.

The numerators are `πⁿ` and `[ϖ]`; the second one adds only the fraction `[ϖ]/[ϖ] = 1`.

## Main definitions

* `TauCeti.RamifiedWittVector.PeriodChart`: the complete ring `Bₙ`.
* `TauCeti.RamifiedWittVector.periodChartPairOfDefinition`: its pair of definition, with ring of
  definition `Cₙ`.
* `TauCeti.RamifiedWittVector.periodChartPair`: the Huber pair `(Bₙ, Bₙ⁺)`.
* `TauCeti.RamifiedWittVector.periodChartPairMap`: the extension to period charts of an
  `O`-algebra homomorphism `f : W_O(A) → W_O(B)` with `f [ϖ] ^ j = [ψ] ^ k`, where `j, k ≠ 0`, from
  exponent `n` to exponent `m` with `m * k ≤ n * j`.
* `TauCeti.RamifiedWittVector.periodChartFrobeniusIso`: if `π = 0` in `A`, the `q`-th power map of
  `A` is bijective and `ψ ^ k = ϖ ^ q` with `k ≠ 0`, the Frobenius identifies the period chart of
  exponent `m * k` at `ϖ` with the one of exponent `m` at `ψ`.

## Main results

* `TauCeti.RamifiedWittVector.isPseudoUniformizer_algebraMap_periodChart`: `[ϖ]` is a topologically
  nilpotent unit of `Bₙ`.
* `TauCeti.RamifiedWittVector.isTateRing_periodChart`: `Bₙ` is a Tate ring.
* `TauCeti.RamifiedWittVector.periodChartPair_plus`: `Bₙ⁺` is the integral closure of `Cₙ`,
  and `TauCeti.RamifiedWittVector.mem_periodChartPair_plus` is the membership form.
* `TauCeti.RamifiedWittVector.periodChartPairOfDefinition_ringOfDefinition`: `Cₙ` is the completion
  of the subring `W[πⁿ/[ϖ]]` of `W[1/[ϖ]]`.
* `TauCeti.RamifiedWittVector.vle_algebraMap_periodChart`: the chart satisfies `|π|ⁿ ≤ |[ϖ]| ≠ 0`.
* `TauCeti.RamifiedWittVector.periodChartPair_hom_ext`: a morphism from `(Bₙ, Bₙ⁺)` to a
  Hausdorff Huber pair is determined by its restriction to `W`.
* `TauCeti.RamifiedWittVector.periodChartPairMap_id`,
  `TauCeti.RamifiedWittVector.periodChartPairMap_comp`: `periodChartPairMap` respects identities and
  composition.
* `TauCeti.RamifiedWittVector.existsUnique_periodChartPair_hom`: a continuous homomorphism from `W`
  to a complete Hausdorff Huber pair `(R, R⁺)`, with values in `R⁺` and with `|π|ⁿ ≤ |[ϖ]| ≠ 0` on
  `Spa (R, R⁺)`, factors uniquely through `(Bₙ, Bₙ⁺)`.

## References

The numerator presentation adapts `isOpen_span_windowNumerators` and
`hasDenominatorPower_windowNumerators` from `TauCeti.RingTheory.WittVector.Window.Localization`.

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1.1.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic], §8.1.
-/

public section

namespace TauCeti.RamifiedWittVector

open Huber IsLocalRing UniformSpace ValuationSpectrum

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {π : O}
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  {A : Type*} [CommRing A] [Algebra O A]

local notation "W" => RamifiedWittVector π

variable (π) in
/-- The numerators `πⁿ` and `[ϖ]` of the period chart `|π|ⁿ ≤ |[ϖ]| ≠ 0`. -/
noncomputable def periodNumerators (ϖ : A) (n : ℕ) : Finset (W A) :=
  letI := Classical.decEq (W A)
  {algebraMap O (W A) π ^ n, teichmuller ϖ}

@[simp]
theorem mem_periodNumerators {ϖ : A} {n : ℕ} {x : W A} :
    x ∈ periodNumerators π ϖ n ↔ x = algebraMap O (W A) π ^ n ∨ x = teichmuller ϖ := by
  simp [periodNumerators]

variable [TopologicalSpace (RamifiedWittVector π A)] [IsTopologicalRing (RamifiedWittVector π A)]
  {ϖ : A} (hI : IsAdic (Ideal.span {algebraMap O (RamifiedWittVector π A) π, teichmuller ϖ}))
  (n : ℕ)

-- the Teichmüller representative `[ϖ]`, the pair of definition `(W, (π, [ϖ]))`, and the inclusion
-- of its ring of definition in `W°`
local notation "τ" => (teichmuller ϖ : W A)
-- `id` states the finite generation for `Ideal.span`, so that `rw` and `simp` can use `P₀`
local notation "P₀" =>
  PairOfDefinition.adic _ hI (id (α := Ideal.FG _) (Submodule.fg_span (Set.toFinite _)))
local notation "hHuber" => Huber.isHuberRing_of_isAdic _ hI (Submodule.fg_span (Set.toFinite _))
local notation "hP₀" =>
  LE.le.trans_eq (PairOfDefinition.le_powerBoundedSubring P₀) (Eq.symm Pair.powerBounded_plus)

include hI in
/-- The numerators of a period chart span an open ideal for the `(π, [ϖ])`-adic topology. -/
theorem isOpen_span_periodNumerators :
    IsOpen (Ideal.span (periodNumerators π ϖ n : Set (W A)) : Set (W A)) := by
  rw [(P₀).isOpen_iff_le_radical, PairOfDefinition.adic_extendedIdealOfDefinition, Ideal.span_le,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Ideal.mem_radical_of_pow_mem (Ideal.le_radical (Ideal.subset_span
      (mem_periodNumerators.mpr (.inl rfl)))),
    Ideal.le_radical (Ideal.subset_span (mem_periodNumerators.mpr (.inr rfl)))⟩

include hI in
/-- The numerators and the denominator of a period chart satisfy the standing hypothesis of the
localisation topology. -/
theorem hasDenominatorPower_periodNumerators (P : PairOfDefinition (W A)) (S : Type*) [CommRing S]
    [Algebra (W A) S] [IsLocalization.Away τ S] :
    P.HasDenominatorPower (periodNumerators π ϖ n) τ S :=
  P.hasDenominatorPower_of_isOpen_span _ _ _ (isOpen_span_periodNumerators hI n)

/-- The **period chart ring** `Bₙ = W⟨πⁿ/[ϖ]⟩[1/[ϖ]]`: the completed rational localisation of the
ramified Witt vectors on `|π|ⁿ ≤ |[ϖ]| ≠ 0`. It is reducible, so that it carries the instances of
`TauCeti.Huber.ratLoc`. -/
noncomputable abbrev PeriodChart : Type _ :=
  ratLoc P₀ (periodNumerators π ϖ n) τ (hasDenominatorPower_periodNumerators hI n _ _)

/-- The pair of definition of the period chart ring; its ring of definition is
`Cₙ = W⟨πⁿ/[ϖ]⟩`. -/
noncomputable def periodChartPairOfDefinition : PairOfDefinition (PeriodChart hI n) :=
  (P₀).completionLocalization (periodNumerators π ϖ n) τ (Localization.Away τ)
    (hasDenominatorPower_periodNumerators hI n _ _)

/-- **The ring of definition of a period chart** is `Cₙ = W⟨πⁿ/[ϖ]⟩`: the completion of the subring
`W[πⁿ/[ϖ]]` of `W[1/[ϖ]]`, that is, the closure of its image in `Bₙ`. -/
@[simp]
theorem periodChartPairOfDefinition_ringOfDefinition :
    letI := (P₀).locUniformSpace (periodNumerators π ϖ n) τ (Localization.Away τ)
      (hasDenominatorPower_periodNumerators hI n _ _)
    letI := (P₀).isUniformAddGroup_locUniformSpace (periodNumerators π ϖ n) τ (Localization.Away τ)
      (hasDenominatorPower_periodNumerators hI n _ _)
    letI := (P₀).isTopologicalRing_locUniformSpace (periodNumerators π ϖ n) τ (Localization.Away τ)
      (hasDenominatorPower_periodNumerators hI n _ _)
    (periodChartPairOfDefinition hI n).ringOfDefinition =
      ((P₀).localizationUniform (periodNumerators π ϖ n) τ (Localization.Away τ)
        (hasDenominatorPower_periodNumerators hI n _ _)).completionRingOfDefinition := by
  rw [periodChartPairOfDefinition, PairOfDefinition.completionLocalization_ringOfDefinition]

/-- The ideal of definition of `Cₙ` is the completed ideal of definition of `W[πⁿ/[ϖ]]`. -/
@[simp]
theorem mem_periodChartPairOfDefinition_idealOfDefinition :
    letI := (P₀).locUniformSpace (periodNumerators π ϖ n) τ (Localization.Away τ)
      (hasDenominatorPower_periodNumerators hI n _ _)
    letI := (P₀).isUniformAddGroup_locUniformSpace (periodNumerators π ϖ n) τ (Localization.Away τ)
      (hasDenominatorPower_periodNumerators hI n _ _)
    letI := (P₀).isTopologicalRing_locUniformSpace (periodNumerators π ϖ n) τ (Localization.Away τ)
      (hasDenominatorPower_periodNumerators hI n _ _)
    ∀ {x : (periodChartPairOfDefinition hI n).ringOfDefinition},
      x ∈ (periodChartPairOfDefinition hI n).idealOfDefinition ↔
        (⟨x, by rw [← periodChartPairOfDefinition_ringOfDefinition]; exact x.property⟩ :
          ((P₀).localizationUniform (periodNumerators π ϖ n) τ (Localization.Away τ)
        (hasDenominatorPower_periodNumerators hI n _ _)).completionRingOfDefinition) ∈
            ((P₀).localizationUniform (periodNumerators π ϖ n) τ (Localization.Away τ)
        (hasDenominatorPower_periodNumerators hI n _ _)).completionIdeal :=
  (P₀).mem_completionLocalization_idealOfDefinition _ _ _ _

/-- The structure map `W → Bₙ` has values in `Cₙ`. -/
theorem algebraMap_mem_periodChartPairOfDefinition_ringOfDefinition (a : W A) :
    algebraMap (W A) (PeriodChart hI n) a ∈
      (periodChartPairOfDefinition hI n).ringOfDefinition := by
  rw [algebraMap_ratLoc, periodChartPairOfDefinition]
  exact (P₀).toCompletionLoc_mem_completionLocalization_ringOfDefinition _ _ _ _ (by simp)

/-- The fraction `πⁿ/[ϖ]` lies in `Cₙ`, and so in `Bₙ⁺` by
`periodChartPairOfDefinition_ringOfDefinition_le`. -/
theorem exists_mem_ringOfDefinition_algebraMap_pow_eq_mul :
    ∃ y ∈ (periodChartPairOfDefinition hI n).ringOfDefinition,
      algebraMap (W A) (PeriodChart hI n) (algebraMap O (W A) π ^ n) =
        algebraMap (W A) (PeriodChart hI n) τ * y := by
  rw [algebraMap_ratLoc, periodChartPairOfDefinition]
  refine ⟨_, (P₀).divBy_mem_completionLocalization_ringOfDefinition _ _ _ _
    (mem_periodNumerators.mpr (.inl rfl)), ?_⟩
  rw [mul_comm]
  exact ((P₀).map_divBy_mul_toCompletionLoc _ _ _ _ _ (RingHom.id _)).symm

/-- On a period chart, `[ϖ]` is a topologically nilpotent unit. -/
theorem isPseudoUniformizer_algebraMap_periodChart :
    IsPseudoUniformizer (algebraMap (W A) (PeriodChart hI n) τ) := by
  rw [algebraMap_ratLoc]
  refine (P₀).isPseudoUniformizer_toCompletionLoc _ _ _ _ ?_
  exact hI.isTopologicallyNilpotent_of_mem (Ideal.subset_span (by simp))

/-- The period chart ring is a Tate ring. -/
instance isTateRing_periodChart : IsTateRing (PeriodChart hI n) :=
  ⟨⟨_, isPseudoUniformizer_algebraMap_periodChart hI n⟩⟩

/-- The period chart `(Bₙ, Bₙ⁺)` as a Huber pair. Its plus ring is described by
`periodChartPair_plus`. -/
noncomputable def periodChartPair : Pair (PeriodChart hI n) :=
  haveI : IsHuberRing (W A) := hHuber
  (P₀).rationalLocalizationPair (Pair.powerBounded (W A)) hP₀
    (periodNumerators π ϖ n) τ (Localization.Away τ)
    (hasDenominatorPower_periodNumerators hI n _ _)

/-- The ring of definition `Cₙ` lies in the plus ring `Bₙ⁺`. -/
theorem periodChartPairOfDefinition_ringOfDefinition_le :
    (periodChartPairOfDefinition hI n).ringOfDefinition ≤ (periodChartPair hI n).plus :=
  haveI : IsHuberRing (W A) := hHuber
  (P₀).completionLocalization_ringOfDefinition_le_rationalLocalizationPair
    (Pair.powerBounded (W A)) hP₀ _ _ _ _

/-- **The plus ring of a period chart** is the integral closure of `Cₙ` in `Bₙ`. -/
@[simp]
theorem periodChartPair_plus :
    (periodChartPair hI n).plus =
      (integralClosure (periodChartPairOfDefinition hI n).ringOfDefinition
        (PeriodChart hI n)).toSubring := by
  have : IsHuberRing (W A) := hHuber
  rw [periodChartPair, periodChartPairOfDefinition]
  -- the ring of definition of `W` is all of `W`, so everything is integral over it
  exact (P₀).rationalLocalizationPair_plus_eq_integralClosure _ _ _ _ _ _ fun a _ ↦
    isIntegral_algebraMap (x := (⟨a, by simp⟩ : (P₀).ringOfDefinition))

/-- An element of `Bₙ` lies in `Bₙ⁺` if and only if it is integral over `Cₙ`. -/
theorem mem_periodChartPair_plus {x : PeriodChart hI n} :
    x ∈ (periodChartPair hI n).plus ↔
      IsIntegral (periodChartPairOfDefinition hI n).ringOfDefinition x := by
  rw [periodChartPair_plus]
  exact mem_integralClosure_iff _ _

/-- The structure map `W → Bₙ` has values in `Bₙ⁺`. -/
theorem algebraMap_mem_periodChartPair_plus (a : W A) :
    algebraMap (W A) (PeriodChart hI n) a ∈ (periodChartPair hI n).plus :=
  periodChartPairOfDefinition_ringOfDefinition_le hI n
    (algebraMap_mem_periodChartPairOfDefinition_ringOfDefinition hI n a)

/-- **A period chart satisfies its own bounds**: `|π|ⁿ ≤ |[ϖ]| ≠ 0` at every point of
`Spa (Bₙ, Bₙ⁺)`. With `algebraMap_mem_periodChartPair_plus`, this is what
`existsUnique_periodChartPair_hom` asks of a target. -/
theorem vle_algebraMap_periodChart {w : ValuationSpectrum (PeriodChart hI n)}
    (hw : w ∈ spa (periodChartPair hI n).plus) :
    w.toValuativeRel.vle (algebraMap (W A) (PeriodChart hI n) (algebraMap O (W A) π) ^ n)
        (algebraMap (W A) (PeriodChart hI n) τ) ∧
      ¬ w.toValuativeRel.vle (algebraMap (W A) (PeriodChart hI n) τ) 0 := by
  have : IsHuberRing (W A) := hHuber
  have h := (P₀).spaComap_toCompletionLocHom_mem_rationalSubset (Pair.powerBounded (W A))
    hP₀ (periodNumerators π ϖ n) τ (Localization.Away τ)
    (hasDenominatorPower_periodNumerators hI n _ _) ⟨w, hw⟩
  rw [Set.mem_preimage, mem_rationalSubset_iff] at h
  obtain ⟨-, h₁, h₂⟩ := h
  have h₁ := h₁ _ (mem_periodNumerators.mpr (.inl rfl))
  rw [Pair.Hom.spaComap_val, comap_vle, PairOfDefinition.toRingHom_toCompletionLocHom] at h₁ h₂
  rw [map_pow] at h₁
  rw [map_zero] at h₂
  rw [algebraMap_ratLoc]
  exact ⟨h₁, h₂⟩

/-- **The universal property of a period chart.** Let `(R, R⁺)` be a complete Hausdorff Huber pair
and `f : W → R` a continuous homomorphism with values in `R⁺`. If `|f(π)|ⁿ ≤ |f([ϖ])| ≠ 0` at every
point of `Spa (R, R⁺)`, then `f` factors uniquely through a morphism `(Bₙ, Bₙ⁺) → (R, R⁺)`. -/
theorem existsUnique_periodChartPair_hom {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [IsTopologicalRing R] [IsHuberRing R] [CompleteSpace R] [T0Space R]
    {V : Pair R} {f : W A →+* R} (hf : Continuous f) (hV : ∀ a, f a ∈ V.plus)
    (hbound : ∀ w ∈ spa V.plus,
      w.toValuativeRel.vle (f (algebraMap O (W A) π) ^ n) (f τ) ∧
        ¬ w.toValuativeRel.vle (f τ) 0) :
    ∃! g : Pair.Hom (periodChartPair hI n) V,
      g.toRingHom.comp (algebraMap (W A) (PeriodChart hI n)) = f := by
  have : IsHuberRing (W A) := hHuber
  let F : Pair.Hom (Pair.powerBounded (W A)) V := ⟨f, hf, fun a _ ↦ hV a⟩
  have hF : ∀ w : spa V.plus, F.spaComap w ∈
      Subtype.val ⁻¹' rationalSubset (Pair.powerBounded (W A)).plus
        (periodNumerators π ϖ n) τ := by
    intro w
    obtain ⟨h₁, h₂⟩ := hbound w w.property
    rw [Set.mem_preimage, mem_rationalSubset_iff]
    refine ⟨(F.spaComap w).property, fun t ht ↦ ?_, ?_⟩
    · rcases mem_periodNumerators.mp ht with rfl | rfl
      · rw [Pair.Hom.spaComap_val, comap_vle, map_pow]
        exact h₁
      · exact (F.spaComap w).val.toValuativeRel.vle_refl _
    · rw [Pair.Hom.spaComap_val, comap_vle, map_zero]
      exact h₂
  obtain ⟨g, hg, huniq⟩ :=
    (P₀).existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset (Pair.powerBounded (W A))
      hP₀ (periodNumerators π ϖ n) τ (Localization.Away τ)
      (hasDenominatorPower_periodNumerators hI n _ _) F hF
  rw [algebraMap_ratLoc]
  refine ⟨g, ?_, fun k hk ↦ huniq k (Pair.Hom.ext ?_)⟩
  · simpa only [Pair.Hom.toRingHom_comp, PairOfDefinition.toRingHom_toCompletionLocHom] using
      congrArg Pair.Hom.toRingHom hg
  · refine (Pair.Hom.toRingHom_comp ..).trans ?_
    rw [PairOfDefinition.toRingHom_toCompletionLocHom]
    exact hk

/-- Two morphisms from a period chart pair to a Hausdorff Huber pair are equal if they agree on the
ramified Witt vectors. -/
theorem periodChartPair_hom_ext {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsHuberRing R] [T2Space R]
    {V : Pair R} {g g' : Pair.Hom (periodChartPair hI n) V}
    (h : g.toRingHom.comp (algebraMap (W A) (PeriodChart hI n)) =
      g'.toRingHom.comp (algebraMap (W A) (PeriodChart hI n))) : g = g' := by
  rw [algebraMap_ratLoc] at h
  exact Pair.Hom.ext ((P₀).completion_locTopology_ringHom_ext_of_continuous
    (periodNumerators π ϖ n) τ (Localization.Away τ) (hasDenominatorPower_periodNumerators hI n _ _)
    g.toRingHom g'.toRingHom g.continuous_toRingHom g'.continuous_toRingHom h)

section Map

variable {B : Type*} [CommRing B] [Algebra O B]
  [TopologicalSpace (RamifiedWittVector π B)] [IsTopologicalRing (RamifiedWittVector π B)]
  {ψ : B} (hJ : IsAdic (Ideal.span {algebraMap O (RamifiedWittVector π B) π, teichmuller ψ}))
  {n} {m j k : ℕ}

-- the pair of definition `(W_O(B), (π, [ψ]))`
local notation "P₁" =>
  PairOfDefinition.adic _ hJ (id (α := Ideal.FG _) (Submodule.fg_span (Set.toFinite _)))

omit [TopologicalSpace (RamifiedWittVector π A)] [IsTopologicalRing (RamifiedWittVector π A)]
  [TopologicalSpace (RamifiedWittVector π B)] [IsTopologicalRing (RamifiedWittVector π B)] in
/-- The valuation estimate behind `periodChartPairMap`: if `|π| ≤ 1` and `|π|ᵐ ≤ |[ψ]|`, then
`|f(π)|ⁿ ≤ |f([ϖ])|`. -/
private theorem vle_map_pow_map_teichmuller {f : W A →ₐ[O] W B} (hj : j ≠ 0)
    (hfτ : f (teichmuller ϖ) ^ j = teichmuller ψ ^ k) (hnm : m * k ≤ n * j)
    {w : ValuationSpectrum (W B)} (hπ : w.toValuativeRel.vle (algebraMap O (W B) π) 1)
    (hψ : w.toValuativeRel.vle (algebraMap O (W B) π ^ m) (teichmuller ψ)) :
    w.toValuativeRel.vle (f (algebraMap O (W A) π ^ n)) (f (teichmuller ϖ)) := by
  rw [← vle_pow_pow_iff w _ _ hj, hfτ, ← valuation_le_iff]
  rw [← valuation_le_iff, map_one] at hπ
  rw [← valuation_le_iff] at hψ
  calc w.valuation (f (algebraMap O (W A) π ^ n) ^ j)
      = w.valuation (algebraMap O (W B) π) ^ (n * j) := by
        rw [map_pow f, f.commutes, ← pow_mul, map_pow]
    _ ≤ w.valuation (algebraMap O (W B) π) ^ (m * k) := pow_le_pow_of_le_one zero_le hπ hnm
    _ = w.valuation (algebraMap O (W B) π ^ m) ^ k := by rw [pow_mul, map_pow]
    _ ≤ w.valuation (teichmuller ψ) ^ k := pow_le_pow_left₀ zero_le hψ k
    _ = w.valuation (teichmuller ψ ^ k) := (map_pow ..).symm

/-- **Functoriality of period charts.** Let `f : W_O(A) → W_O(B)` be an `O`-algebra homomorphism
with `f [ϖ] ^ j = [ψ] ^ k` for some `j, k ≠ 0`. If `m * k ≤ n * j`, then `f` extends to a morphism
from the period chart pair `|π|ⁿ ≤ |[ϖ]| ≠ 0` of `A` to the period chart pair `|π|ᵐ ≤ |[ψ]| ≠ 0`
of `B`. For `f = id` and `j = k = 1` this is the restriction from exponent `n` to exponent `m ≤ n`.
It is the only extension by `periodChartPair_hom_ext`. -/
noncomputable def periodChartPairMap (f : W A →ₐ[O] W B) (hj : j ≠ 0) (hk : k ≠ 0)
    (hfτ : f (teichmuller ϖ) ^ j = teichmuller ψ ^ k) (hnm : m * k ≤ n * j) :
    Pair.Hom (periodChartPair hI n) (periodChartPair hJ m) :=
  haveI : IsHuberRing (W A) := hHuber
  haveI : IsHuberRing (W B) :=
    Huber.isHuberRing_of_isAdic _ hJ (Submodule.fg_span (Set.toFinite _))
  have hP₁ := (PairOfDefinition.le_powerBoundedSubring P₁).trans_eq Pair.powerBounded_plus.symm
  (P₀).pairHomOfSpaComapImageSubset (Pair.powerBounded (W A)) hP₀
    (periodNumerators π ϖ n) τ (Localization.Away τ) (hasDenominatorPower_periodNumerators hI n _ _)
    P₁ (Pair.powerBounded (W B)) hP₁ (periodNumerators π ψ m) (teichmuller ψ)
    (Localization.Away (teichmuller ψ : W B)) (hasDenominatorPower_periodNumerators hJ m _ _)
    ⟨f, continuous_of_teichmuller_pow_eq hI hJ f hk hfτ, fun a _ ↦ hP₁ (by simp)⟩ <| by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨-, h₁, h₂⟩ := (mem_rationalSubset_iff ..).mp hw
      have hπ := ((mem_spa_iff ..).mp w.property).2 (algebraMap O (W B) π) (hP₁ (by simp))
      refine (mem_rationalSubset_iff ..).mpr ⟨Subtype.property _, fun t ht ↦ ?_, ?_⟩
      · rcases mem_periodNumerators.mp ht with rfl | rfl
        · rw [Pair.Hom.spaComap_val, comap_vle]
          exact vle_map_pow_map_teichmuller hj hfτ hnm hπ
            (h₁ _ (mem_periodNumerators.mpr (.inl rfl)))
        · exact (Pair.Hom.spaComap _ w).val.toValuativeRel.vle_refl _
      · rw [Pair.Hom.spaComap_val, comap_vle, map_zero, RingHom.coe_coe]
        rwa [← vle_pow_zero_iff _ _ hj, hfτ, vle_pow_zero_iff _ _ hk]

/-- The restriction of `periodChartPairMap` to `W_O(A)` is the given homomorphism `f`, as an
equality of ring homomorphisms. -/
@[simp]
theorem toRingHom_periodChartPairMap_comp_algebraMap (f : W A →ₐ[O] W B) (hj : j ≠ 0)
    (hk : k ≠ 0) (hfτ : f (teichmuller ϖ) ^ j = teichmuller ψ ^ k) (hnm : m * k ≤ n * j) :
    (periodChartPairMap hI hJ f hj hk hfτ hnm).toRingHom.comp
        (algebraMap (W A) (PeriodChart hI n)) =
      (algebraMap (W B) (PeriodChart hJ m)).comp (f : W A →+* W B) := by
  have : IsHuberRing (W A) := hHuber
  have : IsHuberRing (W B) :=
    Huber.isHuberRing_of_isAdic _ hJ (Submodule.fg_span (Set.toFinite _))
  rw [algebraMap_ratLoc, algebraMap_ratLoc]
  exact PairOfDefinition.toRingHom_pairHomOfSpaComapImageSubset_comp_toCompletionLoc ..

/-- On `W_O(A)`, the morphism `periodChartPairMap` is the given homomorphism `f`. -/
@[simp]
theorem toRingHom_periodChartPairMap_algebraMap (f : W A →ₐ[O] W B) (hj : j ≠ 0) (hk : k ≠ 0)
    (hfτ : f (teichmuller ϖ) ^ j = teichmuller ψ ^ k) (hnm : m * k ≤ n * j) (a : W A) :
    (periodChartPairMap hI hJ f hj hk hfτ hnm).toRingHom
        (algebraMap (W A) (PeriodChart hI n) a) = algebraMap (W B) (PeriodChart hJ m) (f a) :=
  DFunLike.congr_fun (toRingHom_periodChartPairMap_comp_algebraMap hI hJ f hj hk hfτ hnm) a

/-- The identity of `W_O(A)` induces the identity of each period chart pair. -/
@[simp]
theorem periodChartPairMap_id (hj : j ≠ 0) (hk : k ≠ 0)
    (hϖ : AlgHom.id O (W A) (teichmuller ϖ) ^ j = teichmuller ϖ ^ k) (hn : n * k ≤ n * j) :
    periodChartPairMap hI hI (AlgHom.id O (W A)) hj hk hϖ hn =
      Pair.Hom.id (periodChartPair hI n) := by
  refine periodChartPair_hom_ext hI n (RingHom.ext fun a ↦ ?_)
  simp only [RingHom.comp_apply, toRingHom_periodChartPairMap_algebraMap, AlgHom.id_apply,
    Pair.Hom.toRingHom_id, RingHom.id_apply]

/-- The morphisms `periodChartPairMap` compose as the homomorphisms of ramified Witt vectors. -/
theorem periodChartPairMap_comp {C : Type*} [CommRing C] [Algebra O C]
    [TopologicalSpace (W C)] [IsTopologicalRing (W C)] {χ : C}
    (hK : IsAdic (Ideal.span {algebraMap O (W C) π, teichmuller χ})) {l j' k' : ℕ}
    (f : W A →ₐ[O] W B) (hj : j ≠ 0) (hk : k ≠ 0)
    (hfτ : f (teichmuller ϖ) ^ j = teichmuller ψ ^ k) (hnm : m * k ≤ n * j)
    (g : W B →ₐ[O] W C) (hj' : j' ≠ 0) (hk' : k' ≠ 0)
    (hgτ : g (teichmuller ψ) ^ j' = teichmuller χ ^ k') (hml : l * k' ≤ m * j') :
    (periodChartPairMap hJ hK g hj' hk' hgτ hml).comp (periodChartPairMap hI hJ f hj hk hfτ hnm) =
      periodChartPairMap hI hK (g.comp f) (mul_ne_zero hj hj') (mul_ne_zero hk' hk)
        (by calc g (f (teichmuller ϖ)) ^ (j * j')
              = g (f (teichmuller ϖ) ^ j) ^ j' := by rw [pow_mul, map_pow]
            _ = (g (teichmuller ψ) ^ j') ^ k := by rw [hfτ, map_pow, pow_right_comm]
            _ = teichmuller χ ^ (k' * k) := by rw [hgτ, pow_mul])
        (by calc l * (k' * k) = l * k' * k := by rw [mul_assoc]
            _ ≤ m * j' * k := Nat.mul_le_mul_right k hml
            _ = m * k * j' := mul_right_comm ..
            _ ≤ n * j * j' := Nat.mul_le_mul_right j' hnm
            _ = n * (j * j') := mul_assoc ..) := by
  refine periodChartPair_hom_ext hI n (RingHom.ext fun a ↦ ?_)
  simp only [Pair.Hom.toRingHom_comp, RingHom.comp_apply, toRingHom_periodChartPairMap_algebraMap,
    AlgHom.comp_apply]

end Map

section Frobenius

open CategoryTheory HuberPairCat

variable {ψ : A} {n} {m k : ℕ} (hπ : algebraMap O A π = 0)
  (hA : Function.Bijective fun a : A ↦ a ^ Nat.card (ResidueField O))
  (hk : k ≠ 0) (hψ : ψ ^ k = ϖ ^ Nat.card (ResidueField O)) (hnm : n = m * k)

-- the topology of `W` is also `(π, [ψ])`-adic
local notation "hJ" =>
  isAdic_span_algebraMap_teichmuller_of_pow_eq hI hk (Nat.card_pos.ne') hψ

/-- **The Frobenius identifies period charts.** Let `π = 0` in `A`, let the `q`-th power map of `A`
be bijective, and let `ψ ^ k = ϖ ^ q` with `k ≠ 0`. The Frobenius of `W_O(A)` extends to an
isomorphism from the period chart pair `|π| ^ (m * k) ≤ |[ϖ]| ≠ 0` to the period chart pair
`|π| ^ m ≤ |[ψ]| ≠ 0`. The topology is `(π, [ψ])`-adic by
`isAdic_span_algebraMap_teichmuller_of_pow_eq`.

For `ψ = ϖ` and `k = q` it compares the exponents `m * q` and `m` at the same `ϖ`; for `ψ = ϖ ^ q`
and `k = 1` it compares `ϖ` and `ϖ ^ q` at the same exponent. -/
noncomputable def periodChartFrobeniusIso :
    of (periodChartPair hI n) ≅ of (periodChartPair hJ m) :=
  { hom := ofHom (periodChartPairMap hI hJ (frobeniusEquiv hπ hA) one_ne_zero hk
      (by rw [pow_one, AlgEquiv.toAlgHom_apply, frobeniusEquiv_teichmuller_of_pow_eq hπ hA hψ])
      (by rw [mul_one, hnm]))
    inv := ofHom (periodChartPairMap hJ hI (frobeniusEquiv hπ hA).symm hk one_ne_zero
      (by rw [pow_one, AlgEquiv.toAlgHom_apply,
        frobeniusEquiv_symm_teichmuller_pow_of_pow_eq hπ hA hψ])
      (by rw [mul_one, hnm]))
    hom_inv_id := by
      rw [← ofHom_comp, ← ofHom_id]
      refine ofHom_inj.mpr ((periodChartPairMap_comp ..).trans ?_)
      simp only [AlgEquiv.symm_comp, periodChartPairMap_id]
    inv_hom_id := by
      rw [← ofHom_comp, ← ofHom_id]
      refine ofHom_inj.mpr ((periodChartPairMap_comp ..).trans ?_)
      simp only [AlgEquiv.comp_symm, periodChartPairMap_id] }

/-- On `W_O(A)`, the isomorphism `periodChartFrobeniusIso` is the Frobenius. -/
@[simp]
theorem periodChartFrobeniusIso_hom_algebraMap (a : W A) :
    (periodChartFrobeniusIso hI hπ hA hk hψ hnm).hom.hom.toRingHom
        (algebraMap (W A) (PeriodChart hI n) a) =
      algebraMap (W A) (PeriodChart hJ m) (frobenius a) := by
  rw [periodChartFrobeniusIso, hom_ofHom]
  exact (toRingHom_periodChartPairMap_algebraMap ..).trans
    (congrArg _ (frobeniusEquiv_apply hπ hA a))

/-- On `W_O(A)`, the inverse of `periodChartFrobeniusIso` is the inverse Frobenius. -/
@[simp]
theorem periodChartFrobeniusIso_inv_algebraMap (a : W A) :
    (periodChartFrobeniusIso hI hπ hA hk hψ hnm).inv.hom.toRingHom
        (algebraMap (W A) (PeriodChart hJ m) a) =
      algebraMap (W A) (PeriodChart hI n) ((frobeniusEquiv hπ hA).symm a) := by
  rw [periodChartFrobeniusIso, hom_ofHom]
  exact toRingHom_periodChartPairMap_algebraMap ..

end Frobenius

end TauCeti.RamifiedWittVector
