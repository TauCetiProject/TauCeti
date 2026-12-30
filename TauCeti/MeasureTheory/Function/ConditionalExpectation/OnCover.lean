/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Conditional expectation glued along a conditioning cover

Let `m ≤ m0` be a sub-σ-algebra, `A n` a sequence of `m`-measurable sets whose union has null
complement, and `f` a function integrable on each `A n` but not necessarily integrable. Mathlib's
conditional expectation `μ[(A n).indicator f | m]` is then defined for every `n`, and these
functions are compatible on overlaps. Gluing them along the disjoint differences
`disjointed A n` gives a single strongly `m`-measurable function `TauCeti.condExpOnCover m μ A f`,
the conditional expectation of `f` on the explicit domain of functions integrable on the pieces of
the cover. This is the signed extension of conditional expectation used, for instance, to condition
a real random variable that is only integrable on an increasing sequence of conditioning events.

The main result identifies the glued function with the relative conditional expectation of
`TauCeti.IsRelativeCondExp`: when `μ.trim hm` is σ-finite, `condExpOnCover m μ A f` is a relative
conditional expectation of `f` (`TauCeti.isRelativeCondExp_condExpOnCover`), and a function is one
exactly when it agrees with `condExpOnCover m μ A f` almost everywhere
(`TauCeti.isRelativeCondExp_iff_ae_eq_condExpOnCover`). The theory of relative conditional
expectations then gives, for instance, independence of the cover and the pull-out property.

As for Mathlib's `MeasureTheory.condExp`, the glued function vanishes when `m ≤ m0` fails or
`μ.trim hm` is not σ-finite (`TauCeti.condExpOnCover_of_not_le`,
`TauCeti.condExpOnCover_of_not_sigmaFinite`), so statements that hold in these degenerate cases do
not assume σ-finiteness.

## Main definitions

* `TauCeti.condExpOnCover m μ A f`: on `disjointed A n`, the conditional expectation
  `μ[(A n).indicator f | m]`; zero off `⋃ n, A n`.

## Main results

* `TauCeti.isRelativeCondExp_condExpOnCover`, `TauCeti.isRelativeCondExp_iff_ae_eq_condExpOnCover`:
  identification with the relative conditional expectation.
* `TauCeti.indicator_condExpOnCover_ae_eq_condExp`: on every `m`-measurable set `s` on which `f` is
  integrable and which the cover exhausts up to a null set,
  `s.indicator (condExpOnCover m μ A f) = μ[s.indicator f | m]` almost everywhere; for `s = A n`
  these are the defining indicator identities.
* `TauCeti.ae_eq_condExpOnCover_iff_forall_indicator_ae_eq_condExp`: the indicator identities
  along the cover characterize the glued function up to null sets; one direction,
  `TauCeti.ae_eq_condExpOnCover_of_forall_indicator_ae_eq`, needs no integrability.
* `TauCeti.condExpOnCover_ae_eq_condExpOnCover`: independence of the cover.
* `TauCeti.condExpOnCover_ae_eq_condExp`: agreement with Mathlib's conditional expectation for
  integrable `f`.
* `TauCeti.condExpOnCover_congr_ae`: invariance under almost everywhere equality of `f`.
* `TauCeti.condExpOnCover_zero`, `TauCeti.condExpOnCover_add`, `TauCeti.condExpOnCover_neg`,
  `TauCeti.condExpOnCover_sub`, `TauCeti.condExpOnCover_smul`: linearity on a common cover.
* `TauCeti.condExpOnCover_bilin_left`: pull-out of an `m`-measurable factor.
* `TauCeti.condExpOnCover_condExpOnCover_of_le`: the tower property.
* `TauCeti.eLpNorm_condExpOnCover_le`: `Lᵖ` contraction.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §2.6.
-/

public section

noncomputable section

open MeasureTheory Set

open scoped ENNReal

namespace TauCeti

variable {α E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m m0 : MeasurableSpace α} {μ : Measure α} {A B : ℕ → Set α} {f f' g : α → E}

variable (m μ A f) in
/-- The **conditional expectation of `f` glued along the cover `A`**: on the disjoint difference
`disjointed A n`, it is Mathlib's conditional expectation `μ[(A n).indicator f | m]`, and it
vanishes off `⋃ n, A n`. When `m ≤ m0`, the trimmed measure `μ.trim hm` is σ-finite, the sets `A n`
are `m`-measurable and cover the space up to a null set, and `f` is integrable on each of them, this
is a relative conditional expectation of `f` (`TauCeti.isRelativeCondExp_condExpOnCover`). It is
zero if either of the first two conditions fails. -/
def condExpOnCover : α → E :=
  fun x ↦ ∑' n, (disjointed A n).indicator (μ[(A n).indicator f | m]) x

/-- On the `n`-th disjoint difference of the cover, the glued function is the conditional
expectation of the restriction of `f` to `A n`. -/
theorem condExpOnCover_eqOn_disjointed (n : ℕ) :
    EqOn (condExpOnCover m μ A f) (μ[(A n).indicator f | m]) (disjointed A n) := fun _ hx ↦
  (disjoint_disjointed A).tsum_indicator_apply_of_mem _ hx

/-- Off the union of the cover, the glued function vanishes. -/
theorem condExpOnCover_of_notMem {x : α} (hx : x ∉ ⋃ n, A n) : condExpOnCover m μ A f x = 0 := by
  rw [← iUnion_disjointed, mem_iUnion, not_exists] at hx
  simp [condExpOnCover, indicator_of_notMem (hx _)]

/-- If `m` is not a sub-σ-algebra of `m0`, the glued function vanishes, as does Mathlib's
conditional expectation. -/
theorem condExpOnCover_of_not_le (hm : ¬m ≤ m0) : condExpOnCover m μ A f = 0 := by
  ext x
  simp [condExpOnCover, condExp_of_not_le hm]

/-- If the trimmed measure `μ.trim hm` is not σ-finite, the glued function vanishes, as does
Mathlib's conditional expectation. -/
theorem condExpOnCover_of_not_sigmaFinite (hm : m ≤ m0) (hμm : ¬SigmaFinite (μ.trim hm)) :
    condExpOnCover m μ A f = 0 := by
  ext x
  simp [condExpOnCover, condExp_of_not_sigmaFinite hm hμm]

/-- The glued function is strongly `m`-measurable as soon as the sets of the cover are
`m`-measurable. -/
theorem stronglyMeasurable_condExpOnCover (hA : ∀ n, MeasurableSet[m] (A n)) :
    StronglyMeasurable[m] (condExpOnCover m μ A f) :=
  -- The measurable space is given explicitly, since instance synthesis would find `m0`.
  @StronglyMeasurable.hasSum _ _ _ m _ _ _ _ _ _ _ _ _
    (fun n ↦ stronglyMeasurable_condExp.indicator (MeasurableSet.disjointed hA n))
    fun x ↦ (disjoint_disjointed A).hasSum_indicator_apply _ x

/-- The glued function of the zero function is zero. -/
@[simp]
theorem condExpOnCover_zero : condExpOnCover m μ A (0 : α → E) = 0 := by
  ext x
  simp [condExpOnCover]

/-- **Gluing.** Let the union of the sets `A n` have null complement. A function `g` whose
restriction to each `A n` agrees almost everywhere with Mathlib's conditional expectation of the
restriction of `f` agrees almost everywhere with the glued function. Neither measurability of the
cover, integrability of `f` nor σ-finiteness of the trimmed measure is assumed. -/
theorem ae_eq_condExpOnCover_of_forall_indicator_ae_eq (hA0 : μ (⋃ n, A n)ᶜ = 0)
    (hg : ∀ n, (A n).indicator g =ᵐ[μ] μ[(A n).indicator f | m]) :
    g =ᵐ[μ] condExpOnCover m μ A f := by
  -- Almost every point lies in some `disjointed A n ⊆ A n`, where both sides are
  -- `μ[(A n).indicator f | m]`.
  filter_upwards [ae_all_iff.2 hg, mem_ae_iff.2 hA0] with x hx hxA
  rw [← iUnion_disjointed, mem_iUnion] at hxA
  obtain ⟨n, hn⟩ := hxA
  rw [condExpOnCover_eqOn_disjointed n hn, ← hx n, indicator_of_mem (disjointed_subset A n hn)]

/-- Glued functions inherit almost everywhere identities between the conditional expectations they
glue, for an operation fixing zero. -/
private theorem condExpOnCover_ae_eq_map₂ {f₁ f₂ f₃ : α → E} (φ : E → E → E) (hφ : φ 0 0 = 0)
    (h : ∀ n, μ[(A n).indicator f₃ | m] =ᵐ[μ]
      fun x ↦ φ (μ[(A n).indicator f₁ | m] x) (μ[(A n).indicator f₂ | m] x)) :
    condExpOnCover m μ A f₃ =ᵐ[μ]
      fun x ↦ φ (condExpOnCover m μ A f₁ x) (condExpOnCover m μ A f₂ x) := by
  filter_upwards [ae_all_iff.2 h] with x hx
  by_cases hxA : x ∈ ⋃ n, A n
  · rw [← iUnion_disjointed, mem_iUnion] at hxA
    obtain ⟨n, hn⟩ := hxA
    simp only [condExpOnCover_eqOn_disjointed n hn, hx n]
  · simp only [condExpOnCover_of_notMem hxA, hφ]

variable [CompleteSpace E]

/-- The glued function is unchanged, up to a null set, when `f` is changed on a null set. No
hypothesis on the cover is needed. -/
@[gcongr]
theorem condExpOnCover_congr_ae (h : f =ᵐ[μ] f') :
    condExpOnCover m μ A f =ᵐ[μ] condExpOnCover m μ A f' :=
  condExpOnCover_ae_eq_map₂ (f₂ := f') (fun a _ ↦ a) rfl fun n ↦
    condExp_congr_ae (h.mono fun x hx ↦ by simp only [indicator, hx])

/-- **Additivity on a common cover.** Neither σ-finiteness of the trimmed measure nor that the
cover exhausts the space is needed. -/
theorem condExpOnCover_add (hA : ∀ n, MeasurableSet (A n)) (hfA : ∀ n, IntegrableOn f (A n) μ)
    (hf'A : ∀ n, IntegrableOn f' (A n) μ) :
    condExpOnCover m μ A (f + f') =ᵐ[μ] condExpOnCover m μ A f + condExpOnCover m μ A f' :=
  condExpOnCover_ae_eq_map₂ (· + ·) (add_zero 0) fun n ↦ by
    rw [indicator_add']
    exact condExp_add ((hfA n).integrable_indicator (hA n)) ((hf'A n).integrable_indicator (hA n)) m

/-- **Negation.** No hypothesis on `f` or on the cover is needed. -/
theorem condExpOnCover_neg : condExpOnCover m μ A (-f) =ᵐ[μ] -condExpOnCover m μ A f :=
  condExpOnCover_ae_eq_map₂ (f₂ := f) (fun a _ ↦ -a) neg_zero fun n ↦ by
    rw [indicator_neg']
    exact condExp_neg _ m

/-- **Subtractivity on a common cover.** Neither σ-finiteness of the trimmed measure nor that the
cover exhausts the space is needed. -/
theorem condExpOnCover_sub (hA : ∀ n, MeasurableSet (A n)) (hfA : ∀ n, IntegrableOn f (A n) μ)
    (hf'A : ∀ n, IntegrableOn f' (A n) μ) :
    condExpOnCover m μ A (f - f') =ᵐ[μ] condExpOnCover m μ A f - condExpOnCover m μ A f' :=
  condExpOnCover_ae_eq_map₂ (· - ·) (sub_zero 0) fun n ↦ by
    rw [indicator_sub']
    exact condExp_sub ((hfA n).integrable_indicator (hA n)) ((hf'A n).integrable_indicator (hA n)) m

/-- **Homogeneity.** No hypothesis on `f` or on the cover is needed. -/
theorem condExpOnCover_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) :
    condExpOnCover m μ A (c • f) =ᵐ[μ] c • condExpOnCover m μ A f :=
  condExpOnCover_ae_eq_map₂ (f₂ := f) (fun a _ ↦ c • a) (smul_zero c) fun n ↦ by
    have hc : (A n).indicator (c • f) = c • (A n).indicator f :=
      funext (indicator_const_smul_apply (A n) c f)
    rw [hc]
    exact condExp_smul c _ m

section SigmaFinite

variable (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]

/-- **Identification with the relative conditional expectation.** Let `μ.trim hm` be σ-finite and
let `A n` be `m`-measurable sets, whose union has null complement, on each of which `f` is
integrable. Then the conditional expectation of `f` glued along `A` is a relative conditional
expectation of `f`. -/
theorem isRelativeCondExp_condExpOnCover (hA : ∀ n, MeasurableSet[m] (A n))
    (hA0 : μ (⋃ n, A n)ᶜ = 0) (hfA : ∀ n, IntegrableOn f (A n) μ) :
    IsRelativeCondExp hm μ f (condExpOnCover m μ A f) := by
  obtain ⟨g, hg⟩ :=
    (sigmaIntegrable_of_measure_compl_iUnion_eq_zero hA hA0 hfA).exists_isRelativeCondExp hm
  exact hg.congr_right (ae_eq_condExpOnCover_of_forall_indicator_ae_eq hA0
    fun n ↦ hg.indicator_ae_eq_condExp (hA n) (hfA n))

/-- **Identification with the relative conditional expectation.** Let `μ.trim hm` be σ-finite and
let `A n` be `m`-measurable sets, whose union has null complement, on each of which `f` is
integrable. Then `g` is a relative conditional expectation of `f` if and only if it agrees almost
everywhere with the conditional expectation of `f` glued along `A`. -/
theorem isRelativeCondExp_iff_ae_eq_condExpOnCover (hA : ∀ n, MeasurableSet[m] (A n))
    (hA0 : μ (⋃ n, A n)ᶜ = 0) (hfA : ∀ n, IntegrableOn f (A n) μ) :
    IsRelativeCondExp hm μ f g ↔ g =ᵐ[μ] condExpOnCover m μ A f :=
  have h := isRelativeCondExp_condExpOnCover hm hA hA0 hfA
  ⟨fun hg ↦ hg.ae_eq h (sigmaIntegrable_of_measure_compl_iUnion_eq_zero hA hA0 hfA),
    fun hg ↦ h.congr_right hg.symm⟩

end SigmaFinite

/-! Except for `setIntegral_condExpOnCover`, the following statements do not assume σ-finiteness of
the trimmed measure, nor, except for the tower property, `m ≤ m0`: in those degenerate cases the
glued function vanishes and the statements hold trivially. -/

/-- **Localization to conditioning events.** Let `s` be an `m`-measurable set on which `f` is
integrable and which is contained in `⋃ n, A n` up to a null set. The restriction of the glued
function to `s` agrees almost everywhere with Mathlib's conditional expectation of the restriction
of `f` to `s`. For `s = A n` these are the defining indicator identities of the glued function. The
cover need not exhaust the space. -/
theorem indicator_condExpOnCover_ae_eq_condExp (hA : ∀ n, MeasurableSet[m] (A n))
    (hfA : ∀ n, IntegrableOn f (A n) μ) {s : Set α} (hs : MeasurableSet[m] s)
    (hsA : μ (s \ ⋃ n, A n) = 0) (hfs : IntegrableOn f s μ) :
    s.indicator (condExpOnCover m μ A f) =ᵐ[μ] μ[s.indicator f | m] := by
  by_cases hm : m ≤ m0
  swap; · simp [condExpOnCover_of_not_le hm, condExp_of_not_le hm]
  have hfs' := hfs.integrable_indicator (hm _ hs)
  -- On `s ∩ A n`, both `μ[(A n).indicator f | m]` and `μ[s.indicator f | m]` are the conditional
  -- expectation of the restriction of `f` to `s ∩ A n`.
  have hsAn (n : ℕ) : s.indicator (μ[(A n).indicator f | m]) =ᵐ[μ]
      (A n).indicator (μ[s.indicator f | m]) := by
    refine (condExp_indicator ((hfA n).integrable_indicator (hm _ (hA n))) hs).symm.trans ?_
    rw [indicator_indicator, inter_comm, ← indicator_indicator]
    exact condExp_indicator hfs' (hA n)
  -- Off `s`, the conditional expectation of `s.indicator f` vanishes.
  have hs0 : μ[s.indicator f | m] =ᵐ[μ] s.indicator (μ[s.indicator f | m]) := by
    simpa only [indicator_indicator, inter_self] using condExp_indicator hfs' hs
  filter_upwards [ae_all_iff.2 hsAn, hs0, measure_eq_zero_iff_ae_notMem.1 hsA] with x hx hx0 hxA
  by_cases hxs : x ∈ s
  · obtain ⟨n, hn⟩ : ∃ n, x ∈ disjointed A n := by
      rw [← mem_iUnion, iUnion_disjointed]
      exact not_not.1 fun h ↦ hxA ⟨hxs, h⟩
    simpa only [indicator_of_mem hxs, indicator_of_mem (disjointed_subset A n hn),
      condExpOnCover_eqOn_disjointed n hn] using hx n
  · rw [hx0, indicator_of_notMem hxs, indicator_of_notMem hxs]

/-- The glued function has the same integral as `f` over every `m`-measurable set on which `f` is
integrable and which is contained in `⋃ n, A n` up to a null set, in particular over every
`m`-measurable subset of some `A n`. -/
theorem setIntegral_condExpOnCover (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    (hA : ∀ n, MeasurableSet[m] (A n)) (hfA : ∀ n, IntegrableOn f (A n) μ) {s : Set α}
    (hs : MeasurableSet[m] s) (hsA : μ (s \ ⋃ n, A n) = 0) (hfs : IntegrableOn f s μ) :
    ∫ x in s, condExpOnCover m μ A f x ∂μ = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator (hm _ hs), ← integral_indicator (hm _ hs),
    integral_congr_ae (indicator_condExpOnCover_ae_eq_condExp hA hfA hs hsA hfs),
    integral_condExp hm]

/-- **The indicator identities characterize the glued function.** Let `A n` be `m`-measurable sets,
whose union has null complement, on each of which `f` is integrable. A function agrees almost
everywhere with the conditional expectation of `f` glued along `A` if and only if its restriction
to each `A n` agrees almost everywhere with Mathlib's conditional expectation of the restriction of
`f` to `A n`. -/
theorem ae_eq_condExpOnCover_iff_forall_indicator_ae_eq_condExp (hA : ∀ n, MeasurableSet[m] (A n))
    (hA0 : μ (⋃ n, A n)ᶜ = 0) (hfA : ∀ n, IntegrableOn f (A n) μ) :
    g =ᵐ[μ] condExpOnCover m μ A f ↔ ∀ n, (A n).indicator g =ᵐ[μ] μ[(A n).indicator f | m] := by
  refine ⟨fun hg n ↦ ?_, fun hg ↦ ?_⟩
  · filter_upwards [indicator_condExpOnCover_ae_eq_condExp hA hfA (hA n)
      (by simp [sdiff_eq_empty.2 (subset_iUnion A n)]) (hfA n), hg] with x hx hgx
    rw [← hx]
    by_cases hxA : x ∈ A n <;> simp [hxA, hgx]
  · exact ae_eq_condExpOnCover_of_forall_indicator_ae_eq hA0 hg

/-- **Independence of the cover.** The conditional expectations of `f` glued along two covers
agree almost everywhere. -/
theorem condExpOnCover_ae_eq_condExpOnCover (hA : ∀ n, MeasurableSet[m] (A n))
    (hA0 : μ (⋃ n, A n)ᶜ = 0) (hfA : ∀ n, IntegrableOn f (A n) μ)
    (hB : ∀ n, MeasurableSet[m] (B n)) (hB0 : μ (⋃ n, B n)ᶜ = 0)
    (hfB : ∀ n, IntegrableOn f (B n) μ) :
    condExpOnCover m μ A f =ᵐ[μ] condExpOnCover m μ B f := by
  by_cases hm : m ≤ m0
  swap; · simp [condExpOnCover_of_not_le hm]
  by_cases hμm : SigmaFinite (μ.trim hm)
  swap; · simp [condExpOnCover_of_not_sigmaFinite hm hμm]
  exact (isRelativeCondExp_iff_ae_eq_condExpOnCover hm hB hB0 hfB).1
    (isRelativeCondExp_condExpOnCover hm hA hA0 hfA)

/-- **Agreement with Mathlib's conditional expectation.** For an integrable function, the
conditional expectation glued along any cover agrees almost everywhere with `μ[f | m]`. -/
theorem condExpOnCover_ae_eq_condExp (hA : ∀ n, MeasurableSet[m] (A n))
    (hA0 : μ (⋃ n, A n)ᶜ = 0) (hf : Integrable f μ) :
    condExpOnCover m μ A f =ᵐ[μ] μ[f | m] := by
  simpa using indicator_condExpOnCover_ae_eq_condExp hA (fun _ ↦ hf.integrableOn)
    MeasurableSet.univ (by rwa [← compl_eq_univ_sdiff]) hf.integrableOn

/-- The glued function is integrable on every `m`-measurable set on which `f` is integrable. The
cover need not exhaust the space. -/
theorem integrableOn_condExpOnCover (hA : ∀ n, MeasurableSet[m] (A n))
    (hfA : ∀ n, IntegrableOn f (A n) μ) {s : Set α} (hs : MeasurableSet[m] s)
    (hfs : IntegrableOn f s μ) : IntegrableOn (condExpOnCover m μ A f) s μ := by
  by_cases hm : m ≤ m0
  swap; · rw [condExpOnCover_of_not_le hm]; exact integrableOn_zero
  -- The glued function vanishes on the part of `s` off the cover.
  have hsU : (s ∩ ⋃ n, A n).indicator (condExpOnCover m μ A f) =
      s.indicator (condExpOnCover m μ A f) := by
    rw [← indicator_indicator, indicator_eq_self.2 fun x hx ↦
      not_not.1 fun hxA ↦ hx (condExpOnCover_of_notMem hxA)]
  rw [← integrable_indicator_iff (hm _ hs), ← hsU]
  exact integrable_condExp.congr (indicator_condExpOnCover_ae_eq_condExp hA hfA
    (hs.inter (MeasurableSet.iUnion hA)) (by simp [sdiff_eq_empty.2 inter_subset_right])
    (hfs.mono_set inter_subset_left)).symm

/-- **Pull-out property.** Let `a` be almost everywhere strongly `m`-measurable and `Bl` a
continuous bilinear map. If `f` is integrable on the sets of the cover `A` and
`x ↦ Bl (a x) (f x)` on the sets of the cover `B`, then conditioning `x ↦ Bl (a x) (f x)` along `B`
is pairing `a` with the conditional expectation of `f` glued along `A`. -/
theorem condExpOnCover_bilin_left [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (Bl : F →L[ℝ] E →L[ℝ] G) {a : α → F}
    (ha : AEStronglyMeasurable[m] a μ) (hA : ∀ n, MeasurableSet[m] (A n))
    (hA0 : μ (⋃ n, A n)ᶜ = 0) (hfA : ∀ n, IntegrableOn f (A n) μ)
    (hB : ∀ n, MeasurableSet[m] (B n)) (hB0 : μ (⋃ n, B n)ᶜ = 0)
    (hfB : ∀ n, IntegrableOn (fun x ↦ Bl (a x) (f x)) (B n) μ) :
    condExpOnCover m μ B (fun x ↦ Bl (a x) (f x)) =ᵐ[μ]
      fun x ↦ Bl (a x) (condExpOnCover m μ A f x) := by
  by_cases hm : m ≤ m0
  swap; · simp only [condExpOnCover_of_not_le hm, Pi.zero_apply, map_zero]; exact .rfl
  by_cases hμm : SigmaFinite (μ.trim hm)
  swap; · simp only [condExpOnCover_of_not_sigmaFinite hm hμm, Pi.zero_apply, map_zero]; exact .rfl
  exact (isRelativeCondExp_iff_ae_eq_condExpOnCover hm hB hB0 hfB).1
    ((isRelativeCondExp_condExpOnCover hm hA hA0 hfA).bilin_of_aestronglyMeasurable_left Bl ha
      (sigmaIntegrable_of_measure_compl_iUnion_eq_zero hA hA0 hfA)) |>.symm

/-- **Tower property.** For `m₁ ≤ m ≤ m0` and `m₁`-measurable sets `A n` on which `f` is
integrable, conditioning along `A` first on `m` and then on `m₁` is conditioning on `m₁`. The cover
need not exhaust the space. -/
theorem condExpOnCover_condExpOnCover_of_le {m₁ : MeasurableSpace α} (hm : m ≤ m0)
    (hm₁ : m₁ ≤ m) (hA : ∀ n, MeasurableSet[m₁] (A n)) (hfA : ∀ n, IntegrableOn f (A n) μ) :
    condExpOnCover m₁ μ A (condExpOnCover m μ A f) =ᵐ[μ] condExpOnCover m₁ μ A f := by
  have hm₁₀ : m₁ ≤ m0 := hm₁.trans hm
  by_cases hμm₁ : SigmaFinite (μ.trim hm₁₀)
  swap; · simp [condExpOnCover_of_not_sigmaFinite hm₁₀ hμm₁]
  have := sigmaFiniteTrim_mono (μ := μ) hm hm₁
  -- On each piece this is the tower property of Mathlib's conditional expectation.
  exact condExpOnCover_ae_eq_map₂ (f₂ := f) (fun a _ ↦ a) rfl fun n ↦
    (condExp_congr_ae (indicator_condExpOnCover_ae_eq_condExp (fun k ↦ hm₁ _ (hA k)) hfA
      (hm₁ _ (hA n)) (by simp [sdiff_eq_empty.2 (subset_iUnion A n)]) (hfA n))).trans
      (condExp_condExp_of_le hm₁ hm)

/-- **`Lᵖ` contraction.** For `1 ≤ p ≤ ∞`, the glued function has `Lᵖ` seminorm at most that of
`f`. The ambient measure may be infinite, the cover need not exhaust the space, and `f` need not be
integrable, not even on the sets of the cover. -/
theorem eLpNorm_condExpOnCover_le (hA : ∀ n, MeasurableSet[m] (A n)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (condExpOnCover m μ A f) p μ ≤ eLpNorm f p μ := by
  by_cases hm : m ≤ m0
  swap; · simp [condExpOnCover_of_not_le hm]
  by_cases hμm : SigmaFinite (μ.trim hm)
  swap; · simp [condExpOnCover_of_not_sigmaFinite hm hμm]
  rcases eq_top_or_lt_top (eLpNorm f p μ) with hfp | hfp
  · simp [hfp]
  obtain ⟨h, hh⟩ := (MemLp.sigmaIntegrable hm hp ((memLp_iff_eLpNorm_of_ne_zero
    (zero_lt_one.trans_le hp).ne').2 hfp)).exists_isRelativeCondExp hm
  -- On `A n`, the glued piece is the relative conditional expectation `h` of `f` if `f` is
  -- integrable on `A n`, and zero otherwise.
  have hpiece (n : ℕ) : ∀ᵐ x ∂μ, x ∈ A n → ‖μ[(A n).indicator f | m] x‖ ≤ ‖h x‖ := by
    by_cases hfn : IntegrableOn f (A n) μ
    · filter_upwards [hh.indicator_ae_eq_condExp (hA n) hfn] with x hx hxA
      rw [← hx, indicator_of_mem hxA]
    · rw [condExp_of_not_integrable (mt (integrable_indicator_iff (hm _ (hA n))).1 hfn)]
      simp
  refine (eLpNorm_mono_ae ((stronglyMeasurable_condExpOnCover hA).mono hm).aestronglyMeasurable
    ?_).trans (hh.eLpNorm_le hp)
  filter_upwards [ae_all_iff.2 hpiece] with x hx
  by_cases hxA : x ∈ ⋃ n, A n
  · rw [← iUnion_disjointed, mem_iUnion] at hxA
    obtain ⟨n, hn⟩ := hxA
    rw [condExpOnCover_eqOn_disjointed n hn]
    exact hx n (disjointed_subset A n hn)
  · simp [condExpOnCover_of_notMem hxA]

end TauCeti
