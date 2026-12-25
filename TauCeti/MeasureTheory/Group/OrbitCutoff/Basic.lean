/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.IdentDistrib
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.WithDensity.Fibre

/-!
# Integration over orbit spaces by cutoffs

Let a group `H` with a measure `ν` act measurably on a measure space `(X, μ)`. An integral over the
orbit space `H \ X` can be taken on `X` itself, against a weight whose integral along every orbit is
one. Such a weight is an *orbit cutoff* (`MeasureTheory.IsOrbitCutoff ν β`): a measurable
`β : X → [0, ∞]` with `∫ β (h • x) dν(h) = 1` for every `x`. For an `H`-invariant function `F`,
`∫_{H\X} F` is `∫_X F β dμ`. No orbit space, section or quotient measure is needed, and the action
need not come from a subgroup acting on its group.

When `ν` is invariant under inversion and `μ` is `H`-invariant, both s-finite, the map
`(x, h) ↦ h • x` carries `(β μ) × ν` to `μ` (`MeasureTheory.IsOrbitCutoff.measurePreserving_smul`).
This is the unfolding identity `∫_X (∫_H f (h • x) dν(h)) β(x) dμ(x) = ∫_X f dμ`, from which the
rest follows by Fubini's theorem. In particular an invariant function has the same distribution
under `β μ` for every cutoff `β` (`MeasureTheory.IsOrbitCutoff.identDistrib_withDensity`), so the
integral over the orbit space does not depend on the cutoff.

`MeasureTheory.Measure.cutoffMeasure ν μ` is `μ` weighted by a cutoff chosen once and for all; it is
the measure that computes integrals over `H \ X` when the action has a cutoff
(`MeasureTheory.HasOrbitCutoff`). For a subgroup `Γ` of a group `G`, acting by left multiplication
with counting measure, `Subgroup.cutoffMeasure Γ μ` computes integrals over `Γ \ G`.

This is a measure-theoretic notion, distinct from the topological cutoff functions
`TauCeti.MulAction.IsCutoff`: real-valued nonnegative functions whose translates sum to one at every
point and whose support meets the translates of each compact set for only finitely many group
elements. For a countable group with counting measure an orbit cutoff is a measurable weight whose
values along every orbit sum to one (`MeasureTheory.isOrbitCutoff_count_iff`).

## Main definitions

* `MeasureTheory.IsOrbitCutoff ν β`: `β` is a measurable weight with integral one on every orbit.
* `MeasureTheory.HasOrbitCutoff ν X`: the action of `H` on `X` has an orbit cutoff for `ν`.
* `MeasureTheory.Measure.cutoffMeasure ν μ`: `μ` weighted by a chosen orbit cutoff.
* `Subgroup.cutoffMeasure Γ μ`: the measure computing integrals over `Γ \ G`.
* `MeasureTheory.IsAddOrbitCutoff`, `MeasureTheory.HasAddOrbitCutoff`,
  `MeasureTheory.Measure.addCutoffMeasure` and `AddSubgroup.cutoffMeasure`: the same for an
  additive action. Each result below has an additive form.

## Main results

* `MeasureTheory.IsOrbitCutoff.comp_monoidHom`: a cutoff for the image of a subgroup under a
  homomorphism that is injective on it pulls back to a cutoff for the subgroup.
* `MeasureTheory.IsOrbitCutoff.measurePreserving_smul`: unfolding, `(β μ) × ν ↦ μ`.
* `MeasureTheory.IsOrbitCutoff.lintegral_lintegral_smul_mul`,
  `MeasureTheory.IsOrbitCutoff.integral_integral_smul`: unfolding for nonnegative and for integrable
  functions.
* `MeasureTheory.IsOrbitCutoff.identDistrib_withDensity_of_measurePreserving`: an invariant `F`
  under `β μ` has the distribution of `F ∘ T` under any measure `m` unfolding to `μ` along `T`.
* `MeasureTheory.identDistrib_cutoffMeasure_of_measurePreserving`: the same for the measure
  `ν.cutoffMeasure μ` weighted by the chosen cutoff.
* `MeasureTheory.ae_cutoffMeasure_iff`: an invariant measurable property holds almost everywhere for
  `ν.cutoffMeasure μ` exactly when it does for `μ`.
* `MeasureTheory.ae_cutoffMeasure_iff_of_countable`: the same for a countable group and an arbitrary
  invariant property.
* `MeasureTheory.sfinite_of_sfinite_cutoffMeasure`: an invariant measure for a countable group is
  s-finite if its cutoff measure is.
* `MeasureTheory.IsOrbitCutoff.identDistrib_withDensity`: independence of the cutoff.
* `MeasureTheory.identDistrib_cutoffMeasure_comp`: change of variables along an equivariant measure
  preserving map.

## References

* O. Kallenberg, *Invariant measures and disintegrations with applications to Palm and related
  kernels*, Probab. Theory Related Fields 139 (2007), 285–310, as cited in D. Gentner and G. Last,
  *Palm pairs and the general mass-transport principle*, Math. Z. 267 (2011), §2.
* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.

The statements and proofs are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/QuotientMeasure/Basic.lean` (`New.IsCutoff`,
`New.measurePreserving_smul_prod`, `New.IsCutoff.measurePreserving`,
`New.identDistrib_orbitMeasure_of_unfold`, `New.identDistrib_orbitMeasure`,
`New.identDistrib_orbitMeasure_comp`) and `src/Lib/Adelic/QuotientMeasure/MovingTheQuotient.lean`
(`New.IsCutoff.integrable_orbitMeasure_iff`).
-/

public section

open MeasureTheory Measure ProbabilityTheory

open scoped ENNReal

namespace MeasureTheory

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

section Defs

variable [SMul H X]

omit [SMul H X] in
/-- An **additive orbit cutoff** for the additive action of `H` on `X` and the measure `ν` on `H`
is a measurable weight `β : X → [0, ∞]` whose integral along every orbit is one:
`∫ β (h +ᵥ x) dν(h) = 1` for every `x`. -/
structure IsAddOrbitCutoff [VAdd H X] (ν : Measure H) (β : X → ℝ≥0∞) : Prop where
  /-- An additive orbit cutoff is measurable. -/
  measurable : Measurable β
  /-- An additive orbit cutoff has integral one along every orbit. -/
  lintegral_vadd (x : X) : ∫⁻ h, β (h +ᵥ x) ∂ν = 1

/-- An **orbit cutoff** for the action of `H` on `X` and the measure `ν` on `H` is a measurable
weight `β : X → [0, ∞]` whose integral along every orbit is one: `∫ β (h • x) dν(h) = 1` for every
`x`. Integrating an `H`-invariant function against `β μ` computes its integral over `H \ X`. -/
@[to_additive existing IsAddOrbitCutoff]
structure IsOrbitCutoff (ν : Measure H) (β : X → ℝ≥0∞) : Prop where
  /-- An orbit cutoff is measurable. -/
  measurable : Measurable β
  /-- An orbit cutoff has integral one along every orbit. -/
  lintegral_smul (x : X) : ∫⁻ h, β (h • x) ∂ν = 1

/-- The additive action of `H` on `X` **has an orbit cutoff** for the measure `ν` on `H`. -/
class HasAddOrbitCutoff (ν : Measure H) (X : Type*) [MeasurableSpace X] [VAdd H X] : Prop where
  /-- Some weight is an additive orbit cutoff. -/
  exists_isAddOrbitCutoff : ∃ β : X → ℝ≥0∞, IsAddOrbitCutoff ν β

/-- The action of `H` on `X` **has an orbit cutoff** for the measure `ν` on `H`. -/
@[to_additive existing HasAddOrbitCutoff]
class HasOrbitCutoff (ν : Measure H) (X : Type*) [MeasurableSpace X] [SMul H X] : Prop where
  /-- Some weight is an orbit cutoff. -/
  exists_isOrbitCutoff : ∃ β : X → ℝ≥0∞, IsOrbitCutoff ν β

variable (ν : Measure H)

/-- A weight on `X` that is an orbit cutoff for `ν` whenever the action has one
(`MeasureTheory.Measure.isOrbitCutoff_orbitCutoff`), chosen once and for all; otherwise it is an
unspecified function. -/
@[to_additive Measure.addOrbitCutoff
  /-- A weight on `X` that is an additive orbit cutoff for `ν` whenever the additive action has
one (`MeasureTheory.Measure.isAddOrbitCutoff_addOrbitCutoff`), chosen once and for all;
otherwise it is an unspecified function. -/]
noncomputable def Measure.orbitCutoff : X → ℝ≥0∞ :=
  Classical.epsilon (IsOrbitCutoff ν)

/-- The measure `μ` weighted by the chosen orbit cutoff `ν.orbitCutoff`. When the action has a
cutoff, `ν` is inversion invariant and `μ` is `H`-invariant, both s-finite, integrating an
`H`-invariant function against it computes its integral over `H \ X`, and every cutoff gives the
same result (`MeasureTheory.IsOrbitCutoff.identDistrib_withDensity`). -/
@[to_additive Measure.addCutoffMeasure
  /-- The measure `μ` weighted by the chosen additive orbit cutoff `ν.addOrbitCutoff`. -/]
noncomputable def Measure.cutoffMeasure (μ : Measure X) : Measure X :=
  μ.withDensity ν.orbitCutoff

/-- If the action has an orbit cutoff, the chosen weight `ν.orbitCutoff` is an orbit cutoff. -/
@[to_additive Measure.isAddOrbitCutoff_addOrbitCutoff]
theorem Measure.isOrbitCutoff_orbitCutoff [h : HasOrbitCutoff ν X] :
    IsOrbitCutoff ν (ν.orbitCutoff : X → ℝ≥0∞) :=
  Classical.epsilon_spec h.exists_isOrbitCutoff

/-- An orbit cutoff gives the action an orbit cutoff. -/
@[to_additive IsAddOrbitCutoff.hasAddOrbitCutoff]
theorem IsOrbitCutoff.hasOrbitCutoff {ν : Measure H} {β : X → ℝ≥0∞} (hβ : IsOrbitCutoff ν β) :
    HasOrbitCutoff ν X :=
  ⟨β, hβ⟩

/-- An equivariant measurable equivalence transports an orbit cutoff to a cutoff for
the pushforward of the acting measure. -/
@[to_additive /-- An equivariant measurable equivalence transports an additive orbit cutoff
to a cutoff for the pushforward of the acting measure. -/]
theorem IsOrbitCutoff.map {ν : Measure H} {β : X → ℝ≥0∞} (hβ : IsOrbitCutoff ν β)
    {H' Y : Type*} [MeasurableSpace H'] [MeasurableSpace Y] [SMul H' Y] [MeasurableSMul H' Y]
    {σ : H → H'} (hσ : Measurable σ) (T : X ≃ᵐ Y)
    (hT : ∀ (h : H) (x : X), T (h • x) = σ h • T x) :
    IsOrbitCutoff (ν.map σ) (β ∘ T.symm) := by
  have hm := hβ.measurable.comp T.symm.measurable
  refine ⟨hm, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := T.surjective y
  rw [lintegral_map (f := fun h ↦ (β ∘ T.symm) (h • T x))
    (hm.comp (measurable_smul_const (T x))) hσ]
  simp only [Function.comp_apply, ← hT, MeasurableEquiv.symm_apply_apply, hβ.lintegral_smul]

/-- The measure `cutoffMeasure ν μ` is `μ` weighted by the chosen cutoff. -/
@[to_additive Measure.addCutoffMeasure_def]
theorem Measure.cutoffMeasure_def (μ : Measure X) :
    ν.cutoffMeasure μ = μ.withDensity ν.orbitCutoff :=
  (rfl)

/-- The cutoff measure of the zero measure is zero. -/
@[to_additive (attr := simp) Measure.addCutoffMeasure_zero]
theorem Measure.cutoffMeasure_zero : ν.cutoffMeasure (0 : Measure X) = 0 := by
  rw [cutoffMeasure_def, withDensity_zero_left]

/-- The cutoff measure is additive in the measure. -/
@[to_additive Measure.addCutoffMeasure_add]
theorem Measure.cutoffMeasure_add (μ μ' : Measure X) :
    ν.cutoffMeasure (μ + μ') = ν.cutoffMeasure μ + ν.cutoffMeasure μ' := by
  rw [cutoffMeasure_def, cutoffMeasure_def, cutoffMeasure_def, withDensity_add_measure]

/-- The cutoff measure commutes with scaling the measure. -/
@[to_additive Measure.addCutoffMeasure_smul]
theorem Measure.cutoffMeasure_smul (c : ℝ≥0∞) (μ : Measure X) :
    ν.cutoffMeasure (c • μ) = c • ν.cutoffMeasure μ := by
  rw [cutoffMeasure_def, cutoffMeasure_def, withDensity_smul_measure]

end Defs

/-- For counting measure, an orbit cutoff is a measurable weight whose values along every orbit sum
to one. -/
@[to_additive isAddOrbitCutoff_count_iff]
theorem isOrbitCutoff_count_iff [SMul H X] [MeasurableSingletonClass H] {β : X → ℝ≥0∞} :
    IsOrbitCutoff (count : Measure H) β ↔ Measurable β ∧ ∀ x : X, ∑' h : H, β (h • x) = 1 := by
  simp only [← lintegral_count]
  exact ⟨fun h ↦ ⟨h.measurable, h.lintegral_smul⟩, fun ⟨hm, h⟩ ↦ ⟨hm, h⟩⟩

/-- **Pullback of an orbit cutoff along a homomorphism.** Let `f : G → G'` be a measurable
homomorphism that is injective on the subgroup `Γ`. If `β` is an orbit cutoff on `G'` for the
counting measure of the image `f(Γ)`, then `β ∘ f` is an orbit cutoff on `G` for the counting
measure of `Γ`. -/
@[to_additive
  /-- **Pullback of an additive orbit cutoff along a homomorphism.** Let `f : G → G'` be a
measurable homomorphism that is injective on the subgroup `Γ`. If `β` is an additive orbit cutoff on
`G'` for the counting measure of the image `f(Γ)`, then `β ∘ f` is an additive orbit cutoff on `G`
for the counting measure of `Γ`. -/]
theorem IsOrbitCutoff.comp_monoidHom {G G' : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [Group G'] [MeasurableSpace G'] [MeasurableSingletonClass G']
    {f : G →* G'} (hf : Measurable f) {Γ : Subgroup G} (hΓ : Set.InjOn f Γ) {β : G' → ℝ≥0∞}
    (hβ : IsOrbitCutoff (count : Measure (Γ.map f)) β) :
    IsOrbitCutoff (count : Measure Γ) (β ∘ f) := by
  refine isOrbitCutoff_count_iff.2 ⟨hβ.measurable.comp hf, fun x ↦ ?_⟩
  rw [← (isOrbitCutoff_count_iff.1 hβ).2 (f x)]
  simp only [Function.comp_apply, Subgroup.smul_def, smul_eq_mul, map_mul]
  exact (tsum_image (fun t ↦ β (t * f x)) hΓ).symm

/-- A counting orbit cutoff is pointwise bounded by one, since the identity term occurs in
its normalized orbit sum. -/
@[to_additive IsAddOrbitCutoff.le_one
  /-- An additive counting orbit cutoff is pointwise bounded by one, since the zero translate
occurs in its normalized orbit sum. -/]
theorem IsOrbitCutoff.le_one [Monoid H] [MulAction H X] [MeasurableSingletonClass H]
    {β : X → ℝ≥0∞} (hβ : IsOrbitCutoff (count : Measure H) β) (x : X) : β x ≤ 1 := by
  rw [← (isOrbitCutoff_count_iff.mp hβ).2 x]
  simpa using le_tsum (fun h : H ↦ β (h • x)) 1

/-- If the acting group is trivial, the only orbit cutoff for counting measure is the constant
function `1`, so the cutoff measure of `μ` is `μ`. -/
@[to_additive (attr := simp) Measure.addCutoffMeasure_count_of_subsingleton
  /-- If the acting additive group is trivial, the only additive orbit cutoff for counting measure
is the constant function `1`, so the cutoff measure of `μ` is `μ`. -/]
theorem Measure.cutoffMeasure_count_of_subsingleton [Monoid H] [MulAction H X] [Subsingleton H]
    (μ : Measure X) : (count : Measure H).cutoffMeasure μ = μ := by
  have h_sum (β : X → ℝ≥0∞) (x : X) : ∑' h : H, β (h • x) = β x := by
    rw [tsum_eq_single 1 fun h hh ↦ (hh (Subsingleton.elim h 1)).elim, one_smul]
  have : HasOrbitCutoff (count : Measure H) X :=
    ⟨1, isOrbitCutoff_count_iff.2 ⟨measurable_const, fun x ↦ h_sum 1 x⟩⟩
  have h_one : (Measure.orbitCutoff (count : Measure H) : X → ℝ≥0∞) = 1 := funext fun x ↦
    (h_sum _ x).symm.trans ((isOrbitCutoff_count_iff.1 (isOrbitCutoff_orbitCutoff _)).2 x)
  rw [cutoffMeasure_def, h_one, withDensity_one]

/-! ### Countable groups -/

/-- **Null sets of the cutoff measure of a countable group.** Let `H` be countable and let `μ` be
`H`-invariant. A property of `x ∈ X` that holds at `x` whenever it holds at some `h • x` holds
almost everywhere for `ν.cutoffMeasure μ` exactly when it holds almost everywhere for `μ`. Unlike in
`MeasureTheory.ae_cutoffMeasure_iff`, neither the property nor the action need be measurable, and
the measures need not be s-finite. -/
@[to_additive ae_addCutoffMeasure_iff_of_countable
  /-- **Null sets of the cutoff measure of a countable additive group.** Let `H` be countable and
let `μ` be `H`-invariant. A property of `x ∈ X` that holds at `x` whenever it holds at some `h +ᵥ x`
holds almost everywhere for `ν.addCutoffMeasure μ` exactly when it holds almost everywhere for `μ`.
Unlike in `MeasureTheory.ae_addCutoffMeasure_iff`, neither the property nor the action need be
measurable, and the measures need not be s-finite. -/]
theorem ae_cutoffMeasure_iff_of_countable [SMul H X] [Countable H] {ν : Measure H}
    [HasOrbitCutoff ν X] {μ : Measure X} [SMulInvariantMeasure H X μ] {p : X → Prop}
    (hp : ∀ (h : H) (x : X), p (h • x) → p x) :
    (∀ᵐ x ∂ν.cutoffMeasure μ, p x) ↔ ∀ᵐ x ∂μ, p x := by
  have hβ := isOrbitCutoff_orbitCutoff (X := X) ν
  rw [cutoffMeasure_def, ae_withDensity_iff hβ.measurable]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hx _ ↦ hx⟩
  have h_all : ∀ᵐ x ∂μ, ∀ g : H, ν.orbitCutoff (g • x) ≠ 0 → p (g • x) :=
    ae_all_iff.2 fun g ↦ (tendsto_smul_ae μ g).eventually h
  filter_upwards [h_all] with x hx
  -- the cutoff has integral one along the orbit of `x`, so it is nonzero somewhere on it
  obtain ⟨g, hg⟩ : ∃ g : H, ν.orbitCutoff (g • x) ≠ 0 := by
    by_contra! h_zero
    simpa [h_zero] using hβ.lintegral_smul x
  exact hp g x (hx g hg)

/-- A measure `μ` invariant under a countable group is s-finite if its cutoff measure is, since `μ`
is absolutely continuous with respect to the sum of the translates of the cutoff measure. -/
@[to_additive sfinite_of_sfinite_addCutoffMeasure
  /-- A measure `μ` invariant under a countable additive group is s-finite if its cutoff measure is,
since `μ` is absolutely continuous with respect to the sum of the translates of the cutoff
measure. -/]
theorem sfinite_of_sfinite_cutoffMeasure [Group H] [MulAction H X] [Countable H]
    [MeasurableConstSMul H X] (ν : Measure H) [HasOrbitCutoff ν X] {μ : Measure X}
    [SMulInvariantMeasure H X μ] [SFinite (ν.cutoffMeasure μ)] : SFinite μ := by
  refine sfinite_of_absolutelyContinuous
    (ν := Measure.sum fun h : H ↦ (ν.cutoffMeasure μ).map (h • ·)) (.mk fun t ht h_null ↦ ?_)
  -- almost every orbit for the cutoff measure misses `t`, hence almost every orbit for `μ` does
  have h_orbit : ∀ᵐ x ∂ν.cutoffMeasure μ, ∀ h : H, h • x ∉ t := by
    refine ae_all_iff.2 fun h ↦ ?_
    have h_map := Measure.sum_apply_eq_zero.1 h_null h
    rw [map_apply (measurable_const_smul h) ht] at h_map
    exact measure_eq_zero_iff_ae_notMem.1 h_map
  rw [ae_cutoffMeasure_iff_of_countable fun g x hx h ↦ by
    simpa only [smul_smul, inv_mul_cancel_right] using hx (h * g⁻¹)] at h_orbit
  exact measure_eq_zero_iff_ae_notMem.2 (h_orbit.mono fun x hx ↦ by simpa using hx 1)

/-! ### Unfolding along a measure that unfolds to `μ` -/

section Unfold

variable [SMul H X] [MeasurableSMul₂ H X] {ν : Measure H} {μ : Measure X} {β : X → ℝ≥0∞}
  {Y : Type*} [MeasurableSpace Y] {F : X → Y}

/-- **The quotient integral does not depend on how `μ` is unfolded.** Let `β` be an orbit cutoff
for `ν`, let `σ` carry an s-finite measure `ρ` to `ν`, and let `(z, l) ↦ σ l • T z` carry `m × ρ`
to `μ`, with `T` measurable. Then a measurable `H`-invariant function `F` has the
same distribution under `β μ` as `F ∘ T` under `m`. -/
@[to_additive]
theorem IsOrbitCutoff.identDistrib_withDensity_of_measurePreserving (hβ : IsOrbitCutoff ν β)
    {Z L : Type*} [MeasurableSpace Z] [MeasurableSpace L] {ρ : Measure L} [SFinite ρ]
    {σ : L → H} (hσ : MeasurePreserving σ ρ ν) {T : Z → X} {m : Measure Z}
    (hT_unfold : MeasurePreserving (fun p : Z × L ↦ σ p.2 • T p.1) (m.prod ρ) μ)
    (hF : Measurable F) (hT : Measurable T) (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F (F ∘ T) (μ.withDensity β) m := by
  have hβm := hβ.measurable
  have h_orbit (z : Z) : ∫⁻ l, β (σ l • T z) ∂ρ = 1 := by
    rw [← hβ.lintegral_smul (T z), ← hσ.lintegral_comp (by fun_prop)]
  simpa only [one_smul] using hT_unfold.identDistrib_withDensity_of_lintegral_const
    hβ.measurable (ae_of_all _ h_orbit) hF (hF.comp hT) (ae_of_all _ fun p ↦ hF_inv _ _)

/-- **The quotient integral does not depend on how `μ` is unfolded**, for the chosen cutoff. Let `σ`
carry an s-finite measure `ρ` to `ν`, and let `(z, l) ↦ σ l • T z` carry `m × ρ` to `μ`, with `T`
measurable. Then a measurable `H`-invariant function `F` has the same distribution under
`ν.cutoffMeasure μ` as `F ∘ T` under `m`. -/
@[to_additive identDistrib_addCutoffMeasure_of_measurePreserving]
theorem identDistrib_cutoffMeasure_of_measurePreserving [HasOrbitCutoff ν X] {Z L : Type*}
    [MeasurableSpace Z] [MeasurableSpace L] {ρ : Measure L} [SFinite ρ] {σ : L → H}
    (hσ : MeasurePreserving σ ρ ν) {T : Z → X} {m : Measure Z}
    (hT_unfold : MeasurePreserving (fun p : Z × L ↦ σ p.2 • T p.1) (m.prod ρ) μ)
    (hF : Measurable F) (hT : Measurable T) (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F (F ∘ T) (ν.cutoffMeasure μ) m := by
  rw [cutoffMeasure_def]
  exact (isOrbitCutoff_orbitCutoff ν).identDistrib_withDensity_of_measurePreserving hσ hT_unfold hF
    hT hF_inv

end Unfold

/-! ### Unfolding with a cutoff -/

section Group

variable [Group H] [MulAction H X] [MeasurableInv H] [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite ν] {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]
  {β : X → ℝ≥0∞}

/-- For any measurable weight `β`, the map `(x, h) ↦ h • x` carries `(β μ) × ν` to `μ` weighted by
the integral of `β` along orbits, `x ↦ ∫ β (h • x) dν⁻¹(h)`. -/
@[to_additive measurePreserving_vadd_prod_withDensity]
theorem measurePreserving_smul_prod_withDensity (hβ : Measurable β) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν)
      (μ.withDensity fun x ↦ ∫⁻ h, β (h • x) ∂ν.inv) := by
  have h_smul : Measurable fun p : X × H ↦ p.2 • p.1 := by fun_prop
  refine ⟨h_smul, ext fun s hs ↦ ?_⟩
  -- For fixed `h` substitute `x ↦ h • x`, which preserves `μ`; then swap the integrals.
  have h_slice (h : H) : μ.withDensity β ((h • ·) ⁻¹' s) = ∫⁻ x in s, β (h⁻¹ • x) ∂μ := by
    rw [← (measurePreserving_smul h μ).setLIntegral_comp_preimage hs (by fun_prop),
      withDensity_apply _ (measurable_const_smul h hs)]
    simp
  rw [map_apply h_smul hs, prod_apply_symm (h_smul hs), withDensity_apply _ hs]
  calc _ = ∫⁻ h, ∫⁻ x in s, β (h⁻¹ • x) ∂μ ∂ν := lintegral_congr h_slice
    _ = ∫⁻ x in s, ∫⁻ h, β (h⁻¹ • x) ∂ν ∂μ := lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x in s, ∫⁻ h, β (h • x) ∂ν.inv ∂μ := by
        refine setLIntegral_congr_fun hs fun x _ ↦ ?_
        rw [Measure.inv, lintegral_map (f := fun h ↦ β (h • x)) (hβ.comp (measurable_smul_const x))
          measurable_inv]

variable [ν.IsInvInvariant]

/-- **Unfolding.** For an orbit cutoff `β`, an inversion-invariant measure `ν` and an
`H`-invariant measure `μ`, both s-finite, the map `(x, h) ↦ h • x` carries `(β μ) × ν` to `μ`. -/
@[to_additive]
theorem IsOrbitCutoff.measurePreserving_smul (hβ : IsOrbitCutoff ν β) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν) μ := by
  simpa [Measure.inv_eq_self, hβ.lintegral_smul] using
    measurePreserving_smul_prod_withDensity (ν := ν) (μ := μ) hβ.measurable

/-- **Unfolding for nonnegative functions**: for an orbit cutoff `β`,
`∫_X (∫_H f (h • x) dν(h)) β(x) dμ(x) = ∫_X f dμ` for every measurable `f ≥ 0`. -/
@[to_additive IsAddOrbitCutoff.lintegral_lintegral_vadd_mul]
theorem IsOrbitCutoff.lintegral_lintegral_smul_mul (hβ : IsOrbitCutoff ν β) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, (∫⁻ h, f (h • x) ∂ν) * β x ∂μ = ∫⁻ x, f x ∂μ := by
  rw [← hβ.measurePreserving_smul.lintegral_comp hf, lintegral_prod _ (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hβ.measurable (by fun_prop)]
  simp only [Pi.mul_apply, mul_comm]

/-- **Unfolding for integrable functions**: for an orbit cutoff `β` and a `μ`-integrable `f` with
values in a real Banach space, `x ↦ ∫_H f (h • x) dν(h)` is integrable for `β μ`, and
`∫_X (∫_H f (h • x) dν(h)) β(x) dμ(x) = ∫_X f dμ`. -/
@[to_additive]
theorem IsOrbitCutoff.integral_integral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hβ : IsOrbitCutoff ν β) {f : X → E} (hf : Integrable f μ) :
    Integrable (fun x ↦ ∫ h, f (h • x) ∂ν) (μ.withDensity β) ∧
      ∫ x, ∫ h, f (h • x) ∂ν ∂μ.withDensity β = ∫ x, f x ∂μ :=
  ⟨(hβ.measurePreserving_smul.integrable_comp_of_integrable hf).integral_prod_left,
    hβ.measurePreserving_smul.integral_integral_comp hf⟩

/-- **Independence of the cutoff.** For two orbit cutoffs `β` and `β'`, a measurable
`H`-invariant function has the same distribution under `β μ` and under `β' μ`. -/
@[to_additive]
theorem IsOrbitCutoff.identDistrib_withDensity {Y : Type*} [MeasurableSpace Y] {F : X → Y}
    {β' : X → ℝ≥0∞} (hβ : IsOrbitCutoff ν β) (hβ' : IsOrbitCutoff ν β') (hF : Measurable F)
    (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F F (μ.withDensity β) (μ.withDensity β') :=
  hβ.identDistrib_withDensity_of_measurePreserving (.id ν) hβ'.measurePreserving_smul hF
    measurable_id hF_inv

/-- An orbit cutoff is finite almost everywhere. -/
@[to_additive]
theorem IsOrbitCutoff.ae_lt_top (hβ : IsOrbitCutoff ν β) : ∀ᵐ x ∂μ, β x < ∞ := by
  -- Along each orbit `β` has finite integral, so it is finite almost everywhere there; unfold.
  have h_orbit (x : X) : ∀ᵐ h ∂ν, β (h • x) < ∞ :=
    MeasureTheory.ae_lt_top (hβ.measurable.comp (measurable_smul_const x))
      (by simp [hβ.lintegral_smul])
  have h_set : MeasurableSet {x | β x < ∞} := measurableSet_lt hβ.measurable measurable_const
  have h_prod : ∀ᵐ p ∂(μ.withDensity β).prod ν, β (p.2 • p.1) < ∞ :=
    (ae_prod_iff_ae_ae (h_set.preimage (by fun_prop))).2 (.of_forall h_orbit)
  rw [← (hβ.measurePreserving_smul (μ := μ)).map_eq]
  exact (ae_map_iff (by fun_prop) h_set).2 h_prod

end Group

/-! ### The measure weighted by the chosen cutoff -/

section CutoffMeasure

variable [Group H] [MulAction H X] [MeasurableInv H] [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite ν] [ν.IsInvInvariant] {μ : Measure X} [SFinite μ]
  [SMulInvariantMeasure H X μ] {β : X → ℝ≥0∞} {Y : Type*} [MeasurableSpace Y] {F : X → Y}

@[to_additive instSFiniteAddCutoffMeasure]
instance (ν : Measure H) (μ : Measure X) [SFinite μ] : SFinite (ν.cutoffMeasure μ) := by
  rw [cutoffMeasure_def]; infer_instance

/-- **Unfolding** for the chosen cutoff: `(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to
`μ`. -/
@[to_additive measurePreserving_addCutoffMeasure]
theorem measurePreserving_cutoffMeasure [HasOrbitCutoff ν X] :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ :=
  (isOrbitCutoff_orbitCutoff ν).measurePreserving_smul

/-- **Null sets of the cutoff measure.** An `H`-invariant measurable property of `x ∈ X` holds
almost everywhere for `ν.cutoffMeasure μ` exactly when it holds almost everywhere for `μ`. -/
@[to_additive ae_addCutoffMeasure_iff]
theorem ae_cutoffMeasure_iff [HasOrbitCutoff ν X] {p : X → Prop} (hp : MeasurableSet {x | p x})
    (hp_inv : ∀ (h : H) (x : X), p (h • x) ↔ p x) :
    (∀ᵐ x ∂ν.cutoffMeasure μ, p x) ↔ ∀ᵐ x ∂μ, p x := by
  have h := measurePreserving_cutoffMeasure (ν := ν) (μ := μ)
  have h_prod : (∀ᵐ x ∂μ, p x) ↔ ∀ᵐ y ∂(ν.cutoffMeasure μ).prod ν, p y.1 := by
    conv_lhs => rw [← h.map_eq]
    simp only [ae_map_iff h.aemeasurable hp, hp_inv]
  rw [h_prod]
  refine ⟨fun h' ↦ quasiMeasurePreserving_fst.ae h', fun h' ↦ ?_⟩
  filter_upwards [ae_ae_of_ae_prod h'] with x hx
  -- The cutoff has integral one along the orbit of `x`, so `ν` is not zero.
  have : NeZero ν := ⟨by
    rintro rfl
    simpa using (isOrbitCutoff_orbitCutoff (X := X) (0 : Measure H)).lintegral_smul x⟩
  simpa only [Filter.eventually_const] using hx

/-- **Unfolding for nonnegative functions** over the orbit space:
`∫_{H\X} ∫_H f (h • x) dν(h) = ∫_X f dμ`. -/
@[to_additive lintegral_addCutoffMeasure_lintegral]
theorem lintegral_cutoffMeasure_lintegral [HasOrbitCutoff ν X] {f : X → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, ∫⁻ h, f (h • x) ∂ν ∂ν.cutoffMeasure μ = ∫⁻ x, f x ∂μ := by
  rw [← (measurePreserving_cutoffMeasure (ν := ν) (μ := μ)).lintegral_comp hf]
  exact lintegral_lintegral (by fun_prop)

/-- **Unfolding for integrable functions** over the orbit space: for `f` integrable on `X`,
`x ↦ ∫_H f (h • x) dν(h)` is integrable on `H \ X` and its integral there is `∫_X f dμ`. -/
@[to_additive integral_addCutoffMeasure_integral]
theorem integral_cutoffMeasure_integral [HasOrbitCutoff ν X] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : X → E} (hf : Integrable f μ) :
    Integrable (fun x ↦ ∫ h, f (h • x) ∂ν) (ν.cutoffMeasure μ) ∧
      ∫ x, ∫ h, f (h • x) ∂ν ∂ν.cutoffMeasure μ = ∫ x, f x ∂μ :=
  (isOrbitCutoff_orbitCutoff ν).integral_integral_smul hf

/-- For any orbit cutoff `β`, a measurable `H`-invariant function has the same distribution under
`ν.cutoffMeasure μ` as under `β μ`. -/
@[to_additive IsAddOrbitCutoff.identDistrib_addCutoffMeasure]
theorem IsOrbitCutoff.identDistrib_cutoffMeasure (hβ : IsOrbitCutoff ν β) (hF : Measurable F)
    (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F F (ν.cutoffMeasure μ) (μ.withDensity β) :=
  haveI : HasOrbitCutoff ν X := hβ.hasOrbitCutoff
  (isOrbitCutoff_orbitCutoff ν).identDistrib_withDensity hβ hF hF_inv

/-- For any orbit cutoff `β`, the lower integral of a measurable `H`-invariant function over `H \ X`
is `∫_X F β dμ`. -/
@[to_additive IsAddOrbitCutoff.lintegral_addCutoffMeasure]
theorem IsOrbitCutoff.lintegral_cutoffMeasure (hβ : IsOrbitCutoff ν β) {F : X → ℝ≥0∞}
    (hF : Measurable F) (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    ∫⁻ x, F x ∂ν.cutoffMeasure μ = ∫⁻ x, β x * F x ∂μ := by
  rw [(hβ.identDistrib_cutoffMeasure hF hF_inv).lintegral_eq,
    lintegral_withDensity_eq_lintegral_mul _ hβ.measurable hF]
  simp only [Pi.mul_apply]

/-- For any orbit cutoff `β`, the integral of a measurable `H`-invariant function over `H \ X` is
`∫_X β F dμ`. -/
@[to_additive IsAddOrbitCutoff.integral_addCutoffMeasure]
theorem IsOrbitCutoff.integral_cutoffMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hβ : IsOrbitCutoff ν β) {F : X → E} (hF : Measurable F)
    (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    ∫ x, F x ∂ν.cutoffMeasure μ = ∫ x, (β x).toReal • F x ∂μ := by
  rw [(hβ.identDistrib_cutoffMeasure hF hF_inv).integral_eq,
    integral_withDensity_eq_integral_toReal_smul hβ.measurable hβ.ae_lt_top]

/-- For any orbit cutoff `β`, a measurable `H`-invariant function is integrable over `H \ X` if and
only if `β F` is `μ`-integrable. -/
@[to_additive IsAddOrbitCutoff.integrable_addCutoffMeasure_iff]
theorem IsOrbitCutoff.integrable_cutoffMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (hβ : IsOrbitCutoff ν β) {F : X → E}
    (hF : Measurable F)
    (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    Integrable F (ν.cutoffMeasure μ) ↔ Integrable (fun x ↦ (β x).toReal • F x) μ := by
  rw [(hβ.identDistrib_cutoffMeasure hF hF_inv).integrable_iff,
    integrable_withDensity_iff_integrable_smul' hβ.measurable hβ.ae_lt_top]

/-- **Change of variables on orbit spaces.** Let `σ : H → H'` and `T : X → Y` preserve the measures,
with `T (h • x) = σ h • T x`, and let both actions have orbit cutoffs. For a measurable
`H'`-invariant `F` on `Y`, the function `F ∘ T` on `H \ X` and the function `F` on `H' \ Y` have the
same distribution. -/
@[to_additive identDistrib_addCutoffMeasure_comp]
theorem identDistrib_cutoffMeasure_comp [HasOrbitCutoff ν X] {H' Z : Type*} [MeasurableSpace H']
    [MeasurableSpace Z] [SMul H' Y] [MeasurableSMul₂ H' Y] {ν' : Measure H'} {μ' : Measure Y}
    [HasOrbitCutoff ν' Y] {σ : H → H'} (hσ : MeasurePreserving σ ν ν') {T : X → Y}
    (hT : MeasurePreserving T μ μ') (hT_equiv : ∀ (h : H) (x : X), T (h • x) = σ h • T x)
    {F : Y → Z} (hF : Measurable F) (hF_inv : ∀ (h : H') (y : Y), F (h • y) = F y) :
    IdentDistrib (F ∘ T) F (ν.cutoffMeasure μ) (ν'.cutoffMeasure μ') := by
  -- `ν.cutoffMeasure μ` unfolds to `μ`, and `T` is equivariant, so along `σ` it unfolds to `μ'`.
  have h_unfold : MeasurePreserving (fun p : X × H ↦ σ p.2 • T p.1)
      ((ν.cutoffMeasure μ).prod ν) μ' := by
    simpa only [Function.comp_def, hT_equiv] using
      hT.comp (measurePreserving_cutoffMeasure (ν := ν) (μ := μ))
  exact ((isOrbitCutoff_orbitCutoff ν').identDistrib_withDensity_of_measurePreserving hσ h_unfold
    hF hT.measurable hF_inv).symm

/-- If `μ` is right invariant on the group `X`, and the action of `H` commutes with right
multiplication, then right translation by `g` does not change the distribution on `H \ X` of a
measurable `H`-invariant function. -/
@[to_additive identDistrib_addCutoffMeasure_add_right]
theorem identDistrib_cutoffMeasure_mul_right [HasOrbitCutoff ν X] [Group X] [MeasurableMul X]
    [IsScalarTower H X X] [μ.IsMulRightInvariant] (g : X) (hF : Measurable F)
    (hF_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib (fun x ↦ F (x * g)) F (ν.cutoffMeasure μ) (ν.cutoffMeasure μ) :=
  identDistrib_cutoffMeasure_comp (.id ν) (measurePreserving_mul_right μ g)
    (fun h x ↦ smul_mul_assoc h x g) hF hF_inv

end CutoffMeasure

end MeasureTheory

/-- For a subgroup `Γ` of a group `G` acting on `G` by left multiplication, with counting measure,
`Γ.cutoffMeasure μ` is `μ` weighted by a chosen orbit cutoff. When `Γ` is discrete in a second
countable locally compact group and `μ` is a left Haar measure, it computes integrals over `Γ \ G`
(`Subgroup.integral_cutoffMeasure_tsum`), and its total mass is the covolume `vol(Γ \ G)`. -/
@[to_additive
  /-- For an additive subgroup `Γ` of an additive group `G` acting on `G` by left addition, with
counting measure, `Γ.cutoffMeasure μ` is `μ` weighted by a chosen additive orbit cutoff. -/]
noncomputable abbrev Subgroup.cutoffMeasure {G : Type*} [Group G] [MeasurableSpace G]
    (Γ : Subgroup G) (μ : Measure G) : Measure G :=
  (count : Measure Γ).cutoffMeasure μ

namespace Subgroup

/-- An almost-everywhere bound for the averages of a nonnegative left `Λ`-invariant function
bounds its integral over `Λ \ H` by the same constant times the covolume. The s-finite measure `ν`
is invariant under left multiplication by `Λ` and under `κ`-almost every selected right
translation. The averaging measure `κ` is finite and nonzero; it need not be normalized.

Adapted from `New.Filling.lintegral_cutoff_mul_le_of_average` in
[grh-lean, SchurTest.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Spanning/RemainingTerms/SchurTest.lean). -/
@[to_additive]
theorem lintegral_cutoffMeasure_le_of_mul_right_average {H X : Type*} [Group H]
    [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableSpace X]
    (Λ : Subgroup H) [MeasurableSingletonClass Λ] [Countable Λ]
    [HasOrbitCutoff (count : Measure Λ) H] {ν : Measure H} [SFinite ν]
    [SMulInvariantMeasure Λ H ν] {κ : Measure X} [IsFiniteMeasure κ] (hκ : κ ≠ 0)
    {t : X → H} (ht : Measurable t) (hpres : ∀ᵐ x ∂κ, MeasurePreserving (· * t x) ν ν)
    {F : H → ℝ≥0∞} (hF : Measurable F) (hinv : ∀ (γ : Λ) h, F (γ • h) = F h)
    {C : ℝ≥0∞} (hmean : ∀ᵐ h ∂Λ.cutoffMeasure ν, (∫⁻ x, F (h * t x) ∂κ) ≤ C * κ Set.univ) :
    (∫⁻ h, F h ∂Λ.cutoffMeasure ν) ≤ C * Λ.cutoffMeasure ν Set.univ := by
  let : MeasurableSMul₂ Λ H := ⟨by
    simp only [Subgroup.smul_def, smul_eq_mul, Function.uncurry_def]
    exact (measurable_subtypeVal.comp measurable_fst).mul measurable_snd⟩
  let : MeasurableInv Λ := ⟨measurable_of_countable Inv.inv⟩
  have hjoint : Measurable (fun p : X × H ↦ F (p.2 * t p.1)) := by fun_prop
  have hright : ∀ᵐ x ∂κ,
      (∫⁻ h, F (h * t x) ∂Λ.cutoffMeasure ν) = ∫⁻ h, F h ∂Λ.cutoffMeasure ν := by
    filter_upwards [hpres] with x hx
    exact (identDistrib_cutoffMeasure_comp (.id (count : Measure Λ)) hx
      (fun γ h ↦ smul_mul_assoc γ h (t x)) hF hinv).lintegral_eq
  have hcompare : (∫⁻ h, F h ∂Λ.cutoffMeasure ν) * κ Set.univ ≤
      (C * Λ.cutoffMeasure ν Set.univ) * κ Set.univ := calc
    _ = ∫⁻ x, ∫⁻ h, F (h * t x) ∂Λ.cutoffMeasure ν ∂κ := by
      rw [lintegral_congr_ae hright, lintegral_const]
    _ = ∫⁻ h, ∫⁻ x, F (h * t x) ∂κ ∂Λ.cutoffMeasure ν :=
      lintegral_lintegral_swap hjoint.aemeasurable
    _ ≤ ∫⁻ _ : H, C * κ Set.univ ∂Λ.cutoffMeasure ν := lintegral_mono_ae hmean
    _ = _ := by rw [lintegral_const, mul_right_comm]
  exact (ENNReal.mul_le_mul_iff_left (measure_univ_ne_zero.mpr hκ) (measure_ne_top κ _)).mp hcompare

end Subgroup
