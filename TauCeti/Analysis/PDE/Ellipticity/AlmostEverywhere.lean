/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.Analysis.Normed.Module.FiniteDimension.ConvexRetraction
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Prod
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Coefficients elliptic at almost every point

A coefficient field `a` is uniformly elliptic with constants `λ, Λ` at the point `x` when
`TauCeti.PDE.UniformlyEllipticOn {x} a λ Λ` holds, so

`∀ᵐ x ∂μ.restrict s, UniformlyEllipticOn {x} a λ Λ`

says that `a` is uniformly elliptic at almost every point of `s`. This is the natural hypothesis on
the coefficients of an equation that holds almost everywhere on `s`. This file replaces such a field
by one that is elliptic at every point of the space. The constructions for a single field do not
change it where it is already elliptic:

* `TauCeti.PDE.exists_uniformlyEllipticOn_univ_and_forall_eq` (in
  `TauCeti.Analysis.PDE.Ellipticity.Basic`): change `a` only at the points where it is not elliptic.
  This suffices when `a` is elliptic almost everywhere in the whole space, since then `a` changes
  only on a null set (`TauCeti.PDE.exists_uniformlyEllipticOn_univ_ae_eq`).
* `TauCeti.PDE.exists_forall_uniformlyEllipticOn_univ_and_vmoModulus_le`: compose `a` with a
  Lipschitz retraction onto the elliptic matrices. This keeps local integrability, and multiplies
  the VMO modulus by at most a constant `L` depending only on the size of the matrices, and not on
  the space, the measure, `λ`, `Λ` or `a`, so it applies to fields elliptic almost everywhere on a
  set `s` only. `TauCeti.PDE.exists_forall_uniformlyEllipticOn_univ_and_ae_restrict_eq` is the form
  for such a field whose VMO modulus is small at one scale.

For a family `a(t, ·)` jointly a.e. strongly measurable in `(t, x)`, the replacements are chosen so
that the new family is jointly a.e. strongly measurable too. They are only asserted to agree with
`a(t, ·)` almost everywhere, for almost every `t`, and not at every point where `a(t, ·)` is
elliptic:

* `TauCeti.PDE.exists_forall_uniformlyEllipticOn_univ_and_ae_ae_eq`: for fields elliptic at almost
  every point for almost every `t`, the new fields are elliptic at every point for every `t`.
* `TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_and_bounds_and_ae_ae_eq`: for fields
  elliptic in the almost-everywhere inverse-coercive sense on an open set `Ω`, together with
  lower-order coefficients `b(t, ·)`, `c(t, ·)` bounded almost everywhere on `Ω`, the new
  coefficients satisfy the ellipticity and norm bounds at every point of `Ω`, with the same
  constants, for almost every `t`. A lower bound on `c` is only inherited almost everywhere,
  through the agreement of the new coefficient with `c`.

The retraction exists because the operators elliptic with constants `λ, Λ` form a nonempty closed
convex set in a finite-dimensional space
(`TauCeti.exists_forall_lipschitzWith_retraction_of_convex`). Its Lipschitz constant
does not depend on `λ` and `Λ`. In contrast to an interpolation with a constant matrix by a cutoff
function (`TauCeti.PDE.UniformlyEllipticOn.exists_bmoSeminorm_le_and_eqOn_ball`), it needs no
neighbourhood of `s` on which `a` is elliptic; but it controls the oscillation of the new field only
at the scales at which that of `a` is controlled.
-/

public section

open MeasureTheory Set Matrix
open scoped ENNReal NNReal

namespace TauCeti.PDE

variable {X ι : Type*} [Fintype ι] [DecidableEq ι] {a : X → Matrix ι ι ℝ} {lam Lam : ℝ}

/-- A coefficient field uniformly elliptic on a measurable set is uniformly elliptic at almost every
point of it. -/
theorem UniformlyEllipticOn.ae_restrict [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (h : UniformlyEllipticOn s a lam Lam) (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ.restrict s, UniformlyEllipticOn {x} a lam Lam :=
  (ae_restrict_mem hs).mono fun _ hx => h.mono_set (singleton_subset_iff.2 hx)

/-- A coefficient field uniformly elliptic on the whole space is uniformly elliptic at almost every
point, for every measure. -/
theorem UniformlyEllipticOn.ae [MeasurableSpace X] {μ : Measure X}
    (h : UniformlyEllipticOn univ a lam Lam) : ∀ᵐ x ∂μ, UniformlyEllipticOn {x} a lam Lam :=
  ae_of_all _ fun _ => h.mono_set (subset_univ _)

/-- If `a` is uniformly elliptic with constants `λ, Λ` at almost every point of a set of nonzero
measure, then `0 < λ ≤ Λ`. -/
theorem pos_and_le_of_ae_restrict_uniformlyEllipticOn [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : μ s ≠ 0) (h : ∀ᵐ x ∂μ.restrict s, UniformlyEllipticOn {x} a lam Lam) :
    0 < lam ∧ lam ≤ Lam := by
  have : (ae (μ.restrict s)).NeBot := ae_neBot.2 (Measure.restrict_eq_zero.not.2 hs)
  obtain ⟨x, hx⟩ := h.exists
  exact ⟨hx.pos, hx.le⟩

/-- If `a` is uniformly elliptic with constants `λ, Λ` at almost every point for a nonzero measure,
then `0 < λ ≤ Λ`. -/
theorem pos_and_le_of_ae_uniformlyEllipticOn [MeasurableSpace X] {μ : Measure X} [NeZero μ]
    (h : ∀ᵐ x ∂μ, UniformlyEllipticOn {x} a lam Lam) : 0 < lam ∧ lam ≤ Lam := by
  obtain ⟨x, hx⟩ := h.exists
  exact ⟨hx.pos, hx.le⟩

/-- **An elliptic representative.** A coefficient field uniformly elliptic with constants `λ, Λ` at
almost every point agrees almost everywhere with a field elliptic with these constants at every
point. The operators of the new field are still locally integrable, and have the same VMO modulus at
every scale. -/
theorem exists_uniformlyEllipticOn_univ_ae_eq [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [NeZero μ] (hell : ∀ᵐ x ∂μ, UniformlyEllipticOn {x} a lam Lam)
    (ha : LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ) :
    ∃ a' : X → Matrix ι ι ℝ, UniformlyEllipticOn univ a' lam Lam ∧ a' =ᵐ[μ] a ∧
      LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) μ ∧
      ∀ r, vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) μ r =
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ r := by
  obtain ⟨hlam, hle⟩ := pos_and_le_of_ae_uniformlyEllipticOn hell
  obtain ⟨a', hell', haa'⟩ := exists_uniformlyEllipticOn_univ_and_forall_eq hlam hle a
  have h : a' =ᵐ[μ] a := hell.mono haa'
  have hop : (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) =ᵐ[μ]
      fun x => toEuclideanCLM (𝕜 := ℝ) (a x) := h.fun_comp (toEuclideanCLM (𝕜 := ℝ))
  exact ⟨a', hell', h, ha.congr hop.symm, vmoModulus_congr_ae hop⟩

/-- **Making a coefficient field elliptic everywhere, with control of the VMO modulus.** There is a
constant `L > 0`, depending only on the size of the matrices, with the following property. Let `μ`
be a locally finite measure on a second-countable pseudometric space, let `0 < λ ≤ Λ` and let `a` be
a coefficient field whose operators `a(x)` are locally integrable. Then `a` agrees, at all points
where it is elliptic with constants `λ, Λ`, with a field `a'` which is elliptic with these constants
at every point, whose operators are locally integrable, and whose VMO modulus is at most `L` times
that of `a` at every scale. -/
theorem exists_forall_uniformlyEllipticOn_univ_and_vmoModulus_le (ι : Type*) [Fintype ι]
    [DecidableEq ι] :
    ∃ L : ℝ≥0, 0 < L ∧ ∀ {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] {lam Lam : ℝ}, 0 < lam →
      lam ≤ Lam → ∀ {a : X → Matrix ι ι ℝ},
      LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ →
      ∃ a' : X → Matrix ι ι ℝ,
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) μ ∧
        UniformlyEllipticOn univ a' lam Lam ∧
        (∀ r, vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) μ r ≤
          L * vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ r) ∧
        ∀ x, UniformlyEllipticOn {x} a lam Lam → a' x = a x := by
  obtain ⟨L, hP⟩ := exists_forall_lipschitzWith_retraction_of_convex
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  refine ⟨2 * L + 1, by positivity, fun {X} _ _ _ μ _ {lam Lam} hlam hle {a} ha => ?_⟩
  -- Retract onto the elliptic operators, which contain `λ I`.
  obtain ⟨P, hPL, hPmem, hPfix⟩ := hP ⟨_, (uniformlyEllipticOn_singleton_iff.1
      (uniformlyEllipticOn_const_smul_one (n := ι) {()} hlam le_rfl hle)).2.2⟩
    (isClosed_ellipticCLMSet (n := ι) lam Lam) (convex_ellipticCLMSet lam Lam)
  have he : (fun x => toEuclideanCLM (𝕜 := ℝ)
      ((toEuclideanCLM (𝕜 := ℝ)).symm (P (toEuclideanCLM (𝕜 := ℝ) (a x))))) =
        P ∘ fun x => toEuclideanCLM (𝕜 := ℝ) (a x) :=
    funext fun x => StarAlgEquiv.apply_symm_apply _ _
  refine ⟨fun x => (toEuclideanCLM (𝕜 := ℝ)).symm (P (toEuclideanCLM (𝕜 := ℝ) (a x))), ?_,
    uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hlam hle fun x _ => ?_, fun r => ?_,
    fun x hx => ?_⟩
  · rw [he]
    exact locallyIntegrableOn_univ.1 ((locallyIntegrableOn_univ.2 ha).comp_lipschitz hPL)
  · rw [StarAlgEquiv.apply_symm_apply]
    exact hPmem _
  · rw [he]
    refine (hPL.vmoModulus_comp_le ha.aestronglyMeasurable r).trans (mul_le_mul_left ?_ _)
    exact_mod_cast le_self_add
  · beta_reduce
    rw [hPfix _ (uniformlyEllipticOn_singleton_iff.1 hx).2.2, StarAlgEquiv.symm_apply_apply]

/-- **Making a coefficient field elliptic everywhere, at one scale.** There is a constant `c > 0`,
depending only on the size of the matrices, with the following property. Let `μ` be a locally finite
measure on a second-countable pseudometric space, let `s` be a set of nonzero measure, and let `a`
be a coefficient field, uniformly elliptic with constants `λ, Λ` at almost every point of `s`, whose
operators `a(x)` are locally integrable and have VMO modulus at most `c δ` at the scale `r`. Then
`a` agrees almost everywhere on `s` with a field which is elliptic with these constants at every
point, whose operators are locally integrable, and whose VMO modulus at the scale `r` is at most
`δ`. -/
theorem exists_forall_uniformlyEllipticOn_univ_and_ae_restrict_eq (ι : Type*) [Fintype ι]
    [DecidableEq ι] :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ] {s : Set X}
      {lam Lam δ r : ℝ} {a : X → Matrix ι ι ℝ}, μ s ≠ 0 →
      LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ →
      (∀ᵐ x ∂μ.restrict s, UniformlyEllipticOn {x} a lam Lam) →
      vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ r ≤ ENNReal.ofReal (c * δ) →
      ∃ a' : X → Matrix ι ι ℝ,
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) μ ∧
        UniformlyEllipticOn univ a' lam Lam ∧
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a' x)) μ r ≤ ENNReal.ofReal δ ∧
        a' =ᵐ[μ.restrict s] a := by
  obtain ⟨L, hL, hretr⟩ := exists_forall_uniformlyEllipticOn_univ_and_vmoModulus_le ι
  refine ⟨(L : ℝ)⁻¹, by positivity, fun {X} _ _ _ μ _ {s lam Lam δ r a} hs hloc hell hη => ?_⟩
  obtain ⟨hlam, hle⟩ := pos_and_le_of_ae_restrict_uniformlyEllipticOn hs hell
  obtain ⟨a', hloc', hell', hηa, haa'⟩ := hretr μ hlam hle hloc
  refine ⟨a', hloc', hell', ((hηa r).trans (mul_le_mul_right hη _)).trans_eq ?_, hell.mono haa'⟩
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg,
    mul_inv_cancel_left₀ (by positivity)]

/-- **Joint a.e. strong measurability of an elliptic representative.** Let `a(t, ·)` be a family of
coefficient fields, jointly a.e. strongly measurable in `(t, x)`, such that for almost every `t` the
field `a(t, ·)` is uniformly elliptic with constants `λ, Λ` at almost every point. Then there is a
jointly a.e. strongly measurable family `a'` of fields uniformly elliptic with constants `λ, Λ` at
every point, for every `t`, such that `a(t, ·) = a'(t, ·)` almost everywhere for almost every
`t`. -/
theorem exists_forall_uniformlyEllipticOn_univ_and_ae_ae_eq {T : Type*} [MeasurableSpace T]
    {ν : Measure T} [MeasurableSpace X] {mu : Measure X} [SFinite mu]
    {a : T → X → Matrix ι ι ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (ha : AEStronglyMeasurable (Function.uncurry a) (ν.prod mu))
    (hell : ∀ᵐ t ∂ν, ∀ᵐ x ∂mu, UniformlyEllipticOn {x} (a t) lam Lam) :
    ∃ a' : T → X → Matrix ι ι ℝ, AEStronglyMeasurable (Function.uncurry a') (ν.prod mu) ∧
      (∀ t, UniformlyEllipticOn univ (a' t) lam Lam) ∧ ∀ᵐ t ∂ν, a t =ᵐ[mu] a' t := by
  -- The matrices elliptic with constants `λ, Λ` form a nonempty closed set.
  let S : Set (Matrix ι ι ℝ) := Matrix.toEuclideanCLM (𝕜 := ℝ) ⁻¹' ellipticCLMSet lam Lam
  have hS : IsClosed S := (isClosed_ellipticCLMSet lam Lam).preimage
    (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).toLinearEquiv.toLinearMap)
  have hne : S.Nonempty := ⟨lam • 1, (uniformlyEllipticOn_singleton_iff.1
    (uniformlyEllipticOn_const_smul_one (n := ι) {()} hlam le_rfl hle)).2.2⟩
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix ι ι ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ι → ι → ℝ))
  obtain ⟨a', ha', ha'S, haa'⟩ := ha.exists_stronglyMeasurable_uncurry_forall_mem hS.measurableSet
    hne (hell.mono fun t ht ↦ ht.mono fun x hx ↦ (uniformlyEllipticOn_singleton_iff.1 hx).2.2)
  exact ⟨a', ha'.aestronglyMeasurable, fun t ↦
    uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hlam hle fun x _ ↦ ha'S t x, haa'⟩

/-- **From almost-everywhere to pointwise bounds on time-dependent coefficients.** Let
`a(t, ·)`, `b(t, ·)`, `c(t, ·)` be jointly a.e. strongly measurable on `T × Ω`, and for almost every
`t` let `a(t, ·)` be inverse-coercive on `Ω` with constants `λ, Λ`, and `‖b(t, ·)‖ ≤ β` and
`|c(t, ·)| ≤ γ` almost everywhere on `Ω`. Then there are jointly a.e. strongly measurable
coefficients `a'`, `b'`, `c'` which satisfy these bounds at every point of `Ω` for almost every `t`,
with the same constants, and agree with `a`, `b`, `c` almost everywhere on `Ω` for almost every `t`;
for `a'` the bound is the pointwise operator-bound predicate. -/
theorem IsUniformlyEllipticAE.exists_uniformlyEllipticOn_and_bounds_and_ae_ae_eq {T : Type*}
    [MeasurableSpace T] {ν : Measure T} [TopologicalSpace X] [MeasurableSpace X] {mu : Measure X}
    [SFinite mu] [mu.IsOpenPosMeasure] {Omega : TopologicalSpace.Opens X}
    {a : T → X → Matrix ι ι ℝ} {b : T → X → EuclideanSpace ℝ ι} {c : T → X → ℝ} {beta gamma : ℝ}
    (ha : AEStronglyMeasurable (Function.uncurry a) (ν.prod (mu.restrict Omega)))
    (hb : AEStronglyMeasurable (Function.uncurry b) (ν.prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c) (ν.prod (mu.restrict Omega)))
    (hell : ∀ᵐ t ∂ν, IsUniformlyEllipticAE mu (Omega : Set X) (a t) lam Lam)
    (hb_bound : ∀ᵐ t ∂ν, ∀ᵐ x ∂mu.restrict Omega, ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂ν, ∀ᵐ x ∂mu.restrict Omega, ‖c t x‖ ≤ gamma) :
    ∃ (a' : T → X → Matrix ι ι ℝ) (b' : T → X → EuclideanSpace ℝ ι) (c' : T → X → ℝ),
      AEStronglyMeasurable (Function.uncurry a') (ν.prod (mu.restrict Omega)) ∧
      AEStronglyMeasurable (Function.uncurry b') (ν.prod (mu.restrict Omega)) ∧
      AEStronglyMeasurable (Function.uncurry c') (ν.prod (mu.restrict Omega)) ∧
      (∀ᵐ t ∂ν, UniformlyEllipticOn (Omega : Set X) (a' t) lam Lam) ∧
      (∀ᵐ t ∂ν, ∀ x ∈ (Omega : Set X), ‖b' t x‖ ≤ beta) ∧
      (∀ᵐ t ∂ν, ∀ x ∈ (Omega : Set X), ‖c' t x‖ ≤ gamma) ∧
      ∀ᵐ t ∂ν, a t =ᵐ[mu.restrict Omega] a' t ∧ b t =ᵐ[mu.restrict Omega] b' t ∧
        c t =ᵐ[mu.restrict Omega] c' t := by
  obtain rfl | hν := eq_or_ne ν 0
  · exact ⟨a, b, c, ha, hb, hc, by simp⟩
  have : (ae ν).NeBot := ae_neBot.2 hν
  obtain ⟨t₀, h₀⟩ := hell.exists
  obtain ⟨a', ha', hell', haa'⟩ := exists_forall_uniformlyEllipticOn_univ_and_ae_ae_eq h₀.pos h₀.le
    ha (hell.mono fun t ht ↦ ht.ae_uniformlyEllipticOn_singleton)
  obtain ⟨b', hb', hb'_bound, hbb'⟩ := hb.exists_uncurry_forall_mem_norm_le hb_bound
  obtain ⟨c', hc', hc'_bound, hcc'⟩ := hc.exists_uncurry_forall_mem_norm_le hc_bound
  refine ⟨a', b', c', ha', hb', hc', ae_of_all _ fun t ↦ (hell' t).mono_set (subset_univ _),
    hb'_bound, hc'_bound, ?_⟩
  filter_upwards [haa', hbb', hcc'] with t h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

end TauCeti.PDE
