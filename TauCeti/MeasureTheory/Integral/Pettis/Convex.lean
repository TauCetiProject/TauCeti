/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
public import TauCeti.MeasureTheory.Integral.WeakIntegralConvex
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Convexity of weak integrals

Let `f : α → X` be a function into a real or complex normed space whose scalar evaluations
`a ↦ ℓ (f a)`, for continuous linear functionals `ℓ`, are integrable. A vector `x ∈ X` is a *weak
integral* of `f` when `ℓ x = ∫ a, ℓ (f a) ∂μ` for every `ℓ`; for instance the Pettis integral of a
Pettis integrable function. This file extends the convexity properties of the Bochner integral in
`Mathlib/Analysis/Convex/Integral.lean` and `TauCeti.Analysis.Convex.Integral` to weak integrals.
The membership and Jensen statements need neither measurability of `f` nor completeness of `X`.

The statements that need only scalar tests live in the lower-level module
`TauCeti.MeasureTheory.Integral.WeakIntegralConvex`, which the Bochner integral also uses:
* if `μ` is a probability measure and `f` takes values almost everywhere in a closed convex set
  `C`, every weak integral of `f` lies in `C`
  (`Convex.mem_of_forall_strongDual_apply_eq_integral`), and similarly for weak averages over a
  finite nonzero measure or over a set of finite positive measure;
* **convex detection:** on a semifinite measure space, an a.e. strongly measurable, weakly
  integrable `f` takes values almost everywhere in a closed convex set `C` as soon as, on every
  measurable set of finite positive measure, `f` has a weak average in `C`
  (`TauCeti.ae_mem_of_weak_set_averages`), and on an arbitrary measure space when `0 ∈ C`
  (`TauCeti.ae_mem_of_weak_set_averages_of_zero_mem`).

This file deduces from them:
* a weak integral lies in the closed convex hull of the values of `f` on any set of full measure
  (`TauCeti.mem_closedConvexHull_image_of_forall_strongDual_apply_eq_integral`);
* **Jensen's inequality:** if `g` is convex and lower semicontinuous on `C` and `g ∘ f` is
  integrable, then `g x ≤ ∫ a, g (f a) ∂μ` for a weak integral `x`
  (`ConvexOn.map_le_integral_of_forall_strongDual_apply_eq_integral`).

Convexity is over `ℝ`. Over `ℂ` the separation theorems test with real parts of complex
functionals; a weak integral for the complex dual is also one for the real dual
(`TauCeti.strongDual_real_apply_eq_integral`). Jensen's inequality reduces to the membership
statement in the real space `X × ℝ`: the pair `(x, ∫ a, g (f a) ∂μ)` is a weak integral of
`a ↦ (f a, g (f a))` (`TauCeti.strongDual_apply_prodMk_eq_integral`), and the values of this
function lie in the closed convex epigraph of `g` over `C`.

For a Pettis integrable `f` (`TauCeti.PettisIntegrable`) the Pettis integral is a weak integral,
so these results specialize to the Pettis integral `TauCeti.pettisIntegral 𝕜 μ f` and to the
Pettis average `(μ.real t)⁻¹ • pettisIntegral 𝕜 (μ.restrict t) f` over a set `t` of finite
positive measure:
* membership in closed convex sets (`Convex.pettisIntegral_mem`,
  `Convex.inv_smul_pettisIntegral_restrict_mem`) and in the closed convex hull of the values
  (`TauCeti.PettisIntegrable.pettisIntegral_mem_closedConvexHull_image`);
* Jensen's inequality (`ConvexOn.map_pettisIntegral_le`,
  `ConvexOn.map_inv_smul_pettisIntegral_restrict_le`);
* convex detection by Pettis averages for an a.e. strongly measurable Pettis integrable function,
  on semifinite measure spaces (`TauCeti.PettisIntegrable.ae_mem_of_pettis_set_averages`) and,
  when `0 ∈ C`, on arbitrary ones
  (`TauCeti.PettisIntegrable.ae_mem_of_pettis_set_averages_of_zero_mem`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Propositions 1.2.42–1.2.45, and Propositions 1.2.11–1.2.13 for the Bochner
  integral.
-/

public section

open MeasureTheory Set RCLike TopologicalSpace
open scoped ENNReal

variable {𝕜 α X : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
  {μ : Measure α} {f : α → X} {C : Set X} {x : X}

/-! ### Weak integrals for the real dual -/

namespace TauCeti

/-- If every scalar evaluation of `f` by a `𝕜`-linear functional is integrable, so is every
evaluation by an `ℝ`-linear functional: the latter is the real part of a `𝕜`-linear one. -/
theorem integrable_strongDual_real_apply
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ) (ℓ : StrongDual ℝ X) :
    Integrable (fun a ↦ ℓ (f a)) μ := by
  simpa using (hf (StrongDual.extendRCLike (𝕜 := 𝕜) ℓ)).re

/-- A weak integral of `f` for the `𝕜`-dual is also a weak integral for the real dual. -/
theorem strongDual_real_apply_eq_integral
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ a, ℓ (f a) ∂μ) (ℓ : StrongDual ℝ X) :
    ℓ x = ∫ a, ℓ (f a) ∂μ := by
  have h := congrArg re (hx (StrongDual.extendRCLike (𝕜 := 𝕜) ℓ))
  rw [← integral_re (hf _)] at h
  simpa using h

/-! ### Closed convex hulls -/

/-- A weak integral of `f` against a probability measure lies in the closed convex hull of the
values of `f` on any set of full measure. -/
theorem mem_closedConvexHull_image_of_forall_strongDual_apply_eq_integral
    [IsProbabilityMeasure μ] {t : Set α} (ht : ∀ᵐ a ∂μ, a ∈ t)
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ a, ℓ (f a) ∂μ) : x ∈ closedConvexHull ℝ (f '' t) :=
  convex_closedConvexHull.mem_of_forall_strongDual_apply_eq_integral isClosed_closedConvexHull
    (ht.mono fun _ ha ↦ subset_closedConvexHull (mem_image_of_mem f ha)) hf hx

/-- A weak average of `f` over a finite nonzero measure lies in the closed convex hull of the
values of `f` on any set of full measure. -/
theorem mem_closedConvexHull_image_of_forall_strongDual_apply_eq_average [IsFiniteMeasure μ]
    [NeZero μ] {t : Set α} (ht : ∀ᵐ a ∂μ, a ∈ t)
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ⨍ a, ℓ (f a) ∂μ) : x ∈ closedConvexHull ℝ (f '' t) :=
  convex_closedConvexHull.mem_of_forall_strongDual_apply_eq_average isClosed_closedConvexHull
    (ht.mono fun _ ha ↦ subset_closedConvexHull (mem_image_of_mem f ha)) hf hx

/-! ### Jensen's inequality -/

/-- If `f` has integrable scalar evaluations and `φ` is integrable, then `a ↦ (f a, φ a)` has
integrable evaluations by the real functionals on `X × ℝ`. -/
theorem integrable_strongDual_apply_prodMk {φ : α → ℝ}
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ) (hφ : Integrable φ μ)
    (L : StrongDual ℝ (X × ℝ)) : Integrable (fun a ↦ L (f a, φ a)) μ := by
  simp_rw [← L.comp_inl_add_comp_inr]
  exact (integrable_strongDual_real_apply hf _).add ((L.comp (.inr ℝ X ℝ)).integrable_comp hφ)

/-- If `x` is a weak integral of `f` and `φ` is integrable, then `(x, ∫ a, φ a ∂μ)` is a weak
integral of `a ↦ (f a, φ a)` for the real dual of `X × ℝ`. -/
theorem strongDual_apply_prodMk_eq_integral {φ : α → ℝ}
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ a, ℓ (f a) ∂μ) (hφ : Integrable φ μ)
    (L : StrongDual ℝ (X × ℝ)) : L (x, ∫ a, φ a ∂μ) = ∫ a, L (f a, φ a) ∂μ := by
  simp_rw [← L.comp_inl_add_comp_inr]
  rw [integral_add (integrable_strongDual_real_apply hf _)
      ((L.comp (.inr ℝ X ℝ)).integrable_comp hφ),
    (L.comp (.inr ℝ X ℝ)).integral_comp_comm hφ, strongDual_real_apply_eq_integral hf hx]

end TauCeti

open TauCeti in
/-- **Jensen's inequality for weak integrals.** Let `g` be convex and lower semicontinuous on a
closed convex set `C`, `μ` a probability measure, and `f` a function with values almost
everywhere in `C` such that `g ∘ f` is integrable. Then `g x ≤ ∫ a, g (f a) ∂μ` for every weak
integral `x` of `f`. -/
theorem ConvexOn.map_le_integral_of_forall_strongDual_apply_eq_integral [IsProbabilityMeasure μ]
    {g : X → ℝ} (hg : ConvexOn ℝ C g) (hgc : LowerSemicontinuousOn g C) (hCc : IsClosed C)
    (hfC : ∀ᵐ a ∂μ, f a ∈ C) (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hgi : Integrable (g ∘ f) μ) (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ∫ a, ℓ (f a) ∂μ) :
    g x ≤ ∫ a, g (f a) ∂μ :=
  (hg.convex_epigraph.mem_of_forall_strongDual_apply_eq_integral (𝕜 := ℝ)
    ((lowerSemicontinuousOn_iff_isClosed_epigraph hCc).1 hgc)
    (hfC.mono fun _ ha ↦ ⟨ha, le_rfl⟩) (integrable_strongDual_apply_prodMk hf hgi)
    (strongDual_apply_prodMk_eq_integral hf hx hgi)).2

/-- **Jensen's inequality for weak averages** over a finite nonzero measure: if `g` is convex and
lower semicontinuous on a closed convex set `C`, `f` takes values almost everywhere in `C` and
`g ∘ f` is integrable, then `g x ≤ ⨍ a, g (f a) ∂μ` for every weak average `x` of `f`. -/
theorem ConvexOn.map_le_average_of_forall_strongDual_apply_eq_average [IsFiniteMeasure μ]
    [NeZero μ] {g : X → ℝ} (hg : ConvexOn ℝ C g) (hgc : LowerSemicontinuousOn g C)
    (hCc : IsClosed C) (hfC : ∀ᵐ a ∂μ, f a ∈ C)
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ) (hgi : Integrable (g ∘ f) μ)
    (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ⨍ a, ℓ (f a) ∂μ) : g x ≤ ⨍ a, g (f a) ∂μ :=
  hg.map_le_integral_of_forall_strongDual_apply_eq_integral hgc hCc
    (Measure.ae_mono' Measure.smul_absolutelyContinuous hfC) (fun ℓ ↦ (hf ℓ).to_average)
    hgi.to_average fun ℓ ↦ (hx ℓ).trans (average_eq' _ _)

/-- **Jensen's inequality for weak set averages**: if `g` is convex and lower semicontinuous on a
closed convex set `C`, `f` sends almost every point of a set `t` of finite positive measure to `C`
and `g ∘ f` is integrable on `t`, then `g x ≤ ⨍ a in t, g (f a) ∂μ` for every weak average `x`
of `f` over `t`. -/
theorem ConvexOn.map_le_setAverage_of_forall_strongDual_apply_eq_setAverage {t : Set α}
    {g : X → ℝ} (hg : ConvexOn ℝ C g) (hgc : LowerSemicontinuousOn g C) (hCc : IsClosed C)
    (h0 : μ t ≠ 0) (ht : μ t ≠ ∞) (hfC : ∀ᵐ a ∂μ.restrict t, f a ∈ C)
    (hf : ∀ ℓ : StrongDual 𝕜 X, IntegrableOn (fun a ↦ ℓ (f a)) t μ)
    (hgi : IntegrableOn (g ∘ f) t μ) (hx : ∀ ℓ : StrongDual 𝕜 X, ℓ x = ⨍ a in t, ℓ (f a) ∂μ) :
    g x ≤ ⨍ a in t, g (f a) ∂μ :=
  have := Fact.mk ht.lt_top
  have := NeZero.mk h0
  hg.map_le_average_of_forall_strongDual_apply_eq_average hgc hCc hfC hf hgi hx


/-! ### The Pettis integral -/

namespace TauCeti

variable {t : Set α}

/-- The scalar tests of the Pettis average `(μ.real t)⁻¹ • pettisIntegral 𝕜 (μ.restrict t) f` of
`f` over `t` are the set averages over `t` of the scalar tests of `f`. -/
theorem PettisIntegrable.strongDual_apply_inv_smul_pettisIntegral_restrict
    (hf : PettisIntegrable 𝕜 f (μ.restrict t)) (ℓ : StrongDual 𝕜 X) :
    ℓ ((μ.real t)⁻¹ • pettisIntegral 𝕜 (μ.restrict t) f) = ⨍ a in t, ℓ (f a) ∂μ := by
  rw [ℓ.map_smul_of_tower, hf.strongDual_apply_pettisIntegral, setAverage_eq]

/-- The Pettis integral of `f` against a probability measure lies in the closed convex hull of the
values of `f` on any set of full measure. -/
theorem PettisIntegrable.pettisIntegral_mem_closedConvexHull_image [IsProbabilityMeasure μ]
    (hf : PettisIntegrable 𝕜 f μ) (ht : ∀ᵐ a ∂μ, a ∈ t) :
    pettisIntegral 𝕜 μ f ∈ closedConvexHull ℝ (f '' t) :=
  mem_closedConvexHull_image_of_forall_strongDual_apply_eq_integral ht
    hf.weaklyIntegrable.integrable_apply hf.strongDual_apply_pettisIntegral

/-- The Pettis average of `f` over a null-measurable set `t` of finite positive measure lies in the
closed convex hull of the values of `f` on `t`. -/
theorem PettisIntegrable.inv_smul_pettisIntegral_restrict_mem_closedConvexHull_image
    (hf : PettisIntegrable 𝕜 f (μ.restrict t)) (htm : NullMeasurableSet t μ) (h0 : μ t ≠ 0)
    (ht : μ t ≠ ∞) :
    (μ.real t)⁻¹ • pettisIntegral 𝕜 (μ.restrict t) f ∈ closedConvexHull ℝ (f '' t) :=
  convex_closedConvexHull.mem_of_forall_strongDual_apply_eq_setAverage isClosed_closedConvexHull
    h0 ht ((ae_restrict_mem₀ htm).mono fun _ ha ↦ subset_closedConvexHull (mem_image_of_mem f ha))
    hf.weaklyIntegrable.integrable_apply hf.strongDual_apply_inv_smul_pettisIntegral_restrict

/-- **Convex detection by Pettis averages.** On a semifinite measure space, let `f` be Pettis
integrable and a.e. strongly measurable. If the Pettis average of `f` over every measurable set of
finite positive measure lies in a closed convex set `C`, then `f` takes values almost everywhere
in `C`. Semifiniteness is stated explicitly as the existence of a measurable subset of finite
positive measure in every measurable nonnull set. -/
theorem PettisIntegrable.ae_mem_of_pettis_set_averages
    (hμ : ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    (hf : PettisIntegrable 𝕜 f μ) (hfm : AEStronglyMeasurable f μ) (hC : Convex ℝ C)
    (hCc : IsClosed C)
    (hav : ∀ s, MeasurableSet s → μ s ≠ 0 → μ s < ∞ →
      (μ.real s)⁻¹ • pettisIntegral 𝕜 (μ.restrict s) f ∈ C) :
    ∀ᵐ a ∂μ, f a ∈ C :=
  ae_mem_of_weak_set_averages hμ hfm hf.weaklyIntegrable.integrable_apply hC hCc
    fun s hs h0 hfin ↦ ⟨_, hav s hs h0 hfin,
      (hf.restrict hs.nullMeasurableSet).strongDual_apply_inv_smul_pettisIntegral_restrict⟩

/-- **Convex detection by Pettis averages on an arbitrary measure space.** Let `f` be Pettis
integrable and a.e. strongly measurable, and let `C` be a closed convex set containing `0`. If the
Pettis average of `f` over every measurable set of finite positive measure lies in `C`, then `f`
takes values almost everywhere in `C`. -/
theorem PettisIntegrable.ae_mem_of_pettis_set_averages_of_zero_mem
    (hf : PettisIntegrable 𝕜 f μ) (hfm : AEStronglyMeasurable f μ) (hC : Convex ℝ C)
    (hCc : IsClosed C) (hzero : (0 : X) ∈ C)
    (hav : ∀ s, MeasurableSet s → μ s ≠ 0 → μ s < ∞ →
      (μ.real s)⁻¹ • pettisIntegral 𝕜 (μ.restrict s) f ∈ C) :
    ∀ᵐ a ∂μ, f a ∈ C :=
  ae_mem_of_weak_set_averages_of_zero_mem hfm hf.weaklyIntegrable.integrable_apply hC hCc hzero
    fun s hs h0 hfin ↦ ⟨_, hav s hs h0 hfin,
      (hf.restrict hs.nullMeasurableSet).strongDual_apply_inv_smul_pettisIntegral_restrict⟩

end TauCeti

open TauCeti

variable {t : Set α}

/-- The Pettis integral of a Pettis integrable function against a probability measure lies in every
closed convex set containing almost every value of the function. -/
theorem Convex.pettisIntegral_mem [IsProbabilityMeasure μ] (hC : Convex ℝ C) (hCc : IsClosed C)
    (hfC : ∀ᵐ a ∂μ, f a ∈ C) (hf : PettisIntegrable 𝕜 f μ) : pettisIntegral 𝕜 μ f ∈ C :=
  hC.mem_of_forall_strongDual_apply_eq_integral hCc hfC hf.weaklyIntegrable.integrable_apply
    hf.strongDual_apply_pettisIntegral

/-- The Pettis average of `f` over a set `t` of finite positive measure lies in every closed convex
set containing the values of `f` at almost every point of `t`. -/
theorem Convex.inv_smul_pettisIntegral_restrict_mem (hC : Convex ℝ C) (hCc : IsClosed C)
    (h0 : μ t ≠ 0) (ht : μ t ≠ ∞) (hfC : ∀ᵐ a ∂μ.restrict t, f a ∈ C)
    (hf : PettisIntegrable 𝕜 f (μ.restrict t)) :
    (μ.real t)⁻¹ • pettisIntegral 𝕜 (μ.restrict t) f ∈ C :=
  hC.mem_of_forall_strongDual_apply_eq_setAverage hCc h0 ht hfC
    hf.weaklyIntegrable.integrable_apply hf.strongDual_apply_inv_smul_pettisIntegral_restrict

/-- **Jensen's inequality for the Pettis integral.** Let `g` be convex and lower semicontinuous on
a closed convex set `C`, `μ` a probability measure, and `f` a Pettis integrable function with
values almost everywhere in `C` such that `g ∘ f` is integrable. Then
`g (pettisIntegral 𝕜 μ f) ≤ ∫ a, g (f a) ∂μ`. -/
theorem ConvexOn.map_pettisIntegral_le [IsProbabilityMeasure μ] {g : X → ℝ}
    (hg : ConvexOn ℝ C g) (hgc : LowerSemicontinuousOn g C) (hCc : IsClosed C)
    (hfC : ∀ᵐ a ∂μ, f a ∈ C) (hf : PettisIntegrable 𝕜 f μ) (hgi : Integrable (g ∘ f) μ) :
    g (pettisIntegral 𝕜 μ f) ≤ ∫ a, g (f a) ∂μ :=
  hg.map_le_integral_of_forall_strongDual_apply_eq_integral hgc hCc hfC
    hf.weaklyIntegrable.integrable_apply hgi hf.strongDual_apply_pettisIntegral

/-- **Jensen's inequality for Pettis averages.** Let `g` be convex and lower semicontinuous on a
closed convex set `C`, and let `t` be a set of finite positive measure. If `f` is Pettis integrable
on `t` and sends almost every point of `t` to `C`, and `g ∘ f` is integrable on `t`, then `g`
of the Pettis average of `f` over `t` is at most `⨍ a in t, g (f a) ∂μ`. -/
theorem ConvexOn.map_inv_smul_pettisIntegral_restrict_le {g : X → ℝ} (hg : ConvexOn ℝ C g)
    (hgc : LowerSemicontinuousOn g C) (hCc : IsClosed C) (h0 : μ t ≠ 0) (ht : μ t ≠ ∞)
    (hfC : ∀ᵐ a ∂μ.restrict t, f a ∈ C) (hf : PettisIntegrable 𝕜 f (μ.restrict t))
    (hgi : IntegrableOn (g ∘ f) t μ) :
    g ((μ.real t)⁻¹ • pettisIntegral 𝕜 (μ.restrict t) f) ≤ ⨍ a in t, g (f a) ∂μ :=
  hg.map_le_setAverage_of_forall_strongDual_apply_eq_setAverage hgc hCc h0 ht hfC
    hf.weaklyIntegrable.integrable_apply hgi hf.strongDual_apply_inv_smul_pettisIntegral_restrict
