/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Integral.WeakIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Pettis integrability and the Pettis integral

Let `f : S → X` be a function into a normed space over `𝕜 = ℝ` or `ℂ`. It is *Pettis integrable*
(`TauCeti.PettisIntegrable 𝕜 f μ`) if it is weakly integrable, that is, every scalar test
`s ↦ x' (f s)` with `x' ∈ X⋆` is integrable, and if for every measurable set `A` the scalar set
integrals `x' ↦ ∫ s in A, x' (f s) ∂μ` are represented by a vector of `X`. Equivalently, the
Dunford set integral of `f` over every measurable set, an element of the bidual `X⋆⋆`, lies in the
canonical image of `X` (`TauCeti.pettisIntegrable_iff_forall_dunfordSetIntegral_mem_range`).
Representation over the whole space alone would not be enough: it is not inherited by measurable
subsets.

The Pettis integral `TauCeti.pettisIntegral 𝕜 μ f` is the representing vector over the whole
space, and `0` when `f` is not Pettis integrable, following the convention of the Bochner integral.
The Pettis integral over a set `A` is `TauCeti.pettisIntegral 𝕜 (μ.restrict A) f`; for a Pettis
integrable `f` and a null-measurable `A` its scalar tests are the set integrals
`∫ s in A, x' (f s) ∂μ` (`TauCeti.PettisIntegrable.strongDual_apply_pettisIntegral_restrict`),
and the scalar tests of the Pettis average `(μ.real A)⁻¹ • pettisIntegral 𝕜 (μ.restrict A) f` are
the set averages `⨍ s in A, x' (f s) ∂μ`
(`TauCeti.PettisIntegrable.strongDual_apply_inv_smul_pettisIntegral_restrict`).
The representing vector is unique, since the dual of a normed space over `ℝ` or `ℂ` separates
points (`TauCeti.PettisIntegrable.pettisIntegral_eq_iff`). No measurability of `f` is assumed, the
measure is arbitrary, and `X` need not be complete.

The file develops the basic API:
* invariance of Pettis integrability and of the Pettis integral under almost-everywhere equality;
* linearity: sums, negatives, differences and scalar multiples;
* restriction of the measure to null-measurable sets, and multiplication by the indicator of a
  measurable set (`TauCeti.pettisIntegrable_indicator_iff`, `TauCeti.pettisIntegral_indicator`);
* functoriality along bounded linear maps (`ContinuousLinearMap.pettisIntegral_comp_comm`);
* agreement with the Bochner integral: a Bochner-integrable function into a Banach space is Pettis
  integrable, and its Pettis integral is its Bochner integral
  (`MeasureTheory.Integrable.pettisIntegral_eq_integral`).

## References

* B. J. Pettis, *On integration in vector spaces*, Trans. Amer. Math. Soc. 44 (1938), 277–304.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter II, §3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Definition 1.2.35.
-/

public section

noncomputable section

open MeasureTheory Set NormedSpace

namespace TauCeti

variable {𝕜 S X W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {mS : MeasurableSpace S} {μ : Measure S} {f g : S → X} {A B : Set S}

variable (𝕜) in
/-- A function `f : S → X` is Pettis integrable if it is weakly integrable and, for every
measurable set `A`, there is a vector `x ∈ X` with `x' x = ∫ s in A, x' (f s) ∂μ` for every
continuous linear functional `x'` on `X`. No measurability of `f` is required. -/
def PettisIntegrable (f : S → X) (μ : Measure S) : Prop :=
  WeaklyIntegrable 𝕜 f μ ∧
    ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ

/-- Pettis integrability unfolds to weak integrability together with the representation of every
measurable set integral by a vector of `X`. -/
theorem pettisIntegrable_iff :
    PettisIntegrable 𝕜 f μ ↔ WeaklyIntegrable 𝕜 f μ ∧
      ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ :=
  Iff.rfl

/-- A function is Pettis integrable if all its scalar tests are integrable and its set integral
over every measurable set is represented by a vector of `X`. -/
theorem PettisIntegrable.of_forall_integrable
    (hw : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ)
    (hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ) :
    PettisIntegrable 𝕜 f μ :=
  pettisIntegrable_iff.2 ⟨weaklyIntegrable_iff.2 hw, hP⟩

/-- A Pettis integrable function is weakly integrable. -/
theorem PettisIntegrable.weaklyIntegrable (hf : PettisIntegrable 𝕜 f μ) :
    WeaklyIntegrable 𝕜 f μ :=
  hf.1

/-- The set integral of a Pettis integrable function over a measurable set is represented by a
vector of `X`. -/
theorem PettisIntegrable.exists_strongDual_apply_eq_setIntegral (hf : PettisIntegrable 𝕜 f μ)
    (hA : MeasurableSet A) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ :=
  hf.2 A hA

/-- **Dunford-integral form.** A function is Pettis integrable exactly when it is weakly integrable
and its Dunford set integral over every measurable set lies in the canonical image of `X` in its
bidual. -/
theorem pettisIntegrable_iff_forall_dunfordSetIntegral_mem_range :
    PettisIntegrable 𝕜 f μ ↔ ∃ hf : WeaklyIntegrable 𝕜 f μ,
      ∀ A, MeasurableSet A → dunfordSetIntegral f hf A ∈ range (inclusionInDoubleDual 𝕜 X) := by
  refine ⟨fun h ↦ ⟨h.1, fun A hA ↦ ?_⟩, fun ⟨hf, h⟩ ↦ ⟨hf, fun A hA ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := h.2 A hA
    exact ⟨x, (eq_dunfordSetIntegral_iff h.1).2 fun x' ↦ by rw [dual_def, hx]⟩
  · obtain ⟨x, hx⟩ := h A hA
    exact ⟨x, fun x' ↦ by rw [← dual_def 𝕜 X x x', hx, dunfordSetIntegral_apply]⟩

/-! ### The Pettis integral -/

variable (𝕜) in
open Classical in
/-- The Pettis integral of `f` with respect to `μ`: the vector `x ∈ X` with
`x' x = ∫ s, x' (f s) ∂μ` for every continuous linear functional `x'`, if `f` is Pettis integrable,
and `0` otherwise. The Pettis integral over a set `A` is `pettisIntegral 𝕜 (μ.restrict A) f`. -/
def pettisIntegral (μ : Measure S) (f : S → X) : X :=
  if hf : PettisIntegrable 𝕜 f μ then (hf.2 univ MeasurableSet.univ).choose else 0

/-- The Pettis integral of a function that is not Pettis integrable is `0`. -/
theorem pettisIntegral_undef (hf : ¬PettisIntegrable 𝕜 f μ) : pettisIntegral 𝕜 μ f = 0 := by
  simp [pettisIntegral, hf]

/-- The scalar tests of the Pettis integral are the integrals of the scalar tests of `f`. -/
theorem PettisIntegrable.strongDual_apply_pettisIntegral (hf : PettisIntegrable 𝕜 f μ)
    (x' : StrongDual 𝕜 X) : x' (pettisIntegral 𝕜 μ f) = ∫ s, x' (f s) ∂μ := by
  simpa [pettisIntegral, hf] using (hf.2 univ MeasurableSet.univ).choose_spec x'

/-- **Uniqueness.** The Pettis integral of a Pettis integrable function is the only vector whose
scalar tests are the integrals of the scalar tests of `f`. -/
theorem PettisIntegrable.pettisIntegral_eq_iff (hf : PettisIntegrable 𝕜 f μ) {x : X} :
    pettisIntegral 𝕜 μ f = x ↔ ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, x' (f s) ∂μ := by
  refine ⟨fun h x' ↦ h ▸ hf.strongDual_apply_pettisIntegral x', fun h ↦ ?_⟩
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun x' ↦ ?_
  rw [hf.strongDual_apply_pettisIntegral, h]

/-- The canonical image of the Pettis integral in the bidual is the Dunford integral over the whole
space. -/
theorem PettisIntegrable.inclusionInDoubleDual_pettisIntegral (hf : PettisIntegrable 𝕜 f μ) :
    inclusionInDoubleDual 𝕜 X (pettisIntegral 𝕜 μ f) =
      dunfordSetIntegral f hf.weaklyIntegrable univ :=
  (eq_dunfordSetIntegral_iff hf.1).2 fun x' ↦ by
    rw [dual_def, hf.strongDual_apply_pettisIntegral, Measure.restrict_univ]

/-! ### Almost-everywhere equality -/

/-- Pettis integrability is invariant under almost-everywhere equality. -/
theorem PettisIntegrable.congr (hf : PettisIntegrable 𝕜 f μ) (hfg : f =ᵐ[μ] g) :
    PettisIntegrable 𝕜 g μ := by
  refine ⟨hf.1.congr hfg, fun A hA ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf.2 A hA
  refine ⟨x, fun x' ↦ (hx x').trans (integral_congr_ae (ae_restrict_of_ae ?_))⟩
  filter_upwards [hfg] with s hs
  rw [hs]

/-- Pettis integrability only depends on the almost-everywhere class of the function. -/
theorem pettisIntegrable_congr (hfg : f =ᵐ[μ] g) :
    PettisIntegrable 𝕜 f μ ↔ PettisIntegrable 𝕜 g μ :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- The Pettis integral only depends on the almost-everywhere class of the function. -/
theorem pettisIntegral_congr_ae (hfg : f =ᵐ[μ] g) :
    pettisIntegral 𝕜 μ f = pettisIntegral 𝕜 μ g := by
  by_cases hf : PettisIntegrable 𝕜 f μ
  · refine (((hf.congr hfg).pettisIntegral_eq_iff).2 fun x' ↦ ?_).symm
    rw [hf.strongDual_apply_pettisIntegral]
    refine integral_congr_ae ?_
    filter_upwards [hfg] with s hs
    rw [hs]
  · rw [pettisIntegral_undef hf,
      pettisIntegral_undef fun hg ↦ hf ((pettisIntegrable_congr hfg).2 hg)]

/-! ### Linearity -/

/-- The zero function is Pettis integrable. -/
@[simp]
theorem pettisIntegrable_zero : PettisIntegrable 𝕜 (0 : S → X) μ :=
  ⟨weaklyIntegrable_zero, fun _ _ ↦ ⟨0, fun x' ↦ by simp⟩⟩

/-- The Pettis integral of the zero function vanishes. -/
@[simp]
theorem pettisIntegral_zero : pettisIntegral 𝕜 μ (0 : S → X) = 0 :=
  (pettisIntegrable_zero.pettisIntegral_eq_iff).2 fun x' ↦ by simp

/-- A sum of Pettis integrable functions is Pettis integrable. -/
theorem PettisIntegrable.add (hf : PettisIntegrable 𝕜 f μ) (hg : PettisIntegrable 𝕜 g μ) :
    PettisIntegrable 𝕜 (f + g) μ := by
  refine ⟨hf.1.add hg.1, fun A hA ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf.2 A hA
  obtain ⟨y, hy⟩ := hg.2 A hA
  refine ⟨x + y, fun x' ↦ ?_⟩
  simp only [map_add, hx, hy, Pi.add_apply]
  exact (integral_add (hf.1.integrable_apply x').integrableOn
    (hg.1.integrable_apply x').integrableOn).symm

/-- The Pettis integral is additive. -/
theorem pettisIntegral_add (hf : PettisIntegrable 𝕜 f μ) (hg : PettisIntegrable 𝕜 g μ) :
    pettisIntegral 𝕜 μ (f + g) = pettisIntegral 𝕜 μ f + pettisIntegral 𝕜 μ g := by
  refine ((hf.add hg).pettisIntegral_eq_iff).2 fun x' ↦ ?_
  simp only [map_add, hf.strongDual_apply_pettisIntegral, hg.strongDual_apply_pettisIntegral,
    Pi.add_apply]
  exact (integral_add (hf.1.integrable_apply x') (hg.1.integrable_apply x')).symm

/-- A scalar multiple of a Pettis integrable function is Pettis integrable. -/
theorem PettisIntegrable.const_smul (hf : PettisIntegrable 𝕜 f μ) (c : 𝕜) :
    PettisIntegrable 𝕜 (c • f) μ := by
  refine ⟨hf.1.const_smul c, fun A hA ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf.2 A hA
  exact ⟨c • x, fun x' ↦ by simp [hx, integral_const_mul]⟩

/-- A nonzero scalar multiple of `f` is Pettis integrable exactly when `f` is. -/
theorem pettisIntegrable_const_smul_iff {c : 𝕜} (hc : c ≠ 0) :
    PettisIntegrable 𝕜 (c • f) μ ↔ PettisIntegrable 𝕜 f μ :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.const_smul c⁻¹,
    fun h ↦ h.const_smul c⟩

/-- The Pettis integral is homogeneous. No integrability hypothesis is needed. -/
@[simp]
theorem pettisIntegral_smul (c : 𝕜) (f : S → X) :
    pettisIntegral 𝕜 μ (c • f) = c • pettisIntegral 𝕜 μ f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hf : PettisIntegrable 𝕜 f μ
  · refine ((hf.const_smul c).pettisIntegral_eq_iff).2 fun x' ↦ ?_
    simp [hf.strongDual_apply_pettisIntegral, integral_const_mul]
  · rw [pettisIntegral_undef hf,
      pettisIntegral_undef ((pettisIntegrable_const_smul_iff hc).not.2 hf), smul_zero]

/-- The negative of a Pettis integrable function is Pettis integrable. -/
theorem PettisIntegrable.neg (hf : PettisIntegrable 𝕜 f μ) : PettisIntegrable 𝕜 (-f) μ := by
  simpa using hf.const_smul (-1 : 𝕜)

/-- `-f` is Pettis integrable exactly when `f` is. -/
@[simp]
theorem pettisIntegrable_neg_iff : PettisIntegrable 𝕜 (-f) μ ↔ PettisIntegrable 𝕜 f μ :=
  ⟨fun h ↦ by simpa using h.neg, PettisIntegrable.neg⟩

/-- The Pettis integral commutes with negation. No integrability hypothesis is needed. -/
@[simp]
theorem pettisIntegral_neg (f : S → X) : pettisIntegral 𝕜 μ (-f) = -pettisIntegral 𝕜 μ f := by
  simpa using pettisIntegral_smul (μ := μ) (-1 : 𝕜) f

/-- A difference of Pettis integrable functions is Pettis integrable. -/
theorem PettisIntegrable.sub (hf : PettisIntegrable 𝕜 f μ) (hg : PettisIntegrable 𝕜 g μ) :
    PettisIntegrable 𝕜 (f - g) μ := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- The Pettis integral is subtractive. -/
theorem pettisIntegral_sub (hf : PettisIntegrable 𝕜 f μ) (hg : PettisIntegrable 𝕜 g μ) :
    pettisIntegral 𝕜 μ (f - g) = pettisIntegral 𝕜 μ f - pettisIntegral 𝕜 μ g := by
  rw [sub_eq_add_neg, pettisIntegral_add hf hg.neg, pettisIntegral_neg, ← sub_eq_add_neg]

/-! ### Restriction and indicators -/

/-- A Pettis integrable function is Pettis integrable for the restriction of the measure to a
null-measurable set. -/
theorem PettisIntegrable.restrict (hf : PettisIntegrable 𝕜 f μ) (hB : NullMeasurableSet B μ) :
    PettisIntegrable 𝕜 f (μ.restrict B) := by
  rw [Measure.restrict_congr_set hB.toMeasurable_ae_eq.symm]
  refine ⟨hf.1.restrict _, fun A hA ↦ ?_⟩
  simpa only [Measure.restrict_restrict hA] using
    hf.2 _ (hA.inter (measurableSet_toMeasurable μ B))

/-- The scalar tests of the Pettis integral over a null-measurable set `A` are the set integrals of
the scalar tests of `f`. -/
theorem PettisIntegrable.strongDual_apply_pettisIntegral_restrict (hf : PettisIntegrable 𝕜 f μ)
    (hA : NullMeasurableSet A μ) (x' : StrongDual 𝕜 X) :
    x' (pettisIntegral 𝕜 (μ.restrict A) f) = ∫ s in A, x' (f s) ∂μ :=
  (hf.restrict hA).strongDual_apply_pettisIntegral x'

/-- The canonical image in the bidual of the Pettis integral over a null-measurable set `A` is the
Dunford set integral over `A`. -/
theorem PettisIntegrable.inclusionInDoubleDual_pettisIntegral_restrict
    (hf : PettisIntegrable 𝕜 f μ) (hA : NullMeasurableSet A μ) :
    inclusionInDoubleDual 𝕜 X (pettisIntegral 𝕜 (μ.restrict A) f) =
      dunfordSetIntegral f hf.weaklyIntegrable A :=
  (eq_dunfordSetIntegral_iff hf.1).2 fun x' ↦ by
    rw [dual_def, hf.strongDual_apply_pettisIntegral_restrict hA]

/-- The scalar tests of the Pettis average `(μ.real t)⁻¹ • pettisIntegral 𝕜 (μ.restrict t) f` of
`f` over `t` are the set averages over `t` of the scalar tests of `f`. -/
theorem PettisIntegrable.strongDual_apply_inv_smul_pettisIntegral_restrict [NormedSpace ℝ X]
    [IsScalarTower ℝ 𝕜 X] (hf : PettisIntegrable 𝕜 f (μ.restrict A)) (x' : StrongDual 𝕜 X) :
    x' ((μ.real A)⁻¹ • pettisIntegral 𝕜 (μ.restrict A) f) = ⨍ s in A, x' (f s) ∂μ := by
  rw [x'.map_smul_of_tower, hf.strongDual_apply_pettisIntegral, setAverage_eq]

/-- Multiplying `f` by the indicator of a measurable set `B` gives a Pettis integrable function
exactly when `f` is Pettis integrable for the restriction of the measure to `B`. -/
theorem pettisIntegrable_indicator_iff (hB : MeasurableSet B) :
    PettisIntegrable 𝕜 (B.indicator f) μ ↔ PettisIntegrable 𝕜 f (μ.restrict B) := by
  have htest (x' : StrongDual 𝕜 X) :
      (fun s ↦ x' (B.indicator f s)) = B.indicator fun s ↦ x' (f s) :=
    (indicator_comp_of_zero (map_zero x')).symm
  simp only [pettisIntegrable_iff, weaklyIntegrable_iff, htest, integrable_indicator_iff hB,
    setIntegral_indicator hB]
  refine and_congr Iff.rfl (forall₂_congr fun A hA ↦ ?_)
  simp only [Measure.restrict_restrict hA]

/-- Multiplying `f` by the indicator of a measurable set `B` preserves Pettis integrability. -/
theorem PettisIntegrable.indicator (hf : PettisIntegrable 𝕜 f μ) (hB : MeasurableSet B) :
    PettisIntegrable 𝕜 (B.indicator f) μ :=
  (pettisIntegrable_indicator_iff hB).2 (hf.restrict hB.nullMeasurableSet)

/-- The Pettis integral of `f` times the indicator of a measurable set `B` is the Pettis integral of
`f` over `B`. No integrability hypothesis is needed. -/
theorem pettisIntegral_indicator (hB : MeasurableSet B) :
    pettisIntegral 𝕜 μ (B.indicator f) = pettisIntegral 𝕜 (μ.restrict B) f := by
  by_cases hf : PettisIntegrable 𝕜 f (μ.restrict B)
  · refine (((pettisIntegrable_indicator_iff hB).2 hf).pettisIntegral_eq_iff).2 fun x' ↦ ?_
    rw [hf.strongDual_apply_pettisIntegral, ← integral_indicator hB]
    exact congr_arg (∫ s, · s ∂μ) (indicator_comp_of_zero (map_zero x'))
  · rw [pettisIntegral_undef hf,
      pettisIntegral_undef ((pettisIntegrable_indicator_iff hB).not.2 hf)]

/-! ### Bounded linear maps -/

/-- The image of a Pettis integrable function under a bounded linear map is Pettis integrable. -/
theorem _root_.ContinuousLinearMap.pettisIntegrable_comp (T : X →L[𝕜] W)
    (hf : PettisIntegrable 𝕜 f μ) : PettisIntegrable 𝕜 (T ∘ f) μ := by
  refine ⟨T.weaklyIntegrable_comp hf.1, fun A hA ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf.2 A hA
  exact ⟨T x, fun w' ↦ by simpa using hx (w'.comp T)⟩

/-- **Functoriality.** A bounded linear map commutes with the Pettis integral. -/
theorem _root_.ContinuousLinearMap.pettisIntegral_comp_comm (T : X →L[𝕜] W)
    (hf : PettisIntegrable 𝕜 f μ) : pettisIntegral 𝕜 μ (T ∘ f) = T (pettisIntegral 𝕜 μ f) :=
  ((T.pettisIntegrable_comp hf).pettisIntegral_eq_iff).2 fun w' ↦ by
    simpa using hf.strongDual_apply_pettisIntegral (w'.comp T)

/-! ### Comparison with the Bochner integral -/

variable [CompleteSpace X]

/-- A Bochner-integrable function into a Banach space is Pettis integrable. -/
theorem _root_.MeasureTheory.Integrable.pettisIntegrable (hf : Integrable f μ) :
    PettisIntegrable 𝕜 f μ :=
  letI := NormedSpace.restrictScalars ℝ 𝕜 X
  ⟨hf.weaklyIntegrable, fun A _ ↦
    ⟨∫ s in A, f s ∂μ, fun x' ↦ (x'.integral_comp_comm hf.integrableOn).symm⟩⟩

variable [NormedSpace ℝ X]

/-- The Pettis integral of a Bochner-integrable function into a Banach space is its Bochner
integral. -/
theorem _root_.MeasureTheory.Integrable.pettisIntegral_eq_integral (hf : Integrable f μ) :
    pettisIntegral 𝕜 μ f = ∫ s, f s ∂μ :=
  ((hf.pettisIntegrable (𝕜 := 𝕜)).pettisIntegral_eq_iff).2 fun x' ↦
    (x'.integral_comp_comm hf).symm

end TauCeti
