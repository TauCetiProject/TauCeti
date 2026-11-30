/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.Star
public import TauCeti.Analysis.Normed.Operator.Completion
public import TauCeti.Analysis.Normed.Ring.Completion
public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported.L1.Basic
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Completion equivalence between `CompactlySupportedL1` and Bochner `L¹`

This file isolates the density and completion identification for
`TauCeti.CompactlySupportedL1 tag E μ` so users of the basic `L¹` wrapper or `liftCLM` do not have
to import Urysohn's lemma and `Lᵖ` density theory.

On a weakly locally compact `R₁` Borel space `X` equipped with a measure `μ` that is finite on
compact sets and inner regular with respect to compact sets on sets of finite measure,
`CompactlySupportedL1.toL1 𝕜` has dense range in `Lp E 1 μ` (`denseRange_toL1`,
`denseRange_toL1LI`) whenever `E` is a real normed space, and extends for any normed scalar ring
`𝕜` and complete target `E` to a `𝕜`-linear isometric equivalence
`CompactlySupportedL1.completionEquivL1 tag E μ 𝕜` between
`UniformSpace.Completion (CompactlySupportedL1 tag E μ)` and `Lp E 1 μ`, commuting with
retagging equivalences `Completion.map (retagLIE tag tag' E μ 𝕜)` (for any `[NormedRing 𝕜]`) and
`(retagLIE tag tag' E μ 𝕜).completion` (for `[NormedField 𝕜]`).

When `CompactlySupportedL1 tag E μ` carries a `NonUnitalSeminormedRing` structure and a continuous
bilinear/binary product `mulL1` on `Lp E 1 μ` agrees with multiplication along `toL1 𝕜`,
`completionEquivL1_mul`, `completionEquivL1_symm_mul`, and `mulL1_assoc` transport multiplication
and associativity between `Completion (CompactlySupportedL1 tag E μ)` and `Lp E 1 μ`. Likewise,
when `CompactlySupportedL1 tag E μ` carries an isometric `StarAddMonoid` (`NormedStarGroup`,
`StarModule 𝕜` for `[NormedCommRing 𝕜] [StarRing 𝕜]`), `CompactlySupportedL1.starL1` transports
`star` to a conjugate-linear isometric equivalence `Lp E 1 μ ≃ₗᵢ⋆[𝕜] Lp E 1 μ`, yielding
compatibility, involutivity, and (when `StarRing` holds) product reversal (`starL1_mul`).
-/

public section

noncomputable section

open MeasureTheory UniformSpace
open scoped CompactlySupported

namespace TauCeti.CompactlySupportedL1

section CompletionEquiv

variable {ι : Type*} {tag : ι} {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
  [IsFiniteMeasureOnCompacts μ] [R1Space X] [WeaklyLocallyCompactSpace X] [BorelSpace X]
  [NormedSpace ℝ E] [μ.InnerRegularCompactLTTop]

section DenseRange

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- `CompactlySupportedL1` has dense image in `Lp E 1 μ` on a weakly locally compact `R₁` Borel
space for a real normed space `E` and a measure finite on compact sets and inner regular for
compact sets on sets of finite measure. -/
theorem denseRange_toL1 : DenseRange (toL1 (tag := tag) (E := E) (μ := μ) 𝕜) := by
  refine (CompactlySupportedContinuousMap.denseRange_toLp ENNReal.one_ne_top μ 𝕜).mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨ofFun f, toL1_eq_toLp 𝕜 (ofFun f)⟩

/-- `toL1LI` has dense range in `Lp E 1 μ`. -/
theorem denseRange_toL1LI : DenseRange (toL1LI tag E μ 𝕜) := by
  have hfun : (⇑(toL1LI tag E μ 𝕜)) = ⇑(toL1 (tag := tag) (E := E) (μ := μ) 𝕜) :=
    funext fun f => toL1LI_apply 𝕜 f
  rw [DenseRange, hfun]
  exact denseRange_toL1 𝕜

end DenseRange

section Complete

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [CompleteSpace E]

variable (tag E μ) in
/-- **Identification of the abstract `L¹` completion with Bochner `L¹`**: `toL1` extends to a
`𝕜`-linear isometric equivalence between `UniformSpace.Completion (CompactlySupportedL1 tag E μ)`
and `Lp E 1 μ`, valid over any normed ring of scalars `𝕜`. -/
def completionEquivL1 : Completion (CompactlySupportedL1 tag E μ) ≃ₗᵢ[𝕜] Lp E 1 μ :=
  LinearIsometryEquiv.ofSurjective (toL1LI tag E μ 𝕜).fromCompletion
    ((toL1LI tag E μ 𝕜).fromCompletion_surjective_of_denseRange (denseRange_toL1LI 𝕜))

@[simp]
theorem completionEquivL1_coe (f : CompactlySupportedL1 tag E μ) :
    completionEquivL1 tag E μ 𝕜 f = toL1 𝕜 f := by
  rw [completionEquivL1, LinearIsometryEquiv.coe_ofSurjective,
    LinearIsometry.fromCompletion_apply_coe, toL1LI_apply]

@[simp]
theorem completionEquivL1_symm_toL1 (f : CompactlySupportedL1 tag E μ) :
    (completionEquivL1 tag E μ 𝕜).symm (toL1 𝕜 f) = f := by
  apply (completionEquivL1 tag E μ 𝕜).injective
  rw [LinearIsometryEquiv.apply_symm_apply, completionEquivL1_coe]

@[simp]
theorem completionEquivL1_symm_toLp (f : C_c(X, E)) :
    (completionEquivL1 tag E μ 𝕜).symm (CompactlySupportedContinuousMap.toLp 1 μ 𝕜 f) =
      ((ofFun f : CompactlySupportedL1 tag E μ) : Completion (CompactlySupportedL1 tag E μ)) := by
  rw [← toL1_eq_toLp 𝕜 (ofFun f), completionEquivL1_symm_toL1]

section Retag

section Ring

variable {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- `Completion.map (retagLIE tag tag' E μ 𝕜)` commutes with `completionEquivL1`, acting as the
identity on Bochner `Lp E 1 μ`. -/
@[simp]
theorem completionEquivL1_map_retagLIE {ι' : Type*} (tag' : ι')
    (x : Completion (CompactlySupportedL1 tag E μ)) :
    completionEquivL1 tag' E μ 𝕜 (Completion.map (retagLIE tag tag' E μ 𝕜) x) =
      completionEquivL1 tag E μ 𝕜 x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    simp only [Completion.map_coe (retagLIE tag tag' E μ 𝕜).isometry.uniformContinuous,
      completionEquivL1_coe, toL1_eq_toLp 𝕜, toFun_retagLIE]

/-- `Completion.map (retagLIE tag tag' E μ 𝕜).symm` commutes with `completionEquivL1`. -/
@[simp]
theorem completionEquivL1_map_retagLIE_symm {ι' : Type*} (tag' : ι')
    (y : Completion (CompactlySupportedL1 tag' E μ)) :
    completionEquivL1 tag E μ 𝕜 (Completion.map (retagLIE tag tag' E μ 𝕜).symm y) =
      completionEquivL1 tag' E μ 𝕜 y := by
  induction y using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    simp only [Completion.map_coe (retagLIE tag tag' E μ 𝕜).symm.isometry.uniformContinuous,
      completionEquivL1_coe, toL1_eq_toLp 𝕜, toFun_retagLIE_symm]

/-- Mapping a Bochner `L¹` element back to `Completion (CompactlySupportedL1 tag E μ)` and
applying `Completion.map (retagLIE tag tag' E μ 𝕜)` gives the corresponding element in
`Completion (CompactlySupportedL1 tag' E μ)`. -/
@[simp]
theorem map_retagLIE_completionEquivL1_symm {ι' : Type*} (tag' : ι') (f : Lp E 1 μ) :
    Completion.map (retagLIE tag tag' E μ 𝕜) ((completionEquivL1 tag E μ 𝕜).symm f) =
      (completionEquivL1 tag' E μ 𝕜).symm f := by
  apply (completionEquivL1 tag' E μ 𝕜).injective
  simp only [completionEquivL1_map_retagLIE, LinearIsometryEquiv.apply_symm_apply]

/-- Mapping a Bochner `L¹` element back to `Completion (CompactlySupportedL1 tag' E μ)` and
applying `Completion.map (retagLIE tag tag' E μ 𝕜).symm` gives the corresponding element in
`Completion (CompactlySupportedL1 tag E μ)`. -/
@[simp]
theorem map_retagLIE_symm_completionEquivL1_symm {ι' : Type*} (tag' : ι') (f : Lp E 1 μ) :
    Completion.map (retagLIE tag tag' E μ 𝕜).symm ((completionEquivL1 tag' E μ 𝕜).symm f) =
      (completionEquivL1 tag E μ 𝕜).symm f := by
  apply (completionEquivL1 tag E μ 𝕜).injective
  simp only [completionEquivL1_map_retagLIE_symm, LinearIsometryEquiv.apply_symm_apply]

end Ring

section Field

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- `(retagLIE tag tag' E μ 𝕜).completion` commutes with `completionEquivL1`, acting as the
identity on Bochner `Lp E 1 μ`. -/
theorem completionEquivL1_retagLIE_completion {ι' : Type*} (tag' : ι')
    (x : Completion (CompactlySupportedL1 tag E μ)) :
    completionEquivL1 tag' E μ 𝕜 ((retagLIE tag tag' E μ 𝕜).completion x) =
      completionEquivL1 tag E μ 𝕜 x := by
  simpa only [LinearIsometryEquiv.coe_completion] using completionEquivL1_map_retagLIE tag' x

/-- The inverse `(retagLIE tag tag' E μ 𝕜).completion.symm` commutes with
`completionEquivL1`. -/
theorem completionEquivL1_retagLIE_completion_symm {ι' : Type*} (tag' : ι')
    (y : Completion (CompactlySupportedL1 tag' E μ)) :
    completionEquivL1 tag E μ 𝕜 ((retagLIE tag tag' E μ 𝕜).completion.symm y) =
      completionEquivL1 tag' E μ 𝕜 y := by
  simpa only [LinearIsometryEquiv.completion_symm, LinearIsometryEquiv.coe_completion] using
    completionEquivL1_map_retagLIE_symm tag' y

/-- Mapping a Bochner `L¹` element back to `Completion (CompactlySupportedL1 tag E μ)` and
applying `(retagLIE tag tag' E μ 𝕜).completion` gives the corresponding element in
`Completion (CompactlySupportedL1 tag' E μ)`. -/
theorem retagLIE_completion_completionEquivL1_symm {ι' : Type*} (tag' : ι') (f : Lp E 1 μ) :
    (retagLIE tag tag' E μ 𝕜).completion ((completionEquivL1 tag E μ 𝕜).symm f) =
      (completionEquivL1 tag' E μ 𝕜).symm f := by
  simpa only [LinearIsometryEquiv.coe_completion] using map_retagLIE_completionEquivL1_symm tag' f

/-- Mapping a Bochner `L¹` element back to `Completion (CompactlySupportedL1 tag' E μ)` and
applying `(retagLIE tag tag' E μ 𝕜).completion.symm` gives the corresponding element in
`Completion (CompactlySupportedL1 tag E μ)`. -/
theorem retagLIE_completion_symm_completionEquivL1_symm {ι' : Type*} (tag' : ι') (f : Lp E 1 μ) :
    (retagLIE tag tag' E μ 𝕜).completion.symm ((completionEquivL1 tag' E μ 𝕜).symm f) =
      (completionEquivL1 tag E μ 𝕜).symm f := by
  simpa only [LinearIsometryEquiv.completion_symm, LinearIsometryEquiv.coe_completion] using
    map_retagLIE_symm_completionEquivL1_symm tag' f

end Field

end Retag

section Mul

variable {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [Mul (CompactlySupportedL1 tag E μ)]

/-- If a continuous product `mulL1` on `Lp E 1 μ` agrees with multiplication in
`CompactlySupportedL1 tag E μ` along `toL1 𝕜`, then `completionEquivL1` intertwines
multiplication in `Completion (CompactlySupportedL1 tag E μ)` with `mulL1`. -/
theorem completionEquivL1_mul [ContinuousMul (CompactlySupportedL1 tag E μ)]
    [ContinuousMul (Completion (CompactlySupportedL1 tag E μ))]
    (mulL1 : Lp E 1 μ → Lp E 1 μ → Lp E 1 μ)
    (hmul_cont : Continuous (Function.uncurry mulL1))
    (hmul_toL1 : ∀ f g : CompactlySupportedL1 tag E μ,
      toL1 𝕜 (f * g) = mulL1 (toL1 𝕜 f) (toL1 𝕜 g))
    (x y : Completion (CompactlySupportedL1 tag E μ)) :
    completionEquivL1 tag E μ 𝕜 (x * y) =
      mulL1 (completionEquivL1 tag E μ 𝕜 x) (completionEquivL1 tag E μ 𝕜 y) := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq ((completionEquivL1 tag E μ 𝕜).continuous.comp continuous_mul)
      (hmul_cont.comp ((completionEquivL1 tag E μ 𝕜).continuous.prodMap
        (completionEquivL1 tag E μ 𝕜).continuous))
  | ih f g =>
    simp only [← Completion.coe_mul', completionEquivL1_coe, hmul_toL1]

/-- Symmetric form of `completionEquivL1_mul`: `(completionEquivL1 tag E μ 𝕜).symm` sends
`mulL1 f g` to the product in `Completion (CompactlySupportedL1 tag E μ)`. -/
theorem completionEquivL1_symm_mul [ContinuousMul (CompactlySupportedL1 tag E μ)]
    [ContinuousMul (Completion (CompactlySupportedL1 tag E μ))]
    (mulL1 : Lp E 1 μ → Lp E 1 μ → Lp E 1 μ)
    (hmul_cont : Continuous (Function.uncurry mulL1))
    (hmul_toL1 : ∀ f g : CompactlySupportedL1 tag E μ,
      toL1 𝕜 (f * g) = mulL1 (toL1 𝕜 f) (toL1 𝕜 g))
    (f g : Lp E 1 μ) :
    (completionEquivL1 tag E μ 𝕜).symm (mulL1 f g) =
      (completionEquivL1 tag E μ 𝕜).symm f * (completionEquivL1 tag E μ 𝕜).symm g := by
  apply (completionEquivL1 tag E μ 𝕜).injective
  simp only [LinearIsometryEquiv.apply_symm_apply,
    completionEquivL1_mul mulL1 hmul_cont hmul_toL1]

/-- Associativity of `mulL1` transported from associativity on
`CompactlySupportedL1 tag E μ`. -/
theorem mulL1_assoc (mulL1 : Lp E 1 μ → Lp E 1 μ → Lp E 1 μ)
    (hmul_cont : Continuous (Function.uncurry mulL1))
    (hmul_toL1 : ∀ f g : CompactlySupportedL1 tag E μ,
      toL1 𝕜 (f * g) = mulL1 (toL1 𝕜 f) (toL1 𝕜 g))
    (hmul_assoc : ∀ f g h : CompactlySupportedL1 tag E μ, (f * g) * h = f * (g * h))
    (f g h : Lp E 1 μ) :
    mulL1 (mulL1 f g) h = mulL1 f (mulL1 g h) := by
  have h123 : ∀ x y z : Completion (CompactlySupportedL1 tag E μ),
      mulL1 (mulL1 (completionEquivL1 tag E μ 𝕜 x) (completionEquivL1 tag E μ 𝕜 y))
          (completionEquivL1 tag E μ 𝕜 z) =
        mulL1 (completionEquivL1 tag E μ 𝕜 x)
          (mulL1 (completionEquivL1 tag E μ 𝕜 y) (completionEquivL1 tag E μ 𝕜 z)) := by
    intro x y z
    induction x, y, z using Completion.induction_on₃ with
    | hp =>
      refine isClosed_eq ?_ ?_
      · exact hmul_cont.comp
          ((hmul_cont.comp (((completionEquivL1 tag E μ 𝕜).continuous.comp continuous_fst).prodMk
            ((completionEquivL1 tag E μ 𝕜).continuous.comp
              (continuous_fst.comp continuous_snd)))).prodMk
            ((completionEquivL1 tag E μ 𝕜).continuous.comp
              (continuous_snd.comp continuous_snd)))
      · exact hmul_cont.comp
          (((completionEquivL1 tag E μ 𝕜).continuous.comp continuous_fst).prodMk
            (hmul_cont.comp
              (((completionEquivL1 tag E μ 𝕜).continuous.comp
                (continuous_fst.comp continuous_snd)).prodMk
                ((completionEquivL1 tag E μ 𝕜).continuous.comp
                  (continuous_snd.comp continuous_snd)))))
    | ih a b c =>
      simp only [completionEquivL1_coe, ← hmul_toL1, hmul_assoc]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    h123 ((completionEquivL1 tag E μ 𝕜).symm f) ((completionEquivL1 tag E μ 𝕜).symm g)
      ((completionEquivL1 tag E μ 𝕜).symm h)

end Mul

section Star

variable (tag E μ)
variable {𝕜 : Type*} [NormedCommRing 𝕜] [StarRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [StarAddMonoid (CompactlySupportedL1 tag E μ)]
  [NormedStarGroup (CompactlySupportedL1 tag E μ)]
  [StarModule 𝕜 (CompactlySupportedL1 tag E μ)]

/-- Transport the isometric `star` operation on `Completion (CompactlySupportedL1 tag E μ)`
across `completionEquivL1` to a conjugate-linear isometric equivalence on `Lp E 1 μ`. -/
def starL1 (𝕜 : Type*) [NormedCommRing 𝕜] [StarRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [StarModule 𝕜 (CompactlySupportedL1 tag E μ)] : Lp E 1 μ ≃ₗᵢ⋆[𝕜] Lp E 1 μ :=
  ((completionEquivL1 tag E μ 𝕜).symm.trans (starₗᵢ 𝕜)).trans (completionEquivL1 tag E μ 𝕜)

variable {tag E μ}

/-- `completionEquivL1` intertwines `star` on `Completion (CompactlySupportedL1 tag E μ)` with
`starL1` on `Lp E 1 μ`. -/
theorem completionEquivL1_starL1 (x : Completion (CompactlySupportedL1 tag E μ)) :
    completionEquivL1 tag E μ 𝕜 (star x) =
      starL1 tag E μ 𝕜 (completionEquivL1 tag E μ 𝕜 x) := by
  simp only [starL1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    starₗᵢ_apply]

/-- `(completionEquivL1 tag E μ 𝕜).symm` sends `starL1` on `Lp E 1 μ` to `star` on
`Completion (CompactlySupportedL1 tag E μ)`. -/
theorem completionEquivL1_symm_starL1 (f : Lp E 1 μ) :
    (completionEquivL1 tag E μ 𝕜).symm (starL1 tag E μ 𝕜 f) =
      star ((completionEquivL1 tag E μ 𝕜).symm f) := by
  simp only [starL1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    starₗᵢ_apply]

/-- `toL1 𝕜` intertwines `star` on `CompactlySupportedL1 tag E μ` with `starL1` on `Lp E 1 μ`. -/
theorem toL1_starL1 (f : CompactlySupportedL1 tag E μ) :
    toL1 𝕜 (star f) = starL1 tag E μ 𝕜 (toL1 𝕜 f) := by
  rw [← completionEquivL1_coe (tag := tag) (E := E) (μ := μ) 𝕜 (star f), Completion.coe_star,
    completionEquivL1_starL1]
  simp only [completionEquivL1_coe]

/-- `starL1` is involutive on `Lp E 1 μ`. -/
theorem starL1_starL1 (f : Lp E 1 μ) :
    starL1 tag E μ 𝕜 (starL1 tag E μ 𝕜 f) = f := by
  simp only [starL1, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    starₗᵢ_apply, star_star, LinearIsometryEquiv.apply_symm_apply]

/-- `starL1` is its own inverse as a conjugate-linear isometric equivalence. -/
theorem starL1_symm :
    (starL1 tag E μ 𝕜).symm = starL1 tag E μ 𝕜 :=
  LinearIsometryEquiv.ext fun f =>
    (LinearIsometryEquiv.symm_apply_eq _).2 (starL1_starL1 f).symm

/-- If `mulL1` agrees with multiplication in `CompactlySupportedL1 tag E μ` along `toL1 𝕜`,
and `star` reverses multiplication on `CompactlySupportedL1 tag E μ`, then `starL1` reverses
`mulL1`. -/
theorem starL1_mul [Mul (CompactlySupportedL1 tag E μ)]
    (mulL1 : Lp E 1 μ → Lp E 1 μ → Lp E 1 μ)
    (hmul_cont : Continuous (Function.uncurry mulL1))
    (hmul_toL1 : ∀ f g : CompactlySupportedL1 tag E μ,
      toL1 𝕜 (f * g) = mulL1 (toL1 𝕜 f) (toL1 𝕜 g))
    (hstar_mul : ∀ f g : CompactlySupportedL1 tag E μ, star (f * g) = star g * star f)
    (f g : Lp E 1 μ) :
    starL1 tag E μ 𝕜 (mulL1 f g) =
      mulL1 (starL1 tag E μ 𝕜 g) (starL1 tag E μ 𝕜 f) := by
  have hmul_star : ∀ x y : Completion (CompactlySupportedL1 tag E μ),
      starL1 tag E μ 𝕜 (mulL1 (completionEquivL1 tag E μ 𝕜 x) (completionEquivL1 tag E μ 𝕜 y)) =
        mulL1 (starL1 tag E μ 𝕜 (completionEquivL1 tag E μ 𝕜 y))
          (starL1 tag E μ 𝕜 (completionEquivL1 tag E μ 𝕜 x)) := by
    intro x y
    induction x, y using Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq
        ((starL1 tag E μ 𝕜).continuous.comp
          (hmul_cont.comp ((completionEquivL1 tag E μ 𝕜).continuous.prodMap
            (completionEquivL1 tag E μ 𝕜).continuous)))
        (hmul_cont.comp
          ((((starL1 tag E μ 𝕜).continuous.comp (completionEquivL1 tag E μ 𝕜).continuous).prodMap
            ((starL1 tag E μ 𝕜).continuous.comp (completionEquivL1 tag E μ 𝕜).continuous)).comp
            continuous_swap))
    | ih a b =>
      simp only [completionEquivL1_coe, ← hmul_toL1, ← toL1_starL1, hstar_mul]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    hmul_star ((completionEquivL1 tag E μ 𝕜).symm f) ((completionEquivL1 tag E μ 𝕜).symm g)

end Star

end Complete

end CompletionEquiv

end TauCeti.CompactlySupportedL1
