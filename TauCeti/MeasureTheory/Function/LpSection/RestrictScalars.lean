/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Dense

/-!
# `Lᵖ` sections of a complex vector bundle as a real space

Let `E → B` be a complex vector bundle, regarded also as a real vector bundle. A section is
a.e.-strongly measurable for the complex structure exactly when it is for the real one
(`TauCeti.aestronglyMeasurableSection_real_iff`): the coordinates of a section in a trivialization
are the same map for both structures. So the complex space `Lᵖ(E, μ)` and the real space
`Lᵖ(E, μ)` of the underlying real bundle have the same elements, and the identity of
representatives is a real-linear isometric equivalence between them
(`TauCeti.LpSection.complexToReal`).

For `p = 2` and Hermitian fibres, give the underlying real bundle the real parts of the Hermitian
inner products (`InnerProductSpace.rclikeToReal`). The real `L²` inner product is then the real part
of the complex one (`TauCeti.LpSection.inner_complexToReal`). This is how operators on a Hermitian
bundle defined over the reals, such as the operators of real quadratic forms on its sections, are
compared with complex-linear operators on the same sections.

## Main definitions

* `TauCeti.LpSection.complexToReal`: the real-linear isometric equivalence between the complex and
  the real `Lᵖ` spaces of sections of a complex vector bundle.

## Main results

* `TauCeti.LpSection.coeFn_complexToReal`, `TauCeti.LpSection.coeFn_complexToReal_symm`,
  `TauCeti.LpSection.complexToReal_mk`, `TauCeti.LpSection.complexToReal_symm_mk`,
  `TauCeti.LpSection.complexToReal_ofCompactlySupported`: the equivalence does not change
  representatives, and so identifies the complex and the real classes of a compactly supported
  smooth section.
* `TauCeti.LpSection.inner_complexToReal`: `⟪f, g⟫_ℝ = re ⟪f, g⟫_ℂ` in `L²`.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped InnerProductSpace ENNReal ContDiff

namespace TauCeti

variable {B F : Type*} [TopologicalSpace B] [MeasurableSpace B] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)] {μ : Measure B}

section Normed

variable [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [VectorBundle ℂ F E]

/-- A section of a complex vector bundle is a.e.-strongly measurable for the underlying real
bundle exactly when it is for the complex bundle: in a trivialization, its coordinates are the same
map for both structures. -/
theorem aestronglyMeasurableSection_real_iff {s : ∀ x, E x} :
    AEStronglyMeasurableSection ℝ F μ s ↔ AEStronglyMeasurableSection ℂ F μ s := by
  have h (e : Trivialization F (π F E)) [MemTrivializationAtlas e] (x : B) :
      e.continuousLinearMapAt ℝ x (s x) = e.continuousLinearMapAt ℂ x (s x) := by
    simp only [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt]
  refine ⟨fun hs ↦ .mk fun e _ ↦ ?_, fun hs ↦ .mk fun e _ ↦ ?_⟩
  · simpa only [h] using hs.aestronglyMeasurable_continuousLinearMapAt e
  · simpa only [h] using hs.aestronglyMeasurable_continuousLinearMapAt e

namespace LpSection

variable [OpensMeasurableSpace B] [SecondCountableTopology B] [ContinuousFiberNorm F E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The complex space `Lᵖ(E, μ)` of a complex vector bundle and the real space `Lᵖ(E, μ)` of its
underlying real bundle have the same elements: the identity of representatives is a real-linear
isometric equivalence between them. -/
def complexToReal : LpSection ℂ F E p μ ≃ₗᵢ[ℝ] LpSection ℝ F E p μ where
  toFun f := mk (f : ∀ x, E x) (aestronglyMeasurableSection_real_iff.2
    f.aestronglyMeasurableSection) f.memLp_norm
  invFun f := mk (f : ∀ x, E x) (aestronglyMeasurableSection_real_iff.1
    f.aestronglyMeasurableSection) f.memLp_norm
  left_inv f := ext _ _ <| by
    filter_upwards [coeFn_mk (𝕜 := ℂ) (p := p) (aestronglyMeasurableSection_real_iff.1
      (mk (f : ∀ x, E x) (aestronglyMeasurableSection_real_iff.2 f.aestronglyMeasurableSection)
        f.memLp_norm : LpSection ℝ F E p μ).aestronglyMeasurableSection) (memLp_norm _),
      coeFn_mk (𝕜 := ℝ) (p := p) (aestronglyMeasurableSection_real_iff.2
        f.aestronglyMeasurableSection) f.memLp_norm] with x h₁ h₂
    rw [h₁, h₂]
  right_inv f := ext _ _ <| by
    filter_upwards [coeFn_mk (𝕜 := ℝ) (p := p) (aestronglyMeasurableSection_real_iff.2
      (mk (f : ∀ x, E x) (aestronglyMeasurableSection_real_iff.1 f.aestronglyMeasurableSection)
        f.memLp_norm : LpSection ℂ F E p μ).aestronglyMeasurableSection) (memLp_norm _),
      coeFn_mk (𝕜 := ℂ) (p := p) (aestronglyMeasurableSection_real_iff.1
        f.aestronglyMeasurableSection) f.memLp_norm] with x h₁ h₂
    rw [h₁, h₂]
  map_add' f g := ext _ _ <| by
    filter_upwards [coeFn_mk (𝕜 := ℝ) (p := p) (aestronglyMeasurableSection_real_iff.2
        (f + g).aestronglyMeasurableSection) (f + g).memLp_norm,
      coeFn_add (mk (f : ∀ x, E x) (aestronglyMeasurableSection_real_iff.2
          f.aestronglyMeasurableSection) f.memLp_norm : LpSection ℝ F E p μ)
        (mk (g : ∀ x, E x) (aestronglyMeasurableSection_real_iff.2
          g.aestronglyMeasurableSection) g.memLp_norm),
      coeFn_mk (𝕜 := ℝ) (p := p) (aestronglyMeasurableSection_real_iff.2
        f.aestronglyMeasurableSection) f.memLp_norm,
      coeFn_mk (𝕜 := ℝ) (p := p) (aestronglyMeasurableSection_real_iff.2
        g.aestronglyMeasurableSection) g.memLp_norm, coeFn_add f g] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₃, h₄, h₅]
  map_smul' c f := ext _ _ <| by
    filter_upwards [coeFn_mk (𝕜 := ℝ) (p := p) (aestronglyMeasurableSection_real_iff.2
        (c • f).aestronglyMeasurableSection) (c • f).memLp_norm,
      coeFn_smul (mk (f : ∀ x, E x) (aestronglyMeasurableSection_real_iff.2
          f.aestronglyMeasurableSection) f.memLp_norm : LpSection ℝ F E p μ) c,
      coeFn_mk (𝕜 := ℝ) (p := p) (aestronglyMeasurableSection_real_iff.2
        f.aestronglyMeasurableSection) f.memLp_norm, coeFn_smul f (c : ℂ)] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₂, h₃, RCLike.real_smul_eq_coe_smul (K := ℂ) c f]
    exact h₄.trans (RCLike.real_smul_eq_coe_smul (K := ℂ) c (f x)).symm
  norm_map' f := by
    rw [norm_def, norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((coeFn_mk (𝕜 := ℝ) (p := p)
      (aestronglyMeasurableSection_real_iff.2 f.aestronglyMeasurableSection) f.memLp_norm).mono
        fun x hx ↦ congrArg norm hx))

/-- The real `Lᵖ` section `complexToReal f` is represented by the representative of `f`. -/
theorem coeFn_complexToReal (f : LpSection ℂ F E p μ) :
    ∀ᵐ x ∂μ, complexToReal f x = f x :=
  coeFn_mk _ _

/-- The complex `Lᵖ` section `complexToReal.symm f` is represented by the representative of `f`. -/
theorem coeFn_complexToReal_symm (f : LpSection ℝ F E p μ) :
    ∀ᵐ x ∂μ, complexToReal.symm f x = f x :=
  coeFn_mk _ _

/-- `complexToReal` sends the complex class `mk s` to the real class `mk s`. -/
@[simp]
theorem complexToReal_mk {s : ∀ x, E x} (hs : AEStronglyMeasurableSection ℂ F μ s)
    (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    complexToReal (mk s hs hsp) = mk s (aestronglyMeasurableSection_real_iff.2 hs) hsp :=
  ext _ _ <| by
    filter_upwards [coeFn_complexToReal (mk s hs hsp), coeFn_mk (𝕜 := ℂ) (p := p) hs hsp,
      coeFn_mk (𝕜 := ℝ) (p := p) (aestronglyMeasurableSection_real_iff.2 hs) hsp]
      with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]

/-- `complexToReal.symm` sends the real class `mk s` to the complex class `mk s`. -/
@[simp]
theorem complexToReal_symm_mk {s : ∀ x, E x} (hs : AEStronglyMeasurableSection ℝ F μ s)
    (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    complexToReal.symm (mk s hs hsp) = mk s (aestronglyMeasurableSection_real_iff.1 hs) hsp := by
  rw [LinearIsometryEquiv.symm_apply_eq, complexToReal_mk]

/-- The real class of a compactly supported `C^n` section is the image of its complex class. -/
@[simp]
theorem complexToReal_ofCompactlySupported {EB HB : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
    [IsFiniteMeasureOnCompacts μ] {n : ℕ∞ω} (s : ContMDiffSection.compactlySupported I F n E) :
    complexToReal (ofCompactlySupported ℂ I p μ s) = ofCompactlySupported ℝ I p μ s := by
  rw [ofCompactlySupported_apply, complexToReal_mk, ofCompactlySupported_apply]

end LpSection

end Normed

section Inner

variable [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [VectorBundle ℂ F E] [OpensMeasurableSpace B] [SecondCountableTopology B]
  [ContinuousFiberNorm F E]

namespace LpSection

/-- **The real `L²` inner product is the real part of the complex one.** For the real parts of the
Hermitian inner products on the fibres, `⟪f, g⟫_ℝ = re ⟪f, g⟫_ℂ` in `L²(E, μ)`. -/
theorem inner_complexToReal (f g : LpSection ℂ F E 2 μ) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    ⟪complexToReal f, complexToReal g⟫_ℝ = RCLike.re ⟪f, g⟫_ℂ := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  rw [inner_def, inner_def, ← integral_re (integrable_inner f g)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_complexToReal f, coeFn_complexToReal g] with x hf hg
  rw [hf, hg]
  rfl

end LpSection

end Inner

end TauCeti
