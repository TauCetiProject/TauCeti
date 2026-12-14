/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Complexification
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.ToLp
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Complex interpolation of real Lebesgue spaces

Calderón's complex method interpolates a couple of real Banach spaces through complex endpoints
`Y₀ ⊇ X₀`, `Y₁ ⊇ X₁`: the interpolation space is the closure of `X₀ ∩ X₁` in `[Y₀, Y₁]_θ`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.realInterClosure`). For the real Lebesgue couple
`(L^{p₀}(μ; ℝ), L^{p₁}(μ; ℝ))` the natural complex endpoints are the complex Lebesgue spaces
`L^{pⱼ}(μ; ℂ)` with their usual norms, a real function being viewed as a complex one. The
resulting real subspace of `[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ` is
`TauCeti.CompatibleCouple.realLebesgueComplexMethod μ p₀ p₁ θ`.

On a σ-finite measure space, for `1 ≤ p₀, p₁ ≤ ∞`, `0 < θ < 1` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, this space is the real Lebesgue space `L^p(μ; ℝ)` with equal
norms. Under Calderón's identification `[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ ≃ L^p(μ; ℂ)`
(`TauCeti.CompatibleCouple.lebesgueComplexMethodEquiv`), its elements are exactly the
almost everywhere real-valued functions
(`TauCeti.CompatibleCouple.mem_realLebesgueComplexMethod_iff`). The isometry
`TauCeti.CompatibleCouple.realLebesgueComplexMethodEquiv` takes such an element to its real
part, and it restricts on `L^{p₀}(μ; ℝ) ∩ L^{p₁}(μ; ℝ)` to the identity on functions.

The real-valued elements form a closed subspace, because the real functions form a complete
subspace of `L^p(μ; ℂ)`. It contains the image of the real intersection, and conversely the real
intersection is dense in `L^p(μ; ℝ)`: for `p < ∞` it contains the simple functions of `L^p`, and
for `p = ∞`, that is `p₀ = p₁ = ∞`, it is all of `L^∞(μ; ℝ)`.

## Main declarations

* `TauCeti.CompatibleCouple.realLebesgueComplexMethod`: the complex interpolation space of the
  real Lebesgue couple, inside the complex interpolation space of the complex Lebesgue couple.
* `TauCeti.CompatibleCouple.mem_realLebesgueComplexMethod_iff`: its elements are the real-valued
  functions.
* `TauCeti.CompatibleCouple.realLebesgueComplexMethodEquiv`: its isometric identification with
  `L^p(μ; ℝ)`.

## References

* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Appendix C.2 (complex interpolation of real Banach couples).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

section Inclusion

/-- The inclusion `L^p(μ; ℝ) → L^p(μ; ℂ)` that views a real function as a complex one, as a
continuous real-linear isometry (`norm_lpOfRealCLM`). The real structure on `L^p(μ; ℂ)` is that of
the complex normed space regarded as a real one (`NormedSpace.complexToReal`), under which
`ComplexMethodSpace.realInterClosure` forms complex interpolation spaces of real couples. Instance
search finds instead the structure of `L^p` of the real normed space `ℂ`, which is equal to it but
not reducibly so; the type names the structure so that lemmas about `realInterClosure` apply to
this map by rewriting. -/
def lpOfRealCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    letI : Module ℝ (Lp ℂ p μ) := NormedSpace.complexToReal.toModule
    Lp ℝ p μ →L[ℝ] Lp ℂ p μ :=
  Complex.ofRealCLM.compLpL p μ

theorem lpOfRealCLM_apply [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    lpOfRealCLM p μ f = Complex.ofRealCLM.compLp f :=
  (rfl)

theorem coeFn_lpOfRealCLM [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    ⇑(lpOfRealCLM p μ f) =ᵐ[μ] fun s ↦ (f s : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

@[simp]
theorem norm_lpOfRealCLM [Fact (1 ≤ p)] (f : Lp ℝ p μ) : ‖lpOfRealCLM p μ f‖ = ‖f‖ := by
  rw [lpOfRealCLM_apply]
  exact ContinuousLinearMap.norm_compLp_of_isometry (L := Complex.ofRealCLM)
    Complex.isometry_ofReal f

end Inclusion

/-- The inclusions `L^{p₀}(μ; ℝ) → L^{p₀}(μ; ℂ)` and `L^{p₁}(μ; ℝ) → L^{p₁}(μ; ℂ)` agree on
`L^{p₀}(μ; ℝ) ∩ L^{p₁}(μ; ℝ)`. -/
theorem lebesgue_embed₀_lpOfRealCLM_interFst (x : (lebesgue ℝ ℝ μ p₀ p₁).inter) :
    (lebesgue ℂ ℂ μ p₀ p₁).embed₀ (lpOfRealCLM p₀ μ ((lebesgue ℝ ℝ μ p₀ p₁).interFst x)) =
      (lebesgue ℂ ℂ μ p₀ p₁).embed₁ (lpOfRealCLM p₁ μ ((lebesgue ℝ ℝ μ p₀ p₁).interSnd x)) := by
  rw [lebesgue_embed₀, lebesgue_embed₁, L1AddLinfty.ofLp_eq_ofLp_iff]
  filter_upwards [coeFn_lpOfRealCLM ((lebesgue ℝ ℝ μ p₀ p₁).interFst x),
    coeFn_lpOfRealCLM ((lebesgue ℝ ℝ μ p₀ p₁).interSnd x),
    mem_lebesgue_inter_iff.1 x.property] with s h₀ h₁ hx
  rw [h₀, h₁, interFst_apply, interSnd_apply, hx]

variable (μ p₀ p₁) in
/-- The complex interpolation space `[L^{p₀}(μ; ℝ), L^{p₁}(μ; ℝ)]_θ` of the real Lebesgue couple:
the closure of `L^{p₀}(μ; ℝ) ∩ L^{p₁}(μ; ℝ)` in the complex interpolation space
`[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ` of the complex Lebesgue couple, with the inherited norm. -/
abbrev realLebesgueComplexMethod (θ : ℝ) :
    Submodule ℝ ((lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ) :=
  ComplexMethodSpace.realInterClosure θ (lpOfRealCLM p₀ μ) (lpOfRealCLM p₁ μ)
    lebesgue_embed₀_lpOfRealCLM_interFst

variable [SigmaFinite μ] [Fact (1 ≤ p)] {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)

/-- A real function of `L^p(μ; ℝ)`, as an element of `[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ` through
Calderón's identification. -/
private def lpToComplexMethod :
    Lp ℝ p μ →ₗᵢ[ℝ] (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ :=
  -- the real structure of `L^p(μ; ℂ)` in which `lpOfRealCLM` is real-linear
  letI : Module ℝ (Lp ℂ p μ) := NormedSpace.complexToReal.toModule
  { toLinearMap := ((lebesgueComplexMethodEquiv hθ hp).symm.toLinearEquiv.toLinearMap
      |>.restrictScalars ℝ).comp (lpOfRealCLM p μ).toLinearMap
    norm_map' f := by simp }

private theorem lebesgueComplexMethodEquiv_lpToComplexMethod (f : Lp ℝ p μ) :
    lebesgueComplexMethodEquiv hθ hp (lpToComplexMethod hθ hp f) = lpOfRealCLM p μ f := by
  simp [lpToComplexMethod]

/-- The elements of `[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ` that are real functions are those of
`L^p(μ; ℝ)`. -/
private theorem mem_range_lpToComplexMethod_iff
    {u : (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ} :
    u ∈ LinearMap.range (lpToComplexMethod hθ hp).toLinearMap ↔
      ∀ᵐ s ∂μ, (lebesgueComplexMethodEquiv hθ hp u s).im = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [LinearIsometry.coe_toLinearMap, lebesgueComplexMethodEquiv_lpToComplexMethod]
    filter_upwards [coeFn_lpOfRealCLM f] with s hs
    rw [hs, Complex.ofReal_im]
  · intro hu
    refine ⟨Complex.reCLM.compLp (lebesgueComplexMethodEquiv hθ hp u), ?_⟩
    rw [LinearIsometry.coe_toLinearMap, ← (lebesgueComplexMethodEquiv hθ hp).injective.eq_iff,
      lebesgueComplexMethodEquiv_lpToComplexMethod]
    refine Lp.ext ?_
    filter_upwards [coeFn_lpOfRealCLM (Complex.reCLM.compLp (lebesgueComplexMethodEquiv hθ hp u)),
      Complex.reCLM.coeFn_compLp (lebesgueComplexMethodEquiv hθ hp u), hu] with s h₁ h₂ hs
    rw [h₁, h₂, Complex.reCLM_apply]
    exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, hs])

/-- Under Calderón's identification, an element of the real intersection is the same function,
viewed as a complex one. -/
private theorem coeFn_lebesgueComplexMethodEquiv_ofInter (x : (lebesgue ℝ ℝ μ p₀ p₁).inter) :
    ⇑(lebesgueComplexMethodEquiv hθ hp (ComplexMethodSpace.ofInter θ
        (interOfReal _ _ lebesgue_embed₀_lpOfRealCLM_interFst x))) =ᵐ[μ]
      fun s ↦ (((lebesgue ℝ ℝ μ p₀ p₁).interFst x s : ℝ) : ℂ) := by
  have h : (L1AddLinfty.ofLp (lebesgueComplexMethodEquiv hθ hp (ComplexMethodSpace.ofInter θ
        (interOfReal _ _ lebesgue_embed₀_lpOfRealCLM_interFst x))) : L1AddLinfty ℂ ℂ μ) =
      L1AddLinfty.ofLp (lpOfRealCLM p₀ μ ((lebesgue ℝ ℝ μ p₀ p₁).interFst x)) := by
    rw [lebesgueComplexMethodEquiv_apply, ComplexMethodSpace.ofLp_lebesgueToLp,
      ComplexMethodSpace.toSum_ofInter (Ioo_subset_Icc_self hθ), sumSpaceEmbed_fstToSum,
      interFst_interOfReal, lebesgue_embed₀]
  exact (L1AddLinfty.ofLp_eq_ofLp_iff.1 h).trans (coeFn_lpOfRealCLM _)

/-- A real function that agrees with an element of the real intersection is that element. -/
private theorem lpToComplexMethod_eq_ofInter {f : Lp ℝ p μ} {x : (lebesgue ℝ ℝ μ p₀ p₁).inter}
    (hfx : ⇑f =ᵐ[μ] (lebesgue ℝ ℝ μ p₀ p₁).interFst x) :
    lpToComplexMethod hθ hp f = ComplexMethodSpace.ofInter θ
      (interOfReal _ _ lebesgue_embed₀_lpOfRealCLM_interFst x) := by
  rw [← (lebesgueComplexMethodEquiv hθ hp).injective.eq_iff,
    lebesgueComplexMethodEquiv_lpToComplexMethod]
  refine Lp.ext ?_
  filter_upwards [coeFn_lpOfRealCLM f, coeFn_lebesgueComplexMethodEquiv_ofInter hθ hp x, hfx]
    with s h₁ h₂ hs
  rw [h₁, h₂, hs]

omit [SigmaFinite μ] in
include hθ hp in
/-- The real functions of `L^p(μ; ℝ)` that lie in `L^{p₀}(μ; ℝ) ∩ L^{p₁}(μ; ℝ)` are dense in
`L^p(μ; ℝ)`: for `p < ∞` they contain the simple functions, and for `p = ∞` they are everything,
since then `p₀ = p₁ = ∞`. -/
private theorem dense_setOf_ae_eq_interFst :
    Dense {f : Lp ℝ p μ | ∃ x : (lebesgue ℝ ℝ μ p₀ p₁).inter,
      ⇑f =ᵐ[μ] (lebesgue ℝ ℝ μ p₀ p₁).interFst x} := by
  by_cases hp_top : p = ∞
  · obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hp).1 hp_top
    subst hp_top
    refine dense_univ.mono fun f _ ↦ ⟨⟨(f, f), mem_lebesgue_inter_iff.2 .rfl⟩, ?_⟩
    rw [interFst_apply]
  refine (Lp.simpleFunc.denseRange hp_top).mono ?_
  rintro _ ⟨g, rfl⟩
  have h₀ := Lp.simpleFunc.memLp_of_ne_top hp_top p₀ g
  have h₁ := Lp.simpleFunc.memLp_of_ne_top hp_top p₁ g
  refine ⟨⟨(h₀.toLp _, h₁.toLp _),
    mem_lebesgue_inter_iff.2 (h₀.coeFn_toLp.trans h₁.coeFn_toLp.symm)⟩, ?_⟩
  rw [interFst_apply]
  exact h₀.coeFn_toLp.symm

/-- The complex interpolation space of the real Lebesgue couple consists of the real functions of
`L^p(μ; ℝ)`: it is closed and contains the real intersection, which is dense in `L^p(μ; ℝ)`. -/
private theorem realLebesgueComplexMethod_eq_range :
    realLebesgueComplexMethod μ p₀ p₁ θ =
      LinearMap.range (lpToComplexMethod hθ hp).toLinearMap := by
  refine le_antisymm ((ComplexMethodSpace.realInterClosure_le_iff θ _ _ _ ?_).2 fun x ↦ ?_) ?_
  · exact (lpToComplexMethod hθ hp).isometry.isClosedEmbedding.isClosed_range
  · refine (mem_range_lpToComplexMethod_iff hθ hp).2 ?_
    filter_upwards [coeFn_lebesgueComplexMethodEquiv_ofInter hθ hp x] with s hs
    rw [hs, Complex.ofReal_im]
  · rintro _ ⟨f, rfl⟩
    refine (ComplexMethodSpace.isClosed_realInterClosure θ _ _ _).closure_subset
      (map_mem_closure (lpToComplexMethod hθ hp).continuous (dense_setOf_ae_eq_interFst hθ hp f)
        fun g ⟨x, hgx⟩ ↦ ?_)
    rw [SetLike.mem_coe, LinearIsometry.coe_toLinearMap, lpToComplexMethod_eq_ofInter hθ hp hgx]
    exact ComplexMethodSpace.ofInter_interOfReal_mem_realInterClosure θ _ _ _ x

include hθ hp in
/-- **Complex interpolation of real Lebesgue spaces.** On a σ-finite measure space, for
`1 ≤ p₀, p₁ ≤ ∞`, `0 < θ < 1` and `1 / p = (1 - θ) / p₀ + θ / p₁`, the complex interpolation
space `[L^{p₀}(μ; ℝ), L^{p₁}(μ; ℝ)]_θ`, taken inside `[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ`, is
`L^p(μ; ℝ)` with equal norms. An element is sent to the real function that Calderón's
identification `lebesgueComplexMethodEquiv` gives (`lpOfRealCLM_realLebesgueComplexMethodEquiv`). -/
def realLebesgueComplexMethodEquiv : realLebesgueComplexMethod μ p₀ p₁ θ ≃ₗᵢ[ℝ] Lp ℝ p μ :=
  (LinearIsometryEquiv.ofEq _ _ (realLebesgueComplexMethod_eq_range hθ hp)).trans
    (lpToComplexMethod hθ hp).equivRange.symm

private theorem lpToComplexMethod_realLebesgueComplexMethodEquiv
    (u : realLebesgueComplexMethod μ p₀ p₁ θ) :
    lpToComplexMethod hθ hp (realLebesgueComplexMethodEquiv hθ hp u) = u := by
  rw [realLebesgueComplexMethodEquiv, LinearIsometryEquiv.trans_apply,
    ← LinearIsometry.equivRange_apply_coe, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.coe_ofEq_apply]

/-- The identification of `[L^{p₀}(μ; ℝ), L^{p₁}(μ; ℝ)]_θ` with `L^p(μ; ℝ)` agrees with Calderón's
identification of `[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ` with `L^p(μ; ℂ)`: the real function an element
is sent to, viewed as a complex one, is the function Calderón's identification gives. -/
@[simp]
theorem lpOfRealCLM_realLebesgueComplexMethodEquiv (u : realLebesgueComplexMethod μ p₀ p₁ θ) :
    lpOfRealCLM p μ (realLebesgueComplexMethodEquiv hθ hp u) =
      lebesgueComplexMethodEquiv hθ hp u := by
  rw [← lebesgueComplexMethodEquiv_lpToComplexMethod hθ hp,
    lpToComplexMethod_realLebesgueComplexMethodEquiv]

/-- The inverse of `realLebesgueComplexMethodEquiv` views a real function as a complex one and
applies the inverse of Calderón's identification. -/
@[simp]
theorem coe_realLebesgueComplexMethodEquiv_symm_apply (f : Lp ℝ p μ) :
    ((realLebesgueComplexMethodEquiv hθ hp).symm f :
        (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ) =
      (lebesgueComplexMethodEquiv hθ hp).symm (lpOfRealCLM p μ f) := by
  rw [LinearIsometryEquiv.eq_symm_apply, ← lpOfRealCLM_realLebesgueComplexMethodEquiv,
    LinearIsometryEquiv.apply_symm_apply]

/-- **Elements of the complex interpolation space of the real Lebesgue couple.** An element of
`[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ` lies in `[L^{p₀}(μ; ℝ), L^{p₁}(μ; ℝ)]_θ` exactly when the
function of `L^p(μ; ℂ)` that Calderón's identification gives is almost everywhere real. -/
theorem mem_realLebesgueComplexMethod_iff {u : (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ} :
    u ∈ realLebesgueComplexMethod μ p₀ p₁ θ ↔
      ∀ᵐ s ∂μ, (lebesgueComplexMethodEquiv hθ hp u s).im = 0 := by
  rw [realLebesgueComplexMethod_eq_range hθ hp, mem_range_lpToComplexMethod_iff]

/-- On `L^{p₀}(μ; ℝ) ∩ L^{p₁}(μ; ℝ)`, the identification of `[L^{p₀}(μ; ℝ), L^{p₁}(μ; ℝ)]_θ` with
`L^p(μ; ℝ)` is the identity on functions. -/
theorem coeFn_realLebesgueComplexMethodEquiv_interToRealInterClosure
    (x : (lebesgue ℝ ℝ μ p₀ p₁).inter) :
    ⇑(realLebesgueComplexMethodEquiv hθ hp
        (ComplexMethodSpace.interToRealInterClosure θ _ _ _ x)) =ᵐ[μ]
      (lebesgue ℝ ℝ μ p₀ p₁).interFst x := by
  have h := coeFn_lebesgueComplexMethodEquiv_ofInter hθ hp x
  rw [← ComplexMethodSpace.coe_interToRealInterClosure θ _ _ lebesgue_embed₀_lpOfRealCLM_interFst,
    ← lpOfRealCLM_realLebesgueComplexMethodEquiv] at h
  filter_upwards [coeFn_lpOfRealCLM (realLebesgueComplexMethodEquiv hθ hp
    (ComplexMethodSpace.interToRealInterClosure θ _ _ _ x)), h] with s h₁ h₂
  exact_mod_cast h₁.symm.trans h₂

end TauCeti.CompatibleCouple
