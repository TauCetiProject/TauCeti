/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.ToLp
import TauCeti.MeasureTheory.Function.Lp.Complexify
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# The real part of complex interpolation of Lebesgue spaces

Let `μ` be σ-finite, `1 ≤ p₀, p₁ ≤ ∞`, `0 < θ < 1` and `1 / p = (1 - θ) / p₀ + θ / p₁` with
`p < ∞`. The complex interpolation space `[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ` is `Lᵖ(μ; ℂ)` with equal
norms (`TauCeti.CompatibleCouple.lebesgueComplexMethodEquiv`). This file identifies the real
`Lᵖ(μ; ℝ)` inside it, as the complex method assigns it to a real couple: take the real-valued
elements of the intersection `L^{p₀} ∩ L^{p₁}`, close them up in `[L^{p₀}, L^{p₁}]_θ`, and give the
closure the inherited norm.

* `TauCeti.CompatibleCouple.lebesgueRealInter μ p₀ p₁`: the real subspace of
  `L^{p₀}(μ; ℂ) ∩ L^{p₁}(μ; ℂ)` of the functions whose imaginary part vanishes almost everywhere.
* `TauCeti.CompatibleCouple.lebesgueRealSubmodule μ p₀ p₁ θ`: the closure of its image in
  `[L^{p₀}, L^{p₁}]_θ`, a closed real subspace (`coe_lebesgueRealSubmodule`).

The main results are:

* `TauCeti.CompatibleCouple.mem_lebesgueRealSubmodule_iff`: an element of `[L^{p₀}, L^{p₁}]_θ` lies
  in the closure exactly when the function of `Lᵖ` it is has almost everywhere vanishing
  imaginary part.
* `TauCeti.CompatibleCouple.image_lebesgueComplexMethodEquiv_lebesgueRealSubmodule`: the
  identification `[L^{p₀}, L^{p₁}]_θ ≃ Lᵖ(μ; ℂ)` maps the closure onto the real functions, the image
  of `Lᵖ(μ; ℝ)` under `Complex.ofRealCLM`.
* `TauCeti.CompatibleCouple.lebesgueRealComplexMethodEquiv`: the closure, with the norm of
  `[L^{p₀}, L^{p₁}]_θ`, is isometric to `Lᵖ(μ; ℝ)` by taking real parts.

The endpoint exponents may be infinite; only `p < ∞` is used.

## The argument

The identification sends the element of `[L^{p₀}, L^{p₁}]_θ` given by `v ∈ L^{p₀} ∩ L^{p₁}` to the
function `v` (`TauCeti.CompatibleCouple.ComplexMethodSpace.coeFn_lebesgueToLp_ofInter`). So
the real elements of the intersection go to real functions. These form the image of the complete
space `Lᵖ(μ; ℝ)` under an isometry, a closed set, which therefore contains the image of the
closure. Conversely, the real simple functions of `Lᵖ` lie in `L^{p₀} ∩ L^{p₁}` and are dense in
`Lᵖ(μ; ℝ)`, so every real function of `Lᵖ` is a limit of images of real elements of the
intersection.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §5.1 (Theorem 5.1.1).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] {θ : ℝ}

/-! ### The real elements of the intersection and their closure -/

section Real

variable (μ p₀ p₁) in
/-- The real elements of the intersection `L^{p₀}(μ; ℂ) ∩ L^{p₁}(μ; ℂ)` of the complex Lebesgue
couple: those whose class in `L^{p₀}(μ; ℂ)` comes from `L^{p₀}(μ; ℝ)` under `Complex.ofRealCLM`,
that is, the functions whose imaginary part vanishes almost everywhere
(`mem_lebesgueRealInter_iff`). They form a real subspace, the intersection of the real Lebesgue
couple. -/
def lebesgueRealInter : Submodule ℝ (lebesgue ℂ ℂ μ p₀ p₁).inter :=
  (LinearMap.range (Complex.ofRealCLM.compLpL p₀ μ : Lp ℝ p₀ μ →ₗ[ℝ] Lp ℂ p₀ μ)).comap
    ((lebesgue ℂ ℂ μ p₀ p₁).interFst.restrictScalars ℝ :
      (lebesgue ℂ ℂ μ p₀ p₁).inter →L[ℝ] Lp ℂ p₀ μ).toLinearMap

/-- An element of the intersection is real exactly when its imaginary part vanishes almost
everywhere. -/
@[simp]
theorem mem_lebesgueRealInter_iff {v : (lebesgue ℂ ℂ μ p₀ p₁).inter} :
    v ∈ lebesgueRealInter μ p₀ p₁ ↔ ∀ᵐ x ∂μ, ((lebesgue ℂ ℂ μ p₀ p₁).interFst v x).im = 0 := by
  rw [lebesgueRealInter, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_restrictScalars', LinearMap.mem_range,
    ← Lp.mem_range_ofRealCLM_compLp_iff]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.compLpL_apply, Set.mem_range]

variable (μ p₀ p₁ θ) in
/-- The closure in `[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ` of the real elements of the intersection
`L^{p₀} ∩ L^{p₁}`, a closed real subspace. With the inherited norm it is the complex interpolation
space of the real Lebesgue couple; for σ-finite `μ`, `0 < θ < 1` and `p < ∞` it is isometric to
`Lᵖ(μ; ℝ)` (`TauCeti.CompatibleCouple.lebesgueRealComplexMethodEquiv`). -/
def lebesgueRealSubmodule :
    Submodule ℝ ((lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ) :=
  ((lebesgueRealInter μ p₀ p₁).map
    ((ComplexMethodSpace.ofInter θ).restrictScalars ℝ :
      (lebesgue ℂ ℂ μ p₀ p₁).inter →L[ℝ] (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ).toLinearMap)
    |>.topologicalClosure

/-- The real subspace of `[L^{p₀}, L^{p₁}]_θ` is the closure of the image of the real elements of
the intersection. -/
theorem coe_lebesgueRealSubmodule :
    (lebesgueRealSubmodule μ p₀ p₁ θ : Set ((lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ)) =
      closure (ComplexMethodSpace.ofInter θ ''
        {v | ∀ᵐ x ∂μ, ((lebesgue ℂ ℂ μ p₀ p₁).interFst v x).im = 0}) := by
  rw [lebesgueRealSubmodule, Submodule.topologicalClosure_coe, Submodule.map_coe,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrictScalars']
  exact congrArg (closure <| ComplexMethodSpace.ofInter θ '' ·)
    (Set.ext fun _ => mem_lebesgueRealInter_iff)

/-- The real elements of the intersection lie in the real subspace of `[L^{p₀}, L^{p₁}]_θ`. -/
theorem ofInter_mem_lebesgueRealSubmodule {v : (lebesgue ℂ ℂ μ p₀ p₁).inter}
    (hv : v ∈ lebesgueRealInter μ p₀ p₁) :
    ComplexMethodSpace.ofInter θ v ∈ lebesgueRealSubmodule μ p₀ p₁ θ :=
  Submodule.le_topologicalClosure _ ⟨v, hv, rfl⟩

end Real

/-! ### Identification with `Lᵖ(μ; ℝ)` -/

section Identification

variable [SigmaFinite μ] [Fact (1 ≤ p)] (hθ : θ ∈ Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
include hθ hp hp_top

/-- A real function `g` of `Lᵖ` that also lies in `L^{p₀}` and in `L^{p₁}` comes from a real
element of the intersection: the identification `[L^{p₀}, L^{p₁}]_θ ≃ Lᵖ` sends it to `g`, read as
a complex function. -/
private theorem exists_ofInter_eq_ofRealCLM_compLp {g : Lp ℝ p μ} (hg₀ : MemLp g p₀ μ)
    (hg₁ : MemLp g p₁ μ) : ∃ v ∈ lebesgueRealInter μ p₀ p₁,
      ComplexMethodSpace.lebesgueToLp hθ hp hp_top (ComplexMethodSpace.ofInter θ v) =
        Complex.ofRealCLM.compLp g := by
  set f : Lp ℂ p₀ μ := (hg₀.ofReal (K := ℂ)).toLp _
  have hf : ⇑f =ᵐ[μ] fun x => ((g x : ℝ) : ℂ) := (hg₀.ofReal (K := ℂ)).coeFn_toLp
  obtain ⟨v, hv⟩ := (mem_range_lebesgue_interFst_iff (𝕜 := ℂ) (p₁ := p₁)).2
    ((hg₁.ofReal (K := ℂ)).ae_eq hf.symm)
  refine ⟨v, mem_lebesgueRealInter_iff.2 ?_, Lp.ext ?_⟩
  · filter_upwards [hf] with x hx
    rw [hv, hx, Complex.ofReal_im]
  · filter_upwards [ComplexMethodSpace.coeFn_lebesgueToLp_ofInter hθ hp hp_top v, hf,
      Complex.ofRealCLM.coeFn_compLp g] with x h₁ h₂ h₃
    rw [h₁, hv, h₂, h₃, Complex.ofRealCLM_apply]

/-- **The real subspace of `[L^{p₀}, L^{p₁}]_θ`.** On a σ-finite measure space, for `0 < θ < 1`
and `1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`, an element of the complex interpolation space
`[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ` lies in the closure of the real elements of the intersection
exactly when the function of `Lᵖ` it is has almost everywhere vanishing imaginary part. -/
theorem mem_lebesgueRealSubmodule_iff {u : (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ} :
    u ∈ lebesgueRealSubmodule μ p₀ p₁ θ ↔
      ∀ᵐ x ∂μ, (ComplexMethodSpace.lebesgueToLp hθ hp hp_top u x).im = 0 := by
  set e := lebesgueComplexMethodEquiv (E := ℂ) (μ := μ) hθ hp hp_top
  rw [← SetLike.mem_coe, coe_lebesgueRealSubmodule, ← Lp.mem_range_ofRealCLM_compLp_iff]
  constructor
  · -- The real functions form a closed set containing the images of the real elements.
    refine fun hu => closure_minimal (s := ComplexMethodSpace.ofInter θ '' _)
      (t := ComplexMethodSpace.lebesgueToLp hθ hp hp_top ⁻¹'
        range (Complex.ofRealCLM.compLp (p := p) (μ := μ))) ?_
      (((Complex.ofRealCLM.isometry_compLpL (p := p) (μ := μ) Complex.isometry_ofReal
        ).isClosedEmbedding.isClosed_range).preimage (ContinuousLinearMap.continuous _)) hu
    rintro _ ⟨v, hv, rfl⟩
    refine Lp.mem_range_ofRealCLM_compLp_iff.2 ?_
    filter_upwards [ComplexMethodSpace.coeFn_lebesgueToLp_ofInter hθ hp hp_top v, hv] with x h₁ h₂
    rw [h₁, h₂]
  · -- A real function of `Lᵖ` is a limit of real functions of `L^{p₀} ∩ L^{p₁}`.
    rintro ⟨g, hg⟩
    set ψ : Lp ℝ p μ → (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ :=
      fun w => e.symm (Complex.ofRealCLM.compLp w)
    have hψ : Continuous ψ := e.symm.continuous.comp
      (Complex.ofRealCLM.compLpL p μ).continuous
    have hdense : Dense {g : Lp ℝ p μ | MemLp g p₀ μ ∧ MemLp g p₁ μ} :=
      (Lp.simpleFunc.denseRange hp_top).mono <| range_subset_iff.2 fun s =>
        ⟨Lp.simpleFunc.memLp_of_ne_top (zero_lt_one.trans_le Fact.out).ne' hp_top p₀ s,
          Lp.simpleFunc.memLp_of_ne_top (zero_lt_one.trans_le Fact.out).ne' hp_top p₁ s⟩
    have hu : u = ψ g := by
      rw [← e.symm_apply_apply u, lebesgueComplexMethodEquiv_apply, ← hg]
    rw [hu]
    refine closure_mono ?_ (image_closure_subset_closure_image hψ
      (mem_image_of_mem ψ (hdense g)))
    rintro _ ⟨g', ⟨hg₀, hg₁⟩, rfl⟩
    obtain ⟨v, hv, hv'⟩ := exists_ofInter_eq_ofRealCLM_compLp hθ hp hp_top hg₀ hg₁
    refine ⟨v, mem_lebesgueRealInter_iff.1 hv, ?_⟩
    rw [← lebesgueComplexMethodEquiv_apply hθ hp hp_top] at hv'
    exact e.eq_symm_apply.2 hv'

/-- **The real part of `[L^{p₀}, L^{p₁}]_θ = Lᵖ`.** On a σ-finite measure space, for `0 < θ < 1`
and `1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`, the identification
`[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ ≃ Lᵖ(μ; ℂ)` maps the closure of the real elements of the
intersection onto the real functions of `Lᵖ`. -/
theorem image_lebesgueComplexMethodEquiv_lebesgueRealSubmodule :
    lebesgueComplexMethodEquiv hθ hp hp_top '' (lebesgueRealSubmodule μ p₀ p₁ θ : Set _) =
      range (Complex.ofRealCLM.compLp (p := p) (μ := μ)) := by
  ext f
  refine ⟨?_, fun hf => ⟨(lebesgueComplexMethodEquiv hθ hp hp_top).symm f,
    (mem_lebesgueRealSubmodule_iff hθ hp hp_top).2 ?_, by simp⟩⟩
  · rintro ⟨u, hu, rfl⟩
    rw [lebesgueComplexMethodEquiv_apply]
    exact Lp.mem_range_ofRealCLM_compLp_iff.2 ((mem_lebesgueRealSubmodule_iff hθ hp hp_top).1 hu)
  · rw [← lebesgueComplexMethodEquiv_apply hθ hp hp_top, LinearIsometryEquiv.apply_symm_apply]
    exact Lp.mem_range_ofRealCLM_compLp_iff.1 hf

/-- An element of the real subspace of `[L^{p₀}, L^{p₁}]_θ` is the real function of `Lᵖ` it
represents. -/
private theorem ofRealCLM_compLp_reCLM_compLp_lebesgueToLp
    {u : (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ} (hu : u ∈ lebesgueRealSubmodule μ p₀ p₁ θ) :
    Complex.ofRealCLM.compLp (Complex.reCLM.compLp (ComplexMethodSpace.lebesgueToLp hθ hp hp_top u))
      = ComplexMethodSpace.lebesgueToLp hθ hp hp_top u :=
  Lp.ofRealCLM_compLp_reCLM_compLp ((mem_lebesgueRealSubmodule_iff hθ hp hp_top).1 hu)

/-- Taking real parts, as a real linear isometry from the real subspace of `[L^{p₀}, L^{p₁}]_θ`
into `Lᵖ(μ; ℝ)`. -/
private def lebesgueRealToLp : lebesgueRealSubmodule μ p₀ p₁ θ →ₗᵢ[ℝ] Lp ℝ p μ where
  toFun u := Complex.reCLM.compLpL p μ (ComplexMethodSpace.lebesgueToLp hθ hp hp_top u)
  map_add' u w := by
    rw [Submodule.coe_add, map_add, map_add]
  map_smul' c u := by
    rw [Submodule.coe_smul, ContinuousLinearMap.map_smul_of_tower, map_smul, RingHom.id_apply]
  norm_map' u := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, ← Submodule.norm_coe,
      ← ContinuousLinearMap.norm_compLp_of_isometry (L := Complex.ofRealCLM)
        Complex.isometry_ofReal]
    refine (congrArg norm
      (ofRealCLM_compLp_reCLM_compLp_lebesgueToLp hθ hp hp_top u.property)).trans ?_
    rw [← lebesgueComplexMethodEquiv_apply hθ hp hp_top, LinearIsometryEquiv.norm_map]

private theorem lebesgueRealToLp_apply (u : lebesgueRealSubmodule μ p₀ p₁ θ) :
    lebesgueRealToLp hθ hp hp_top u =
      Complex.reCLM.compLp (ComplexMethodSpace.lebesgueToLp hθ hp hp_top u) :=
  (rfl)

private theorem lebesgueRealToLp_surjective :
    Function.Surjective (lebesgueRealToLp (μ := μ) (p₀ := p₀) (p₁ := p₁) hθ hp hp_top) := by
  intro g
  obtain ⟨u, hu, hug⟩ := (image_lebesgueComplexMethodEquiv_lebesgueRealSubmodule hθ hp hp_top).ge
    (mem_range_self (f := Complex.ofRealCLM.compLp (p := p) (μ := μ)) g)
  refine ⟨⟨u, hu⟩, ?_⟩
  rw [lebesgueRealToLp_apply, ← lebesgueComplexMethodEquiv_apply hθ hp hp_top, hug,
    Lp.reCLM_compLp_ofRealCLM_compLp]

/-- **Complex interpolation of real Lebesgue spaces.** On a σ-finite measure space, for
`1 ≤ p₀, p₁ ≤ ∞`, `0 < θ < 1` and `1 / p = (1 - θ) / p₀ + θ / p₁` with `p < ∞`, the closure in
`[L^{p₀}(μ; ℂ), L^{p₁}(μ; ℂ)]_θ` of the real elements of the intersection, with the inherited norm,
is isometric to `Lᵖ(μ; ℝ)`. The isometry takes the real part of the function of `Lᵖ` an element
represents (`lebesgueRealComplexMethodEquiv_apply`), and reading its value as a complex function
gives back that function (`ofRealCLM_compLp_lebesgueRealComplexMethodEquiv`). -/
def lebesgueRealComplexMethodEquiv : lebesgueRealSubmodule μ p₀ p₁ θ ≃ₗᵢ[ℝ] Lp ℝ p μ :=
  LinearIsometryEquiv.ofSurjective _ (lebesgueRealToLp_surjective hθ hp hp_top)

/-- The isometry `lebesgueRealComplexMethodEquiv` takes the real part of the function of `Lᵖ`
that an element represents. -/
theorem lebesgueRealComplexMethodEquiv_apply (u : lebesgueRealSubmodule μ p₀ p₁ θ) :
    lebesgueRealComplexMethodEquiv hθ hp hp_top u =
      Complex.reCLM.compLp (ComplexMethodSpace.lebesgueToLp hθ hp hp_top u) :=
  (rfl)

/-- The isometry `lebesgueRealComplexMethodEquiv` is compatible with the identification
`[L^{p₀}, L^{p₁}]_θ ≃ Lᵖ(μ; ℂ)`: reading its value as a complex function gives the function of `Lᵖ`
that the element represents. -/
@[simp]
theorem ofRealCLM_compLp_lebesgueRealComplexMethodEquiv (u : lebesgueRealSubmodule μ p₀ p₁ θ) :
    Complex.ofRealCLM.compLp (lebesgueRealComplexMethodEquiv hθ hp hp_top u) =
      ComplexMethodSpace.lebesgueToLp hθ hp hp_top u :=
  ofRealCLM_compLp_reCLM_compLp_lebesgueToLp hθ hp hp_top u.property

/-- The inverse of `lebesgueRealComplexMethodEquiv` sends a real function `g` of `Lᵖ` to the element
of `[L^{p₀}, L^{p₁}]_θ` given by `g`, read as a complex function. -/
@[simp]
theorem coe_lebesgueRealComplexMethodEquiv_symm_apply (g : Lp ℝ p μ) :
    ((lebesgueRealComplexMethodEquiv hθ hp hp_top).symm g :
        (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ) =
      lpToLebesgueComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top
        (Complex.ofRealCLM.compLp g) := by
  conv_rhs => rw [← (lebesgueRealComplexMethodEquiv hθ hp hp_top).apply_symm_apply g,
    ofRealCLM_compLp_lebesgueRealComplexMethodEquiv, lpToLebesgueComplexMethod_lebesgueToLp]

end Identification

end TauCeti.CompatibleCouple
