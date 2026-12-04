/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Darboux.Manifold
public import TauCeti.Geometry.Manifold.Distribution.Coorientation
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Orientation.Basis

/-!
# Contact Darboux charts respecting a coorientation

Let `ξ` be a smooth contact distribution on a manifold `M` modelled on a finite-dimensional
space. The contact Darboux theorem for contact structures
(`TauCeti.IsContactDistribution.exists_darbouxChart_of_isInteriorPoint`) gives, around every
interior point, a chart onto an open subset of `ℝⁿ × ℝⁿ × ℝ` carrying `ξ` onto the kernel of the
standard contact form `α_std = dz - Σᵢ pᵢ dqᵢ`. Such a chart pulls `α_std` back to a covector field
`φ^* α_std` annihilating `ξ`, and since `ξ` need not be cooriented nothing fixes its sign. This
file shows that the chart can be chosen to carry a given coorientation of `ξ` to the coorientation
of `α_std`.

The coorientation can be given in two ways.

* By a covector field `σ`, continuous and annihilating `ξ` on a neighbourhood `V` of a point
  `x₀` and nonzero at `x₀`. If `x₀` is an interior point, there is a Darboux chart around `x₀`,
  with source in `V`, pulling `α_std` back to `g σ` for a positive function `g`
  (`TauCeti.IsContactDistribution.exists_darbouxChart_pos_smul_of_isInteriorPoint`). Only the
  values of `σ` near `x₀` matter, so this applies to a coorientation of `ξ` given on a
  neighbourhood of `x₀` only.
* By a coorientation `o` of `ξ` in the sense of `TauCeti.IsCoorientation`, an orientation of each
  annihilator line `ξ⁰_x` varying continuously with `x`. Around every interior point there is a
  Darboux chart such that at each point `x` of its source the covector `φ^* α_std` is a positively
  oriented basis vector of `ξ⁰_x` for `o x`
  (`TauCeti.IsContactDistribution.exists_darbouxChart_orientation_eq_of_isInteriorPoint`).

In both cases the chart still carries `ξ` onto `ker α_std`. The opposite coorientation of `ξ`
gives a chart reversing the given one. The proof takes near the point a one-form `α` defining `ξ`,
which is a contact form there (`TauCeti.IsContactDistribution.exists_isContactFormAt`), and replaces
it by `-α` if needed. Pairing with a local frame of the tangent bundle shows that `α` is then a
positive multiple of `σ` near the point, and the Darboux theorem for one-forms
(`TauCeti.IsContactFormAt.exists_darbouxChart_of_isInteriorPoint`) gives a chart pulling `α_std`
back to a positive multiple of `α`, hence of `σ`.

## Main results

* `TauCeti.IsContactDistribution.exists_darbouxChart_pos_smul_of_isInteriorPoint`,
  `TauCeti.IsContactDistribution.exists_darbouxChart_pos_smul`: Darboux charts pulling `α_std` back
  to a positive multiple of a given annihilating covector field.
* `TauCeti.IsContactDistribution.exists_darbouxChart_orientation_eq_of_isInteriorPoint`,
  `TauCeti.IsContactDistribution.exists_darbouxChart_orientation_eq`: Darboux charts carrying a
  given coorientation of a contact structure to the coorientation of `α_std`.

## References

* S. Courte and S. Guillermou, *Introduction to symplectic and contact geometry*, course notes,
  Université Grenoble Alpes (2018), Theorem 3.11 (Darboux charts for a contact structure with a
  fixed coorientation).
* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Section 1.1 (coorientations) and Theorem 2.5.1.
-/

public section

noncomputable section

open Set Bundle Module
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)}

namespace IsContactDistribution

/-- If a covector field `σ` is, near `x₀`, a multiple of a covector field `τ`, both continuous at
`x₀`, and `σ x₀` is a nonzero positive multiple of `τ x₀`, then `σ` is a positive multiple of `τ`
near `x₀`. -/
private theorem eventually_exists_pos_smul_of_pos_smul {σ τ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {x₀ : M} (hσ : ContinuousAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (σ x)) x₀)
    (hτ : ContinuousAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (τ x)) x₀)
    (hστ : ∀ᶠ y in 𝓝 x₀, ∃ c : ℝ, σ y = c • τ y) {b : ℝ} (hb : 0 < b) (hσb : σ x₀ = b • τ x₀)
    (hσ₀ : σ x₀ ≠ 0) :
    ∀ᶠ y in 𝓝 x₀, ∃ c : ℝ, 0 < c ∧ σ y = c • τ y := by
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have := TangentBundle.contMDiffVectorBundle (n := ∞) (I := I) (M := M)
  -- A local frame `F` of the tangent bundle near `x₀`; `σ x₀` does not vanish on some `F j x₀`.
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  set F := e.localFrame (Module.finBasis ℝ E)
  have hF := e.isLocalFrameOn_localFrame_baseSet I ∞ (Module.finBasis ℝ E)
  obtain ⟨j, hj⟩ : ∃ j, σ x₀ (F j x₀) ≠ 0 := by
    by_contra! h
    refine hσ₀ (ContinuousLinearMap.coe_injective ((hF.toBasisAt hx₀e).ext fun i ↦ ?_))
    simpa [IsLocalFrameOn.toBasisAt_coe] using h i
  -- Pairing a covector field continuous at `x₀` with `F j` is continuous at `x₀`.
  have hpair (τ' : Π y : M, TangentSpace I y →L[ℝ] ℝ)
      (hτ' : ContinuousAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (τ' y)) x₀) :
      ContinuousAt (fun y ↦ τ' y (F j y)) x₀ :=
    (continuous_snd.comp (Bundle.Trivial.homeomorphProd M ℝ).continuous).continuousAt.comp
      (hτ'.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ)
        ((hF.contMDiffOn j).contMDiffAt (e.open_baseSet.mem_nhds hx₀e)).continuousAt)
  -- `τ (F j) * σ (F j)` is positive at `x₀`, hence near `x₀`, which fixes the sign of the factor.
  have hpos : 0 < τ x₀ (F j x₀) * σ x₀ (F j x₀) := by
    rw [hσb, smul_apply, smul_eq_mul] at hj
    rw [hσb, smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_pos hb (mul_self_pos.2 (right_ne_zero_of_mul hj))
  filter_upwards [hστ, ((hpair τ hτ).mul (hpair σ hσ)).eventually (lt_mem_nhds hpos)]
    with y ⟨c, hc⟩ hy
  rw [Pi.mul_apply, hc, smul_apply, smul_eq_mul, mul_left_comm] at hy
  exact ⟨c, pos_of_mul_pos_left hy (mul_self_nonneg _), hc⟩

/-- Near a point `x₀` at which a continuous annihilating covector field `σ` of a contact
distribution is nonzero, there are an open set `U ∋ x₀` inside the domain of `σ` and a one-form
`α`, smooth on `U` and a contact form at `x₀`, which is a positive multiple of `σ` at every point
of `U`, where `σ` has kernel `D`. -/
private theorem exists_roughForm_pos_smul (hD : IsContactDistribution I ∞ D) {x₀ : M}
    {V : Set M} (hV : V ∈ 𝓝 x₀) {σ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hσ : ContinuousOn (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (σ x)) V)
    (hσD : ∀ x ∈ V, σ x ∈ CotangentBundle.annihilatorSpace I D x) (hσ₀ : σ x₀ ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ V ∧ ∃ α : RoughForm I M ℝ 1,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U ∧
      IsContactFormAt α x₀ ∧ ∃ c : M → ℝ, ∀ y ∈ U,
        0 < c y ∧ (∀ v, α y ![v] = c y * σ y v) ∧ LinearMap.ker (σ y).toLinearMap = D y := by
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  -- The covector `τ α y` of a one-form `α` at `y`.
  let τ : RoughForm I M ℝ 1 → Π y : M, TangentSpace I y →L[ℝ] ℝ := fun α y ↦
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1)).symm (α y)
  have hτ (α : RoughForm I M ℝ 1) (y : M) (v : TangentSpace I y) : τ α y v = α y ![v] := by
    simp only [τ]
    rw [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply, Matrix.vec_single_eq_const]
  have hτker (α : RoughForm I M ℝ 1) (y : M) : LinearMap.ker (τ α y).toLinearMap = α.ker y := by
    ext v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hτ, RoughForm.mem_ker]
  -- Where `α` defines `D`, the annihilator line is spanned by `τ α`.
  have hline {α : RoughForm I M ℝ 1} {y : M} (hαy : α.ker y = D y) (hy : y ∈ V) :
      ∃ c : ℝ, c • τ α y = σ y := by
    have h := hσD y hy
    rwa [CotangentBundle.annihilatorSpace_eq_span_singleton ((hτker α y).trans hαy),
      Submodule.mem_span_singleton] at h
  -- A one-form `α₀` defining `D` near `x₀`; up to sign, it is a positive multiple of `σ` at `x₀`.
  obtain ⟨U₁, hU₁, hx₀U₁, α₀, hα₀, hα₀D⟩ := hD.exists_isContactFormAt (by simp) x₀
  obtain ⟨α, hα, hαD, b, hb, hσb⟩ : ∃ α : RoughForm I M ℝ 1,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U₁ ∧
      (∀ y ∈ U₁, α.ker y = D y ∧ IsContactFormAt α y) ∧
      ∃ b : ℝ, 0 < b ∧ σ x₀ = b • τ α x₀ := by
    obtain ⟨b, hb⟩ := hline (hα₀D x₀ hx₀U₁).1 (mem_of_mem_nhds hV)
    rcases lt_or_gt_of_ne (show b ≠ 0 by rintro rfl; exact hσ₀ (by rw [← hb, zero_smul]))
      with hb₀ | hb₀
    · refine ⟨-α₀, fun y hy ↦ (hα₀ y hy).neg_section, fun y hy ↦ ⟨(RoughForm.ker_neg α₀ y).trans
        (hα₀D y hy).1, isContactFormAt_neg_iff.2 (hα₀D y hy).2⟩, -b, neg_pos.2 hb₀,
        ContinuousLinearMap.ext fun v ↦ ?_⟩
      rw [← hb, smul_apply, smul_apply, hτ, hτ, smul_eq_mul, smul_eq_mul, Pi.neg_apply,
        neg_apply, neg_mul_neg]
    · exact ⟨α₀, hα₀, hα₀D, b, hb₀, hb.symm⟩
  -- Hence `σ` is a positive multiple of `τ α` on an open set `W ∋ x₀`.
  have hτc : ContinuousAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (τ α y)) x₀ :=
    (contMDiffAt_ofSubsingleton_iff (V := Bundle.Trivial M ℝ) (n := ∞) |>.1 (by
      simpa [τ] using (hα x₀ hx₀U₁).contMDiffAt (hU₁.mem_nhds hx₀U₁))).continuousAt
  have hUV : U₁ ∩ V ∈ 𝓝 x₀ := Filter.inter_mem (hU₁.mem_nhds hx₀U₁) hV
  obtain ⟨W, hWc, hW, hx₀W⟩ := eventually_nhds_iff.1 <|
    (eventually_exists_pos_smul_of_pos_smul (hσ.continuousAt hV) hτc
      (Filter.eventually_of_mem hUV fun y hy ↦ (hline (hαD y hy.1).1 hy.2).imp fun _ ↦ Eq.symm)
      hb hσb hσ₀).and hUV
  choose! c hc using fun y (hy : y ∈ W) ↦ (hWc y hy).1
  refine ⟨W, hW, hx₀W, fun y hy ↦ (hWc y hy).2.2, α, hα.mono fun y hy ↦ (hWc y hy).2.1,
    (hαD x₀ hx₀U₁).2, fun y ↦ (c y)⁻¹, fun y hy ↦ ⟨inv_pos.2 (hc y hy).1, fun v ↦ ?_, ?_⟩⟩
  · rw [(hc y hy).2, smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (hc y hy).1.ne', hτ]
  · rw [(hc y hy).2, ContinuousLinearMap.toLinearMap_smul, LinearMap.ker_smul _ _ (hc y hy).1.ne',
      hτker, (hαD y (hWc y hy).2.1).1]

/-- **Contact Darboux charts with a prescribed coorientation.** Let `D` be a smooth contact
distribution, `x₀` an interior point, and `σ` a covector field which is continuous and annihilates
`D` on a neighbourhood `V` of `x₀`, and is nonzero at `x₀`. Then there are `n` with
`dim E = 2n + 1`, a smooth partial diffeomorphism `chart` from `M` to `ℝⁿ × ℝⁿ × ℝ` with
`x₀ ∈ chart.source ⊆ V` and `chart x₀ = 0`, and a function `g`, positive on `chart.source`, such
that `chart` pulls the standard contact form `dz - Σᵢ pᵢ dqᵢ` back to `g σ` and carries `D x` onto
its kernel at every `x ∈ chart.source`. -/
theorem exists_darbouxChart_pos_smul_of_isInteriorPoint (hD : IsContactDistribution I ∞ D)
    {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) {V : Set M} (hV : V ∈ 𝓝 x₀)
    {σ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hσ : ContinuousOn (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (σ x)) V)
    (hσD : ∀ x ∈ V, σ x ∈ CotangentBundle.annihilatorSpace I D x) (hσ₀ : σ x₀ ≠ 0) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞) (g : M → ℝ),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart.source ⊆ V ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, 0 < g x ∧
        (∀ v : TangentSpace I x,
          (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
            ![mvfderiv I chart x v] = g x * σ x v) ∧
        D x = ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution
          (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap := by
  obtain ⟨U, hU, hx₀U, hUV, α, hα, hcontact, c, hc⟩ :=
    exists_roughForm_pos_smul hD hV hσ hσD hσ₀
  obtain ⟨n, chart, g, hdim, hx₀', hsU, h0, hchart⟩ :=
    hcontact.exists_darbouxChart_of_isInteriorPoint hU hx₀U hα hx₀
  -- The chart pulls `α_std` back to `g α = g c σ`.
  have hpos : ∀ x ∈ chart.source, 0 < g x * c x := fun x hx ↦
    mul_pos (hchart x hx).1 (hc x (hsU hx)).1
  have hpull : ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
      (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
        ![mvfderiv I chart x v] = (g x * c x) * σ x v := fun x hx v ↦ by
    rw [(hchart x hx).2 v, (hc x (hsU hx)).2.1, mul_assoc]
  refine ⟨n, chart, fun x ↦ g x * c x, hdim, hx₀', fun x hx ↦ hUV (hsU hx), h0,
    fun x hx ↦ ⟨hpos x hx, hpull x hx, ?_⟩⟩
  -- The pulled-back form is a nonzero multiple of `σ x`, whose kernel is `D x`.
  ext v
  rw [Submodule.mem_comap, SmoothForm.mem_kerDistribution, ContinuousLinearMap.coe_coe,
    ← mvfderiv_apply_eq_mfderiv_apply, hpull x hx v, mul_eq_zero_iff_left (hpos x hx).ne',
    ← (hc x (hsU hx)).2.2, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- **Contact Darboux charts with a prescribed coorientation**, on a boundaryless manifold: a
Darboux chart around `x₀` pulling the standard contact form back to a positive multiple of a
covector field `σ` which is continuous and annihilates the contact structure near `x₀`, and is
nonzero at `x₀`. -/
theorem exists_darbouxChart_pos_smul [I.Boundaryless] (hD : IsContactDistribution I ∞ D)
    {x₀ : M} {V : Set M} (hV : V ∈ 𝓝 x₀) {σ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hσ : ContinuousOn (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (σ x)) V)
    (hσD : ∀ x ∈ V, σ x ∈ CotangentBundle.annihilatorSpace I D x) (hσ₀ : σ x₀ ≠ 0) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞) (g : M → ℝ),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart.source ⊆ V ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, 0 < g x ∧
        (∀ v : TangentSpace I x,
          (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
            ![mvfderiv I chart x v] = g x * σ x v) ∧
        D x = ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution
          (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap :=
  hD.exists_darbouxChart_pos_smul_of_isInteriorPoint BoundarylessManifold.isInteriorPoint hV hσ
    hσD hσ₀

/-- **The contact Darboux theorem for cooriented contact structures.** Let `D` be a smooth
contact distribution with a coorientation `o`. Around every interior point `x₀` there are `n` with
`dim E = 2n + 1` and a smooth partial diffeomorphism `chart` from `M` to `ℝⁿ × ℝⁿ × ℝ` with
`x₀ ∈ chart.source` and `chart x₀ = 0` such that at every `x ∈ chart.source`
the differential of `chart` carries `D x` onto the kernel of the standard contact form
`α_std = dz - Σᵢ pᵢ dqᵢ`, and the covector `v ↦ α_std (d chart_x v)` is a basis vector of the
annihilator line of `D x` which is positively oriented for `o x`. -/
theorem exists_darbouxChart_orientation_eq_of_isInteriorPoint (hD : IsContactDistribution I ∞ D)
    {o : Π x : M, Orientation ℝ (CotangentBundle.annihilatorSpace I D x) (Fin 1)}
    (ho : IsCoorientation I D o) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source,
        D x = ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution
          (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap ∧
        ∃ b : Basis (Fin 1) ℝ (CotangentBundle.annihilatorSpace I D x), b.orientation = o x ∧
          ∀ v : TangentSpace I x, (b 0 : TangentSpace I x →L[ℝ] ℝ) v =
            (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
              ![mvfderiv I chart x v] := by
  -- Near `x₀` the coorientation is given by a continuous field `σ` of positive basis vectors.
  obtain ⟨U, hU, σ, hσ, hσo⟩ := isCoorientation_iff.1 ho x₀
  have hσ₀ : (σ x₀ : TangentSpace I x₀ →L[ℝ] ℝ) ≠ 0 := by
    obtain ⟨β, hβ, -⟩ := hσo x₀ (mem_of_mem_nhds hU)
    rw [← hβ]
    exact (Submodule.coe_eq_zero).not.2 (β.ne_zero 0)
  obtain ⟨n, chart, g, hdim, hx₀', hsU, h0, hchart⟩ :=
    hD.exists_darbouxChart_pos_smul_of_isInteriorPoint hx₀ hU hσ (fun x _ ↦ (σ x).property) hσ₀
  refine ⟨n, chart, hdim, hx₀', h0, fun x hx ↦ ⟨(hchart x hx).2.2, ?_⟩⟩
  obtain ⟨β, hβ, hβo⟩ := hσo x (hsU hx)
  -- Rescaling `β` by the positive factor `g x` keeps its orientation.
  refine ⟨β.isUnitSMul (w := fun _ ↦ g x) fun _ ↦ (hchart x hx).1.ne'.isUnit, ?_, fun v ↦ ?_⟩
  · rw [← hβo, Basis.orientation_eq_iff_sameRay, Basis.isUnitSMul_apply]
    exact SameRay.sameRay_pos_smul_left _ (hchart x hx).1
  · rw [Basis.isUnitSMul_apply, Submodule.coe_smul, smul_apply, hβ,
      smul_eq_mul, (hchart x hx).2.1 v]

/-- **The contact Darboux theorem for cooriented contact structures**, on a boundaryless manifold:
around every point there is a Darboux chart carrying the given coorientation of the contact
structure to the coorientation of the standard contact form. -/
theorem exists_darbouxChart_orientation_eq [I.Boundaryless] (hD : IsContactDistribution I ∞ D)
    {o : Π x : M, Orientation ℝ (CotangentBundle.annihilatorSpace I D x) (Fin 1)}
    (ho : IsCoorientation I D o) (x₀ : M) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source,
        D x = ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution
          (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap ∧
        ∃ b : Basis (Fin 1) ℝ (CotangentBundle.annihilatorSpace I D x), b.orientation = o x ∧
          ∀ v : TangentSpace I x, (b 0 : TangentSpace I x →L[ℝ] ℝ) v =
            (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
              ![mvfderiv I chart x v] :=
  hD.exists_darbouxChart_orientation_eq_of_isInteriorPoint ho BoundarylessManifold.isInteriorPoint

end IsContactDistribution

end TauCeti
