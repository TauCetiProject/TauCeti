/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Darboux.Manifold
public import TauCeti.Geometry.Manifold.Distribution.Coorientation
import TauCeti.Geometry.Manifold.Distribution.Coorientation.Neighborhood
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Contact Darboux charts respecting a coorientation

Let `ξ` be a smooth contact distribution on a Hausdorff manifold `M` modelled on a
finite-dimensional space. The contact Darboux theorem for contact structures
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
gives a chart reversing the given one. The proof chooses near the point a smooth one-form `α`
defining `ξ` which is a positive multiple of `σ`
(`TauCeti.IsContMDiffDistribution.exists_smoothForm_pos_smul_near`). It is a contact form there
(`TauCeti.IsContactDistribution.isContactFormAt_of_eventually_kerDistribution_eq`), and the
Darboux theorem for one-forms (`TauCeti.IsContactFormAt.exists_darbouxChart_of_isInteriorPoint`)
gives a chart pulling `α_std` back to a positive multiple of `α`, hence of `σ`.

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
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)}

namespace IsContactDistribution

/-- Near a point `x₀` at which a continuous annihilating covector field `σ` of a contact
distribution is nonzero, there are an open set `U ∋ x₀` inside the domain of `σ` and a smooth
one-form `α`, a contact form at `x₀`, which is a positive multiple of `σ` at every point of `U`,
where `σ` has kernel `D`. -/
private theorem exists_isContactFormAt_pos_smul (hD : IsContactDistribution I ∞ D) {x₀ : M}
    {V : Set M} (hV : V ∈ 𝓝 x₀) {σ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hσ : ContinuousOn (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (σ x)) V)
    (hσD : ∀ x ∈ V, σ x ∈ CotangentBundle.annihilatorSpace I D x) (hσ₀ : σ x₀ ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ V ∧ ∃ α : SmoothForm I M ℝ 1,
      IsContactFormAt α.val x₀ ∧ ∃ c : M → ℝ, ∀ y ∈ U,
        0 < c y ∧ SmoothForm.degreeOneEquiv α y = c y • σ y ∧
          LinearMap.ker (σ y).toLinearMap = D y := by
  have hk : finrank ℝ E - 1 + 1 = finrank ℝ E := by
    have := hD.finrank_add_one x₀
    omega
  -- Shrink `V` to the open set `W` of its interior points at which `σ` is nonzero.
  set W := interior V ∩ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
    (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (σ x)) ⁻¹'
      zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
  have hW : IsOpen W := (hσ.mono interior_subset).isOpen_inter_preimage isOpen_interior
    (isOpen_zeroSectionCompl _ _)
  have hx₀W : x₀ ∈ W := ⟨mem_interior_iff_mem_nhds.2 hV, mem_zeroSectionCompl.2 hσ₀⟩
  have hWV : W ⊆ V := fun x hx ↦ interior_subset hx.1
  have hWσ : ∀ x ∈ W, σ x ≠ 0 := fun x hx ↦ mem_zeroSectionCompl.1 hx.2
  -- A smooth one-form `α` annihilating `D` near `x₀` and a positive multiple of `σ` along `W`.
  obtain ⟨U, hU, hx₀U, α, -, hασ⟩ := hD.isContMDiffDistribution.exists_smoothForm_pos_smul_near
    hk (ι := ((↑) : W → M)) Topology.IsInducing.subtypeVal
    ((hσ.mono hWV).domRestrict) (fun q ↦ hWσ q q.property) (fun q ↦ hσD q (hWV q.property))
    ⟨x₀, hx₀W⟩
  have hc : ∀ y, ∃ c : ℝ, y ∈ U ∩ W →
      0 < c ∧ SmoothForm.degreeOneEquiv α y = c • σ y := fun y ↦ by
    by_cases hy : y ∈ U ∩ W
    · obtain ⟨c, hc, h⟩ := hασ ⟨y, hy.2⟩ hy.1
      exact ⟨c, fun _ ↦ ⟨hc, h⟩⟩
    · exact ⟨1, fun h ↦ absurd h hy⟩
  choose c hc using hc
  -- On `U ∩ W` the covector `σ y` is nonzero, so its kernel is the hyperplane `D y`.
  have hker : ∀ y ∈ U ∩ W, LinearMap.ker (σ y).toLinearMap = D y := fun y hy ↦
    CotangentBundle.ker_eq_of_mem_annihilatorSpace (hσD y (hWV hy.2)) (hWσ y hy.2)
      (hD.finrank_add_one y)
  -- Since `α` is a positive multiple of `σ` there, it defines `D` on `U ∩ W`.
  have hαker : ∀ y ∈ U ∩ W, α.kerDistribution y = D y := fun y hy ↦ by
    ext v
    rw [SmoothForm.mem_kerDistribution, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
      (hc y hy).2, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (hc y hy).1.ne',
      ← hker y hy, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  exact ⟨U ∩ W, hU.inter hW, ⟨hx₀U, hx₀W⟩, fun y hy ↦ hWV hy.2, α,
    hD.isContactFormAt_of_eventually_kerDistribution_eq (by simp)
      (Filter.eventually_of_mem ((hU.inter hW).mem_nhds ⟨hx₀U, hx₀W⟩) hαker),
    c, fun y hy ↦ ⟨(hc y hy).1, (hc y hy).2, hker y hy⟩⟩

/-- **Contact Darboux charts with a prescribed coorientation.** Let `D` be a smooth contact
distribution on a Hausdorff manifold, `x₀` an interior point, and `σ` a covector field which is
continuous and annihilates `D` on a neighbourhood `V` of `x₀`, and is nonzero at `x₀`. Then there
are `n` with `dim E = 2n + 1`, a smooth partial diffeomorphism `chart` from `M` to `ℝⁿ × ℝⁿ × ℝ`
with `x₀ ∈ chart.source ⊆ V` and `chart x₀ = 0`, and a function `g`, positive on `chart.source`,
such that `chart` pulls the standard contact form `dz - Σᵢ pᵢ dqᵢ` back to `g σ` and carries `D x`
onto its kernel at every `x ∈ chart.source`. -/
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
  obtain ⟨U, hU, hx₀U, hUV, α, hcontact, c, hc⟩ :=
    exists_isContactFormAt_pos_smul hD hV hσ hσD hσ₀
  obtain ⟨n, chart, g, hdim, hx₀', hsU, h0, hchart⟩ :=
    hcontact.exists_darbouxChart_of_isInteriorPoint hU hx₀U α.contMDiff.contMDiffOn hx₀
  -- The chart pulls `α_std` back to `g α = g c σ`.
  have hpos : ∀ x ∈ chart.source, 0 < g x * c x := fun x hx ↦
    mul_pos (hchart x hx).1 (hc x (hsU hx)).1
  have hpull : ∀ x ∈ chart.source, ∀ v : TangentSpace I x,
      (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
        ![mvfderiv I chart x v] = (g x * c x) * σ x v := fun x hx v ↦ by
    rw [(hchart x hx).2 v, ← SmoothForm.degreeOneEquiv_apply_apply_vec, (hc x (hsU hx)).2.1,
      smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨n, chart, fun x ↦ g x * c x, hdim, hx₀', fun x hx ↦ hUV (hsU hx), h0,
    fun x hx ↦ ⟨hpos x hx, hpull x hx, ?_⟩⟩
  ext v
  rw [Submodule.mem_comap, SmoothForm.mem_kerDistribution, ContinuousLinearMap.coe_coe,
    ← mvfderiv_apply_eq_mfderiv_apply, hpull x hx v, mul_eq_zero, or_iff_right (hpos x hx).ne',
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
contact distribution on a Hausdorff manifold with a coorientation `o`. Around every interior point
`x₀` there are `n` with `dim E = 2n + 1` and a smooth partial diffeomorphism `chart` from `M` to
`ℝⁿ × ℝⁿ × ℝ` with `x₀ ∈ chart.source` and `chart x₀ = 0` such that at every `x ∈ chart.source`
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
