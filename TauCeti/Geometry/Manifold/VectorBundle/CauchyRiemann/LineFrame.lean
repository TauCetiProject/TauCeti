/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
public import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.LineTrivialization

/-!
# Real Cauchy–Riemann operators on a complex line bundle read in a frame

Let `V` be a complex line bundle, with model fibre `ℂ`, over a manifold `M` with an almost complex
structure `j`, and let `e` be a section of `V` that vanishes nowhere. Then the coordinate along
`e x` is a complex linear isomorphism `V x ≃ ℂ` on every fibre (`TauCeti.VectorBundle.lineCoord`),
with inverse `c ↦ c • e x`, and these isomorphisms trivialize `V`. An operator `D` from sections
of `V` to `V`-valued one-forms is read in this frame as the operator on complex functions

`D_e σ = e⁻¹ D (σ e)`,

the transport of `D` to the trivial line (`TauCeti.lineFrameOperator`, a case of
`TauCeti.sectionTransport`). It is characterized by `D (σ e) x v = D_e σ x v • e x`
(`TauCeti.apply_smul_eq_lineFrameOperator_smul`).

* If `D` is a real Cauchy–Riemann operator and `e` is differentiable, then `D_e` is a real
  Cauchy–Riemann operator on the trivial line
  (`TauCeti.IsRealCauchyRiemannOperator.lineFrameOperator`).
* If `D` sends `C^(k + 1)` sections to `Cᵏ` one-forms and `e` is smooth, then so does `D_e`
  (`ContMDiffCovariantDerivativeOn.lineFrameOperator`): the coordinates along `e` form a smooth
  section of the bundle of homomorphisms from `V` to the trivial line, since the coordinates of a
  smooth section are smooth (`TauCeti.VectorBundle.contMDiff_lineCoord_apply`).
* **Change of frame.** For a nowhere vanishing function `g`, the operator in the frame `g e` is
  `D_(g e) σ = g⁻¹ D_e (g σ)` (`TauCeti.lineFrameOperator_smul_frame`).

This is how the normal Cauchy–Riemann operator of an embedded pseudoholomorphic curve with trivial
normal line becomes an operator `∂bar + ν + μ conj` on functions, whose coefficients change under a
change of frame by the familiar law `ν ↦ ν + ∂bar g / g`, `μ ↦ μ conj g / g`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators in a trivialization).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle ℂ V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ ℂ V]

/-! ### An operator read in a frame -/

variable [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  {e : Π x, V x} {he : ∀ x, e x ≠ 0}

variable (e he) in
/-- **An operator read in a frame.** For an operator `D` from sections of a complex line bundle `V`
to `V`-valued one-forms and a nowhere vanishing section `e`, the operator `D_e σ = e⁻¹ D (σ e)` on
complex functions: the transport of `D` along the coordinates `V x ≃ ℂ` along `e`
(`TauCeti.VectorBundle.lineCoord`, `TauCeti.sectionTransport`). -/
def lineFrameOperator (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x) :
    (M → ℂ) → Π x : M, TangentSpace I x →L[ℝ] ℂ :=
  sectionTransport (W := Trivial M ℂ)
    (fun x ↦ VectorBundle.lineCoord (Module.finrank_self ℂ) (he x)) D

variable (e he) in
/-- The operator `D_e` at `x` is the coordinate of `D (σ e)` along `e x`. -/
theorem lineFrameOperator_apply (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x)
    (σ : M → ℂ) (x : M) :
    lineFrameOperator e he D σ x =
      ((VectorBundle.lineCoord (Module.finrank_self ℂ) (he x) : V x →L[ℂ] ℂ).restrictScalars ℝ).comp
        (D (fun y ↦ σ y • e y) x) := by
  simp [lineFrameOperator, sectionTransport_apply]

variable (e he) in
/-- **The characterization of `D_e`.** `D (σ e) x v = D_e σ x v • e x`. -/
theorem apply_smul_eq_lineFrameOperator_smul
    (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x) (σ : M → ℂ) (x : M)
    (v : TangentSpace I x) :
    D (fun y ↦ σ y • e y) x v = lineFrameOperator e he D σ x v • e x := by
  simp [lineFrameOperator_apply]

/-- **Change of frame.** For a nowhere vanishing function `g`, the operator read in the frame
`g e` is `D_(g e) σ = g⁻¹ D_e (g σ)`. -/
theorem lineFrameOperator_smul_frame (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x)
    {g : M → ℂ} (hg : ∀ x, g x ≠ 0) (σ : M → ℂ) (x : M) :
    lineFrameOperator (fun y ↦ g y • e y) (fun y ↦ smul_ne_zero (hg y) (he y)) D σ x =
      (g x)⁻¹ • lineFrameOperator e he D (fun y ↦ g y * σ y) x := by
  have h : (fun y ↦ σ y • g y • e y) = fun y ↦ (g y * σ y) • e y := by
    funext y
    rw [smul_smul, mul_comm]
  ext v
  simp only [lineFrameOperator_apply, h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, smul_apply, smul_eq_mul, VectorBundle.lineCoord_eq_iff,
    smul_smul]
  field_simp [hg x]
  simp

/-! ### Real Cauchy–Riemann operators in a frame -/

section CauchyRiemann

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

variable (he)

/-- **A real Cauchy–Riemann operator in a differentiable frame** is a real Cauchy–Riemann
operator on the trivial line. -/
theorem IsRealCauchyRiemannOperator.lineFrameOperator (hD : IsRealCauchyRiemannOperator ℂ j D)
    (hes : MDifferentiable I (I.prod 𝓘(ℝ, ℂ)) fun y ↦ TotalSpace.mk' ℂ y (e y)) :
    IsRealCauchyRiemannOperator ℂ j (V := Trivial M ℂ) (lineFrameOperator e he D) :=
  hD.transport fun _ x hσ ↦ by
    simpa using (Trivial.mdifferentiableAt_section_iff.1 hσ).smul_totalSpace (hes x)

/-- **Smoothness in a smooth frame.** If `D` sends sections of `V` that are `C^(k + 1)` on `u` to
one-forms that are `Cᵏ` on `u`, then so does the operator `D_e` read in a smooth frame `e`. -/
theorem _root_.ContMDiffCovariantDerivativeOn.lineFrameOperator [FiniteDimensional ℝ E]
    [T2Space M] [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I] {k : ℕ∞} {u : Set M}
    (hDs : ContMDiffCovariantDerivativeOn ℂ k D u)
    (hes : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y)) :
    ContMDiffCovariantDerivativeOn ℂ k (V := Trivial M ℂ) (TauCeti.lineFrameOperator e he D) u :=
  -- The coordinates along `e` form a smooth section of the bundle of homomorphisms from `V` to the
  -- trivial line, since they send smooth sections to smooth functions.
  hDs.sectionTransport_of_contMDiff <| by
    refine (Manifold.contMDiff_hom_iff _).2 fun s hs ↦ Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
    simpa using VectorBundle.contMDiff_lineCoord_apply (Module.finrank_self ℂ) hes he hs

end CauchyRiemann

end TauCeti
