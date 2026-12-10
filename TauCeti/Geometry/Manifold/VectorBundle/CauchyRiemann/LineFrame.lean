/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import Mathlib.Geometry.Manifold.Notation

/-!
# Real Cauchy–Riemann operators on a complex line bundle read in a frame

Let `V` be a complex line bundle, with model fibre `ℂ`, over a manifold `M` with an almost complex
structure `j`, and let `e` be a section of `V` that vanishes nowhere. Then `c ↦ c • e x` is a
complex linear isomorphism `ℂ ≃ V x` on every fibre (`TauCeti.lineFrameEquiv`), and these
isomorphisms trivialize `V`. An operator `D` from sections of `V` to `V`-valued one-forms is read in
this frame as the operator on complex functions

`D_e σ = e⁻¹ D (σ e)`,

the transport of `D` to the trivial line (`TauCeti.lineFrameOperator`, a case of
`TauCeti.sectionTransport`). It is characterized by `D (σ e) x v = D_e σ x v • e x`
(`TauCeti.apply_smul_eq_lineFrameOperator_smul`).

* If `D` is a real Cauchy–Riemann operator and `e` is differentiable, then `D_e` is a real
  Cauchy–Riemann operator on the trivial line
  (`TauCeti.IsRealCauchyRiemannOperator.lineFrameOperator`).
* If `D` sends `C^(k + 1)` sections to `Cᵏ` one-forms and `e` is smooth, then so does `D_e`
  (`ContMDiffCovariantDerivativeOn.lineFrameOperator`): the frame isomorphisms form a smooth
  section of the bundle of homomorphisms from `V` to the trivial line.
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

/-! ### The frame of a nonzero vector -/

section Equiv

variable {x : M} (v : V x) (hv : v ≠ 0)

/-- **The frame of a nonzero vector** of a complex line bundle `V` with model fibre `ℂ`: the
complex linear isomorphism `ℂ ≃L[ℂ] V x`, `c ↦ c • v` (`TauCeti.lineFrameEquiv_apply`). -/
def lineFrameEquiv : ℂ ≃L[ℂ] V x :=
  let T := (trivializationAt ℂ V x).continuousLinearEquivAt ℂ x
    (mem_baseSet_trivializationAt ℂ V x)
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (T v) (T.map_ne_zero_iff.2 hv))).trans T.symm

/-- The frame of `v` sends `c` to `c • v`. -/
@[simp]
theorem lineFrameEquiv_apply (c : ℂ) : lineFrameEquiv v hv c = c • v := by
  simp only [lineFrameEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]
  rw [← smul_eq_mul, map_smul, ContinuousLinearEquiv.symm_apply_apply]

/-- The coordinate of `c • v` in the frame of `v` is `c`. -/
theorem lineFrameEquiv_symm_smul (c : ℂ) : (lineFrameEquiv v hv).symm (c • v) = c := by
  rw [ContinuousLinearEquiv.symm_apply_eq, lineFrameEquiv_apply]

/-- Every vector of the fibre is its coordinate in the frame of `v` times `v`. -/
@[simp]
theorem lineFrameEquiv_symm_apply_smul (w : V x) : (lineFrameEquiv v hv).symm w • v = w := by
  rw [← lineFrameEquiv_apply v hv, ContinuousLinearEquiv.apply_symm_apply]

/-- The coordinate of `v` in its own frame is `1`. -/
@[simp]
theorem lineFrameEquiv_symm_self : (lineFrameEquiv v hv).symm v = 1 := by
  simpa using lineFrameEquiv_symm_smul v hv 1

/-- **Change of frame on a fibre.** The coordinate of a vector in the frame of `c • v` is `c⁻¹`
times its coordinate in the frame of `v`. -/
theorem lineFrameEquiv_smul_symm_apply {c : ℂ} (hc : c ≠ 0) (w : V x) :
    (lineFrameEquiv (c • v) (smul_ne_zero hc hv)).symm w = c⁻¹ * (lineFrameEquiv v hv).symm w := by
  rw [ContinuousLinearEquiv.symm_apply_eq, lineFrameEquiv_apply, smul_smul, mul_right_comm,
    inv_mul_cancel₀ hc, one_mul, ← lineFrameEquiv_apply v hv,
    ContinuousLinearEquiv.apply_symm_apply]

end Equiv

/-! ### An operator read in a frame -/

variable [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  {e : Π x, V x} {he : ∀ x, e x ≠ 0}

variable (e he) in
/-- **An operator read in a frame.** For an operator `D` from sections of a complex line bundle `V`
to `V`-valued one-forms and a nowhere vanishing section `e`, the operator `D_e σ = e⁻¹ D (σ e)` on
complex functions: the transport of `D` along the frame isomorphisms `V x ≃ ℂ` of `e`
(`TauCeti.sectionTransport`). -/
def lineFrameOperator (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x) :
    (M → ℂ) → Π x : M, TangentSpace I x →L[ℝ] ℂ :=
  sectionTransport (W := Trivial M ℂ) (fun x ↦ (lineFrameEquiv (e x) (he x)).symm) D

variable (e he) in
/-- The operator `D_e` at `x` is the coordinate, in the frame of `e x`, of `D (σ e)`. -/
theorem lineFrameOperator_apply (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x)
    (σ : M → ℂ) (x : M) :
    lineFrameOperator e he D σ x =
      (((lineFrameEquiv (e x) (he x)).symm : V x →L[ℂ] ℂ).restrictScalars ℝ).comp
        (D (fun y ↦ σ y • e y) x) := by
  simp [lineFrameOperator, sectionTransport_apply]

variable (e he) in
/-- **The characterization of `D_e`.** `D (σ e) x v = D_e σ x v • e x`. -/
theorem apply_smul_eq_lineFrameOperator_smul
    (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x) (σ : M → ℂ) (x : M)
    (v : TangentSpace I x) :
    D (fun y ↦ σ y • e y) x v = lineFrameOperator e he D σ x v • e x := by
  rw [lineFrameOperator_apply, ← lineFrameEquiv_apply (e x) (he x)]
  simp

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
  exact lineFrameEquiv_smul_symm_apply (e x) (he x) (hg x) _

/-! ### Real Cauchy–Riemann operators in a frame -/

section CauchyRiemann

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

omit [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I ∞ M] in
/-- Multiplying a function differentiable at `x` by a section differentiable at `x` gives a section
differentiable at `x`: the inverse of the frame isomorphisms of a differentiable frame preserves
differentiability of sections. -/
theorem mdifferentiableAt_lineFrameEquiv_apply {σ : M → ℂ} {x : M}
    (hσ : MDifferentiableAt I 𝓘(ℝ, ℂ) σ x)
    (hex : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ)) (fun y ↦ TotalSpace.mk' ℂ y (e y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y ↦ TotalSpace.mk' ℂ y (lineFrameEquiv (e y) (he y) (σ y))) x := by
  simp only [lineFrameEquiv_apply]
  exact hσ.smul_totalSpace hex

/-- **A real Cauchy–Riemann operator in a differentiable frame** is a real Cauchy–Riemann
operator on the trivial line. -/
theorem IsRealCauchyRiemannOperator.lineFrameOperator (hD : IsRealCauchyRiemannOperator ℂ j D)
    (hes : MDifferentiable I (I.prod 𝓘(ℝ, ℂ)) fun y ↦ TotalSpace.mk' ℂ y (e y)) :
    IsRealCauchyRiemannOperator ℂ j (V := Trivial M ℂ) (lineFrameOperator e he D) :=
  hD.transport fun _ x hσ ↦ by
    simpa using mdifferentiableAt_lineFrameEquiv_apply (e := e) (he := he)
      (Trivial.mdifferentiableAt_section_iff.1 hσ) (hes x)

/-- The frame isomorphisms `ℂ ≃ V x` of a smooth frame form a smooth section of the bundle of
homomorphisms from the trivial line to `V`. -/
theorem contMDiff_lineFrameEquiv [FiniteDimensional ℝ E] [T2Space M] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V I]
    (hes : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y)) :
    ContMDiff I (I.prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞ fun x ↦
      TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := fun x ↦ Trivial M ℂ x →L[ℝ] V x) x
        ((lineFrameEquiv (e x) (he x)).restrictScalars' ℝ : ℂ →L[ℝ] V x) := by
  rw [← contMDiffOn_univ]
  refine Manifold.contMDiffOn_hom_of_forall_contMDiff le_rfl le_rfl fun s hs ↦ ?_
  have hs' : ContMDiff I 𝓘(ℝ, ℂ) ∞ s := (Trivial.contMDiff_mk_iff.1 hs).2
  refine (hs'.smul_totalSpace (V := V) hes).contMDiffOn.congr fun y _ ↦ ?_
  simp

/-- The inverse frame isomorphisms `V x ≃ ℂ` of a smooth frame, which read off the coordinate of a
vector, form a smooth section of the bundle of homomorphisms from `V` to the trivial line. -/
theorem contMDiff_lineFrameEquiv_symm [FiniteDimensional ℝ E] [T2Space M] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V I]
    (hes : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y)) :
    ContMDiff I (I.prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞ fun x ↦
      TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := fun x ↦ V x →L[ℝ] Trivial M ℂ x)
        x ((lineFrameEquiv (e x) (he x)).symm.restrictScalars' ℝ : V x →L[ℝ] ℂ) := by
  have h := ContMDiff.clm_bundle_equiv_symm (b := fun x : M ↦ x) (E₁ := Trivial M ℂ) (E₂ := V)
    (Φ := fun x ↦ (lineFrameEquiv (e x) (he x)).restrictScalars' ℝ)
    (contMDiff_lineFrameEquiv (he := he) hes)
  simpa only [ContinuousLinearEquiv.toContinuousLinearMap_restrictScalars',
    ContinuousLinearEquiv.restrictScalars'_symm] using h

/-- **The coordinates of a smooth section in a smooth frame are smooth.** -/
theorem contMDiff_lineFrameEquiv_symm_apply [FiniteDimensional ℝ E] [T2Space M]
    [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
    (hes : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y)) {s : Π x, V x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (s y)) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y ↦ (lineFrameEquiv (e y) (he y)).symm (s y) := by
  have h := (contMDiff_lineFrameEquiv_symm (he := he) hes).clm_bundle_apply hs
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars'] at h
  exact (Trivial.contMDiff_mk_iff.1 h).2

/-- **Smoothness in a smooth frame.** If `D` sends sections of `V` that are `C^(k + 1)` on `u` to
one-forms that are `Cᵏ` on `u`, then so does the operator `D_e` read in a smooth frame `e`. -/
theorem _root_.ContMDiffCovariantDerivativeOn.lineFrameOperator [FiniteDimensional ℝ E]
    [T2Space M] [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I] {k : ℕ∞} {u : Set M}
    (hDs : ContMDiffCovariantDerivativeOn ℂ k D u)
    (hes : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y)) :
    ContMDiffCovariantDerivativeOn ℂ k (V := Trivial M ℂ) (TauCeti.lineFrameOperator e he D) u :=
  hDs.sectionTransport_of_contMDiff (contMDiff_lineFrameEquiv_symm (he := he) hes)

end CauchyRiemann

end TauCeti
