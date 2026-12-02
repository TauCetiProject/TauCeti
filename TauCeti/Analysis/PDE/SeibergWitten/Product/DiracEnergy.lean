/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.ScalarOneForm
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Contraction
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# The integrated energy identity of the unperturbed Seiberg–Witten equations on a product

Let `M` be an oriented Riemannian four-manifold without boundary with a parallel unit vector field
`T`, completed to an orthonormal frame by smooth fields `e₁, e₂, e₃` commuting with `T`; on a
product `S¹ × Y` with the product metric these are `T = ∂ₛ` and a frame of `Y`. Let `V` be a
Clifford module bundle over `M` with a metric connection `∇` compatible with Clifford
multiplication `c` and with the Levi-Civita connection, and let `J` be a parallel field of
skew-adjoint endomorphisms commuting with `c`, such as multiplication by `i` on the spinor bundle
of a `Spinᶜ` structure. For a smooth real one-form `θ`, the connection `∇' = ∇ + θ ⊗ J` has the
Dirac operator `D'` and the transverse Dirac operator `B'_T`, with `D' = c(T) ∇'_T + B'_T`.

On the spinor bundle of a `Spinᶜ` structure, if `∇` is the spin connection of a reference
connection `A₀` on the determinant line, then `∇'` is the spin connection of `A = A₀ + 2 i θ`.
Write `F_A = i F` with `F` a real two-form. When the curvature of `A₀` vanishes along `T`, as for a
reference connection pulled back from `Y`, then `ι_T F = 2 ι_T dθ`. The curvature equation
`F_A⁺ = q(σ)` reads `F⁺ = q(σ)` with `F⁺ = (F + ⋆F) / 2`. The quadratic map `q` is characterized
by `⟨q(σ), ω⟩ = ⟪σ, c₂(ω) J σ⟫ / 4` (`TauCeti.SeibergWitten.inner_quadraticTwoForm_eq_re_inner`),
and `c₂(ds ∧ v♭) = c(T) c(v)` for `v` orthogonal to `T`, where `ds = ⟪T, ·⟫`. The self-dual parts
of the two-forms `ds ∧ v♭` with `v ⊥ T` are all the self-dual two-forms, so for the self-dual
forms `F⁺` and `q(σ)` the curvature equation is equivalent to

`⟪σ, c(T) c(v) J σ⟫ = 4 ⟨ds ∧ v♭, F⁺⟩` for every `v ⊥ T`,

which is the form of the curvature equation used here.

This file combines the energy identity of the twisted Dirac operator
(`CovariantDerivative.IsMetricCompatible.`
`integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq`) with the integrated energy
identity of a two-form split along `T`
(`TauCeti.SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart`): by the curvature
equation, the twisting term of the former is `2 ⟨ds ∧ ι_T F, F⁺⟩`. For every compactly supported
smooth section `σ` satisfying the curvature equation with a compactly supported smooth two-form
`F`,

`∫ ‖D' σ‖² = ∫ ‖∇'_T σ‖² + ∫ ‖B'_T σ‖² + ∫ |ι_T F|² + (∫_M F ∧ F) / 2`

(`TauCeti.SeibergWitten.integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge`). For a
solution of the unperturbed Seiberg–Witten equations `D' σ = 0` as well, and the left side
vanishes. So if `∫_M F ∧ F ≥ 0`, then `ι_T F = 0` and `∫_M F ∧ F = 0`
(`TauCeti.SeibergWitten.`
`interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`, from
`TauCeti.SmoothForm.`
`interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integralTopForm_nonpos`). When `F` is the
curvature of a connection on the determinant line `L` over a closed manifold, `[F] = -2π c₁(L)`,
so `(∫_M F ∧ F) / 2 = 2π² ⟨c₁(L)², [M]⟩`, and this is the identity
`0 = ‖∇_T ψ‖² + ‖B_A ψ‖² + ‖ι_T F_A‖² + 2π² ⟨c₁(L)², [M]⟩` for unperturbed solutions on `S¹ × Y`.

## Main results

* `TauCeti.SeibergWitten.integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge`: the
  integrated energy identity.
* `TauCeti.SeibergWitten.`
  `interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`: for a solution
  of the Dirac equation with `∫_M F ∧ F ≥ 0`, `ι_T F = 0` and `∫_M F ∧ F = 0`.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem 15.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open MeasureTheory Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type*} [TopologicalSpace (TotalSpace G V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle G V] [VectorBundle ℝ G V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {T : Π x : M, TangentSpace I x}
  {J : Π x : M, V x →L[ℝ] V x}
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section Fibre

variable (o : Manifold.Orientation I M (Fin (2 + 2)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On an orthonormal frame `T, e₁, …, eₖ` at `x`, the contraction `ι_T F` of a two-form is the
metric dual of the vector `∑ᵢ F(T, eᵢ) eᵢ`. -/
private theorem apply_eq_inner_sum {ι : Type*} [Fintype ι] {x : M}
    {e : ι → Π y : M, TangentSpace I y} (b : OrthonormalBasis (Option ι) ℝ (TangentSpace I x))
    (hb : b none = T x) (hbe : ∀ i, b (some i) = e i x) (F : RoughForm I M ℝ 2)
    (u : TangentSpace I x) :
    F x ![T x, u] = ⟪∑ i, F x ![T x, e i x] • e i x, u⟫ := by
  -- `u ↦ F(T, u)` is the linear functional of the degree-one form `ι_T F` at `x`.
  set L := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm
    ((F x).curryLeft (T x))
  have hL (w : TangentSpace I x) : L w = F x ![T x, w] := by
    have h := congrArg (fun f ↦ f ![w])
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).apply_symm_apply
        ((F x).curryLeft (T x)))
    simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one,
      ContinuousAlternatingMap.curryLeft_apply_apply] at h
    exact h
  have hTT : F x ![T x, T x] = 0 :=
    (F x).map_eq_zero_of_eq ![T x, T x] (i := 0) (j := 1) rfl (by decide)
  rw [← hL, ← b.sum_apply_mul_inner L u, Fintype.sum_option]
  simp [hL, hb, hbe, hTT, sum_inner, real_inner_smul_left]

/-- **The twisting term at a point of the curvature equation.** Let `T, e₁, …, eₖ` be an
orthonormal frame at `x`, let `ι_T F = 2 ι_T dθ` along the frame, and let `σ` satisfy the
curvature equation `⟪σ, c(T) c(v) J σ⟫ = 4 ⟨ds ∧ v♭, F⁺⟩` for `v ⊥ T`. Then the twisting term of
the energy identity of `∇ + θ ⊗ J` at `x` is
`⟪σ, c(T) c(∑ᵢ dθ(T, eᵢ) eᵢ) J σ⟫ = 2 ⟨ds ∧ ι_T F, F⁺⟩`, where `ds = ⟪T, ·⟫`. -/
private theorem inner_clifford_sum_mextDeriv_eq {ι : Type*} [Fintype ι] {x : M}
    {e : ι → Π y : M, TangentSpace I y} (b : OrthonormalBasis (Option ι) ℝ (TangentSpace I x))
    (hb : b none = T x) (hbe : ∀ i, b (some i) = e i x)
    (θ : SmoothForm I M ℝ 1) (F : SmoothForm I M ℝ 2)
    (hθF : ∀ i, F.val x ![T x, e i x] = 2 * mextDeriv θ.val x ![T x, e i x])
    {σ : Π y : M, V y}
    (hq : ∀ v : TangentSpace I x, ⟪v, T x⟫ = 0 →
      ⟪σ x, c x (T x) (c x v (J x (σ x)))⟫ = 4 * alternatingFormInner (TangentSpace I x) 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ (T x))).wedge
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
            (innerSL ℝ v)))
        ((SmoothForm.selfDualPart o F).val x)) :
    ⟪σ x, c x (T x) (c x (∑ i, mextDeriv θ.val x ![T x, e i x] • e i x) (J x (σ x)))⟫ =
      2 * alternatingFormInner (TangentSpace I x) 2
        ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ (T x))).wedge (RoughForm.interior T F.val x))
        ((SmoothForm.selfDualPart o F).val x) := by
  set v := ∑ i, F.val x ![T x, e i x] • e i x
  -- The twisting vector is half the metric dual `v` of `ι_T F`.
  have ha : ∑ i, mextDeriv θ.val x ![T x, e i x] • e i x = (2⁻¹ : ℝ) • v := by
    simp only [v, Finset.smul_sum, smul_smul, hθF]
    exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
  have hvT : ⟪v, T x⟫ = 0 := by
    rw [← apply_eq_inner_sum b hb hbe F.val (T x)]
    exact (F.val x).map_eq_zero_of_eq ![T x, T x] (i := 0) (j := 1) rfl (by decide)
  -- The metric dual of `v` is the contraction `ι_T F`.
  have hflat : ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (innerSL ℝ v) =
      RoughForm.interior T F.val x := by
    rw [RoughForm.interior_apply_eq_curryLeft]
    ext w
    have hw : (Fin.cons (T x) w : Fin 2 → TangentSpace I x) = ![T x, w 0] := by
      ext j
      fin_cases j <;> rfl
    rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, innerSL_apply_apply]
    exact (apply_eq_inner_sum b hb hbe F.val (w 0)).symm.trans (congrArg (F.val x) hw.symm)
  simp only [ha, map_smul, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_right,
    hq v hvT, hflat]
  ring

end Fibre

section Integral

variable [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G V I]
  [IsContMDiffRiemannianBundle I ∞ G V] [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {cov : _root_.CovariantDerivative I G V} [ContMDiffCovariantDerivative cov ∞]
  (θ : SmoothForm I M ℝ 1)
  (hc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] G →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] G →L[ℝ] G)
      (E := fun y ↦ TangentSpace I y →L[ℝ] V y →L[ℝ] V y) x (c x)))
  (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
  (hcomp : ∀ (Y : Π y : M, TangentSpace I y) (τ : Π y : M, V y), CMDiff ∞ (T% Y) →
    CMDiff ∞ (T% τ) → ∀ x u, cov (fun y ↦ c y (Y y) (τ y)) x u =
      c x (leviCivitaConnection I M Y x u) (τ x) + c x (Y x) (cov τ x u))
  (hcov : cov.IsMetricCompatible)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (G →L[ℝ] G) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
  (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
  (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hJpar : ∀ τ : Π y : M, V y, CMDiff ∞ (T% τ) →
    ∀ x v, cov (fun y ↦ J y (τ y)) x v = J x (cov τ x v))
  (hTs : CMDiff ∞ (T% T)) (hTpar : ∀ x, leviCivitaConnection I M T x = 0)
  (hT1 : ∀ x, ‖T x‖ = 1) {ι : Type*} [Fintype ι] (e : ι → Π y : M, TangentSpace I y)
  (he : ∀ i, CMDiff ∞ (T% (e i)))
  (hframe : ∀ x, ∃ b : OrthonormalBasis (Option ι) ℝ (TangentSpace I x),
    b none = T x ∧ ∀ i, b (some i) = e i x)
  (hbr : ∀ i x, VectorField.mlieBracket I T (e i) x = 0)
  {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (hσc : IsCompact (closure {x | σ x ≠ 0}))
  (hR : ∀ i x, curvatureOperator cov T (e i) σ x = 0)
  (o : Manifold.Orientation I M (Fin (2 + 2))) {F : SmoothForm I M ℝ 2}
  (hF : F ∈ compactlySupportedForms I M 2)
  (hθF : ∀ i x, F.val x ![T x, e i x] = 2 * mextDeriv θ.val x ![T x, e i x])
  (hq : ∀ x (v : TangentSpace I x), ⟪v, T x⟫ = 0 →
    ⟪σ x, c x (T x) (c x v (J x (σ x)))⟫ = 4 * alternatingFormInner (TangentSpace I x) 2
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
        (innerSL ℝ (T x))).wedge
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
          (innerSL ℝ v)))
      ((SmoothForm.selfDualPart o F).val x))

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- `contMDiff_alternatingFormInner` needs `C^(∞ + 1)` charts. -/
local instance : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)

omit [T2Space M] [I.Boundaryless] in
include hTs hframe hF hθF hq in
/-- **The integrated twisting term.** Under the curvature equation, the twisting term of the
energy identity of `∇ + θ ⊗ J` integrates to `2 ∫_M ⟨ds ∧ ι_T F, F⁺⟩ vol`, where
`ds = ⟪T, ·⟫`. -/
private theorem integral_inner_clifford_sum_mextDeriv_eq {ds : RoughForm I M ℝ 1}
    (hds : ∀ x, ds x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0 (innerSL ℝ (T x))) :
    ∫ x, ⟪σ x, c x (T x) (c x (∑ i, mextDeriv θ.val x ![T x, e i x] • e i x) (J x (σ x)))⟫
        ∂riemannianVolume I M =
      2 * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) 2
        ((ds.wedge (RoughForm.interior T F.val)) x) ((SmoothForm.selfDualPart o F).val x) •
          riemannianVolumeForm o x) := by
  have hpt (x : M) :
      ⟪σ x, c x (T x) (c x (∑ i, mextDeriv θ.val x ![T x, e i x] • e i x) (J x (σ x)))⟫ =
        2 * alternatingFormInner (TangentSpace I x) 2
          ((ds.wedge (RoughForm.interior T F.val)) x) ((SmoothForm.selfDualPart o F).val x) := by
    obtain ⟨b, hb, hbe⟩ := hframe x
    rw [inner_clifford_sum_mextDeriv_eq o b hb hbe θ F (fun i ↦ hθF i x) (hq x),
      RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def, hds]
  -- The one-form `ds = ⟪T, ·⟫` is smooth, so the integrand is continuous.
  have hds' : IsSmoothForm I ∞ ds := by
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace I y)
    have hg (x : M) : g.inner x (T x) = innerSL ℝ (T x) := by
      ext w
      simp only [g, ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      -- `RiemannianBundle` installs `RiemannianBundle.g.inner` as the fibre `Inner.inner`.
      rfl
    simp only [funext hds, ← hg]
    exact isSmoothForm_ofSubsingleton_iff.2 (g.contMDiff.clm_bundle_apply hTs)
  let dsF : SmoothForm I M ℝ 1 := ⟨ds, hds'.mem_smoothBundleForms⟩
  let ιF : SmoothForm I M ℝ 1 :=
    ⟨RoughForm.interior T F.val, (F.isSmoothForm.interior hTs).mem_smoothBundleForms⟩
  have hcont := ((SmoothForm.wedge dsF ιF).isSmoothForm.contMDiff_alternatingFormInner
    (SmoothForm.selfDualPart o F).isSmoothForm).continuous
  rw [SmoothForm.coe_wedge] at hcont
  rw [integral_congr_ae (.of_forall hpt), integral_const_mul,
    integralTopForm_smul_riemannianVolumeForm o hcont
      (hasCompactSupport_alternatingFormInner_right _ ((mem_compactlySupportedForms I).mp
        (SmoothForm.selfDualPart_mem_compactlySupportedForms o hF)))]

include hc hskew hcomp hcov hcl hJs hJskew hJc hJpar hTs hTpar hT1 he hframe hbr hσ hσc hR hF hθF
  hq

/-- **The integrated energy identity of the unperturbed Seiberg–Witten equations on a product.**
Let `∇' = ∇ + θ ⊗ J` be a Dirac connection twisted by a smooth one-form `θ`, on an oriented
Riemannian four-manifold with a parallel unit field `T` completed to an orthonormal frame
`T, e₁, …, eₖ` of commuting smooth fields, with the curvature of `∇` vanishing along `T`. Let `F`
be a compactly supported smooth two-form with `ι_T F = 2 ι_T dθ`, and let the compactly supported
smooth section `σ` satisfy the curvature equation `F⁺ = q(σ)`, in the form
`⟪σ, c(T) c(v) J σ⟫ = 4 ⟨ds ∧ v♭, F⁺⟩` for `v ⊥ T`, where `ds = ⟪T, ·⟫`. Then

`∫ ‖D' σ‖² = ∫ ‖∇'_T σ‖² + ∫ ‖B'_T σ‖² + ∫ |ι_T F|² + (∫_M F ∧ F) / 2`

for the Riemannian volume. -/
theorem integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge :
    ∫ x, ‖(cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x‖ ^ 2
        ∂riemannianVolume I M =
      ∫ x, ‖cov.addOneForm (smulRightOneForm θ J) σ x (T x)‖ ^ 2 ∂riemannianVolume I M +
        ∫ x, ‖(cov.addOneForm (smulRightOneForm θ J)).transverseDiracOperator c T σ x‖ ^ 2
          ∂riemannianVolume I M +
        ∫ x, alternatingFormInner (TangentSpace I x) 1 (RoughForm.interior T F.val x)
          (RoughForm.interior T F.val x) ∂riemannianVolume I M +
        integralTopForm o (RoughForm.wedge F.val F.val) / 2 := by
  -- `|ι_T F|²` is continuous and supported in the compact support of `F`.
  have hιs : IsSmoothForm I ∞ (RoughForm.interior T F.val) := F.isSmoothForm.interior hTs
  have hι := (hιs.contMDiff_alternatingFormInner hιs).continuous
  have hιc := hasCompactSupport_alternatingFormInner_left
    (RoughForm.isCompact_tsupport_interior T ((mem_compactlySupportedForms I).mp hF))
    (RoughForm.interior T F.val)
  rw [IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq θ hc hskew
      hcomp hcov hcl hJs hJskew hJc hJpar hTs hTpar hT1 e he hframe hbr hσ hσc hR,
    integral_inner_clifford_sum_mextDeriv_eq θ hTs e hframe o hF hθF hq fun _ ↦ rfl,
    SmoothForm.two_mul_integralTopForm_inner_wedge_interior_selfDualPart o hT1 hTs
      (fun _ ↦ rfl) hF,
    integralTopForm_smul_riemannianVolumeForm o hι hιc]
  ring

/-- **Vanishing from the integrated energy identity.** Under the hypotheses of
`TauCeti.SeibergWitten.integral_norm_diracOperator_sq_eq_add_integralTopForm_wedge`, if moreover
`σ` solves the Dirac equation `D' σ = 0` and `∫_M F ∧ F ≥ 0`, then `ι_T F = 0` and
`∫_M F ∧ F = 0`. -/
theorem interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero
    (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x = 0)
    (hpos : 0 ≤ integralTopForm o (RoughForm.wedge F.val F.val)) :
    RoughForm.interior T F.val = 0 ∧ integralTopForm o (RoughForm.wedge F.val F.val) = 0 := by
  -- With `D' σ = 0`, the twisting term is `-(∫ ‖∇'_T σ‖² + ∫ ‖B'_T σ‖²) ≤ 0`.
  have h := IsMetricCompatible.integral_norm_diracOperator_addOneForm_smulRightOneForm_sq_eq θ hc
    hskew hcomp hcov hcl hJs hJskew hJc hJpar hTs hTpar hT1 e he hframe hbr hσ hσc hR
  rw [integral_inner_clifford_sum_mextDeriv_eq θ hTs e hframe o hF hθF hq fun _ ↦ rfl] at h
  simp only [hD, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero] at h
  have h₁ : 0 ≤ ∫ x, ‖cov.addOneForm (smulRightOneForm θ J) σ x (T x)‖ ^ 2
      ∂riemannianVolume I M := integral_nonneg fun _ ↦ sq_nonneg _
  have h₂ : 0 ≤ ∫ x, ‖(cov.addOneForm (smulRightOneForm θ J)).transverseDiracOperator c T σ x‖ ^ 2
      ∂riemannianVolume I M := integral_nonneg fun _ ↦ sq_nonneg _
  exact SmoothForm.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_integralTopForm_nonpos o
    hT1 hTs (fun _ ↦ rfl) hF (by linarith) hpos

end Integral

end TauCeti.SeibergWitten
