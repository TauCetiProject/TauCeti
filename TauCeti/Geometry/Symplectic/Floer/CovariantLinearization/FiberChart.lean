/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Frame
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap

/-!
# The Floer equation in a chart along a map

In a manifold `M` there is no addition of maps, so to study the solutions of the Floer equation

`F(u) = ∂_s u - X_{K_s}(u) + J(u) (∂_t u - X_{K_t}(u)) = 0`

near a map `u₀` one uses a **fibre chart** along `u₀`: a map `Φ : ℝ × ℝ → F → M` with
`Φ z 0 = u₀ z`, whose restrictions `Φ z` are local diffeomorphisms near `0`, for instance
`Φ z y = exp_{u₀ z} (A z y)` for a frame `A` along `u₀`. Maps near `u₀` are then
`u z = Φ z (ξ z)` for functions `ξ` with values in the fixed vector space `F`. This file computes
the Floer equation and its covariant linearization in terms of `ξ`, for an arbitrary `Φ`.

* `TauCeti.Floer.fiberChartFrame I Φ z y : F → T_{Φ z y} M` is the derivative of `Φ z` at
  `y`, and `TauCeti.Floer.fiberChartStructure J Φ z y` and
  `TauCeti.SmoothTwoForm.fiberChartZerothOrder` are the structure `J` and the Floer operator of the
  map `w ↦ Φ w y`, both read in this frame. Where the frame is invertible,
  `TauCeti.Floer.fiberChartStructure_eq_iff` characterizes the former, and
  `TauCeti.SmoothTwoForm.fiberChartZerothOrder_eq_zero_iff` says that the latter vanishes exactly
  where `w ↦ Φ w y` solves the Floer equation. The frame of a `C¹` chart is continuous along
  `z ↦ Φ z y` (`TauCeti.Floer.continuousOn_fiberChartFrame_apply`).
* `TauCeti.Floer.fiberChartStructure_mul_self`, `TauCeti.Floer.fiberChartStructure_apply_eq_I_smul`
  and `TauCeti.Floer.norm_fiberChartStructure_le_one`: the structure in the chart squares to `-1` if
  `J` does, and where the frame carries `i` to `J` it is multiplication by `i`, of norm at most one.
* `TauCeti.Floer.contDiffAt_uncurry_fiberChartStructure` and
  `TauCeti.SmoothTwoForm.contDiffAt_uncurry_fiberChartZerothOrder`: both are `C^m` in `(z, y)`
  jointly, for a `C^(m+1)` chart and `C^m` data.
* `TauCeti.SmoothTwoForm.floerOperator_fiberChart`: where the frame is invertible,
  `F(Φ(·, ξ)) = Φ' (ξ_s + A(z, ξ) ξ_t + G(z, ξ))`
  with `A = fiberChartStructure J Φ` and `G = fiberChartZerothOrder`. The Floer equation is a
  quasilinear first-order equation for `ξ`.
* `TauCeti.SmoothTwoForm.floerOperator_fiberChart_eq_zero_iff_orthonormalJet`: in the orthonormal
  frame of a conformal metric `ρ (ds² + dt²)` the Floer equation reads
  `ξ_s + A(z, ξ) ξ_t + ρ^(-1/2) G(z, ξ) = 0`, where `(ξ, ξ_s, ξ_t)` is the orthonormal jet, at
  points where the frame is invertible and `Φ` and `ξ` are differentiable.
* `TauCeti.SmoothTwoForm.fiberChartZerothOrder_add_sum_mul`: adding `∑ cᵢ δKᵢ` to `K_s` subtracts
  the fields `∑ cᵢ X_{δKᵢ}`, read in the frame, from `G`.
* `TauCeti.Floer.differentiableAt_fiberChartStructure` and
  `TauCeti.SmoothTwoForm.differentiableAt_fiberChartZerothOrder`: for a `C²` chart, `A` and `G` are
  differentiable in the fibre where `J` and the Hamiltonian fields are.
* `TauCeti.SmoothTwoForm.floerLinearization_fiberChart`: at a solution, the linearization of the
  quasilinear equation at `ξ`, in the direction `η`, is the covariant linearization of the Floer
  operator (`TauCeti.SmoothTwoForm.floerLinearization`) on the vector field `Φ' η`. In particular
  the fibre derivative of `G` along a solution `Φ(·, y)` is the zeroth-order coefficient of the
  linearized operator in the frame
  (`TauCeti.SmoothTwoForm.fderiv_fiberChartZerothOrder_eq_floerFrameCoeff`), also after
  multiplication by a scalar, such as a factor of a conformal weight
  (`TauCeti.SmoothTwoForm.fderiv_const_smul_fiberChartZerothOrder_eq_smul_floerFrameCoeff`).

**Proof of the linearization formula.** The covariant linearization is the covariant derivative
along `a ↦ Φ z (ξ z + a η z)` of the Floer operators of the maps `Φ(·, ξ + a η)`. By the first
formula this is the derivative of `Φ' L(a)` for a curve `L` in `F` with `L(0) = 0`, so the
derivative of the frame does not contribute and the result is `Φ' L'(0)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 (linearization of the operator in a chart
  along a map) and Section 8.1 (perturbed pseudoholomorphic curves).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function
open TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.Floer

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Frame

variable (I) in
/-- The **frame of a fibre chart** `Φ : ℝ × ℝ → F → M`: the derivative at `y` of the map `Φ z`, a
linear map from the model space `F` to the tangent space of `M` at `Φ z y`. -/
def fiberChartFrame (Φ : ℝ × ℝ → F → M) (z : ℝ × ℝ) (y : F) : F →L[ℝ] TangentSpace I (Φ z y) :=
  mfderiv 𝓘(ℝ, F) I (Φ z) y

variable (I) in
/-- The frame of a fibre chart is the derivative of the restriction of the chart to a fibre. -/
theorem fiberChartFrame_def (Φ : ℝ × ℝ → F → M) (z : ℝ × ℝ) (y : F) :
    fiberChartFrame I Φ z y = mfderiv 𝓘(ℝ, F) I (Φ z) y :=
  (rfl)

variable {Φ : ℝ × ℝ → F → M} {ξ : ℝ × ℝ → F} {z : ℝ × ℝ}

/-- The frame of a fibre chart is the derivative of `(z, y) ↦ Φ z y` in the fibre directions. -/
theorem fiberChartFrame_apply {y : F}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (z, y)) (v : F) :
    fiberChartFrame I Φ z y v =
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (z, y) ((0 : ℝ × ℝ), v) := by
  -- The model of `(ℝ × ℝ) × F` is the product of the models of the factors.
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hΦ ⊢
  exact (hΦ.mfderiv_uncurry_apply_zero_mk v).symm

/-- The frame of a `C^n` fibre chart is `C^m` in `(z, y)`, for `m + 1 ≤ n`, as a family of maps into
the tangent bundle. -/
theorem contMDiffAt_fiberChartFrame_apply [IsManifold I 1 M] {m n : WithTop ℕ∞}
    {q : (ℝ × ℝ) × F} (hΦ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I n (uncurry Φ) q) (hmn : m + 1 ≤ n)
    (v : F) :
    ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I.tangent m
      (fun q ↦ (⟨Φ q.1 q.2, fiberChartFrame I Φ q.1 q.2 v⟩ : TangentBundle I M)) q := by
  have hev : ∀ᶠ q' in 𝓝 q, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) q' :=
    (hΦ.of_le (le_add_self.trans hmn)).eventually_mdifferentiableAt one_ne_zero
  refine (ContMDiffAt.mfderiv_apply_modelSpace (b := id) (s := fun _ ↦ ((0 : ℝ × ℝ), v)) hΦ
    contDiffAt_id contDiffAt_const hmn).congr_of_eventuallyEq (hev.mono fun q' hq ↦ ?_)
  exact congrArg (TotalSpace.mk' E (Φ q'.1 q'.2)) (fiberChartFrame_apply hq v)

/-- The frame of a `C¹` fibre chart is continuous along `z ↦ Φ z y`, for a fixed fibre point `y`, as
a family of maps into the tangent bundle. -/
theorem continuousOn_fiberChartFrame_apply [IsManifold I 1 M] {U : Set (ℝ × ℝ)} {B : Set F}
    (hU : IsOpen U) (hB : IsOpen B)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I 1 (uncurry Φ) (U ×ˢ B)) {y : F} (hy : y ∈ B) (v : F) :
    ContinuousOn (fun z ↦ (⟨Φ z y, fiberChartFrame I Φ z y v⟩ : TangentBundle I M)) U :=
  fun z hz ↦ ((contMDiffAt_fiberChartFrame_apply (m := 0)
    (hΦ.contMDiffAt ((hU.prod hB).mem_nhds ⟨hz, hy⟩)) (by simp) v).continuousAt.comp
      (f := fun z : ℝ × ℝ ↦ (z, y)) (by fun_prop)).continuousWithinAt

/-- The velocity of `t ↦ Φ (a t) y`, for a fixed fibre point `y`, is the derivative of
`(z, y) ↦ Φ z y` in the direction of the velocity of `a`. -/
private theorem curveVelocity_fiberChart_const {a : ℝ → ℝ × ℝ} {t₀ : ℝ} {v : ℝ × ℝ} {y : F}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (a t₀, y)) (ha : HasDerivAt a v t₀) :
    curveVelocity I (fun t ↦ Φ (a t) y) t₀ =
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (a t₀, y) (v, (0 : F)) := by
  -- The model of `(ℝ × ℝ) × F` is the product of the models of the factors.
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hΦ ⊢
  exact hΦ.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero ha

/-- The velocity of `t ↦ Φ (a t) (ξ (a t))` is the velocity with `ξ` frozen plus the frame applied
to the derivative of `ξ`. -/
private theorem curveVelocity_fiberChart {a : ℝ → ℝ × ℝ} {t₀ : ℝ} {v : ℝ × ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (a t₀, ξ (a t₀)))
    (hξ : DifferentiableAt ℝ ξ (a t₀)) (ha : HasDerivAt a v t₀) :
    curveVelocity I (fun t ↦ Φ (a t) (ξ (a t))) t₀ =
      curveVelocity I (fun t ↦ Φ (a t) (ξ (a t₀))) t₀ +
        fiberChartFrame I Φ (a t₀) (ξ (a t₀)) (fderiv ℝ ξ (a t₀) v) := by
  have hξa : HasDerivAt (fun t ↦ ξ (a t)) (fderiv ℝ ξ (a t₀) v) t₀ :=
    hξ.hasFDerivAt.comp_hasDerivAt t₀ ha
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × F) I (fun p : ℝ × F ↦ Φ (a p.1) p.2) (t₀, ξ (a t₀)) :=
    hΦ.comp (t₀, ξ (a t₀)) (f := fun p : ℝ × F ↦ (a p.1, p.2))
      ((ha.differentiableAt.comp (t₀, ξ (a t₀)) differentiableAt_fst).prodMk
        differentiableAt_snd).mdifferentiableAt
  -- The model of `ℝ × F` is the product of the models of the factors.
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hf
  rw [fiberChartFrame_def, ← hξa.deriv, ← curveVelocity_eq_deriv]
  exact curveVelocity_apply_curve (f := fun t ↦ Φ (a t)) (γ := fun t ↦ ξ (a t)) hf
    hξa.differentiableAt.mdifferentiableAt

end Frame

variable (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)

/-- The endomorphisms `J` of the tangent spaces read in the frame of a fibre chart: the endomorphism
`Φ'⁻¹ J Φ'` of the model space at the point `(z, y)`. -/
def fiberChartStructure (Φ : ℝ × ℝ → F → M) (z : ℝ × ℝ) (y : F) : F →L[ℝ] F :=
  (fiberChartFrame I Φ z y).inverse.comp ((J z (Φ z y)).comp (fiberChartFrame I Φ z y))

/-- The endomorphisms `J` read in the frame of a fibre chart, as a composition. -/
theorem fiberChartStructure_def (Φ : ℝ × ℝ → F → M) (z : ℝ × ℝ) (y : F) :
    fiberChartStructure J Φ z y =
      (fiberChartFrame I Φ z y).inverse.comp ((J z (Φ z y)).comp (fiberChartFrame I Φ z y)) :=
  (rfl)

/-- Where the frame is invertible it intertwines `fiberChartStructure` with `J`. -/
theorem fiberChartFrame_fiberChartStructure_apply {Φ : ℝ × ℝ → F → M} {z : ℝ × ℝ} {y : F}
    (hi : (fiberChartFrame I Φ z y).IsInvertible) (v : F) :
    fiberChartFrame I Φ z y (fiberChartStructure J Φ z y v) =
      J z (Φ z y) (fiberChartFrame I Φ z y v) :=
  hi.self_apply_inverse _

/-- Where the frame is invertible, `fiberChartStructure` is the only endomorphism of the model space
which the frame intertwines with `J`. -/
theorem fiberChartStructure_eq_iff {Φ : ℝ × ℝ → F → M} {z : ℝ × ℝ} {y : F}
    (hi : (fiberChartFrame I Φ z y).IsInvertible) {T : F →L[ℝ] F} :
    fiberChartStructure J Φ z y = T ↔
      ∀ v, J z (Φ z y) (fiberChartFrame I Φ z y v) = fiberChartFrame I Φ z y (T v) := by
  simp only [← fiberChartFrame_fiberChartStructure_apply J hi, hi.injective.eq_iff,
    ContinuousLinearMap.ext_iff]

/-- Where the frame is invertible and `J` squares to `-1`, so does `fiberChartStructure`. -/
theorem fiberChartStructure_mul_self {Φ : ℝ × ℝ → F → M} {z : ℝ × ℝ} {y : F}
    (hi : (fiberChartFrame I Φ z y).IsInvertible)
    (hJ : ∀ v, J z (Φ z y) (J z (Φ z y) v) = -v) :
    fiberChartStructure J Φ z y * fiberChartStructure J Φ z y = -1 := by
  refine ContinuousLinearMap.ext fun v ↦ hi.injective ?_
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    fiberChartFrame_fiberChartStructure_apply J hi, fiberChartFrame_fiberChartStructure_apply J hi,
    hJ]
  simp

section Complex

variable {J} [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {Φ : ℝ × ℝ → F → M} {z : ℝ × ℝ} {y : F}

/-- Where the frame is invertible and carries `i` to `J`, `fiberChartStructure` is multiplication by
`i`. -/
theorem fiberChartStructure_apply_eq_I_smul (hi : (fiberChartFrame I Φ z y).IsInvertible)
    (hJΦ : ∀ v, J z (Φ z y) (fiberChartFrame I Φ z y v) =
      fiberChartFrame I Φ z y (Complex.I • v)) (v : F) :
    fiberChartStructure J Φ z y v = Complex.I • v :=
  congr($((fiberChartStructure_eq_iff J hi (T := ContinuousLinearMap.lsmul ℝ ℂ Complex.I)).2 hJΦ) v)

/-- Where the frame is invertible and carries `i` to `J`, `fiberChartStructure` has norm at most
`1`. -/
theorem norm_fiberChartStructure_le_one (hi : (fiberChartFrame I Φ z y).IsInvertible)
    (hJΦ : ∀ v, J z (Φ z y) (fiberChartFrame I Φ z y v) =
      fiberChartFrame I Φ z y (Complex.I • v)) :
    ‖fiberChartStructure J Φ z y‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [fiberChartStructure_apply_eq_I_smul hi hJΦ, norm_smul, Complex.norm_I]

end Complex

section Differentiability

variable {Φ : ℝ × ℝ → F → M} {z : ℝ × ℝ} {y : F}

/-- The restriction of a `C²` fibre chart to a fibre, followed by the derivative of the chart in a
fixed direction, is differentiable into the tangent bundle. -/
private theorem mdifferentiableAt_mfderiv_uncurry_apply [IsManifold I 1 M]
    (hΦ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (z, y)) (v : (ℝ × ℝ) × F) :
    MDifferentiableAt 𝓘(ℝ, F) I.tangent (fun y' ↦ (⟨Φ z y',
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (z, y') v⟩ : TangentBundle I M)) y :=
  (ContMDiffAt.mfderiv_apply_modelSpace (n := 1) (b := fun y' ↦ (z, y')) (s := fun _ ↦ v) hΦ
    (contDiffAt_const.prodMk contDiffAt_id) contDiffAt_const (by norm_num)).mdifferentiableAt
      one_ne_zero

/-- The frame of a `C²` fibre chart is differentiable in the fibre variable. -/
private theorem mdifferentiableAt_fiberChartFrame_apply [IsManifold I 1 M]
    (hΦ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (z, y)) (v : F) :
    MDifferentiableAt 𝓘(ℝ, F) I.tangent
      (fun y' ↦ (⟨Φ z y', fiberChartFrame I Φ z y' v⟩ : TangentBundle I M)) y :=
  ((contMDiffAt_fiberChartFrame_apply (m := 1) hΦ (by norm_num) v).comp y
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt).mdifferentiableAt one_ne_zero

/-- **The structure in a fibre chart is differentiable in the fibre.** If the chart is `C²` with
invertible frame at `(z, y)` and `J z` is differentiable at `Φ z y`, then
`fiberChartStructure J Φ z` is differentiable at `y`. -/
theorem differentiableAt_fiberChartStructure [IsManifold I 1 M] [FiniteDimensional ℝ F]
    (hΦ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (z, y))
    (hi : (fiberChartFrame I Φ z y).IsInvertible)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (Φ z y)) :
    DifferentiableAt ℝ (fiberChartStructure J Φ z) y := by
  have hframe := mdifferentiableAt_fiberChartFrame_apply hΦ
  have hb : MDifferentiableAt 𝓘(ℝ, F) I (Φ z) y :=
    ((mdifferentiableAt_totalSpace_iff I _).1 (hframe 0)).1
  refine differentiableAt_clm_apply.2 fun v ↦ mdifferentiableAt_iff_differentiableAt.1 ?_
  exact MDifferentiableAt.inverse_frame_apply (V := TangentSpace I) (IB := I) (b := Φ z)
    (Φ := fiberChartFrame I Φ z) (MDifferentiableAt.clm_bundle_apply (E₁ := TangentSpace I)
      (E₂ := TangentSpace I) (b := Φ z) (ϕ := fun y' ↦ J z (Φ z y')) (hJ.comp y hb) (hframe v))
    hframe hi

/-- **The structure in a fibre chart is jointly regular.** If the chart is `C^n` with invertible
frame at `(z, y)` and `J` is a `C^m` family of endomorphisms of the tangent spaces, for `m + 1 ≤ n`,
then `fiberChartStructure J Φ` is `C^m` in `(z, y)`. -/
theorem contDiffAt_uncurry_fiberChartStructure [IsManifold I 1 M] [FiniteDimensional ℝ F]
    {m n : WithTop ℕ∞} {q : (ℝ × ℝ) × F}
    (hΦ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I n (uncurry Φ) q) (hmn : m + 1 ≤ n)
    (hi : (fiberChartFrame I Φ q.1 q.2).IsInvertible)
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (J p.1 p.2))
      (q.1, Φ q.1 q.2)) :
    ContDiffAt ℝ m (uncurry (fiberChartStructure J Φ)) q := by
  have hframe := contMDiffAt_fiberChartFrame_apply hΦ hmn
  refine (contMDiffAt_clm_apply.2 fun v ↦ ?_).contDiffAt
  exact ContMDiffAt.inverse_frame_apply (V := TangentSpace I) (IB := I)
    (b := fun q : (ℝ × ℝ) × F ↦ Φ q.1 q.2) (Φ := fun q ↦ fiberChartFrame I Φ q.1 q.2)
    (ContMDiffAt.clm_bundle_apply (E₁ := TangentSpace I) (E₂ := TangentSpace I)
      (b := fun q : (ℝ × ℝ) × F ↦ Φ q.1 q.2) (ϕ := fun q ↦ J q.1 (Φ q.1 q.2))
      (hJ.comp q (contDiffAt_fst.contMDiffAt.prodMk (hΦ.of_le (le_self_add.trans hmn))))
      (hframe v)) hframe hi

end Differentiability
end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open TauCeti.ConformalSobolev TauCeti.Floer

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)

variable [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)

/-- The **zeroth-order term of the Floer equation in a fibre chart**: at `(z, y)`, the value at `z`
of the Floer operator of the map `w ↦ Φ w y`, read in the frame. -/
def fiberChartZerothOrder (Φ : ℝ × ℝ → F → M) (z : ℝ × ℝ) (y : F) : F :=
  (fiberChartFrame I Φ z y).inverse (ω.floerOperator J Ks Kt (fun w ↦ Φ w y) z)

/-- The zeroth-order term in a fibre chart, as the Floer operator of `w ↦ Φ w y` read in the
frame. -/
theorem fiberChartZerothOrder_def (Φ : ℝ × ℝ → F → M) (z : ℝ × ℝ) (y : F) :
    ω.fiberChartZerothOrder J Ks Kt Φ z y =
      (fiberChartFrame I Φ z y).inverse (ω.floerOperator J Ks Kt (fun w ↦ Φ w y) z) :=
  (rfl)

variable {Φ : ℝ × ℝ → F → M} {ξ : ℝ × ℝ → F} {z : ℝ × ℝ}

/-- Where the frame is invertible it carries `fiberChartZerothOrder` to the Floer operator of the
map `w ↦ Φ w y`. -/
theorem fiberChartFrame_fiberChartZerothOrder {y : F}
    (hi : (fiberChartFrame I Φ z y).IsInvertible) :
    fiberChartFrame I Φ z y (ω.fiberChartZerothOrder J Ks Kt Φ z y) =
      ω.floerOperator J Ks Kt (fun w ↦ Φ w y) z :=
  hi.self_apply_inverse _

/-- Where the frame is invertible, `fiberChartZerothOrder` vanishes if and only if the map
`w ↦ Φ w y` solves the Floer equation. -/
theorem fiberChartZerothOrder_eq_zero_iff {y : F}
    (hi : (fiberChartFrame I Φ z y).IsInvertible) :
    ω.fiberChartZerothOrder J Ks Kt Φ z y = 0 ↔
      ω.floerOperator J Ks Kt (fun w ↦ Φ w y) z = 0 := by
  rw [← ω.fiberChartFrame_fiberChartZerothOrder J Ks Kt hi, map_eq_zero_iff _ hi.injective]

variable {J Ks Kt} in
/-- Where the frame is invertible and the map `w ↦ Φ w y` solves the Floer equation, the multiples
of `fiberChartZerothOrder`, such as its rescaling by a conformal weight, vanish. -/
theorem smul_fiberChartZerothOrder_eq_zero {y : F}
    (hi : (fiberChartFrame I Φ z y).IsInvertible)
    (hF : ω.floerOperator J Ks Kt (fun w ↦ Φ w y) z = 0) (c : ℝ) :
    c • ω.fiberChartZerothOrder J Ks Kt Φ z y = 0 := by
  rw [(ω.fiberChartZerothOrder_eq_zero_iff J Ks Kt hi).2 hF, smul_zero]

/-- **The Floer operator in a fibre chart.** For `u w = Φ w (ξ w)`, at a point where the frame is
invertible, `F(u) = Φ' (ξ_s + A(z, ξ) ξ_t + G(z, ξ))` with `A = fiberChartStructure J Φ` and
`G = ω.fiberChartZerothOrder J Ks Kt Φ`. -/
theorem floerOperator_fiberChart
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (z, ξ z))
    (hi : (fiberChartFrame I Φ z (ξ z)).IsInvertible) (hξ : DifferentiableAt ℝ ξ z) :
    ω.floerOperator J Ks Kt (fun w ↦ Φ w (ξ w)) z =
      fiberChartFrame I Φ z (ξ z) (fderiv ℝ ξ z (1, 0) +
        fiberChartStructure J Φ z (ξ z) (fderiv ℝ ξ z (0, 1)) +
          ω.fiberChartZerothOrder J Ks Kt Φ z (ξ z)) := by
  have h₁ := curveVelocity_fiberChart (I := I) (Φ := Φ) (ξ := ξ) hΦ hξ
    (hasDerivAt_prodMk_left z.1 z.2)
  have h₂ := curveVelocity_fiberChart (I := I) (Φ := Φ) (ξ := ξ) hΦ hξ
    (hasDerivAt_prodMk_right z.1 z.2)
  rw [map_add, map_add, fiberChartFrame_fiberChartStructure_apply J hi,
    ω.fiberChartFrame_fiberChartZerothOrder J Ks Kt hi, floerOperator_def, floerOperator_def]
  rw [h₁, h₂]
  simp only [map_add, map_sub]
  abel

/-- **The Floer equation in a fibre chart, in the orthonormal frame of a conformal metric.** At a
point `z` where the weight `ρ` is positive, `ξ` is differentiable, `Φ` is differentiable at
`(z, ξ z)` and the frame there is invertible, the map `w ↦ Φ w (ξ w)` solves the Floer equation if
and only if the orthonormal jet `(ξ, ξ_s, ξ_t)` of `ξ` satisfies
`ξ_s + A(z, ξ) ξ_t + ρ^(-1/2) G(z, ξ) = 0`, with `A = fiberChartStructure J Φ` and
`G = ω.fiberChartZerothOrder J Ks Kt Φ`. -/
theorem floerOperator_fiberChart_eq_zero_iff_orthonormalJet {ρ : ℝ × ℝ → ℝ} (hρ : 0 < ρ z)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (z, ξ z))
    (hi : (fiberChartFrame I Φ z (ξ z)).IsInvertible) (hξ : DifferentiableAt ℝ ξ z) :
    ω.floerOperator J Ks Kt (fun w ↦ Φ w (ξ w)) z = 0 ↔
      (orthonormalJet ρ ξ z).2.1 + fiberChartStructure J Φ z (ξ z) (orthonormalJet ρ ξ z).2.2 +
        (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z (ξ z) = 0 := by
  rw [ω.floerOperator_fiberChart J Ks Kt hΦ hi hξ, map_eq_zero_iff _ hi.injective,
    orthonormalJet_apply]
  simp only [map_smul, ← smul_add]
  exact (smul_eq_zero_iff_right (inv_ne_zero (Real.sqrt_pos.2 hρ).ne')).symm

/-- **Hamiltonian perturbations in a fibre chart.** Adding `∑ cᵢ δKᵢ` to the component `K_s` of the
perturbation subtracts `∑ cᵢ Φ'⁻¹ X_{δKᵢ}` from the zeroth-order term. No invertibility of the frame
is needed. -/
theorem fiberChartZerothOrder_add_sum_mul {ι : Type*} [Fintype ι] {δK : ι → ℝ × ℝ → M → ℝ} {y : F}
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks z) (Φ z y))
    (hδK : ∀ i, MDifferentiableAt I 𝓘(ℝ) (δK i z) (Φ z y)) (c : ι → ℝ) :
    ω.fiberChartZerothOrder J (fun w x ↦ Ks w x + ∑ i, c i * δK i w x) Kt Φ z y =
      ω.fiberChartZerothOrder J Ks Kt Φ z y - ∑ i, c i •
        (fiberChartFrame I Φ z y).inverse (ω.hamiltonianVectorField (δK i z) (Φ z y)) := by
  have hX : ω.hamiltonianVectorField (fun x ↦ Ks z x + ∑ i, c i * δK i z x) (Φ z y) =
      ω.hamiltonianVectorField (Ks z) (Φ z y) +
        ∑ i, c i • ω.hamiltonianVectorField (δK i z) (Φ z y) := by
    have hs (i : ι) : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ c i * δK i z x) (Φ z y) :=
      (hδK i).const_smul (c i)
    have hsum : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ ∑ i, c i * δK i z x) (Φ z y) := by
      simpa only [Finset.sum_fn] using MDifferentiableAt.sum (t := Finset.univ) fun i _ ↦ hs i
    refine (hamiltonianVectorField_add hKs hsum).trans ?_
    rw [hamiltonianVectorField_fun_sum fun i _ ↦ hs i]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ ω.hamiltonianVectorField_const_smul _ _)
  simp only [fiberChartZerothOrder, floerOperator_def, hX, ← map_smul, ← map_sum, ← map_sub]
  congr 1
  abel

/-- The zeroth-order term in a fibre chart, in terms of the derivative of `(z, y) ↦ Φ z y`. -/
private theorem fiberChartZerothOrder_eq_inverse_mfderiv {q : (ℝ × ℝ) × F}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) q) :
    ω.fiberChartZerothOrder J Ks Kt Φ q.1 q.2 =
      (fiberChartFrame I Φ q.1 q.2).inverse
          (mfderiv 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) q ((1, 0), 0)) -
        (fiberChartFrame I Φ q.1 q.2).inverse (ω.hamiltonianVectorField (Ks q.1) (Φ q.1 q.2)) +
      ((fiberChartFrame I Φ q.1 q.2).inverse (J q.1 (Φ q.1 q.2)
          (mfderiv 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) q ((0, 1), 0))) -
        (fiberChartFrame I Φ q.1 q.2).inverse
          (J q.1 (Φ q.1 q.2) (ω.hamiltonianVectorField (Kt q.1) (Φ q.1 q.2)))) := by
  obtain ⟨z, y⟩ := q
  have hs : curveVelocity I (fun s ↦ Φ (s, z.2) y) z.1 =
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (z, y) ((1, 0), 0) :=
    curveVelocity_fiberChart_const (a := fun s ↦ (s, z.2)) hΦ (hasDerivAt_prodMk_left z.1 z.2)
  have ht : curveVelocity I (fun t ↦ Φ (z.1, t) y) z.2 =
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (z, y) ((0, 1), 0) :=
    curveVelocity_fiberChart_const (a := fun t ↦ (z.1, t)) hΦ (hasDerivAt_prodMk_right z.1 z.2)
  simp only [fiberChartZerothOrder_def, floerOperator_def, map_add, map_sub]
  rw [hs, ht]

section Differentiability

variable [FiniteDimensional ℝ F] {y : F}

/-- **The zeroth-order term in a fibre chart is differentiable in the fibre.** If the chart is `C²`
with invertible frame at `(z, y)`, and `J z` and the Hamiltonian fields of `Ks z` and `Kt z` are
differentiable at `Φ z y`, then `ω.fiberChartZerothOrder J Ks Kt Φ z` is differentiable at `y`. -/
theorem differentiableAt_fiberChartZerothOrder
    (hΦ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (z, y))
    (hi : (fiberChartFrame I Φ z y).IsInvertible)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (Φ z y))
    (hKs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (Φ z y))
    (hKt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (Φ z y)) :
    DifferentiableAt ℝ (ω.fiberChartZerothOrder J Ks Kt Φ z) y := by
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hframe := mdifferentiableAt_fiberChartFrame_apply hΦ
  have hb : MDifferentiableAt 𝓘(ℝ, F) I (Φ z) y :=
    ((mdifferentiableAt_totalSpace_iff I _).1 (hframe 0)).1
  -- Coordinates in the frame of differentiable fields along `Φ z`, and of their images under `J`.
  have hcoord {X : ∀ y', TangentSpace I (Φ z y')} (hX : MDifferentiableAt 𝓘(ℝ, F) I.tangent
      (fun y' ↦ (⟨Φ z y', X y'⟩ : TangentBundle I M)) y) :
      DifferentiableAt ℝ (fun y' ↦ (fiberChartFrame I Φ z y').inverse (X y')) y :=
    mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.inverse_frame_apply
      (V := TangentSpace I) (IB := I) (b := Φ z) (Φ := fiberChartFrame I Φ z) hX hframe hi)
  have hJX {X : ∀ y', TangentSpace I (Φ z y')} (hX : MDifferentiableAt 𝓘(ℝ, F) I.tangent
      (fun y' ↦ (⟨Φ z y', X y'⟩ : TangentBundle I M)) y) :
      DifferentiableAt ℝ (fun y' ↦ (fiberChartFrame I Φ z y').inverse (J z (Φ z y') (X y'))) y :=
    hcoord (MDifferentiableAt.clm_bundle_apply (E₁ := TangentSpace I) (E₂ := TangentSpace I)
      (b := Φ z) (ϕ := fun y' ↦ J z (Φ z y')) (hJ.comp y hb) hX)
  have hev : ∀ᶠ y' in 𝓝 y, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (z, y') :=
    (Continuous.prodMk_right z).continuousAt.eventually
      (hΦ.eventually_mdifferentiableAt two_ne_zero)
  refine (((hcoord (mdifferentiableAt_mfderiv_uncurry_apply hΦ ((1, 0), 0))).sub
    (hcoord (hKs.comp y hb))).add
      ((hJX (mdifferentiableAt_mfderiv_uncurry_apply hΦ ((0, 1), 0))).sub
        (hJX (hKt.comp y hb)))).congr_of_eventuallyEq (hev.mono fun y' hy' ↦ ?_)
  exact ω.fiberChartZerothOrder_eq_inverse_mfderiv J Ks Kt hy'

/-- **The zeroth-order term in a fibre chart is jointly regular.** If the chart is `C^n` with
invertible frame at `(z, y)`, and `J` and the Hamiltonian fields of `Ks` and `Kt` are `C^m` in the
point of the plane and the point of `M`, for `m + 1 ≤ n`, then `ω.fiberChartZerothOrder J Ks Kt Φ`
is `C^m` in `(z, y)`. -/
theorem contDiffAt_uncurry_fiberChartZerothOrder {m n : WithTop ℕ∞} {q : (ℝ × ℝ) × F}
    (hΦ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I n (uncurry Φ) q) (hmn : m + 1 ≤ n)
    (hi : (fiberChartFrame I Φ q.1 q.2).IsInvertible)
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (J p.1 p.2)) (q.1, Φ q.1 q.2))
    (hKs : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent m (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (Ks p.1) p.2⟩ : TangentBundle I M)) (q.1, Φ q.1 q.2))
    (hKt : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent m (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (Kt p.1) p.2⟩ : TangentBundle I M)) (q.1, Φ q.1 q.2)) :
    ContDiffAt ℝ m (uncurry (ω.fiberChartZerothOrder J Ks Kt Φ)) q := by
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hgraph : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) (𝓘(ℝ, ℝ × ℝ).prod I) m
      (fun q : (ℝ × ℝ) × F ↦ (q.1, Φ q.1 q.2)) q :=
    contDiffAt_fst.contMDiffAt.prodMk (hΦ.of_le (le_self_add.trans hmn))
  -- Coordinates in the frame of regular fields along the chart, and of their images under `J`.
  have hcoord {X : ∀ q : (ℝ × ℝ) × F, TangentSpace I (Φ q.1 q.2)}
      (hX : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I.tangent m
        (fun q ↦ (⟨Φ q.1 q.2, X q⟩ : TangentBundle I M)) q) :
      ContDiffAt ℝ m (fun q ↦ (fiberChartFrame I Φ q.1 q.2).inverse (X q)) q :=
    (ContMDiffAt.inverse_frame_apply (V := TangentSpace I) (IB := I)
      (b := fun q : (ℝ × ℝ) × F ↦ Φ q.1 q.2) (Φ := fun q ↦ fiberChartFrame I Φ q.1 q.2) hX
      (contMDiffAt_fiberChartFrame_apply hΦ hmn) hi).contDiffAt
  have hJX {X : ∀ q : (ℝ × ℝ) × F, TangentSpace I (Φ q.1 q.2)}
      (hX : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I.tangent m
        (fun q ↦ (⟨Φ q.1 q.2, X q⟩ : TangentBundle I M)) q) :
      ContDiffAt ℝ m
        (fun q ↦ (fiberChartFrame I Φ q.1 q.2).inverse (J q.1 (Φ q.1 q.2) (X q))) q :=
    hcoord (ContMDiffAt.clm_bundle_apply (E₁ := TangentSpace I) (E₂ := TangentSpace I)
      (b := fun q : (ℝ × ℝ) × F ↦ Φ q.1 q.2) (ϕ := fun q ↦ J q.1 (Φ q.1 q.2))
      (hJ.comp q hgraph) hX)
  have hd (v : ℝ × ℝ) : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I.tangent m (fun q ↦ (⟨Φ q.1 q.2,
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) q (v, (0 : F))⟩ : TangentBundle I M)) q :=
    ContMDiffAt.mfderiv_apply_modelSpace (b := id) (s := fun _ ↦ (v, (0 : F))) hΦ contDiffAt_id
      contDiffAt_const hmn
  have hev : ∀ᶠ q' in 𝓝 q, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) q' :=
    (hΦ.of_le (le_add_self.trans hmn)).eventually_mdifferentiableAt one_ne_zero
  refine (((hcoord (hd (1, 0))).sub (hcoord (hKs.comp q hgraph))).add
    ((hJX (hd (0, 1))).sub (hJX (hKt.comp q hgraph)))).congr_of_eventuallyEq
      (hev.mono fun q' hq' ↦ ?_)
  exact ω.fiberChartZerothOrder_eq_inverse_mfderiv J Ks Kt hq'

end Differentiability

section Linearization

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {η : ℝ × ℝ → F}

omit [FiniteDimensional ℝ F] in
/-- The derivative at `a = 0` of `v + a w + A(ζ a) (v' + a w') + G(ζ a)` along a curve `ζ`. -/
private theorem hasDerivAt_add_clm_apply_add {A : F → F →L[ℝ] F} {G : F → F} {ζ : ℝ → F} {y η : F}
    (hζ0 : ζ 0 = y) (hζ : HasDerivAt ζ η 0) (hA : DifferentiableAt ℝ A y)
    (hG : DifferentiableAt ℝ G y) (v w v' w' : F) :
    HasDerivAt (fun a : ℝ ↦ v + a • w + A (ζ a) (v' + a • w') + G (ζ a))
      (w + A y w' + fderiv ℝ A y η v' + fderiv ℝ G y η) 0 := by
  subst hζ0
  have hline (v w : F) : HasDerivAt (fun a : ℝ ↦ v + a • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  refine (((hline v w).add ((hA.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hζ).clm_apply
    (hline v' w'))).add (hG.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hζ)).congr_deriv ?_
  simp only [comp_apply, zero_smul, add_zero]
  abel

/-- The covariant derivative at `a = 0` of the Floer operators of the maps `Φ(·, ξ + a η)`. The
family `ζ a = ξ + a η` is a variable, so that `ζ 0` occurs in the type of the statement. -/
private theorem alongCurve_floerOperator_fiberChart
    (hΦ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (z, ξ z))
    (hi : ∀ᶠ y in 𝓝 (ξ z), (fiberChartFrame I Φ z y).IsInvertible)
    (hξ : DifferentiableAt ℝ ξ z) (hη : DifferentiableAt ℝ η z)
    (hF : ω.floerOperator J Ks Kt (fun w ↦ Φ w (ξ w)) z = 0)
    (hA : DifferentiableAt ℝ (fiberChartStructure J Φ z) (ξ z))
    (hG : DifferentiableAt ℝ (ω.fiberChartZerothOrder J Ks Kt Φ z) (ξ z)) {ζ : ℝ → ℝ × ℝ → F}
    (hζ : ζ = fun a w ↦ ξ w + a • η w) :
    alongCurve cov (fun a ↦ Φ z (ζ a z)) (fun a ↦ ω.floerOperator J Ks Kt (fun w ↦ Φ w (ζ a w)) z)
        0 = fiberChartFrame I Φ z (ζ 0 z) (fderiv ℝ η z (1, 0) +
      fiberChartStructure J Φ z (ξ z) (fderiv ℝ η z (0, 1)) +
        fderiv ℝ (fiberChartStructure J Φ z) (ξ z) (η z) (fderiv ℝ ξ z (0, 1)) +
          fderiv ℝ (ω.fiberChartZerothOrder J Ks Kt Φ z) (ξ z) (η z)) := by
  have : IsManifold I 2 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hζ0 : ζ 0 z = ξ z := by simp [hζ]
  have hζz : ContDiff ℝ 1 fun a ↦ ζ a z := by
    rw [hζ]
    fun_prop
  have hζz' : HasDerivAt (fun a ↦ ζ a z) (η z) 0 := by
    simpa [hζ] using ((hasDerivAt_id (0 : ℝ)).smul_const (η z)).const_add (ξ z)
  have hζd (a : ℝ) : HasFDerivAt (ζ a) (fderiv ℝ ξ z + a • fderiv ℝ η z) z := by
    rw [hζ]
    exact hξ.hasFDerivAt.add (hη.hasFDerivAt.const_smul a)
  have ht : Tendsto (fun a ↦ ζ a z) (𝓝 0) (𝓝 (ξ z)) := hζ0 ▸ hζz.continuous.tendsto 0
  -- The equation read in the chart, as a curve `L` in `F`; it vanishes at `a = 0`.
  let L : ℝ → F := fun a ↦ fderiv ℝ ξ z (1, 0) + a • fderiv ℝ η z (1, 0) +
    fiberChartStructure J Φ z (ζ a z) (fderiv ℝ ξ z (0, 1) + a • fderiv ℝ η z (0, 1)) +
      ω.fiberChartZerothOrder J Ks Kt Φ z (ζ a z)
  have hL : ∀ᶠ a in 𝓝 (0 : ℝ), ω.floerOperator J Ks Kt (fun w ↦ Φ w (ζ a w)) z =
      fiberChartFrame I Φ z (ζ a z) (L a) := by
    have hev : ∀ᶠ q in 𝓝 (z, ξ z), MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) q :=
      hΦ.eventually_mdifferentiableAt two_ne_zero
    filter_upwards [ht.eventually hi, (tendsto_const_nhds.prodMk_nhds ht).eventually hev]
      with a hia hda
    rw [ω.floerOperator_fiberChart J Ks Kt hda hia (hζd a).differentiableAt, (hζd a).fderiv]
    simp [L]
  have hL0 : L 0 = 0 := by
    have h := ω.floerOperator_fiberChart J Ks Kt (hΦ.mdifferentiableAt two_ne_zero)
      hi.self_of_nhds hξ
    rw [hF] at h
    simpa [L, hζ0] using (hi.self_of_nhds.injective (h.symm.trans (map_zero _).symm))
  have hL' : HasDerivAt L (fderiv ℝ η z (1, 0) +
      fiberChartStructure J Φ z (ξ z) (fderiv ℝ η z (0, 1)) +
        fderiv ℝ (fiberChartStructure J Φ z) (ξ z) (η z) (fderiv ℝ ξ z (0, 1)) +
          fderiv ℝ (ω.fiberChartZerothOrder J Ks Kt Φ z) (ξ z) (η z)) 0 :=
    hasDerivAt_add_clm_apply_add hζ0 hζz' hA hG _ _ _ _
  -- Only the derivative of `L` contributes, because `L` vanishes at `a = 0`.
  have hframe (v : F) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) (fun a ↦ Φ z (ζ a z))
      (fun a ↦ fiberChartFrame I Φ z (ζ a z) v) (Φ z (ζ 0 z))) 0 := by
    refine differentiableAt_sectionCoord (I := I) (V := TangentSpace I) _ _ ?_
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    have hΦz : ContMDiffAt 𝓘(ℝ, F) I 2 (Φ z) (ζ 0 z) := by
      rw [hζ0]
      exact hΦ.comp (ξ z) (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
    exact (ContMDiffAt.mfderiv_apply_modelSpace (n := 1) (b := fun a ↦ ζ a z) (s := fun _ ↦ v) hΦz
      hζz.contDiffAt contDiffAt_const (by norm_num)).mdifferentiableAt one_ne_zero
  rw [alongCurve_congr cov _ _ hL, alongCurve_apply_apply cov _ _ _ hframe hL'.differentiableAt,
    hL'.deriv, hL0]
  simp only [map_zero]
  rw [alongCurve_zero]
  exact zero_add _

/-- **The linearized Floer operator in a fibre chart.** Let `u w = Φ w (ξ w)` solve the Floer
equation at `z`, and let the frame be invertible near `ξ z`. For a torsion-free connection, the
covariant linearization of the Floer operator along `u`, applied to the vector field `Φ' η`, is
`Φ' (η_s + A(z, ξ) η_t + (∂_y A(z, ξ) η) ξ_t + ∂_y G(z, ξ) η)`: the frame applied to the
linearization at `ξ` of the quasilinear equation of `floerOperator_fiberChart`. -/
theorem floerLinearization_fiberChart (htor : cov.IsTorsionFree)
    (hΦ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (z, ξ z))
    (hi : ∀ᶠ y in 𝓝 (ξ z), (fiberChartFrame I Φ z y).IsInvertible)
    (hξ : ContDiffAt ℝ 2 ξ z) (hη : ContDiffAt ℝ 2 η z)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (Φ z (ξ z)))
    (hKs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (Φ z (ξ z)))
    (hKt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (Φ z (ξ z)))
    (hF : ω.floerOperator J Ks Kt (fun w ↦ Φ w (ξ w)) z = 0) :
    ω.floerLinearization cov J Ks Kt (fun w ↦ Φ w (ξ w))
        (fun w ↦ fiberChartFrame I Φ w (ξ w) (η w)) z =
      fiberChartFrame I Φ z (ξ z) (fderiv ℝ η z (1, 0) +
        fiberChartStructure J Φ z (ξ z) (fderiv ℝ η z (0, 1)) +
          fderiv ℝ (fiberChartStructure J Φ z) (ξ z) (η z) (fderiv ℝ ξ z (0, 1)) +
            fderiv ℝ (ω.fiberChartZerothOrder J Ks Kt Φ z) (ξ z) (η z)) := by
  have : IsManifold I 2 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  -- The variation `ζ a = ξ + a η` of `ξ`, whose member `ζ 0` is propositionally `ξ`.
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ → ℝ × ℝ → F, ζ = fun a w ↦ ξ w + a • η w := ⟨_, rfl⟩
  have h0 : ξ = ζ 0 := by simp [hζ]
  have key := ω.alongCurve_floerOperator_fiberChart J Ks Kt cov hΦ hi
    (hξ.differentiableAt two_ne_zero) (hη.differentiableAt two_ne_zero) hF
    (differentiableAt_fiberChartStructure J hΦ hi.self_of_nhds hJ)
    (ω.differentiableAt_fiberChartZerothOrder J Ks Kt hΦ hi.self_of_nhds hJ hKs hKt) hζ
  have hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry fun a w ↦ Φ w (ζ a w)) (0, z) := by
    have hg : ContDiffAt ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ (q.2, ξ q.2 + q.1 • η q.2)) (0, z) :=
      contDiffAt_snd.prodMk ((hξ.comp (0, z) contDiffAt_snd).add
        (contDiffAt_fst.smul (hη.comp (0, z) contDiffAt_snd)))
    have := ContMDiffAt.comp (g := uncurry Φ) (0, z) (by simpa using hΦ) hg.contMDiffAt
    rw [hζ]
    exact this
  -- The velocity field of the family is the frame applied to `η`, near `z`.
  have hvel : ∀ᶠ w in 𝓝 z, curveVelocity I (fun a ↦ Φ w (ζ a w)) 0 =
      fiberChartFrame I Φ w (ζ 0 w) (η w) := by
    have hev : ∀ᶠ q in 𝓝 (z, ξ z), MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) q :=
      hΦ.eventually_mdifferentiableAt two_ne_zero
    filter_upwards [(continuousAt_id.prodMk hξ.continuousAt).eventually hev] with w hw
    have hd : HasDerivAt (fun a ↦ ζ a w) (η w) 0 := by
      simpa [hζ] using ((hasDerivAt_id (0 : ℝ)).smul_const (η w)).const_add (ξ w)
    refine MDifferentiableAt.curveVelocity_comp_mfderiv (I := I) (f := Φ w) ?_ hd
    rw [← h0]
    exact hw.comp (ξ w) (hasFDerivAt_prodMk_right (𝕜 := ℝ) w (ξ w)).hasMFDerivAt.mdifferentiableAt
  subst h0
  rw [← key, ω.alongCurve_floerOperator cov htor J Ks Kt hu hJ hKs hKt]
  exact ω.floerLinearization_congr_of_eventuallyEq cov J Ks Kt _
    (hvel.mono fun w hw ↦ hw.symm)

/-- **The fibre derivative of the zeroth-order term.** Where the map `w ↦ Φ w y` solves the Floer
equation, the derivative of `fiberChartZerothOrder` in the fibre at `y` is the zeroth-order
coefficient `TauCeti.SmoothTwoForm.floerFrameCoeff` of the linearized Floer operator along that map,
in the frame of the chart. -/
theorem fderiv_fiberChartZerothOrder_eq_floerFrameCoeff (htor : cov.IsTorsionFree) {y : F}
    (hΦ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (z, y))
    (hi : ∀ᶠ y' in 𝓝 y, (fiberChartFrame I Φ z y').IsInvertible)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (Φ z y))
    (hKs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (Φ z y))
    (hKt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (Φ z y))
    (hF : ω.floerOperator J Ks Kt (fun w ↦ Φ w y) z = 0) :
    fderiv ℝ (ω.fiberChartZerothOrder J Ks Kt Φ z) y =
      ω.floerFrameCoeff cov J Ks Kt (fun w ↦ Φ w y) (fun w ↦ fiberChartFrame I Φ w y) z := by
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hframe (v : F) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun w ↦ (⟨Φ w y, fiberChartFrame I Φ w y v⟩ : TangentBundle I M)) z :=
    ((contMDiffAt_fiberChartFrame_apply (m := 1) hΦ (by norm_num) v).comp z
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt).mdifferentiableAt one_ne_zero
  ext v
  refine hi.self_of_nhds.injective ?_
  have h := ω.floerLinearization_fiberChart J Ks Kt cov htor (ξ := fun _ ↦ y) (η := fun _ ↦ v)
    hΦ hi contDiffAt_const contDiffAt_const hJ hKs hKt hF
  rw [ω.apply_floerFrameCoeff_of_mdifferentiableAt cov hi.self_of_nhds hframe, h]
  simp

/-- **The fibre derivative of the rescaled zeroth-order term.** Where the map `w ↦ Φ w y` solves the
Floer equation, the derivative in the fibre at `y` of `fiberChartZerothOrder` multiplied by a scalar
`c`, such as the factor `ρ(z)^(-1/2)` of a conformal weight, is `c` times the zeroth-order
coefficient of the linearized Floer operator along that map, in the frame of the chart. -/
theorem fderiv_const_smul_fiberChartZerothOrder_eq_smul_floerFrameCoeff
    (htor : cov.IsTorsionFree) {y : F}
    (hΦ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (z, y))
    (hi : ∀ᶠ y' in 𝓝 y, (fiberChartFrame I Φ z y').IsInvertible)
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (Φ z y))
    (hKs : MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (Φ z y))
    (hKt : MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (Φ z y))
    (hF : ω.floerOperator J Ks Kt (fun w ↦ Φ w y) z = 0) (c : ℝ) :
    fderiv ℝ (fun y ↦ c • ω.fiberChartZerothOrder J Ks Kt Φ z y) y =
      c • ω.floerFrameCoeff cov J Ks Kt (fun w ↦ Φ w y) (fun w ↦ fiberChartFrame I Φ w y) z := by
  rw [← ω.fderiv_fiberChartZerothOrder_eq_floerFrameCoeff J Ks Kt cov htor hΦ hi hJ hKs hKt hF]
  rw [← Pi.smul_def, fderiv_const_smul_field, Pi.smul_apply]

end Linearization

end TauCeti.SmoothTwoForm
