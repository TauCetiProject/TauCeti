/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.LocalInverse
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# The index of a zero of a vector field

Let `V` be a vector field on a manifold `M` modelled on `E`, regarded as the section
`x ↦ (x, V x)` of the tangent bundle. Its **vertical derivative** at `p` is the derivative of this
section at `p`, read in the tangent-bundle chart at `(p, V p)`, followed by the projection
`E × E → E` to the fibre. Its determinant is `TauCeti.zeroDet I V p`, and over `ℝ` the
**index** `TauCeti.zeroSign I V p` is `1` when this determinant is positive and `-1` otherwise.
At a nondegenerate zero, where `zeroDet I V p ≠ 0`, the index is the sign of `det (dV_p)`, the
local index of the zero in the Poincaré–Hopf theorem.

On a boundaryless manifold, the tangent-bundle chart at `(p, V p)` reads the fibre of a point `q`
near `p` through the derivative at `q` of the chart at `p`. So the fibre coordinate of the section
is the coordinate field of `V` in the chart at `p`, and the vertical derivative is the chart
derivative `TauCeti.vectorFieldChartDerivative I V p`, the derivative of that coordinate field
(`TauCeti.snd_comp_mfderiv_eq_fderiv_mpullback`,
`TauCeti.zeroDet_eq_det_vectorFieldChartDerivative`).
This holds whether or not `V` is differentiable at `p`: if it is not, both derivatives are zero.
At a zero of a differentiable field another chart conjugates the chart derivative, so the
determinant can be computed in any chart
(`TauCeti.zeroDet_eq_det_fderiv_mpullback_extChartAt_symm`). On a model space, with its trivial
chart, `zeroDet` is the determinant of the Fréchet derivative of the field
(`TauCeti.zeroDet_modelSpace`). More generally `zeroDet` at a zero is preserved by pullback under a
`C¹` local diffeomorphism (`TauCeti.zeroDet_mpullback`). For instance, on `ℝ` the fields `x ↦ x`
and `x ↦ -x` have indices `1` and `-1` at their zero.

On a boundaryless manifold modelled on a finite-dimensional space over a complete field, a
nondegenerate zero of a field differentiable there is isolated
(`TauCeti.eventually_ne_zero_of_zeroDet_ne_zero`): in the chart at `p`, the coordinate field has
an injective derivative at its zero. Consequently a compact set of nondegenerate zeros is finite
(`IsCompact.finite_of_zeroDet_ne_zero`), and a differentiable vector field on a compact boundaryless
real manifold whose zeros are all nondegenerate has only finitely many zeros
(`TauCeti.finite_setOf_eq_zero_of_zeroDet_ne_zero`), so its indices have a finite sum.
Neither orientability nor connectedness enters: changing the chart changes the orientation of
the source and of the target of `dV_p` at once.

## Main definitions

* `TauCeti.zeroDet I V p`: the determinant of the vertical derivative of `V` at `p`.
* `TauCeti.zeroSign I V p`: `1` when `zeroDet I V p` is positive, `-1` otherwise.

## Main results

* `TauCeti.snd_comp_mfderiv_eq_fderiv_mpullback`: on a boundaryless manifold, the fibre component
  of the derivative of the section `x ↦ (x, V x)` is the derivative of the coordinate field of `V`
  in the chart at `p`.
* `TauCeti.zeroDet_eq_det_vectorFieldChartDerivative`: so `zeroDet` is the determinant of the
  chart derivative.
* `TauCeti.zeroDet_eq_det_fderiv_mpullback_extChartAt_symm`: at a zero, `zeroDet` can be computed
  in any chart.
* `TauCeti.zeroDet_mpullback`: at a zero, `zeroDet` is preserved by pullback under a local
  diffeomorphism.
* `TauCeti.zeroSign_eq_sign`: at a nondegenerate zero, the index is the sign of `zeroDet`.
* `TauCeti.mdifferentiableAt_of_zeroDet_ne_zero`: a field with `zeroDet I V p ≠ 0` is
  differentiable at `p`.
* `TauCeti.eventually_ne_zero_of_zeroDet_ne_zero`: nondegenerate zeros are isolated.
* `IsCompact.finite_of_zeroDet_ne_zero`, `TauCeti.finite_setOf_eq_zero_of_zeroDet_ne_zero`:
  finiteness of nondegenerate zeros on compact sets and compact manifolds.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the index of a nondegenerate zero of a vector field is the sign of the determinant of its
  derivative; isolation of nondegenerate zeros).
* V. Guillemin, A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 3, §5 (the
  index of a nondegenerate zero and the Poincaré–Hopf theorem).
-/

public section

open Bundle Filter Function Set VectorField
open scoped Manifold Topology

namespace TauCeti

section General

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

variable (I) in
/-- The determinant of the **vertical derivative** of a vector field `V` at `p`: the derivative at
`p` of the section `x ↦ (x, V x)` of the tangent bundle, read in the tangent-bundle chart at
`(p, V p)` and projected to the fibre. On a boundaryless manifold it is the determinant of the
chart derivative of `V` (`TauCeti.zeroDet_eq_det_vectorFieldChartDerivative`); at a zero of a
differentiable field it does not depend on the chart. -/
noncomputable def zeroDet (V : (x : M) → TangentSpace I x) (p : M) : 𝕜 :=
  LinearMap.det ((ContinuousLinearMap.snd 𝕜 E E).comp
    (mfderiv I I.tangent (fun x ↦ (V x : TangentBundle I M)) p)).toLinearMap

/-- `zeroDet I V p` is the determinant of the fibre component of the derivative of the section
`x ↦ (x, V x)` at `p`. -/
theorem zeroDet_def (V : (x : M) → TangentSpace I x) (p : M) :
    zeroDet I V p = LinearMap.det ((ContinuousLinearMap.snd 𝕜 E E).comp
      (mfderiv I I.tangent (fun x ↦ (V x : TangentBundle I M)) p)).toLinearMap :=
  (rfl)

/-- **A nondegenerate field is differentiable.** On a manifold modelled on a nonzero
finite-dimensional space, a vector field with `zeroDet I V p ≠ 0` is differentiable at `p`:
otherwise its vertical derivative at `p` is zero, of determinant zero. -/
theorem mdifferentiableAt_of_zeroDet_ne_zero [FiniteDimensional 𝕜 E] [Nontrivial E]
    {V : (x : M) → TangentSpace I x} {p : M} (h : zeroDet I V p ≠ 0) :
    MDifferentiableAt I I.tangent (fun x ↦ (V x : TangentBundle I M)) p := by
  by_contra hV
  rw [zeroDet_def, mfderiv_zero_of_not_mdifferentiableAt hV] at h
  -- The fibre component of the zero derivative is the zero endomorphism of `E`.
  have h0 : ((ContinuousLinearMap.snd 𝕜 E E).comp
      (0 : TangentSpace I p →L[𝕜] TangentSpace I.tangent (V p : TangentBundle I M))).toLinearMap =
      (0 : E →ₗ[𝕜] E) :=
    LinearMap.ext fun _ ↦ rfl
  rw [h0] at h
  exact h (LinearMap.det_zero.trans (zero_pow (Module.finrank_pos (R := 𝕜) (M := E)).ne'))

section Boundaryless

variable [I.Boundaryless] {V : (x : M) → TangentSpace I x} {p : M}

/-- **The vertical derivative is the chart derivative.** On a boundaryless manifold, the fibre
component of the derivative at `p` of the section `x ↦ (x, V x)` of the tangent bundle, read in
the tangent-bundle chart at `(p, V p)`, is the derivative at the chart image of `p` of the
coordinate field of `V` in the chart at `p`. Both sides are zero when `V` is not differentiable at
`p`. -/
theorem snd_comp_mfderiv_eq_fderiv_mpullback (V : (x : M) → TangentSpace I x) (p : M) :
    (ContinuousLinearMap.snd 𝕜 E E).comp
        (mfderiv I I.tangent (fun x ↦ (V x : TangentBundle I M)) p) =
      fderiv 𝕜 (mpullback 𝓘(𝕜, E) I (extChartAt I p).symm V) (extChartAt I p p) := by
  by_cases hV : MDifferentiableAt I I.tangent (fun x ↦ (V x : TangentBundle I M)) p
  · have hd := hV.differentiableWithinAt_writtenInExtChartAt
    rw [I.range_eq_univ, differentiableWithinAt_univ] at hd
    rw [hV.mfderiv, I.range_eq_univ, fderivWithin_univ,
      ← (snd_writtenInExtChartAt_eventuallyEq_mpullback_extChartAt_symm V p).fderiv_eq]
    exact hd.hasFDerivAt.snd.fderiv.symm
  · have hU : ¬DifferentiableAt 𝕜 (mpullback 𝓘(𝕜, E) I (extChartAt I p).symm V)
        (extChartAt I p p) := fun hU ↦
      hV (mdifferentiableAt_section_iff_differentiableAt_mpullbackWithin_extChartAt_symm.2
        (by rwa [I.range_eq_univ, mpullbackWithin_univ]))
    rw [mfderiv_zero_of_not_mdifferentiableAt hV, fderiv_zero_of_not_differentiableAt hU]
    -- Both sides are zero: the tangent space of the tangent bundle is `E × E` by definition.
    ext v
    rfl

/-- On a boundaryless manifold, `zeroDet I V p` is the determinant of the chart derivative of `V`
at `p`. -/
theorem zeroDet_eq_det_vectorFieldChartDerivative (V : (x : M) → TangentSpace I x) (p : M) :
    zeroDet I V p = LinearMap.det (vectorFieldChartDerivative I V p) := by
  rw [zeroDet_def, snd_comp_mfderiv_eq_fderiv_mpullback, vectorFieldChartDerivative_def]
  -- The two sides differ only in reading the tangent space at `p` as the model space `E`.
  rfl

/-- **`zeroDet` is intrinsic at a zero.** At a zero `p` of a vector field differentiable at `p`,
on a boundaryless manifold, `zeroDet I V p` is the determinant of the derivative of the coordinate
field of `V` in any extended chart whose source contains `p`. -/
theorem zeroDet_eq_det_fderiv_mpullback_extChartAt_symm {x' : M}
    (hV : MDifferentiableAt I I.tangent (fun x ↦ (V x : TangentBundle I M)) p) (hV₀ : V p = 0)
    (hp : p ∈ (extChartAt I x').source) :
    zeroDet I V p = LinearMap.det
      (fderiv 𝕜 (mpullback 𝓘(𝕜, E) I (extChartAt I x').symm V) (extChartAt I x' p) :
        E →ₗ[𝕜] E) := by
  rw [zeroDet_eq_det_vectorFieldChartDerivative,
    det_fderiv_mpullback_extChartAt_symm_of_eq_zero hV hV₀ hp]

section Naturality

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {κ : M' → M} {q : M'}

/-- The coordinate field of the pullback of `V` by `κ` is the coordinate field of `V` transported by
the derivative of a local inverse `Λ` of `κ` read in the charts. -/
private theorem mpullback_mpullback_extChartAt_symm_apply {Λ : M → M'} {r : M'}
    (hκ : IsLocalDiffeomorphAt I' I 1 κ r) (hr : r ∈ (extChartAt I' q).source)
    (hκr : κ r ∈ (extChartAt I (κ q)).source)
    (hΛ : (extChartAt I' q ∘ Λ ∘ (extChartAt I (κ q)).symm) ∘ (extChartAt I (κ q) ∘ κ) =ᶠ[𝓝 r]
      extChartAt I' q)
    (hd : DifferentiableAt 𝕜 (extChartAt I' q ∘ Λ ∘ (extChartAt I (κ q)).symm)
      (extChartAt I (κ q) (κ r))) :
    mpullback 𝓘(𝕜, E') I' (extChartAt I' q).symm (mpullback I' I κ V) (extChartAt I' q r) =
      fderiv 𝕜 (extChartAt I' q ∘ Λ ∘ (extChartAt I (κ q)).symm) (extChartAt I (κ q) (κ r))
        (mpullback 𝓘(𝕜, E) I (extChartAt I (κ q)).symm V (extChartAt I (κ q) (κ r))) := by
  have hφ : MDifferentiableAt I 𝓘(𝕜, E) (extChartAt I (κ q)) (κ r) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  -- Near `r`, the chart at `q` is the composite of `κ` read in the chart at `κ q` and its inverse.
  have h := (hd.hasFDerivAt.hasMFDerivAt.comp r (hφ.hasMFDerivAt.comp r
    (hκ.mdifferentiableAt one_ne_zero).hasMFDerivAt)).congr_of_eventuallyEq hΛ.symm
  rw [mpullback_extChartAt_symm_apply_eq_mfderiv _ hr (by simp [I'.range_eq_univ]),
    mpullback_extChartAt_symm_apply_eq_mfderiv _ hκr (by simp [I.range_eq_univ]), h.mfderiv]
  -- The derivative of `κ` undoes the pullback.
  have hv : mfderiv I' I κ r (mpullback I' I κ V r) = V (κ r) :=
    hκ.mfderiv_mpullback_apply one_ne_zero V
  exact congrArg (fun v ↦ fderiv 𝕜 (extChartAt I' q ∘ Λ ∘ (extChartAt I (κ q)).symm)
    (extChartAt I (κ q) (κ r)) (mfderiv I 𝓘(𝕜, E) (extChartAt I (κ q)) (κ r) v)) hv

/-- **`zeroDet` is natural under local diffeomorphisms.** Let `κ` be a `C¹` local diffeomorphism at
`q` between boundaryless manifolds, and let `V` be a vector field differentiable at its zero `κ q`.
Then the pullback of `V` by `κ` has the same `zeroDet` at `q` as `V` has at `κ q`. -/
theorem zeroDet_mpullback (hκ : IsLocalDiffeomorphAt I' I 1 κ q)
    (hV : MDifferentiableAt I I.tangent (fun x ↦ (V x : TangentBundle I M)) (κ q))
    (hV₀ : V (κ q) = 0) :
    zeroDet I' (mpullback I' I κ V) q = zeroDet I V (κ q) := by
  set φ := extChartAt I (κ q)
  set φ' := extChartAt I' q
  -- `Ψ` is `κ` read in the charts, and `Θ` is its local inverse; both are `C¹`.
  let Ψ : E' → E := (φ ∘ κ) ∘ φ'.symm
  let Θ : E → E' := φ' ∘ hκ.localInverse ∘ φ.symm
  have hφq' : φ'.symm (φ' q) = q := extChartAt_to_inv (I := I') q
  have hφs' : ContMDiffAt 𝓘(𝕜, E') I' 1 φ'.symm (φ' q) :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt (extChartAt_target_mem_nhds q)
  have ht : Tendsto φ'.symm (𝓝 (φ' q)) (𝓝 q) := by
    simpa only [ContinuousAt, hφq'] using hφs'.continuousAt
  have hΘ : ContDiffAt 𝕜 1 Θ (φ (κ q)) := hκ.contDiffAt_extChartAt_comp_localInverse
  have hφκ : ContMDiffAt I' 𝓘(𝕜, E) 1 (φ ∘ κ) q := contMDiffAt_extChartAt.comp q hκ.contMDiffAt
  have hΨ : DifferentiableAt 𝕜 Ψ (φ' q) := by
    refine (ContMDiffAt.contDiffAt (ContMDiffAt.comp (I' := I') _ ?_ hφs')).differentiableAt
      one_ne_zero
    rwa [hφq']
  have hinv : Θ ∘ (φ ∘ κ) =ᶠ[𝓝 q] φ' := hκ.extChartAt_comp_localInverse_eventuallyEq
  have hΘΨ : Θ ∘ Ψ =ᶠ[𝓝 (φ' q)] id := by
    filter_upwards [ht.eventually hinv, extChartAt_target_mem_nhds (I := I') q] with z hz hz'
    exact hz.trans (φ'.right_inv hz')
  -- Near `φ' q`, the coordinate field of the pullback is `y ↦ DΘ(y) (U y)` composed with `Ψ`,
  -- where `U` is the coordinate field of `V`.
  have hW : mpullback 𝓘(𝕜, E') I' φ'.symm (mpullback I' I κ V) =ᶠ[𝓝 (φ' q)]
      (fun y ↦ fderiv 𝕜 Θ y (mpullback 𝓘(𝕜, E) I φ.symm V y)) ∘ Ψ := by
    have hd : ∀ᶠ r in 𝓝 q, DifferentiableAt 𝕜 Θ (φ (κ r)) :=
      hφκ.continuousAt.eventually ((hΘ.eventually (by simp)).mono fun y hy ↦
        hy.differentiableAt one_ne_zero)
    filter_upwards [extChartAt_target_mem_nhds (I := I') q, ht.eventually (hκ.eventually.and
      (hd.and ((eventually_eventually_nhds.2 hinv).and
        (hκ.contMDiffAt.continuousAt.preimage_mem_nhds
          (extChartAt_source_mem_nhds (I := I) (κ q))))))] with z hz ⟨h₁, h₂, h₃, h₄⟩
    have h := mpullback_mpullback_extChartAt_symm_apply (V := V) h₁ (φ'.map_target hz) h₄ h₃ h₂
    rwa [φ'.right_inv hz] at h
  rw [zeroDet_eq_det_vectorFieldChartDerivative, zeroDet_eq_det_vectorFieldChartDerivative,
    vectorFieldChartDerivative_def, vectorFieldChartDerivative_def]
  exact det_fderiv_eq_of_eventuallyEq_fderiv_apply_comp (congrArg (φ ∘ κ) hφq') hΘ hΨ hΘΨ
    hκ.extChartAt_comp_comp_localInverse_eventuallyEq
    (hasFDerivAt_mpullback_extChartAt_symm_of_coe_eq hV
      (vectorFieldChartDerivative_def V (κ q)).symm).differentiableAt
    (mpullback_extChartAt_symm_apply_eq_zero (mem_extChartAt_source (κ q)) hV₀) hW

end Naturality

end Boundaryless

/-- On a model space, with its trivial chart, `zeroDet` is the determinant of the Fréchet
derivative of the vector field. -/
@[simp]
theorem zeroDet_modelSpace (V : (x : E) → TangentSpace 𝓘(𝕜, E) x) (x : E) :
    zeroDet 𝓘(𝕜, E) V x = LinearMap.det (fderiv 𝕜 V x : E →ₗ[𝕜] E) := by
  rw [zeroDet_eq_det_vectorFieldChartDerivative, vectorFieldChartDerivative_modelSpace]

/-! ### Nondegenerate zeros are isolated -/

section Isolated

variable [I.Boundaryless] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
  {V : (x : M) → TangentSpace I x} {p : M}

/-- **Nondegenerate zeros are isolated.** On a boundaryless manifold modelled on a
finite-dimensional space over a complete field, if `V` is differentiable at `p` with
`zeroDet I V p ≠ 0`, then `V` has no zero close to `p` other than possibly `p` itself. -/
theorem eventually_ne_zero_of_zeroDet_ne_zero
    (hV : MDifferentiableAt I I.tangent (fun x ↦ (V x : TangentBundle I M)) p)
    (hdet : zeroDet I V p ≠ 0) : ∀ᶠ q in 𝓝[≠] p, V q ≠ 0 := by
  set φ := extChartAt I p
  set U := mpullback 𝓘(𝕜, E) I φ.symm V
  -- The derivative `D` of the coordinate field at `φ p` has nonzero determinant, so it is
  -- injective and bounded below; hence `U z ≠ 0` for `z ≠ φ p` close to `φ p`.
  have hU : DifferentiableAt 𝕜 U (φ p) :=
    (hasFDerivAt_mpullback_extChartAt_symm_of_coe_eq hV
      (vectorFieldChartDerivative_def V p).symm).differentiableAt
  set D := fderiv 𝕜 U (φ p)
  have hinj : Injective (D : E →ₗ[𝕜] E) := by
    rw [zeroDet_eq_det_vectorFieldChartDerivative, vectorFieldChartDerivative_def] at hdet
    exact LinearMap.ker_eq_bot.mp <| (LinearMap.isUnit_iff_ker_eq_bot _).mp <|
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨K, -, hK⟩ := (D : E →ₗ[𝕜] E).injective_iff_antilipschitz.1 hinj
  have hne : ∀ᶠ z in 𝓝[≠] φ p, U z ≠ (0 : E) := hU.hasFDerivAt.eventually_ne ⟨K, hK⟩
  -- The chart sends points `q ≠ p` near `p` to points `≠ φ p` near `φ p`.
  have hsource : φ.source ∈ 𝓝[≠] p := mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds p)
  filter_upwards [(I.tendsto_extChartAt_nhdsNE p).eventually hne, hsource] with q hq hqs hVq
  exact hq (mpullback_extChartAt_symm_apply_eq_zero hqs hVq)

/-- **Finiteness of compact sets of nondegenerate zeros.** On a boundaryless manifold modelled on
a finite-dimensional space over a complete field, a compact set of zeros of `V`, at each of which
`V` is differentiable with `zeroDet I V p ≠ 0`, is finite. -/
theorem _root_.IsCompact.finite_of_zeroDet_ne_zero {s : Set M} (hs : IsCompact s)
    (hV : ∀ p ∈ s, MDifferentiableAt I I.tangent (fun x ↦ (V x : TangentBundle I M)) p)
    (hV₀ : ∀ p ∈ s, V p = 0) (hdet : ∀ p ∈ s, zeroDet I V p ≠ 0) : s.Finite :=
  hs.finite <| isDiscrete_iff_nhdsNE.2 fun p hp ↦ inf_principal_eq_bot.2 <|
    (eventually_ne_zero_of_zeroDet_ne_zero (hV p hp) (hdet p hp)).mono
      fun _ hq hqs ↦ hq (hV₀ _ hqs)

end Isolated

end General

/-! ### The index of a zero -/

section Real

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : (x : M) → TangentSpace I x} {p : M}

variable (I) in
/-- The **index** of a vector field `V` at `p`: `1` when `zeroDet I V p` is positive and `-1`
otherwise. At a nondegenerate zero it is the sign of the determinant of the derivative of `V`
(`TauCeti.zeroSign_eq_sign`), the local index of the zero in the Poincaré–Hopf theorem. -/
noncomputable def zeroSign (V : (x : M) → TangentSpace I x) (p : M) : ℤ :=
  if 0 < zeroDet I V p then 1 else -1

theorem zeroSign_eq_one_iff : zeroSign I V p = 1 ↔ 0 < zeroDet I V p := by
  unfold zeroSign
  split_ifs with h <;> simp [h]

theorem zeroSign_eq_neg_one_iff : zeroSign I V p = -1 ↔ zeroDet I V p ≤ 0 := by
  unfold zeroSign
  split_ifs with h
  · simp [h.not_ge]
  · simp [not_lt.mp h]

/-- At a nondegenerate zero, the index is the sign of `zeroDet`. -/
theorem zeroSign_eq_sign (h : zeroDet I V p ≠ 0) :
    zeroSign I V p = SignType.sign (zeroDet I V p) := by
  unfold zeroSign
  split_ifs with hpos
  · simp [hpos]
  · simp [sign_neg (lt_of_le_of_ne (not_lt.mp hpos) h)]

/-- **Finiteness of nondegenerate zeros.** A differentiable vector field on a compact boundaryless
real manifold, modelled on a finite-dimensional space, whose zeros `p` all have
`zeroDet I V p ≠ 0` has only finitely many zeros. -/
theorem finite_setOf_eq_zero_of_zeroDet_ne_zero [I.Boundaryless] [FiniteDimensional ℝ E]
    [CompactSpace M] (hV : MDifferentiable I I.tangent (fun x ↦ (V x : TangentBundle I M)))
    (hdet : ∀ p, V p = 0 → zeroDet I V p ≠ 0) : {p | V p = 0}.Finite := by
  -- The zeros are the complement of the preimage of the open set of nonzero tangent vectors.
  have hclosed : IsClosed {p | V p = 0} := by
    have h := (isOpen_zeroSectionCompl ℝ E (TangentSpace I : M → Type _)).preimage hV.continuous
    convert h.isClosed_compl using 1
    ext p
    simp
  exact hclosed.isCompact.finite_of_zeroDet_ne_zero (fun p _ ↦ hV p) (fun _ hp ↦ hp)
    fun p hp ↦ hdet p hp

end Real

/-! ### Examples: the fields `x ↦ x` and `x ↦ -x` on `ℝ` have indices `1` and `-1` at `0` -/

example : zeroSign 𝓘(ℝ, ℝ) (fun x ↦ (x : TangentSpace 𝓘(ℝ, ℝ) x)) 0 = 1 := by
  have h : zeroDet 𝓘(ℝ, ℝ) (fun x ↦ (x : TangentSpace 𝓘(ℝ, ℝ) x)) 0 = 1 :=
    (zeroDet_modelSpace _ 0).trans (by simp)
  exact zeroSign_eq_one_iff.mpr (by rw [h]; exact one_pos)

example : zeroSign 𝓘(ℝ, ℝ) (fun x ↦ (-x : TangentSpace 𝓘(ℝ, ℝ) x)) 0 = -1 := by
  have h : zeroDet 𝓘(ℝ, ℝ) (fun x ↦ (-x : TangentSpace 𝓘(ℝ, ℝ) x)) 0 = -1 :=
    (zeroDet_modelSpace _ 0).trans (by simp)
  exact zeroSign_eq_neg_one_iff.mpr (by rw [h]; norm_num)

end TauCeti
