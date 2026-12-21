/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.AlternatingForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

/-!
# The Lefschetz operators on smooth forms of an almost Hermitian manifold

Let `(M, g)` be a smooth Riemannian manifold with a smooth almost complex structure `J` that is
orthogonal at every point, and let `ω = J.kahlerTwoForm hJ` be its fundamental form,
`ω_x(u, w) = ⟪J_x u, w⟫`, so that `g(u, v) = ω(u, J v)`. This file defines the **Lefschetz
operator** `L α = α ∧ ω` (`TauCeti.SmoothAlmostComplexStructure.lefschetz`) and the **dual
Lefschetz operator** `Λ` (`TauCeti.SmoothAlmostComplexStructure.dualLefschetz`) on smooth real
forms. At each point they are the operators `TauCeti.AlmostComplexStructure.formLefschetz` and
`TauCeti.AlmostComplexStructure.formDualLefschetz` of the tangent space, so `Λ` is the pointwise
adjoint of `L` for the inner product of forms, and the pointwise Lefschetz algebra transfers:
`[Λ, L] = (n - k) Id` on `k`-forms, where `dim M = 2n`, and `L` is injective on `k`-forms for
`k < n`. Neither the closedness of `ω` nor the integrability of `J` is used.

The one analytic point is the smoothness of `Λ α`. Near a point, for the chart frame `Fᵢ` and its
metric-dual frame `Dᵢ`, `Λ α = (1/2) ∑ᵢ ι_{J Dᵢ} ι_{Fᵢ} α`, by the basis formula
`TauCeti.AlmostComplexStructure.formDualLefschetz_eq_sum_dualBasis`: a finite sum of interior
products of a smooth form with smooth vector fields.

Their complexifications `TauCeti.SmoothForm.complexifyLinearMap (J.lefschetz hJ k)` and
`TauCeti.SmoothForm.complexifyLinearMap (J.dualLefschetz k)` are complex-linear maps of the
complex-valued forms `SmoothForm I M ℂ k`, the carrier of the Dolbeault operators and the type
projections.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.lefschetz J hJ k`: `L α = α ∧ ω` on smooth `k`-forms.
* `TauCeti.SmoothAlmostComplexStructure.dualLefschetz J k`: its pointwise adjoint `Λ`, from smooth
  `(k + 2)`-forms to smooth `k`-forms.

## Main results

* `TauCeti.AlmostComplexStructure.formDualLefschetz_eq_sum_dualBasis`: `Λ` in an arbitrary basis.
* `TauCeti.SmoothAlmostComplexStructure.isSmoothForm_formDualLefschetz`: smoothness of `Λ α`.
* `TauCeti.SmoothAlmostComplexStructure.lefschetz_apply_val`,
  `TauCeti.SmoothAlmostComplexStructure.dualLefschetz_apply_val`: the pointwise operators.
* `TauCeti.SmoothAlmostComplexStructure.alternatingFormInner_lefschetz_apply_val`: `Λ` is the
  pointwise adjoint of `L`.
* `TauCeti.SmoothAlmostComplexStructure.dualLefschetz_lefschetz_sub_lefschetz_dualLefschetz` and
  `TauCeti.SmoothAlmostComplexStructure.dualLefschetz_lefschetz_of_lt_two`: `[Λ, L] = (n - k) Id`.
* `TauCeti.SmoothAlmostComplexStructure.lefschetz_injective`: `L` is injective on `k`-forms for
  `k < n`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2 and §3.1.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, (6.4), p. 305.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

namespace AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (J : AlmostComplexStructure V)

/-- **`Λ` in an arbitrary basis**: `Λ α = (1/2) ∑ᵢ ι_{J bᵢ'} ι_{bᵢ} α` for every basis `b` of
`V`, where `b'` is its dual basis for the inner product and `ι_u` is the interior product by `u`.
For an orthonormal basis `b' = b`, and this is
`TauCeti.AlmostComplexStructure.formDualLefschetz_eq_sum`. -/
theorem formDualLefschetz_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (k : ℕ) (α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) :
    J.formDualLefschetz k α = (2⁻¹ : ℝ) • ∑ i, (α.curryLeft (b i)).curryLeft
      (J (LinearMap.BilinForm.dualBasis (innerₗ V) TauCeti.nondegenerate_inner b i)) := by
  -- Both sums are the metric trace of the bilinear map `(a, c) ↦ ι_{J c} ι_a α`.
  let B : LinearMap.BilinMap ℝ V (V [⋀^Fin k]→L[ℝ] ℝ) :=
    LinearMap.mk₂ ℝ (fun a c ↦ (α.curryLeft a).curryLeft (J c))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have h := (LinearMap.BilinMap.metricTrace_eq_sum B (stdOrthonormalBasis ℝ V)).symm.trans
    (LinearMap.BilinMap.metricTrace_eq_sum_dualBasis B b)
  rw [J.formDualLefschetz_eq_sum (stdOrthonormalBasis ℝ V)]
  exact congrArg ((2⁻¹ : ℝ) • ·) h

end AlmostComplexStructure

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### The Lefschetz operator -/

/-- The **Lefschetz operator** `L α = α ∧ ω` on smooth real `k`-forms, where `ω` is the Kähler
two-form `ω_x(u, w) = ⟪J_x u, w⟫` of an orthogonal smooth almost complex structure `J`. -/
def lefschetz (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (k : ℕ) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ (k + 2) :=
  SmoothForm.wedge.flip (J.kahlerTwoForm hJ)

/-- The Lefschetz operator is the wedge with the Kähler two-form on the right. -/
theorem lefschetz_apply (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (k : ℕ)
    (α : SmoothForm I M ℝ k) :
    J.lefschetz hJ k α = SmoothForm.wedge α (J.kahlerTwoForm hJ) :=
  LinearMap.flip_apply _ _ _

/-- At each point the Lefschetz operator is the Lefschetz operator of the tangent space:
`(L α)_x = α_x ∧ ω_x`. -/
@[simp]
theorem lefschetz_apply_val (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (k : ℕ)
    (α : SmoothForm I M ℝ k) (x : M) :
    (J.lefschetz hJ k α).val x = (J.almostComplexStructureAt x).formLefschetz k (α.val x) := by
  rw [lefschetz_apply, SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    AlmostComplexStructure.formLefschetz_apply, ContinuousAlternatingMap.wedge_def,
    kahlerTwoForm_apply]

/-! ### The dual Lefschetz operator -/

/-- **Smoothness of the dual Lefschetz operator**: for a smooth almost complex structure `J` on a
smooth Riemannian manifold and a smooth `(k + 2)`-form `α`, the dual Lefschetz operators of the
tangent spaces applied to `α` form a smooth `k`-form. -/
theorem isSmoothForm_formDualLefschetz (J : SmoothAlmostComplexStructure I M) {k : ℕ}
    (α : SmoothForm I M ℝ (k + 2)) :
    IsSmoothForm I ∞ fun x ↦ (J.almostComplexStructureAt x).formDualLefschetz k (α.val x) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  refine (isSmoothForm_def ∞ _).mpr fun x ↦ ?_
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  -- Each `ι_{J Dᵢ} ι_{Fᵢ} α`, for the chart frame `F` and its metric-dual frame `D`, is smooth.
  have hterm (i : Fin (finrank ℝ E)) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y
          (RoughForm.interior (fun y ↦ J y (Riemannian.Tensor.chartDualFrame (I := I) x i y))
            (RoughForm.interior (Riemannian.Tensor.chartLocalFrame (I := I) x i) α.val) y)) x :=
    RoughForm.contMDiffAt_interior
      (J.toEndomorphism.contMDiff.contMDiffAt.clm_bundle_apply
        (Riemannian.Tensor.contMDiffAt_chartDualFrame (I := I) (n := ∞) x hx i))
      (RoughForm.contMDiffAt_interior
        (Riemannian.Tensor.contMDiffAt_chartLocalFrame (I := I) (n := ∞) x i) (α.contMDiff x))
  refine ((ContMDiffAt.sum_section (s := Finset.univ) fun i _ ↦ hterm i).const_smul_section
    (a := (2⁻¹ : ℝ))).congr_of_eventuallyEq ?_
  -- On the base set, these are `Λ α` written in the basis of the chart frame.
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx] with y hy
  have hF (i) : (trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E) hy i =
      Riemannian.Tensor.chartLocalFrame (I := I) x i y := by
    rw [Riemannian.Tensor.chartLocalFrame_eq_symmL, Manifold.basisAt_apply]
  refine congrArg (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y) ?_
  rw [AlmostComplexStructure.formDualLefschetz_eq_sum_dualBasis _
    ((trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E) hy)]
  simp only [hF, Riemannian.Tensor.dualBasis_basisAt_eq_chartDualFrame x hy,
    almostComplexStructureAt_apply, RoughForm.interior_apply_eq_curryLeft, Pi.smul_apply]
  -- The two sides differ only in reading the forms on `TangentSpace I y` or on the model space
  -- `E`, which are the same space (as in `RoughForm.interior_apply_eq_curryLeft`).
  rfl

/-- The **dual Lefschetz operator** `Λ` on smooth real forms, from `(k + 2)`-forms to `k`-forms: at
each point it is the dual Lefschetz operator of the tangent space, the adjoint of the Lefschetz
operator for the inner product of forms
(`TauCeti.SmoothAlmostComplexStructure.alternatingFormInner_lefschetz_apply_val`). -/
def dualLefschetz (J : SmoothAlmostComplexStructure I M) (k : ℕ) :
    SmoothForm I M ℝ (k + 2) →ₗ[ℝ] SmoothForm I M ℝ k where
  toFun α := ⟨fun x ↦ (J.almostComplexStructureAt x).formDualLefschetz k (α.val x),
    (J.isSmoothForm_formDualLefschetz α).mem_smoothBundleForms⟩
  map_add' α β := Subtype.ext <| funext fun x ↦ map_add _ (α.val x) (β.val x)
  map_smul' c α := Subtype.ext <| funext fun x ↦ map_smul _ c (α.val x)

/-- At each point the dual Lefschetz operator is the dual Lefschetz operator of the tangent
space. -/
@[simp]
theorem dualLefschetz_apply_val (J : SmoothAlmostComplexStructure I M) (k : ℕ)
    (α : SmoothForm I M ℝ (k + 2)) (x : M) :
    (J.dualLefschetz k α).val x = (J.almostComplexStructureAt x).formDualLefschetz k (α.val x) :=
  (rfl)

/-! ### The pointwise Lefschetz algebra -/

variable (J : SmoothAlmostComplexStructure I M)
  (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)

/-- **`Λ` is the pointwise adjoint of `L`**: `⟨(L α)_x, β_x⟩ = ⟨α_x, (Λ β)_x⟩` for the inner
product of forms. -/
theorem alternatingFormInner_lefschetz_apply_val (k : ℕ) (α : SmoothForm I M ℝ k)
    (β : SmoothForm I M ℝ (k + 2)) (x : M) :
    alternatingFormInner (TangentSpace I x) (k + 2) ((J.lefschetz hJ k α).val x) (β.val x) =
      alternatingFormInner (TangentSpace I x) k (α.val x) ((J.dualLefschetz k β).val x) := by
  rw [lefschetz_apply_val, dualLefschetz_apply_val,
    AlmostComplexStructure.alternatingFormInner_formLefschetz_left]

/-- **`[Λ, L] = (n - k) Id` on smooth `k`-forms** for `k ≥ 2`, where `dim M = 2n`: for a
`(k + 2)`-form `α`, `Λ (L α) - L (Λ α) = (n - (k + 2)) α`. -/
theorem dualLefschetz_lefschetz_sub_lefschetz_dualLefschetz (k : ℕ)
    (α : SmoothForm I M ℝ (k + 2)) :
    J.dualLefschetz (k + 2) (J.lefschetz hJ (k + 2) α) - J.lefschetz hJ k (J.dualLefschetz k α) =
      ((finrank ℝ E : ℝ) / 2 - (k + 2)) • α :=
  Subtype.ext <| funext fun x ↦ by
    simpa using
      AlmostComplexStructure.formDualLefschetz_formLefschetz_sub_formLefschetz_formDualLefschetz
        (inner_almostComplexStructureAt_almostComplexStructureAt hJ x) k (α.val x)

/-- **`Λ L = (n - k) Id` on smooth `k`-forms** for `k < 2`, where `dim M = 2n`: in these degrees
`Λ` vanishes, so the commutator `[Λ, L]` is `Λ L`. -/
theorem dualLefschetz_lefschetz_of_lt_two {k : ℕ} (hk : k < 2) (α : SmoothForm I M ℝ k) :
    J.dualLefschetz k (J.lefschetz hJ k α) = ((finrank ℝ E : ℝ) / 2 - k) • α :=
  Subtype.ext <| funext fun x ↦ by
    simpa using AlmostComplexStructure.formDualLefschetz_formLefschetz_of_lt_two
      (inner_almostComplexStructureAt_almostComplexStructureAt hJ x) hk (α.val x)

/-- **`L` is injective on smooth `k`-forms for `k < n`**, where `dim M = 2n`. -/
theorem lefschetz_injective {k : ℕ} (hk : 2 * (k + 1) ≤ finrank ℝ E) :
    Function.Injective (J.lefschetz hJ k) := by
  refine (injective_iff_map_eq_zero _).2 fun α hα ↦ Subtype.ext <| funext fun x ↦ ?_
  have hn : k + 1 ≤ (J.almostComplexStructureAt x).complexFinrank := by
    -- The tangent space is the model space `E`.
    have h : finrank ℝ E = 2 * (J.almostComplexStructureAt x).complexFinrank :=
      (J.almostComplexStructureAt x).finrank_real_eq_two_mul_complexFinrank
    omega
  have h : (J.almostComplexStructureAt x).formLefschetz k (α.val x) = 0 := by
    simpa using congrArg (fun β : SmoothForm I M ℝ (k + 2) ↦ β.val x) hα
  simpa using AlmostComplexStructure.formLefschetz_injective
    (inner_almostComplexStructureAt_almostComplexStructureAt hJ x) hn (h.trans (map_zero _).symm)

end SmoothAlmostComplexStructure

end TauCeti
