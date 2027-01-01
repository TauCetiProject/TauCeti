/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared

/-!
# Closed smooth differential forms

Closedness is the vanishing of the generic manifold exterior derivative of a smooth form. This
module also characterizes it by vanishing of the exterior derivatives of the chart expressions
(and hence of ordinary `extDeriv` on the interior of any chart target,
`TauCeti.SmoothForm.IsClosed.extDeriv_inChartAt_eq_zero`).
Finite sums of closed forms are closed (`TauCeti.SmoothForm.isClosed_sum`).
It also restates closedness through the bundled derivative `mextDerivₗ` and shows that
exterior derivatives and their images under coefficient maps are closed
(`TauCeti.SmoothForm.mextDerivₗ_mapCoeff_mextDerivₗ`), as is a form differing from a closed form
by an exterior derivative (`TauCeti.SmoothForm.IsClosed.of_mextDeriv_eq_sub`) and a one-form
equal to a constant multiple of a differential
(`TauCeti.SmoothForm.isClosed_of_degreeOneEquiv_eq_smul_mfderiv`, with the coordinate form
`TauCeti.SmoothForm.isClosed_of_degreeOneEquiv_eq_mul_mfderiv_apply`).
Two forms with the same exterior derivative at a point differ by a form whose exterior derivative
vanishes there (`TauCeti.SmoothForm.mextDerivₗ_sub_apply_eq_zero`).
The degree-two specialization in `TwoForm.Closed` supplies a constant-form convenience theorem.
Since pullback commutes with the exterior derivative, smooth pullback sends closed forms to closed
forms (`TauCeti.SmoothForm.IsClosed.mpullback`), and a map pulling a form `α'` back to `α + dβ` near
a point pulls `dα'` back to `dα` there (`TauCeti.mpullback_mextDeriv_apply_of_eventuallyEq`).
The forms whose exterior derivative vanishes at a given point form an additive subgroup
(`TauCeti.closedAtForms`, with membership through the bundled derivative in
`TauCeti.mem_closedAtForms_iff_mextDerivₗ`); a form lies in it at every point near `b` exactly
when it is closed near `b`.
The predicate and its generic API live here so they can be reused at every degree.
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

section OnceDifferentiable

variable [IsManifold I 1 M] {form : SmoothForm I M F k}

/-- A smooth form is closed when the generic manifold exterior derivative vanishes. -/
def IsClosed (form : SmoothForm I M F k) : Prop := mextDeriv form.val = 0

/-- Closedness is exactly the vanishing of the manifold exterior derivative. -/
theorem isClosed_def (form : SmoothForm I M F k) :
    form.IsClosed ↔ mextDeriv form.val = 0 :=
  Iff.rfl

/-- On a manifold of finite dimension at most `k`, every smooth `k`-form is closed, since there are
no nonzero `(k + 1)`-forms. In particular, top-degree forms are closed. -/
theorem isClosed_of_finrank_le [FiniteDimensional ℝ E] (h : Module.finrank ℝ E ≤ k)
    (form : SmoothForm I M F k) : form.IsClosed :=
  mextDeriv_eq_zero_of_finrank_le h form.val

/-- Closedness can equivalently be checked pointwise on the exterior derivative. -/
theorem isClosed_iff_forall_mextDeriv_apply_eq_zero (form : SmoothForm I M F k) :
    form.IsClosed ↔ ∀ x, mextDeriv form.val x = 0 := by
  rw [isClosed_def, funext_iff]
  simp only [Pi.zero_apply]

/-- The zero smooth form is closed. -/
theorem isClosed_zero : (0 : SmoothForm I M F k).IsClosed := by
  rw [isClosed_def]
  exact mextDeriv_zero

/-- The sum of two closed smooth forms is closed. -/
theorem IsClosed.add {form' : SmoothForm I M F k} (h : form.IsClosed)
    (h' : form'.IsClosed) : (form + form').IsClosed := by
  rw [isClosed_def, SmoothForm.add_toRoughForm]
  have hform : IsSmoothForm I ∞ form.val := form.isSmoothForm
  have hform' : IsSmoothForm I ∞ form'.val := form'.isSmoothForm
  funext x
  rw [mextDeriv_add
    ((hform.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp))
    ((hform'.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)), h, h']
  simp

/-- A finite sum of closed smooth forms is closed. -/
theorem isClosed_sum {ι : Type*} {s : Finset ι} {φ : ι → SmoothForm I M F k}
    (h : ∀ i ∈ s, (φ i).IsClosed) : (∑ i ∈ s, φ i).IsClosed :=
  Finset.sum_induction _ _ (fun _ _ ↦ IsClosed.add) isClosed_zero h

/-- A scalar multiple of a closed smooth form is closed, for any scalars acting continuously on
the coefficients and commuting with the real action (for instance `ℝ`, or `ℂ` on complex-valued
forms). -/
theorem IsClosed.smul {S : Type*} [Monoid S] [DistribMulAction S F] [ContinuousConstSMul S F]
    [SMulCommClass ℝ S F] (c : S) (h : form.IsClosed) : (c • form).IsClosed := by
  rw [isClosed_def, SmoothForm.smul_toRoughForm, RoughForm.smul_eq_mapCoeff,
    mextDeriv_mapCoeff _ (form.isSmoothForm.of_le (by simp)), h, RoughForm.mapCoeff_zero]

/-- The negative of a closed smooth form is closed. -/
theorem IsClosed.neg (h : form.IsClosed) : (-form).IsClosed := by
  rw [isClosed_def, SmoothForm.neg_toRoughForm]
  rw [mextDeriv_neg, h, neg_zero]

/-- The difference of two closed smooth forms is closed. -/
theorem IsClosed.sub {form' : SmoothForm I M F k} (h : form.IsClosed)
    (h' : form'.IsClosed) : (form - form').IsClosed := by
  rw [sub_eq_add_neg]
  exact SmoothForm.IsClosed.add (form := form) h
    (SmoothForm.IsClosed.neg (form := form') h')

/-- Constant forms on a model space are closed. -/
theorem isClosed_const {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (A : V [⋀^Fin k]→L[ℝ] F) :
    (SmoothForm.const A : SmoothForm (modelWithCornersSelf ℝ V) V F k).IsClosed := by
  rw [isClosed_def]
  have hconst : (fun y : V => A.compContinuousLinearMap
      (NormedSpace.fromTangentSpace y).toContinuousLinearMap) = fun _ => A := by
    funext y
    ext v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simp [NormedSpace.fromTangentSpace, tangentSpaceCastModel]
    congr 1
  rw [SmoothForm.const_toRoughForm]
  rw [hconst]
  exact mextDeriv_const A

/-- The coordinate one-form `dz` of the real line is closed. -/
theorem isClosed_realLineCoordForm : realLineCoordForm.IsClosed := by
  -- `dz` agrees pointwise with a constant form, which is closed.
  have h : realLineCoordForm = SmoothForm.const
      (ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 (ContinuousLinearMap.id ℝ ℝ)) := by
    ext z v
    rw [realLineCoordForm_apply, const_apply]
    rfl
  rw [h]
  exact isClosed_const _

end OnceDifferentiable

section TwiceDifferentiable

/-! The statements below assume a `C²` manifold; the `C¹` structure that `SmoothForm` and
`IsClosed` ask for is derived from it. -/

variable [IsManifold I 2 M] {form : SmoothForm I M F k}

/-- Closedness is equivalent to vanishing of the exterior derivative of every chart expression
within the model range, at every point of the chart target. -/
theorem isClosed_iff_forall_extDerivWithin_inChartAt_eq_zero
    (form : SmoothForm I M F k) :
    form.IsClosed ↔ ∀ x₀ z, z ∈ (extChartAt I x₀).target →
      extDerivWithin (RoughForm.inChartAt form.val x₀) (Set.range I) z = 0 := by
  have hform : IsSmoothForm I 1 form.val := form.isSmoothForm.of_le (by norm_num)
  constructor
  · intro h x₀ z hz
    rw [isClosed_def] at h
    rw [← hform.inChartAt_mextDeriv_eq x₀ hz, h, RoughForm.inChartAt_zero]
    simp
  · intro h
    rw [isClosed_def]
    funext x
    rw [mextDeriv_def]
    exact h x (extChartAt I x x) (mem_extChartAt_target x)

/-- For a closed smooth form on a `C²` manifold, the ordinary flat exterior derivative `extDeriv`
of its coordinate expression in any preferred chart vanishes on the interior of the chart
target. -/
theorem IsClosed.extDeriv_inChartAt_eq_zero
    (h : form.IsClosed) (x₀ : M) {z : E} (hz : z ∈ interior (extChartAt I x₀).target) :
    extDeriv (RoughForm.inChartAt form.val x₀) z = 0 := by
  have hform : IsSmoothForm I 1 form.val := form.isSmoothForm.of_le (by norm_num)
  rw [isClosed_def] at h
  rw [← hform.inChartAt_mextDeriv_eq_extDeriv x₀ hz, h, RoughForm.inChartAt_zero, Pi.zero_apply]

/-- Closedness is the vanishing of the bundled exterior derivative. -/
theorem isClosed_iff_mextDerivₗ_eq_zero (form : SmoothForm I M F k) :
    form.IsClosed ↔ mextDerivₗ I k form = 0 := by
  rw [isClosed_def, ← mextDerivₗ_apply I k form, ZeroMemClass.coe_eq_zero]

/-- The exterior derivative of a smooth form is closed. -/
theorem isClosed_mextDerivₗ (form : SmoothForm I M F k) :
    (mextDerivₗ I k form).IsClosed := by
  rw [isClosed_def, mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]

/-- The image of an exterior derivative under a coefficient map is closed: `d(L ∘ dφ) = 0`. -/
theorem mextDerivₗ_mapCoeff_mextDerivₗ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (φ : SmoothForm I M F k) :
    mextDerivₗ I (k + 1) (mapCoeff L (mextDerivₗ I k φ)) = 0 := by
  rw [mextDerivₗ_mapCoeff, ← LinearMap.comp_apply (mextDerivₗ I (k + 1)),
    mextDerivₗ_comp_mextDerivₗ, LinearMap.zero_apply, map_zero]

/-- Two forms with the same exterior derivative at `x`, such as two local primitives of one form,
differ by a form whose exterior derivative vanishes at `x`. -/
theorem mextDerivₗ_sub_apply_eq_zero {φ ψ : SmoothForm I M F k} {x : M}
    (h : (mextDerivₗ I k φ).val x = (mextDerivₗ I k ψ).val x) :
    (mextDerivₗ I k (φ - ψ)).val x = 0 := by
  rw [mextDerivₗ_sub_apply, h, sub_self]

/-- If `σ₀` is closed and `σ₁ - σ₀ = dβ`, then `σ₁ = σ₀ + dβ` is closed. -/
theorem IsClosed.of_mextDeriv_eq_sub {σ₀ σ₁ : SmoothForm I M F (k + 1)} (h₀ : σ₀.IsClosed)
    {β : SmoothForm I M F k} (hβ : mextDeriv β.val = (σ₁ - σ₀).val) : σ₁.IsClosed := by
  have h : (σ₁ - σ₀).IsClosed := by
    rw [isClosed_def, ← hβ]
    exact SmoothForm.mextDeriv_mextDeriv β
  simpa using h₀.add h

/-- A one-form whose values are a constant multiple `c • df` of the differential of a smooth
function `f` is closed. -/
theorem isClosed_of_degreeOneEquiv_eq_smul_mfderiv {φ : SmoothForm I M F 1} {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {c : ℝ}
    (h : ∀ x v, degreeOneEquiv φ x v = c • mfderiv I 𝓘(ℝ, F) f x v) : φ.IsClosed := by
  let g : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ := ⟨f, hf⟩
  -- `φ = c • d f`, compared as sections of the cotangent bundle.
  have hφ : φ = c • mextDerivₗ I 0 (ofFunction g) := by
    refine degreeOneEquiv.injective (ContMDiffSection.ext fun x ↦ ?_)
    ext v
    rw [map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, smul_apply,
      degreeOneEquiv_mextDerivₗ, ofFunction_apply_zero, ContMDiffMap.coeFn_mk,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
    exact h x v
  rw [hφ]
  exact (isClosed_mextDerivₗ _).smul c

/-- A real one-form whose values are a constant multiple `c * d(a_i)` of the differential of a
coordinate of a smooth map `a : M → ℝ^ι` is closed. -/
theorem isClosed_of_degreeOneEquiv_eq_mul_mfderiv_apply {ι : Type*} [Fintype ι]
    {φ : SmoothForm I M ℝ 1} {a : M → ι → ℝ} (ha : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ a) {c : ℝ} {i : ι}
    (h : ∀ x v, degreeOneEquiv φ x v = c * mfderiv I 𝓘(ℝ, ι → ℝ) a x v i) : φ.IsClosed :=
  isClosed_of_degreeOneEquiv_eq_smul_mfderiv
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contMDiff.comp ha) fun x v ↦ by
      rw [h, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasMFDerivAt.comp x
        ((ha x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
      -- The value `(proj i ∘ da_x) v` is the coordinate `da_x v i`, and the scalar multiplication
      -- on `TangentSpace 𝓘(ℝ, ℝ) _ = ℝ` is multiplication, so the two sides agree by definition.
      rfl

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']

/-- The smooth pullback of a closed form is closed. -/
theorem IsClosed.mpullback {φ : SmoothForm I' M' F k} (hφ : φ.IsClosed) (f : M → M')
    (hf : ContMDiff I I' ∞ f) : (mpullback f hf φ).IsClosed := by
  rw [isClosed_def, ← mextDerivₗ_apply, mextDerivₗ_mpullback, coe_mpullback, mextDerivₗ_apply,
    (isClosed_def φ).mp hφ, map_zero]

/-- Along a surjective smooth map whose derivatives are all surjective, a smooth form is closed
exactly when its pullback is. -/
theorem isClosed_mpullback_iff_of_surjective {φ : SmoothForm I' M' F k} {f : M → M'}
    (hf : ContMDiff I I' ∞ f) (hsurj : Function.Surjective f)
    (hdf : ∀ x, Function.Surjective (mfderiv I I' f x)) :
    (mpullback f hf φ).IsClosed ↔ φ.IsClosed := by
  rw [isClosed_def, isClosed_def, ← mextDerivₗ_apply, mextDerivₗ_mpullback, coe_mpullback,
    mextDerivₗ_apply]
  exact (TauCeti.mpullback_injective_of_surjective hsurj hdf).eq_iff'
    (map_zero (TauCeti.mpullback I I' f))

end Pullback

end TwiceDifferentiable

end SmoothForm

section Exact

variable [IsManifold I 2 M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']

/-- **Pullbacks up to an exact form preserve exterior derivatives.** If `φ^* α' = α + dβ` near `x`,
for a map `φ` which is `C²` at `x` and a `C²` form `β`, then `φ^* dα' = dα` at `x`. -/
theorem mpullback_mextDeriv_apply_of_eventuallyEq {α : SmoothForm I M F (k + 1)}
    {α' : SmoothForm I' M' F (k + 1)} {β : RoughForm I M F k} {φ : M → M'} {x : M}
    (hφ : ContMDiffAt I I' 2 φ x) (hβ : IsSmoothForm I 2 β)
    (h : ∀ᶠ y in 𝓝 x, mpullback I I' φ α'.val y = α.val y + mextDeriv β y) :
    mpullback I I' φ (mextDeriv α'.val) x = mextDeriv α.val x := by
  have hdβ : IsSmoothForm I 1 (mextDeriv β) := isSmoothForm_mextDeriv hβ (by norm_num)
  -- `φ^* dα' = d(φ^* α') = d(α + dβ) = dα + d(dβ) = dα` at `x`.
  rw [mpullback_mextDeriv_at hφ ((α'.contMDiff (φ x)).of_le (by simp)),
    mextDeriv_congr_of_eventuallyEq (η := α.val + mextDeriv β) h,
    mextDeriv_add ((α.isSmoothForm.contDiffWithinAt_inChartAt_self x).differentiableWithinAt
        (by simp)) ((hdβ.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)),
    mextDeriv_mextDeriv β ((isSmoothBundleForm_def _ _).mpr hβ.contMDiff), Pi.zero_apply, add_zero]

end Exact

section ClosedAt

variable (I) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [IsManifold I 1 M]

/-- **The forms closed at `b`**: the smooth `k`-forms on `M` whose exterior derivative vanishes
at `b`. A form lies in `closedAtForms I k y` for every `y` near `b` exactly when it is closed
near `b`. -/
def closedAtForms (k : ℕ) (b : M) : AddSubgroup (SmoothForm I M F k) where
  carrier := {α | mextDeriv α.val b = 0}
  zero_mem' := by simp [mextDeriv_zero]
  add_mem' {α α'} hα hα' := by
    simp only [Set.mem_ofPred_eq, SmoothForm.add_toRoughForm] at hα hα' ⊢
    rw [mextDeriv_add
      ((α.isSmoothForm.contDiffWithinAt_inChartAt_self b).differentiableWithinAt (by simp))
      ((α'.isSmoothForm.contDiffWithinAt_inChartAt_self b).differentiableWithinAt (by simp)),
      hα, hα', add_zero]
  neg_mem' {α} hα := by
    simp only [Set.mem_ofPred_eq, SmoothForm.neg_toRoughForm] at hα ⊢
    rw [mextDeriv_neg, Pi.neg_apply, hα, neg_zero]

variable {I} in
@[simp]
theorem mem_closedAtForms {k : ℕ} {b : M} {α : SmoothForm I M F k} :
    α ∈ closedAtForms I k b ↔ mextDeriv α.val b = 0 :=
  Iff.rfl

end ClosedAt

section ClosedAtLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [IsManifold I 2 M]

/-- On a `C²` manifold, a form is closed at `b` exactly when its bundled exterior derivative
`mextDerivₗ` vanishes at `b`. -/
theorem mem_closedAtForms_iff_mextDerivₗ {k : ℕ} {b : M} {α : SmoothForm I M F k} :
    α ∈ closedAtForms I k b ↔ (mextDerivₗ I k α).val b = 0 := by
  rw [mextDerivₗ_apply, mem_closedAtForms]

end ClosedAtLinear

end TauCeti

end
