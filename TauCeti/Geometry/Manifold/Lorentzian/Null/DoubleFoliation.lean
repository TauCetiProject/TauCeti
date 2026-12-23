/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Null.OpticalFunction
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Subspace
import TauCeti.LinearAlgebra.BilinearForm.Null.Pair
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Double null foliations

Let `g` be a nondegenerate metric of any signature `(p, q)` and any class, continuous metrics
included, on a finite-dimensional manifold `M`. A *double null foliation* of an open set `U` is a
pair of optical functions `u`, `w` on `U` with `g⁻¹(du, dw) < 0`. The two gradients are null
vectors that are not orthogonal, so they span a plane of signature `(1, 1)`, and `du`, `dw` are
linearly independent. The common level `{x ∈ U | u x = a, w x = b}` has codimension two, its
tangent space is the orthogonal complement of that plane, and the metric induced on it is
nondegenerate of signature `(p - 1, q - 1)`. For a Lorentzian metric the common levels are
spacelike.

The statements about the tangent image hold for every codimension-two immersion along which `u` and
`w` are locally constant, on manifolds that may have boundary and corners. On a manifold without
boundary `(u, w)` is a submersion at the points of `U`, and the common levels are embedded
submanifolds.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsDoubleNullFoliationOn`: double null foliations.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsDoubleNullFoliationOn.linearIndependent`:
  independence of the two differentials.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsDoubleNullFoliationOn.range_mfderiv_eq`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsDoubleNullFoliationOn.restrict_nondegenerate`
  and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsDoubleNullFoliationOn.sigPos_sigNeg_restrict`:
  the tangent space of a common level and the signature of the metric on it.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsDoubleNullFoliationOn.isSubmersionAtOfComplement`
  and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsDoubleNullFoliationOn.isSmoothEmbedding_level`:
  the pair `(u, w)` is a submersion, with embedded levels.
* `TauCeti.Manifold.LorentzianMetric.apply_mfderiv_pos_of_isDoubleNullFoliationOn`: for a
  Lorentzian metric the common levels are spacelike.
-/

public section

noncomputable section

open Bundle Function Module QuadraticMap Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}

namespace ContMDiffNondegenerateMetric

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-- A **double null foliation** of an open set `U` for a nondegenerate metric `g` of any signature:
two optical functions `u`, `w` on `U` with `g⁻¹(du, dw) < 0`. The inequality is written for the
gradients, as `g(grad u, grad w) < 0`; see `dualForm_mvfderiv`. -/
structure IsDoubleNullFoliationOn (u w : M → ℝ) (U : Set M) : Prop where
  /-- The first function is optical. -/
  left : g.IsOpticalFunctionOn u U
  /-- The second function is optical. -/
  right : g.IsOpticalFunctionOn w U
  /-- The two gradients pair negatively. -/
  apply_gradient_neg : ∀ x ∈ U, g x (g.gradient u x) (g.gradient w x) < 0

namespace IsDoubleNullFoliationOn

variable {g} {u w : M → ℝ} {U : Set M} (h : g.IsDoubleNullFoliationOn u w U)
include h

/-- Exchanging the two functions of a double null foliation gives a double null foliation. -/
theorem symm : g.IsDoubleNullFoliationOn w u U :=
  ⟨h.right, h.left, fun x hx ↦ by
    rw [g.apply_comm]
    exact h.apply_gradient_neg x hx⟩

/-- A double null foliation of a set restricts to every open subset. -/
theorem mono {V : Set M} (hV : IsOpen V) (hVU : V ⊆ U) : g.IsDoubleNullFoliationOn u w V :=
  ⟨h.left.mono hV hVU, h.right.mono hV hVU, fun x hx ↦ h.apply_gradient_neg x (hVU hx)⟩

/-- The two gradients of a double null foliation are null and not orthogonal. -/
private theorem null_pair {x : M} (hx : x ∈ U) :
    (g x).toBilinForm (g.gradient u x) (g.gradient u x) = 0 ∧
      (g x).toBilinForm (g.gradient w x) (g.gradient w x) = 0 ∧
      (g x).toBilinForm (g.gradient u x) (g.gradient w x) ≠ 0 := by
  simp only [ContinuousLinearMap.toBilinForm_apply]
  exact ⟨h.left.eikonal x hx, h.right.eikonal x hx, (h.apply_gradient_neg x hx).ne⟩

/-- The two gradients of a double null foliation are linearly independent. -/
theorem linearIndependent_gradient {x : M} (hx : x ∈ U) :
    LinearIndependent ℝ ![g.gradient u x, g.gradient w x] :=
  LinearMap.BilinForm.linearIndependent_pair_of_null (h.null_pair hx).1 (h.null_pair hx).2.1
    (h.null_pair hx).2.2

/-- **The two differentials of a double null foliation are linearly independent.** -/
theorem linearIndependent {x : M} (hx : x ∈ U) :
    LinearIndependent ℝ ![mvfderiv I u x, mvfderiv I w x] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  refine LinearIndependent.pair_iff.mp (h.linearIndependent_gradient hx) s t ?_
  refine g.nondegenerate x |>.1 _ fun v ↦ ?_
  have hv := congrArg (fun φ : TangentSpace I x →L[ℝ] ℝ ↦ φ v) hst
  simpa using hv

/-- The pair of functions of a double null foliation is `C¹` on its domain. -/
theorem contMDiffAt_pair {x : M} (hx : x ∈ U) :
    ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) 1 (fun z ↦ (u z, w z)) x :=
  (h.left.contMDiffAt hx).prodMk_space (h.right.contMDiffAt hx)

/-- The pair of functions of a double null foliation is differentiable, and its derivative is the
pair of the differentials. -/
private theorem mvfderiv_pair {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    mvfderiv I (fun z ↦ (u z, w z)) x v = (mvfderiv I u x v, mvfderiv I w x v) :=
  MDifferentiableAt.mvfderiv_prodMk_apply
    ((h.left.contMDiffAt hx).mdifferentiableAt one_ne_zero)
    ((h.right.contMDiffAt hx).mdifferentiableAt one_ne_zero) v

/-- Every point of the domain of a double null foliation is a regular point of the pair
`(u, w)`. -/
theorem isRegularPoint {x : M} (hx : x ∈ U) :
    IsRegularPoint I 𝓘(ℝ, ℝ × ℝ) (fun z ↦ (u z, w z)) x := by
  rw [isRegularPoint_iff_surjective_mvfderiv]
  rintro ⟨a, b⟩
  have hne := (h.apply_gradient_neg x hx).ne
  have huu := h.left.eikonal x hx
  have hww := h.right.eikonal x hx
  have hwu : mvfderiv I w x (g.gradient u x) = mvfderiv I u x (g.gradient w x) :=
    (g.apply_gradient_right w x _).symm.trans (g.apply_gradient_left u x _)
  rw [apply_gradient_left] at huu hww hne
  refine ⟨(a / mvfderiv I u x (g.gradient w x)) • g.gradient w x +
    (b / mvfderiv I u x (g.gradient w x)) • g.gradient u x, ?_⟩
  rw [h.mvfderiv_pair hx]
  simp only [map_add, map_smul, huu, hww, hwu, smul_eq_mul, mul_zero, add_zero, zero_add,
    div_mul_cancel₀ _ hne]

section Immersion

variable {F : S → M} {y : S} (hinj : Injective (mfderiv J I F y)) (hFU : F y ∈ U)
  (hdim : finrank ℝ E' + 2 = finrank ℝ E) (hu : ∀ᶠ z in 𝓝 y, u (F z) = u (F y))
  (hw : ∀ᶠ z in 𝓝 y, w (F z) = w (F y))
include hinj hFU hdim hu hw

/-- **Tangent spaces of common levels.** Along a codimension-two immersion on which both functions
of a double null foliation are locally constant, the tangent image is the orthogonal complement of
the plane of the two gradients. -/
theorem range_mfderiv_eq :
    (mfderiv J I F y).range = (g (F y)).toBilinForm.orthogonal
      (Submodule.span ℝ {g.gradient u (F y), g.gradient w (F y)}) := by
  have hconst : ∀ᶠ z in 𝓝 y, (u (F z), w (F z)) = (u (F y), w (F y)) := by
    filter_upwards [hu, hw] with z hzu hzw
    rw [hzu, hzw]
  rw [orthogonal_span_gradient_pair, (h.isRegularPoint hFU).range_mfderiv_eq_ker_mfderiv hconst hinj
    (by simpa using hdim), ← ker_mvfderiv]
  ext v
  simp [-ker_mvfderiv, h.mvfderiv_pair hFU]

/-- The metric is nondegenerate on the common levels of a double null foliation. -/
theorem restrict_nondegenerate :
    ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).Nondegenerate := by
  obtain ⟨h1, h2, h3⟩ := h.null_pair hFU
  rw [h.range_mfderiv_eq hinj hFU hdim hu hw]
  exact LinearMap.BilinForm.restrict_orthogonal_span_pair_nondegenerate_of_null
    (g.nondegenerate _) (g.symm _).isRefl h1 h2 h3

/-- **Signature of the common levels.** In signature `(p, q)`, the metric induced on the common
levels of a double null foliation has signature `(p - 1, q - 1)`. -/
theorem sigPos_sigNeg_restrict :
    sigPos ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).toQuadraticMap =
        (g.signature (F y)).1 - 1 ∧
      sigNeg ((g (F y)).toBilinForm.restrict (mfderiv J I F y).range).toQuadraticMap =
        (g.signature (F y)).2 - 1 := by
  obtain ⟨h1, h2, h3⟩ := h.null_pair hFU
  rw [h.range_mfderiv_eq hinj hFU hdim hu hw, signature_fst, signature_snd]
  exact LinearMap.BilinForm.sigPos_sigNeg_restrict_orthogonal_span_pair_of_null (g.symm _) h1 h2 h3

end Immersion

section Boundaryless

variable [I.Boundaryless]

/-- On a manifold without boundary, the pair of functions of a double null foliation is a `C¹`
submersion: near every point of its domain it is a linear projection in suitable charts, whose
fibres are the plaques of the foliation by the common levels. -/
theorem isSubmersionAtOfComplement {x : M} (hx : x ∈ U) :
    Manifold.IsSubmersionAtOfComplement (Fin (finrank ℝ E - finrank ℝ (ℝ × ℝ)) → ℝ)
      I 𝓘(ℝ, ℝ × ℝ) 1 (fun z ↦ (u z, w z)) x :=
  ContMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv
    (fun _ hx ↦ (h.contMDiffAt_pair hx).contMDiffWithinAt) h.left.isOpen hx le_rfl
    (isRegularPoint_iff.mp (h.isRegularPoint hx))

variable {n : ℕ} (hn : n + 2 = finrank ℝ E) (a b : ℝ)

/-- The regular-level atlas of the common level `{x ∈ U | (u x, w x) = (a, b)}` of a double null
foliation on a manifold without boundary. -/
abbrev levelChartedSpace : ChartedSpace (Fin n → ℝ) {x : M // x ∈ U ∧ (u x, w x) = (a, b)} :=
  regularLevelOnChartedSpace (U := ⟨U, h.left.isOpen⟩) (fun _ hx ↦ h.contMDiffAt_pair hx.1)
    (fun _ ↦ Iff.rfl) (fun _ hx ↦ h.isRegularPoint hx.1)
    (by rw [finrank_prod, finrank_self, ← hn, Nat.add_sub_cancel])

/-- **The common levels of a double null foliation are embedded** `C¹` submanifolds of codimension
two. The metric on their tangent spaces is described by `range_mfderiv_eq`,
`restrict_nondegenerate` and `sigPos_sigNeg_restrict`. -/
theorem isSmoothEmbedding_level :
    letI := h.levelChartedSpace hn a b
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I 1
      (Subtype.val : {x : M // x ∈ U ∧ (u x, w x) = (a, b)} → M) :=
  isSmoothEmbedding_coe_regularLevelOn (U := ⟨U, h.left.isOpen⟩) le_rfl
    (fun _ hx ↦ h.contMDiffAt_pair hx.1) (fun _ ↦ Iff.rfl) (fun _ hx ↦ h.isRegularPoint hx.1)
    (by rw [finrank_prod, finrank_self, ← hn, Nat.add_sub_cancel])

/-- The metric induced on a common level of a double null foliation, with its regular-level atlas,
is nondegenerate of signature `(p - 1, q - 1)`. -/
theorem sigPos_sigNeg_restrict_level (y : {x : M // x ∈ U ∧ (u x, w x) = (a, b)}) :
    letI := h.levelChartedSpace hn a b
    letI W := (mfderiv 𝓘(ℝ, Fin n → ℝ) I
      (Subtype.val : {x : M // x ∈ U ∧ (u x, w x) = (a, b)} → M) y).range
    ((g y).toBilinForm.restrict W).Nondegenerate ∧
      sigPos ((g y).toBilinForm.restrict W).toQuadraticMap = (g.signature y).1 - 1 ∧
      sigNeg ((g y).toBilinForm.restrict W).toQuadraticMap = (g.signature y).2 - 1 := by
  let := h.levelChartedSpace hn a b
  have hinj := (h.isSmoothEmbedding_level hn a b).isImmersion.mfderiv_injective one_ne_zero y
  have hdim : finrank ℝ (Fin n → ℝ) + 2 = finrank ℝ E := by rw [finrank_fin_fun, hn]
  have hconst (z : {x : M // x ∈ U ∧ (u x, w x) = (a, b)}) := z.property.2.trans
    y.property.2.symm
  have hu : ∀ᶠ z : {x : M // x ∈ U ∧ (u x, w x) = (a, b)} in 𝓝 y, u z = u y :=
    .of_forall fun z ↦ congrArg Prod.fst (hconst z)
  have hw : ∀ᶠ z : {x : M // x ∈ U ∧ (u x, w x) = (a, b)} in 𝓝 y, w z = w y :=
    .of_forall fun z ↦ congrArg Prod.snd (hconst z)
  exact ⟨h.restrict_nondegenerate hinj y.property.1 hdim hu hw,
    h.sigPos_sigNeg_restrict hinj y.property.1 hdim hu hw⟩

end Boundaryless

end IsDoubleNullFoliationOn

end ContMDiffNondegenerateMetric

/-- **The common levels of a double null foliation of a Lorentzian manifold are spacelike**: along
a codimension-two immersion on which both functions are locally constant, every nonzero tangent
vector has positive square. -/
theorem LorentzianMetric.apply_mfderiv_pos_of_isDoubleNullFoliationOn {g : LorentzianMetric I M k}
    {u w : M → ℝ} {U : Set M} (h : g.val.IsDoubleNullFoliationOn u w U) {F : S → M} {y : S}
    (hinj : Injective (mfderiv J I F y)) (hFU : F y ∈ U) (hdim : finrank ℝ E' + 2 = finrank ℝ E)
    (hu : ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) (hw : ∀ᶠ z in 𝓝 y, w (F z) = w (F y))
    {v : TangentSpace J y} (hv : v ≠ 0) :
    0 < g (F y) (mfderiv J I F y v) (mfderiv J I F y v) := by
  have hmem : mfderiv J I F y v ∈ (mfderiv J I F y).range := ⟨v, rfl⟩
  rw [h.range_mfderiv_eq hinj hFU hdim hu hw, val_apply] at hmem
  have hsum : g.val.gradient u (F y) + g.val.gradient w (F y) ∈
      Submodule.span ℝ {g.val.gradient u (F y), g.val.gradient w (F y)} :=
    add_mem (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hsp := (g.isLorentzian (F y)).forall_isSpacelike_orthogonal_iff.mpr ⟨_, hsum, ?_⟩ _ hmem
  · refine (LinearMap.BilinForm.isSpacelike_iff.mp hsp).resolve_right fun h0 ↦ hv (hinj ?_)
    rw [h0, map_zero]
  -- The sum of the gradients is timelike: its square is `2 g(grad u, grad w) < 0`.
  · have huw := h.apply_gradient_neg _ hFU
    have huu := h.left.eikonal _ hFU
    have hww := h.right.eikonal _ hFU
    rw [LinearMap.BilinForm.isTimelike_iff, ContinuousLinearMap.toBilinForm_apply, ← val_apply]
    rw [map_add, map_add, add_apply, add_apply, huu, hww, g.val.apply_comm _ (g.val.gradient w _)]
    linarith

end TauCeti.Manifold
