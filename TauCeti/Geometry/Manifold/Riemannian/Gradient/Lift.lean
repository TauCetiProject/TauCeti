/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Minimal lifts of vectors along vector-valued maps

Let `M` be a Riemannian manifold and `μ : M → F` a map to a real normed space. At a point `x`, a
vector `w ∈ F` in the image of the differential `dμ_x` has a unique preimage orthogonal to the
kernel of `dμ_x`, the preimage of least length. This file calls it the **gradient lift**
`TauCeti.Manifold.gradientLift I μ w x`, and sets it to `0` when `w` is not in the image of `dμ_x`.
For a real-valued `μ` and `w = 1` it is `grad μ / |grad μ|²` wherever the gradient is nonzero, and
in general it is a linear combination of the gradients of the coordinates of `μ`.
For a real-valued target and any `r`, `TauCeti.Manifold.gradientLift_real_eq_smul`
gives the formula `(r * ‖grad μ‖⁻²) • grad μ`, which vanishes at critical points.

* **Characterization.** A vector `u` orthogonal to `ker dμ_x` with `dμ_x u = w` is the gradient
  lift (`TauCeti.Manifold.eq_gradientLift`). The gradient lift is always orthogonal to `ker dμ_x`
  (`TauCeti.Manifold.gradientLift_mem_orthogonal_ker`), and it is a preimage of `w` whenever `w` is
  in the image of `dμ_x` (`TauCeti.Manifold.mvfderiv_gradientLift_of_mem_range`), in particular at
  every regular point `x` of `μ`, where `dμ_x` is onto (`TauCeti.Manifold.mvfderiv_gradientLift`).
  When `w` has no preimage orthogonal to `ker dμ_x`, the gradient lift is `0`
  (`TauCeti.Manifold.gradientLift_eq_zero_of_not_exists`). The gradient lift of `0` is `0`
  (`TauCeti.Manifold.gradientLift_zero`), the gradient lift is homogeneous in `w`
  (`TauCeti.Manifold.gradientLift_smul`), and it is additive on the image of `dμ_x`
  (`TauCeti.Manifold.gradientLift_add`).
* **Smoothness.** For a smooth metric and a smooth map `μ` to a finite-dimensional space, the
  vector field `x ↦ gradientLift I μ w x` is smooth near every regular point
  (`TauCeti.Manifold.contMDiffAt_gradientLift`). Near such a point it is
  `∑ i, cᵢ grad μᵢ`, where `μᵢ` are the coordinates of `μ` in a basis and `c = G⁻¹ w` for the Gram
  operator `G` of the gradients `grad μᵢ`; `G` is invertible at the regular points, and inverting
  it is smooth.
* **Naturality.** A map `f` with `μ ∘ f = μ` whose differential preserves the inner product, such
  as an isometry, carries the gradient lift at any point `x` to the gradient lift at `f x`
  (`TauCeti.Manifold.mfderiv_gradientLift`), since its differential carries the kernel and image
  of `dμ_x` onto those of `dμ_(f x)` and preserves orthogonality. In particular the gradient
  lift is invariant under every group acting by isometries and preserving `μ`.

So `x ↦ gradientLift I μ w x` is a smooth vector field near the regular points along which `μ`
moves with constant velocity `w`. For a proper map, an invariant metric and a segment of regular
values, the flow of a cut-off of the gradient lift transports the levels of `μ` over the segment
equivariantly into each other (`TauCeti.Manifold.exists_equivariant_flow_apply_eq_add_smul`).

## Main definitions

* `TauCeti.Manifold.gradientLift I μ w x`: the preimage of `w` under `dμ_x` orthogonal to its
  kernel, or `0` if there is none.

## Main results

* `TauCeti.Manifold.eq_gradientLift`: the characterization of the gradient lift.
* `TauCeti.Manifold.gradientLift_mem_orthogonal_ker`: the lift is orthogonal to `ker dμ_x`.
* `TauCeti.Manifold.mvfderiv_gradientLift_of_mem_range`, `TauCeti.Manifold.mvfderiv_gradientLift`:
  `dμ_x (gradientLift I μ w x) = w` when `w` is in the image of `dμ_x`, e.g. at a regular point.
* `TauCeti.Manifold.contMDiffAt_gradientLift`: the gradient lift is smooth near regular points.
* `TauCeti.Manifold.mfderiv_gradientLift`: isometries preserving `μ` carry gradient lifts to
  gradient lifts.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Chapter 13
  (gradients and Riemannian metrics).
-/

public section

open Bundle Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : M → F} {w : F} {x : M}

variable (I) in
/-- The **gradient lift** of a vector `w ∈ F` along `μ : M → F` at `x`: the unique tangent vector
`u` orthogonal to the kernel of `dμ_x` with `dμ_x u = w`, the preimage of `w` of least length, and
`0` if `w` is not in the image of `dμ_x`. When `w` is in that image it is a preimage of `w`
(`TauCeti.Manifold.mvfderiv_gradientLift_of_mem_range`). -/
def gradientLift (μ : M → F) (w : F) (x : M) : TangentSpace I x := by
  classical
  exact if h : ∃ u ∈ (mvfderiv I μ x).kerᗮ, mvfderiv I μ x u = w then h.choose else 0

omit [FiniteDimensional ℝ E] in
/-- **Characterization of the gradient lift.** A tangent vector orthogonal to the kernel of
`dμ_x` and mapped to `w` by `dμ_x` is the gradient lift of `w`. -/
theorem eq_gradientLift {u : TangentSpace I x} (hu : u ∈ (mvfderiv I μ x).kerᗮ)
    (huw : mvfderiv I μ x u = w) : u = gradientLift I μ w x := by
  have h : ∃ u ∈ (mvfderiv I μ x).kerᗮ, mvfderiv I μ x u = w := ⟨u, hu, huw⟩
  rw [gradientLift, dite_eq_left_of_eq_true (eq_true h)]
  exact LinearMap.eq_of_mem_orthogonal_ker hu h.choose_spec.1 (huw.trans h.choose_spec.2.symm)

omit [FiniteDimensional ℝ E] in
/-- When `w` has no preimage under `dμ_x` orthogonal to the kernel of `dμ_x`, the gradient lift of
`w` is `0`. -/
theorem gradientLift_eq_zero_of_not_exists
    (h : ¬∃ u ∈ (mvfderiv I μ x).kerᗮ, mvfderiv I μ x u = w) : gradientLift I μ w x = 0 := by
  rw [gradientLift, dite_eq_right_of_eq_false (eq_false h)]

omit [FiniteDimensional ℝ E] in
/-- When `w` is not in the image of `dμ_x`, the gradient lift of `w` is `0`. -/
theorem gradientLift_eq_zero_of_notMem_range (hw : w ∉ (mvfderiv I μ x).range) :
    gradientLift I μ w x = 0 :=
  gradientLift_eq_zero_of_not_exists fun ⟨u, _, hu⟩ ↦ hw ⟨u, hu⟩

omit [FiniteDimensional ℝ E] in
/-- The gradient lift of `0` is `0`. -/
@[simp]
theorem gradientLift_zero : gradientLift I μ 0 x = 0 :=
  (eq_gradientLift (Submodule.zero_mem _) (map_zero _)).symm

/-- In a real target, the lift of `r` is the gradient scaled by `r / ‖∇f‖²`.
At a critical point the lift is zero. -/
theorem gradientLift_real_eq_smul [IsManifold I 1 M] {f : M → ℝ} (r : ℝ) :
    gradientLift I f r x = (r * (‖mgradient I f x‖ ^ 2)⁻¹) • mgradient I f x := by
  by_cases hx : mgradient I f x = 0
  · have hd := mgradient_eq_zero_iff.1 hx
    rw [hx, smul_zero]
    rcases eq_or_ne r 0 with rfl | hr
    · exact gradientLift_zero
    exact gradientLift_eq_zero_of_not_exists fun ⟨v, _, hv⟩ ↦
      hr (by simpa only [hd, zero_apply] using hv.symm)
  symm
  refine eq_gradientLift ((Submodule.mem_orthogonal _ _).2 fun v hv ↦ ?_) ?_
  · have hdf : mvfderiv I f x v = 0 := LinearMap.mem_ker.1 hv
    rw [real_inner_smul_right, inner_mgradient_right, hdf, mul_zero]
  · rw [map_smul, smul_eq_mul, mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hx]

omit [FiniteDimensional ℝ E] in
/-- The gradient lift of `w` is orthogonal to the kernel of `dμ_x`. -/
theorem gradientLift_mem_orthogonal_ker (w : F) :
    gradientLift I μ w x ∈ (mvfderiv I μ x).kerᗮ := by
  by_cases h : ∃ u ∈ (mvfderiv I μ x).kerᗮ, mvfderiv I μ x u = w
  · obtain ⟨u, hu, huw⟩ := h
    exact eq_gradientLift hu huw ▸ hu
  · rw [gradientLift_eq_zero_of_not_exists h]
    exact Submodule.zero_mem _

/-- When `w` is in the image of `dμ_x`, the gradient lift of `w` is a preimage of `w`:
`dμ_x (gradientLift) = w`. It is the component orthogonal to `ker dμ_x` of any preimage. -/
theorem mvfderiv_gradientLift_of_mem_range (hw : w ∈ (mvfderiv I μ x).range) :
    mvfderiv I μ x (gradientLift I μ w x) = w := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨u, hu, huw⟩ :=
    LinearMap.exists_mem_orthogonal_ker_apply_eq (mvfderiv I μ x : TangentSpace I x →ₗ[ℝ] F) v
  rw [← eq_gradientLift hu huw]
  exact huw

/-- At a regular point, the gradient lift of `w` is a preimage of `w`: `dμ_x (gradientLift) = w`.
-/
theorem mvfderiv_gradientLift (hx : IsRegularPoint I 𝓘(ℝ, F) μ x) (w : F) :
    mvfderiv I μ x (gradientLift I μ w x) = w :=
  mvfderiv_gradientLift_of_mem_range (isRegularPoint_iff_surjective_mvfderiv.1 hx w)

omit [FiniteDimensional ℝ E] in
/-- The gradient lift is homogeneous in `w`: the gradient lift of `r • w` is `r` times the gradient
lift of `w`. -/
@[simp]
theorem gradientLift_smul (r : ℝ) (w : F) :
    gradientLift I μ (r • w) x = r • gradientLift I μ w x := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  by_cases h : ∃ u ∈ (mvfderiv I μ x).kerᗮ, mvfderiv I μ x u = w
  · obtain ⟨u, hu, rfl⟩ := h
    rw [← eq_gradientLift hu rfl, ← eq_gradientLift (Submodule.smul_mem _ r hu) (map_smul _ r u)]
  · rw [gradientLift_eq_zero_of_not_exists h, smul_zero]
    refine gradientLift_eq_zero_of_not_exists fun ⟨u, hu, huw⟩ ↦
      h ⟨r⁻¹ • u, Submodule.smul_mem _ _ hu, ?_⟩
    rw [map_smul, huw, inv_smul_smul₀ hr]

/-- The gradient lift is additive on the image of `dμ_x`, in particular at every regular point:
the gradient lift of `w + w'` is the sum of the gradient lifts of `w` and `w'`. -/
theorem gradientLift_add {w' : F} (hw : w ∈ (mvfderiv I μ x).range)
    (hw' : w' ∈ (mvfderiv I μ x).range) :
    gradientLift I μ (w + w') x = gradientLift I μ w x + gradientLift I μ w' x :=
  (eq_gradientLift (add_mem (gradientLift_mem_orthogonal_ker w)
    (gradientLift_mem_orthogonal_ker w')) (by
      rw [map_add, mvfderiv_gradientLift_of_mem_range hw,
        mvfderiv_gradientLift_of_mem_range hw'])).symm

/-! ### The gradient lift in coordinates -/

section Coordinates

variable [IsManifold I 1 M] [FiniteDimensional ℝ F]

/-- The `i`-th coordinate of `F` in its standard basis, as a continuous linear form. -/
private def coord (i : Fin (finrank ℝ F)) : F →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ F) ↦ ℝ) i).comp
    ((Module.finBasis ℝ F).equivFunL : F →L[ℝ] Fin (finrank ℝ F) → ℝ)

private theorem coord_apply (i : Fin (finrank ℝ F)) (z : F) :
    coord i z = (Module.finBasis ℝ F).equivFun z i := by
  simp [coord]

variable (I) in
/-- The gradient of the `i`-th coordinate of `μ`. -/
private def coordGrad (μ : M → F) (i : Fin (finrank ℝ F)) (x : M) : TangentSpace I x :=
  mgradient I (coord i ∘ μ) x

/-- The inner product with the gradient of the `i`-th coordinate of `μ` is the `i`-th coordinate of
the differential of `μ`. -/
private theorem inner_coordGrad (hμ : MDifferentiableAt I 𝓘(ℝ, F) μ x) (i : Fin (finrank ℝ F))
    (u : TangentSpace I x) :
    inner ℝ (coordGrad I μ i x) u = coord i (mvfderiv I μ x u) := by
  rw [coordGrad, inner_mgradient, (coord i).mvfderiv_comp_apply hμ]

/-- Each coordinate gradient is orthogonal to the kernel of `dμ_x`. -/
private theorem coordGrad_mem_orthogonal_ker (hμ : MDifferentiableAt I 𝓘(ℝ, F) μ x)
    (i : Fin (finrank ℝ F)) : coordGrad I μ i x ∈ (mvfderiv I μ x).kerᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
  rw [real_inner_comm, inner_coordGrad hμ, hu, map_zero]

variable (I) in
/-- The Gram operator of the coordinate gradients of `μ` at `x`: the operator `c ↦ A *ᵥ c` of the
Gram matrix `A = Matrix.gram ℝ` of the vectors `grad μᵢ`. -/
private def gram (μ : M → F) (x : M) : (Fin (finrank ℝ F) → ℝ) →L[ℝ] (Fin (finrank ℝ F) → ℝ) :=
  (Matrix.gram ℝ fun k ↦ coordGrad I μ k x).mulVecCLM

variable (I) in
/-- The combination `∑ i, cᵢ grad μᵢ` of the coordinate gradients of `μ` at `x`. -/
private def comb (μ : M → F) (x : M) (c : Fin (finrank ℝ F) → ℝ) : TangentSpace I x :=
  ∑ i, c i • coordGrad I μ i x

/-- The Gram operator sends `c` to the coordinates of `dμ_x (∑ i, cᵢ grad μᵢ)`. -/
private theorem gram_apply (hμ : MDifferentiableAt I 𝓘(ℝ, F) μ x)
    (c : Fin (finrank ℝ F) → ℝ) (i : Fin (finrank ℝ F)) :
    gram I μ x c i = coord i (mvfderiv I μ x (comb I μ x c)) := by
  rw [← inner_coordGrad hμ, comb, inner_sum]
  simp [gram, Matrix.mulVec, dotProduct, Matrix.gram_apply, inner_smul_right, mul_comm]

/-- At a regular point the Gram operator is invertible: if `∑ i, cᵢ grad μᵢ` is orthogonal to all
the coordinate gradients, it is zero, so the form `∑ i, cᵢ μᵢ` has zero differential, which forces
`c = 0` since `dμ_x` is onto. -/
private theorem isUnit_gram (hμ : MDifferentiableAt I 𝓘(ℝ, F) μ x)
    (hx : IsRegularPoint I 𝓘(ℝ, F) μ x) : IsUnit (gram I μ x) := by
  have hinj : Injective (gram I μ x) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    -- The combination `u = ∑ i, cᵢ grad μᵢ` has `⟪u, u⟫ = ∑ i, cᵢ (Gc)ᵢ = 0`.
    have hc' : ∀ i, coord i (mvfderiv I μ x (comb I μ x c)) = 0 := fun i ↦ by
      rw [← gram_apply hμ]
      exact congrFun hc i
    have hu : comb I μ x c = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      nth_rewrite 1 [comb]
      rw [sum_inner]
      simp only [real_inner_smul_left, inner_coordGrad hμ, hc', mul_zero, Finset.sum_const_zero]
    -- Hence `∑ i, cᵢ (dμ_x v)ᵢ = ⟪u, v⟫ = 0` for every `v`, and `dμ_x` is onto.
    funext k
    obtain ⟨v, hv⟩ := isRegularPoint_iff_surjective_mvfderiv.1 hx (Module.finBasis ℝ F k)
    have h0 : inner ℝ (comb I μ x c) v = 0 := by rw [hu, inner_zero_left]
    rw [comb, sum_inner] at h0
    simpa [real_inner_smul_left, inner_coordGrad hμ, hv, coord_apply, Pi.single_apply] using h0
  -- An injective endomorphism of a finite-dimensional space is bijective.
  have hsurj : Surjective (gram I μ x : (Fin (finrank ℝ F) → ℝ) →ₗ[ℝ] Fin (finrank ℝ F) → ℝ) :=
    LinearMap.injective_iff_surjective.1 hinj
  exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj, hsurj⟩

/-- Every combination of the coordinate gradients is orthogonal to the kernel of `dμ_x`. -/
private theorem comb_mem_orthogonal_ker (hμ : MDifferentiableAt I 𝓘(ℝ, F) μ x)
    (c : Fin (finrank ℝ F) → ℝ) : comb I μ x c ∈ (mvfderiv I μ x).kerᗮ :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (coordGrad_mem_orthogonal_ker hμ i)

variable (I) in
/-- The explicit combination `∑ i, cᵢ grad μᵢ` with `c = G⁻¹ w` for the Gram operator `G`. -/
private def liftFormula (μ : M → F) (w : F) (x : M) : TangentSpace I x :=
  comb I μ x (Ring.inverse (gram I μ x) ((Module.finBasis ℝ F).equivFun w))

/-- Where the Gram operator is invertible, the explicit combination is the gradient lift. -/
private theorem liftFormula_eq_gradientLift (hμ : MDifferentiableAt I 𝓘(ℝ, F) μ x)
    (hG : IsUnit (gram I μ x)) (w : F) : liftFormula I μ w x = gradientLift I μ w x := by
  refine eq_gradientLift (comb_mem_orthogonal_ker hμ _) ?_
  apply (Module.finBasis ℝ F).equivFun.injective
  funext i
  rw [← coord_apply, liftFormula, ← gram_apply hμ]
  -- `G (G⁻¹ w) = w` for the invertible Gram operator `G`.
  exact congrFun (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hG)
    ((Module.finBasis ℝ F).equivFun w)) i

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The coordinate gradients of a smooth map are smooth vector fields. -/
private theorem contMDiff_coordGrad (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ) (i : Fin (finrank ℝ F)) :
    ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, coordGrad I μ i x⟩ : TangentBundle I M)) :=
  contMDiff_mgradient_infty ((coord i).contMDiff.comp hμ)

/-- The Gram operator of a smooth map depends smoothly on the point. -/
private theorem contMDiff_gram (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ) :
    ContMDiff I 𝓘(ℝ, (Fin (finrank ℝ F) → ℝ) →L[ℝ] (Fin (finrank ℝ F) → ℝ)) ∞ (gram I μ) := by
  -- The bundle argument of `ContMDiff.inner_bundle` is not inferred through `TangentSpace`.
  have hinner (i j : Fin (finrank ℝ F)) : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ inner ℝ (coordGrad I μ i x) (coordGrad I μ j x)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      (contMDiff_coordGrad hμ i) (contMDiff_coordGrad hμ j)
  -- `gram I μ` is a combination of constant operators with these inner products as coefficients.
  have hgram : gram I μ = fun x ↦ ∑ i, ∑ j, inner ℝ (coordGrad I μ i x) (coordGrad I μ j x) •
      (ContinuousLinearMap.single ℝ (fun _ : Fin (finrank ℝ F) ↦ ℝ) i ∘L
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ F) ↦ ℝ) j) :=
    funext fun x ↦ by rw [gram, Matrix.mulVecCLM_eq_sum]; simp only [Matrix.gram_apply]
  rw [hgram]
  exact ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦ (hinner i j).smul contMDiff_const

/-- **The gradient lift is smooth.** For a smooth metric and a smooth map `μ` to a
finite-dimensional space, the gradient lift `x ↦ gradientLift I μ w x` of a fixed vector `w` is a
smooth vector field near every regular point of `μ`. -/
theorem contMDiffAt_gradientLift (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ)
    (hx : IsRegularPoint I 𝓘(ℝ, F) μ x) (w : F) :
    ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, gradientLift I μ w y⟩ : TangentBundle I M)) x := by
  have hμd : ∀ y, MDifferentiableAt I 𝓘(ℝ, F) μ y := fun y ↦ hμ.mdifferentiableAt (by simp)
  obtain ⟨u, hu⟩ := isUnit_gram (hμd x) hx
  -- Near `x` the Gram operator stays invertible, so the gradient lift is the explicit formula.
  have hev : ∀ᶠ y in 𝓝 x, IsUnit (gram I μ y) :=
    (contMDiff_gram hμ).continuous.continuousAt.eventually_mem
      (Units.isOpen.mem_nhds ⟨u, hu⟩)
  have hEq : (fun y ↦ (⟨y, gradientLift I μ w y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
      fun y ↦ ⟨y, liftFormula I μ w y⟩ :=
    hev.mono fun y hy ↦ by simp only [liftFormula_eq_gradientLift (hμd y) hy]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hEq
  -- The coefficients `G⁻¹ w` are smooth near `x`, as inverting is smooth on the units.
  have hinv : ContMDiffAt I 𝓘(ℝ, (Fin (finrank ℝ F) → ℝ) →L[ℝ] (Fin (finrank ℝ F) → ℝ)) ∞
      (fun y ↦ Ring.inverse (gram I μ y)) x :=
    (hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (gram I μ x)).comp_contMDiffAt
      (contMDiff_gram hμ).contMDiffAt
  have hc : ContMDiffAt I 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) ∞
      (fun y ↦ Ring.inverse (gram I μ y) ((Module.finBasis ℝ F).equivFun w)) x :=
    hinv.clm_apply contMDiffAt_const
  simp only [liftFormula, comb]
  exact ContMDiffAt.sum_section fun i _ ↦
    (contMDiffAt_pi_module_iff.1 hc i).smul_section (contMDiff_coordGrad hμ i x)

end Coordinates

/-! ### Naturality -/

/-- **Naturality of the gradient lift.** Let `f : M → M` preserve `μ`, `μ ∘ f = μ`, and let its
differential at `x` preserve the inner product, as for an isometry. Then
`df_x` carries the gradient lift of `w` at `x` to the gradient lift of `w` at `f x`. In particular
gradient lifts are invariant under isometric group actions preserving `μ`. -/
theorem mfderiv_gradientLift {f : M → M} (hf : MDifferentiableAt I I f x)
    (hinner : ∀ v w : TangentSpace I x,
      inner ℝ (mfderiv I I f x v) (mfderiv I I f x w) = inner ℝ v w)
    (hμf : μ ∘ f = μ) (hμ : MDifferentiableAt I 𝓘(ℝ, F) μ (f x)) (w : F) :
    mfderiv I I f x (gradientLift I μ w x) = gradientLift I μ w (f x) := by
  have hchain (v : TangentSpace I x) :
      mvfderiv I μ (f x) (mfderiv I I f x v) = mvfderiv I μ x v := by
    rw [← mvfderiv_comp_apply x hμ hf, hμf]
  -- An inner-product preserving map between spaces of the same finite dimension is onto.
  have hsurj : Surjective (mfderiv I I f x) := by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1
      (LinearMap.isometryOfInner (mfderiv I I f x : TangentSpace I x →ₗ[ℝ] TangentSpace I (f x))
        hinner).injective
  -- Both differentials have the same image, so `w` has a preimage at `x` iff it has one at `f x`.
  by_cases hw : w ∈ (mvfderiv I μ x).range
  swap
  · have hw' : w ∉ (mvfderiv I μ (f x)).range := by
      rintro ⟨v, rfl⟩
      obtain ⟨v', rfl⟩ := hsurj v
      exact hw ⟨v', (hchain v').symm⟩
    rw [gradientLift_eq_zero_of_notMem_range hw, map_zero,
      gradientLift_eq_zero_of_notMem_range hw']
  refine eq_gradientLift ?_ (by rw [hchain, mvfderiv_gradientLift_of_mem_range hw])
  -- The differential of `f` maps `ker dμ_x` onto `ker dμ_(f x)` and preserves orthogonality.
  rw [Submodule.mem_orthogonal]
  intro k hk
  obtain ⟨k', rfl⟩ := hsurj k
  have hk' : k' ∈ (mvfderiv I μ x).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hchain]
    exact LinearMap.mem_ker.1 hk
  rw [hinner]
  exact Submodule.inner_right_of_mem_orthogonal hk' (gradientLift_mem_orthogonal_ker w)

end TauCeti.Manifold
