/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.TangentSpace.FormalCurve.Affine
import TauCeti.Algebra.DualNumber.Basic

/-!
# Checks: curve spans of a fat point, a node and a reducible surface

Computations with the span of the derivatives of formal curves, over a field `k`.

* On an affine space the curve span is the whole tangent space, at every rational point.
* On the fat point `Spec k[ε]` the curve span is zero, because `ε` is nilpotent and `k⟦X⟧` is
  reduced, although the tangent space is not zero.
* At the origin of the node `x * y = 0` the curve span is the whole tangent plane, spanned by the
  derivatives of the two axes. The vector with coordinates `(1, 1)` is nevertheless not the
  derivative of a formal curve: a formal curve in the node lies on one of the axes. So the
  derivatives of formal curves do not form a subspace, and curve-spanned does not mean that each
  tangent vector is the derivative of a formal curve.
* At the origin of the surface `x ^ 2 + x * y * z = 0` the curve span is the plane `x = 0`, which is
  not the whole tangent space. So the curve span can be too small on a reduced scheme as well.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, Remark 4.1.5, for the surface.
-/

public section

open AlgebraicGeometry PowerSeries TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.FormalCurveExamples

/-! ### Affine space -/

/-- At a rational point of an affine space, the curve span is the whole tangent space. -/
example {k : Type u} [Field k] (σ : Type u) (ρ : MvPolynomial σ k →ₐ[k] k) :
    formalCurveSpan k (Spec (.of (MvPolynomial σ k))) ρ.kernelPoint = ⊤ :=
  formalCurveSpan_kernelPoint_eq_top ρ

/-! ### The fat point -/

section FatPoint

variable (k : Type u) [Field k]

/-- The rational point of `Spec k[ε]`. -/
noncomputable abbrev fatPoint : DualNumber k →ₐ[k] k :=
  TrivSqZeroExt.fstHom k k k

/-- The curve span of `Spec k[ε]` at its point is zero. -/
theorem formalCurveSpan_fatPoint :
    formalCurveSpan k (Spec (.of (DualNumber k))) (fatPoint k).kernelPoint = ⊥ := by
  rw [formalCurveSpan_def, Submodule.span_eq_bot]
  intro v hv
  obtain ⟨φ, -, hφ⟩ := mem_formalCurveDerivatives_kernelPoint_iff.mp hv
  refine (fatPoint k).dual_ext_kernelPointDifferential (DualNumber.adjoin_eps k) ?_
  rintro _ rfl
  have h : φ DualNumber.eps * φ DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  rw [hφ, mul_self_eq_zero.mp h, map_zero, LinearMap.zero_apply]

/-- The differential of `ε` is not zero, so the tangent space of `Spec k[ε]` is not zero. -/
theorem kernelPointDifferential_eps_ne_zero :
    (fatPoint k).kernelPointDifferential DualNumber.eps ≠ 0 :=
  AlgHom.kernelPointDifferential_ne_zero_of_dualNumber (AlgHom.id k _) (fun _ ↦ rfl) (by simp)
    fun h ↦ by simpa using congrArg TrivSqZeroExt.snd h

end FatPoint

/-! ### Hypersurfaces through the origin -/

section Hypersurface

variable {k : Type u} [Field k] {σ : Type} {f : MvPolynomial σ k}

/-- The coordinate ring of the hypersurface `f = 0` in affine space. -/
abbrev HypersurfaceRing (f : MvPolynomial σ k) : Type u :=
  MvPolynomial σ k ⧸ Ideal.span {f}

/-- The coordinate functions of a hypersurface. -/
noncomputable abbrev coord (f : MvPolynomial σ k) (i : σ) : HypersurfaceRing f :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The point of a hypersurface with values in `B` given by a solution of its equation. -/
noncomputable def solution {B : Type u} [CommRing B] [Algebra k B] (b : σ → B)
    (hb : MvPolynomial.aeval b f = 0) : HypersurfaceRing f →ₐ[k] B :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval b) fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hb, mul_zero]

@[simp]
theorem solution_coord {B : Type u} [CommRing B] [Algebra k B] (b : σ → B)
    (hb : MvPolynomial.aeval b f = 0) (i : σ) : solution b hb (coord f i) = b i :=
  (Ideal.Quotient.lift_mk _ _ _).trans (MvPolynomial.aeval_X b i)

/-- The coordinate functions generate the coordinate ring. -/
private theorem adjoin_range_coord : Algebra.adjoin k (Set.range (coord f)) = ⊤ := by
  have h := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ k (Ideal.span {f})))
    (MvPolynomial.adjoin_range_X (σ := σ) (R := k))
  rwa [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top,
    (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective k _)] at h

/-- The origin, as a rational point of a hypersurface through it. -/
noncomputable abbrev origin (h0 : MvPolynomial.aeval (0 : σ → k) f = 0) :
    HypersurfaceRing f →ₐ[k] k :=
  solution 0 h0

/-- An algebra homomorphism from the coordinate ring to `k` that kills the coordinates is the
origin. -/
private theorem eq_origin (h0 : MvPolynomial.aeval (0 : σ → k) f = 0)
    {g : HypersurfaceRing f →ₐ[k] k} (hg : ∀ i, g (coord f i) = 0) : g = origin h0 :=
  AlgHom.ext_of_adjoin_eq_top adjoin_range_coord <| Set.forall_mem_range.mpr fun i ↦ by simp [hg]

/-- If the axis of the coordinate `i` lies in the hypersurface, the vector with coordinate `1` in
the direction `i` and `0` in the others is the derivative of a formal curve. -/
theorem exists_mem_formalCurveDerivatives_axis [DecidableEq σ]
    (h0 : MvPolynomial.aeval (0 : σ → k) f = 0) (i : σ)
    (hi : MvPolynomial.aeval (Pi.single i X : σ → k⟦X⟧) f = 0) :
    ∃ v ∈ formalCurveDerivatives k (Spec (.of (HypersurfaceRing f))) (origin h0).kernelPoint,
      ∀ j, v ((origin h0).kernelPointDifferential (coord f j)) = (Pi.single i 1 : σ → k) j := by
  let g : HypersurfaceRing f →ₐ[k] k :=
    { (constantCoeff (R := k)).comp (solution _ hi).toRingHom with commutes' := by simp }
  have hg (a : HypersurfaceRing f) : g a = constantCoeff (solution _ hi a) := rfl
  obtain ⟨v, hv, h⟩ := exists_mem_formalCurveDerivatives_kernelPoint (solution _ hi) <|
    DFunLike.congr_fun <| eq_origin h0 (g := g) fun j ↦ by
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
  refine ⟨v, hv, fun j ↦ ?_⟩
  rw [h, solution_coord]
  rcases eq_or_ne j i with rfl | hj <;> simp [*]

/-- Tangent vectors at the origin of a hypersurface are determined by their coordinates. -/
theorem dual_ext_coord {h0 : MvPolynomial.aeval (0 : σ → k) f = 0}
    {v w : Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing f)))
      (origin h0).kernelPoint)}
    (h : ∀ i, v ((origin h0).kernelPointDifferential (coord f i)) =
      w ((origin h0).kernelPointDifferential (coord f i))) : v = w :=
  (origin h0).dual_ext_kernelPointDifferential adjoin_range_coord (Set.forall_mem_range.mpr h)

end Hypersurface

/-! ### The node -/

section Node

variable (k : Type u) [Field k]

/-- The equation `x * y` of the node. -/
noncomputable abbrev node : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 * MvPolynomial.X 1

/-- The origin of the node. -/
noncomputable abbrev nodeOrigin : HypersurfaceRing (node k) →ₐ[k] k :=
  origin (by simp)

private theorem exists_mem_formalCurveDerivatives_node (i : Fin 2) :
    ∃ v ∈ formalCurveDerivatives k (Spec (.of (HypersurfaceRing (node k))))
        (nodeOrigin k).kernelPoint,
      ∀ j, v ((nodeOrigin k).kernelPointDifferential (coord _ j)) = (Pi.single i 1 : Fin 2 → k) j :=
  exists_mem_formalCurveDerivatives_axis _ i (by fin_cases i <;> simp)

/-- The curve span at the origin of the node is the whole tangent space. -/
theorem formalCurveSpan_node :
    formalCurveSpan k (Spec (.of (HypersurfaceRing (node k)))) (nodeOrigin k).kernelPoint = ⊤ := by
  refine (Submodule.eq_top_iff').mpr fun v ↦ ?_
  choose e he hej using exists_mem_formalCurveDerivatives_node k
  rw [show v = ∑ i, v ((nodeOrigin k).kernelPointDifferential (coord _ i)) • e i from
    dual_ext_coord fun j ↦ by fin_cases j <;> simp [hej]]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (formalCurveDerivatives_subset_formalCurveSpan (he i))

/-- The product of the two coordinates of the derivative of a formal curve through the origin of
the node is zero. -/
theorem mul_eq_zero_of_mem_formalCurveDerivatives_node
    {v : Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing (node k))))
      (nodeOrigin k).kernelPoint)}
    (hv : v ∈ formalCurveDerivatives k (Spec (.of (HypersurfaceRing (node k))))
      (nodeOrigin k).kernelPoint) :
    v ((nodeOrigin k).kernelPointDifferential (coord _ 0)) *
      v ((nodeOrigin k).kernelPointDifferential (coord _ 1)) = 0 := by
  obtain ⟨φ, -, hφ⟩ := mem_formalCurveDerivatives_kernelPoint_iff.mp hv
  have h : φ (coord _ 0) * φ (coord _ 1) = 0 := by
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      map_zero]
  rw [hφ, hφ]
  rcases mul_eq_zero.mp h with h | h <;> simp [h]

/-- The derivatives of formal curves at the origin of the node do not fill the curve span: the
vector with coordinates `(1, 1)` lies in the curve span and is not the derivative of a formal
curve. -/
theorem exists_mem_formalCurveSpan_notMem_formalCurveDerivatives_node :
    ∃ v ∈ formalCurveSpan k (Spec (.of (HypersurfaceRing (node k)))) (nodeOrigin k).kernelPoint,
      (∀ j, v ((nodeOrigin k).kernelPointDifferential (coord _ j)) = 1) ∧
        v ∉ formalCurveDerivatives k (Spec (.of (HypersurfaceRing (node k))))
          (nodeOrigin k).kernelPoint := by
  choose e he hej using exists_mem_formalCurveDerivatives_node k
  have h1 (j : Fin 2) : (e 0 + e 1) ((nodeOrigin k).kernelPointDifferential (coord _ j)) = 1 := by
    fin_cases j <;> simp [hej]
  refine ⟨e 0 + e 1, Submodule.add_mem _ (formalCurveDerivatives_subset_formalCurveSpan (he 0))
    (formalCurveDerivatives_subset_formalCurveSpan (he 1)), h1, fun h ↦ ?_⟩
  simpa [h1] using mul_eq_zero_of_mem_formalCurveDerivatives_node k h

end Node

/-! ### The surface `x ^ 2 + x * y * z = 0` -/

section Surface

variable (k : Type u) [Field k]

/-- The equation `x ^ 2 + x * y * z` of the surface. -/
noncomputable abbrev surface : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

/-- The origin of the surface. -/
noncomputable abbrev surfaceOrigin : HypersurfaceRing (surface k) →ₐ[k] k :=
  origin (by simp)

/-- The derivative of a formal curve through the origin of the surface has first coordinate zero:
such a curve satisfies `x = 0` or `x = -(y * z)`, and `y * z` has no linear term. -/
private theorem apply_eq_zero_of_mem_formalCurveDerivatives_surface
    {v : Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint)}
    (hv : v ∈ formalCurveDerivatives k (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint) :
    v ((surfaceOrigin k).kernelPointDifferential (coord _ 0)) = 0 := by
  obtain ⟨φ, hφ0, hφ⟩ := mem_formalCurveDerivatives_kernelPoint_iff.mp hv
  have h : φ (coord _ 0) * (φ (coord _ 0) + φ (coord _ 1) * φ (coord _ 2)) = 0 := by
    have h := congrArg φ (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self (surface k)))
    simp only [map_add, map_mul, map_pow, map_zero] at h
    linear_combination h
  rw [hφ]
  rcases mul_eq_zero.mp h with h | h
  · rw [h, map_zero]
  · rw [eq_neg_of_add_eq_zero_left h]
    simp [coeff_one_mul, hφ0]

/-- The curve span at the origin of the surface `x ^ 2 + x * y * z = 0` is the plane of tangent
vectors with first coordinate zero. -/
theorem mem_formalCurveSpan_surface_iff
    {v : Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint)} :
    v ∈ formalCurveSpan k (Spec (.of (HypersurfaceRing (surface k))))
        (surfaceOrigin k).kernelPoint ↔
      v ((surfaceOrigin k).kernelPointDifferential (coord _ 0)) = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hle : formalCurveSpan k (Spec (.of (HypersurfaceRing (surface k))))
        (surfaceOrigin k).kernelPoint ≤ LinearMap.ker (Module.Dual.eval k _
          ((surfaceOrigin k).kernelPointDifferential (coord _ 0))) := by
      rw [formalCurveSpan_def, Submodule.span_le]
      exact fun w hw ↦ apply_eq_zero_of_mem_formalCurveDerivatives_surface k hw
    exact hle hv
  · obtain ⟨e₁, he₁, h₁⟩ := exists_mem_formalCurveDerivatives_axis (f := surface k)
      (by simp) 1 (by simp)
    obtain ⟨e₂, he₂, h₂⟩ := exists_mem_formalCurveDerivatives_axis (f := surface k)
      (by simp) 2 (by simp)
    rw [show v = v ((surfaceOrigin k).kernelPointDifferential (coord _ 1)) • e₁ +
        v ((surfaceOrigin k).kernelPointDifferential (coord _ 2)) • e₂ from
      dual_ext_coord fun j ↦ by fin_cases j <;> simp [h₁, h₂, hv]]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (formalCurveDerivatives_subset_formalCurveSpan he₁))
      (Submodule.smul_mem _ _ (formalCurveDerivatives_subset_formalCurveSpan he₂))

/-- The surface `x ^ 2 + x * y * z = 0` is not curve-spanned at the origin. -/
theorem formalCurveSpan_surface_ne_top :
    formalCurveSpan k (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint ≠ ⊤ := by
  intro h
  -- `x ↦ ε`, `y ↦ 0`, `z ↦ 0` is a first-order curve on which `x` does not vanish.
  have hε : MvPolynomial.aeval (Pi.single 0 DualNumber.eps : Fin 3 → DualNumber k)
      (surface k) = 0 := by simp [pow_two]
  have hx : (surfaceOrigin k).kernelPointDifferential (coord _ 0) ≠ 0 :=
    AlgHom.kernelPointDifferential_ne_zero_of_dualNumber (solution _ hε)
      (DFunLike.congr_fun <| eq_origin _ (g := (TrivSqZeroExt.fstHom k k k).comp (solution _ hε))
        fun j ↦ by fin_cases j <;> simp)
      (by simp) fun h ↦ by simpa using congrArg TrivSqZeroExt.snd h
  refine hx ((Module.forall_dual_apply_eq_zero_iff k _).mp fun v ↦ ?_)
  exact (mem_formalCurveSpan_surface_iff k).mp (h ▸ Submodule.mem_top)

end Surface

end TauCeti.FormalCurveExamples
