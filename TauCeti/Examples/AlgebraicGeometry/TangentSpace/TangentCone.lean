/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.TangentSpace.TangentCone.Affine
public import TauCeti.Examples.AlgebraicGeometry.TangentSpace.FormalCurve
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Checks: tangent cones of a node and a reducible surface

Computations with the rational points of the tangent cone, over a field `k`, for the hypersurfaces
of `TauCeti.Examples.AlgebraicGeometry.TangentSpace.FormalCurve`.

* The `k`-points of the tangent cone of the node `x * y = 0` at the origin are the union of the two
  axes. So the points of the tangent cone need not form a subspace.
* The initial form at the origin of the equation `x ^ 2 + x * y * z = 0` is `x ^ 2`, so the
  `k`-points of the tangent cone of this surface, and of its reduction, are the plane `x = 0`. This
  plane is the curve span. The tangent space has dimension three and the curve span has dimension
  two, so the surface is not curve-spanned at the origin.
* This surface is reduced. It is not irreducible, and it is not normal: the functions `x` and
  `x + y * z` have product zero, and neither of them is zero in the local ring at the origin.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, Remark 4.1.5, for the surface.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.FormalCurveExamples

/-! ### Hypersurfaces through the origin -/

section Hypersurface

variable {k : Type u} [Field k] {σ : Type} {f : MvPolynomial σ k}

/-- The `k`-points of the tangent cone of a hypersurface at the origin are the zeros of the
lowest-degree part of its equation. -/
theorem mem_tangentConePoints_origin_iff (h0 : MvPolynomial.aeval (0 : σ → k) f = 0) {n : ℕ}
    (hn : f.orderAt 0 = n)
    {v : Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing f)))
      (origin h0).kernelPoint)} :
    v ∈ tangentConePoints k (Spec (.of (HypersurfaceRing f))) (origin h0).kernelPoint ↔
      MvPolynomial.eval (fun i ↦ v ((origin h0).kernelPointDifferential (coord f i)))
        (MvPolynomial.homogeneousComponent n f) = 0 := by
  have hc : (fun i ↦ origin h0 (Ideal.Quotient.mkₐ k (Ideal.span {f}) (MvPolynomial.X i))) = 0 :=
    funext fun i ↦ solution_coord 0 h0 i
  have h := mem_tangentConePoints_kernelPoint_iff_of_ker_eq_span_singleton (ρ := origin h0) (v := v)
    (Ideal.Quotient.mkₐ_surjective k _) (Ideal.Quotient.mkₐ_ker k (Ideal.span {f})) (hc ▸ hn)
  rwa [hc, MvPolynomial.taylor_zero] at h

/-- If every vector `w ε` with coordinates in `k[ε]` satisfies the equation of a hypersurface, that
is, if the equation has no constant and no linear terms, then the differentials at the origin of the
coordinate functions are linearly independent. -/
theorem linearIndependent_kernelPointDifferential_coord
    (h0 : MvPolynomial.aeval (0 : σ → k) f = 0)
    (hf : ∀ w : σ → k, MvPolynomial.aeval (fun i ↦ (.inr (w i) : DualNumber k)) f = 0) :
    LinearIndependent k fun i ↦ (origin h0).kernelPointDifferential (coord f i) := by
  classical
  refine linearIndependent_iff'.mpr fun s c hc i his ↦ by_contra fun hi ↦ ?_
  simp only [← map_smul, ← map_sum] at hc
  refine AlgHom.kernelPointDifferential_ne_zero_of_dualNumber (solution _ (hf (Pi.single i 1)))
    (fun a ↦ ?_) ?_ hc
  · have hg : (TrivSqZeroExt.fstHom k k k).comp (solution _ (hf (Pi.single i 1))) = origin h0 :=
      eq_origin h0 fun j ↦ by simp
    rw [← hg, AlgHom.comp_apply, TrivSqZeroExt.fstHom_apply]
  · simpa [map_sum, map_smul, Pi.single_apply, his] using hi

/-- If every vector `w ε` with coordinates in `k[ε]` satisfies the equation of a hypersurface in
affine `n`-space, the tangent space of the hypersurface at the origin has dimension `n`. -/
theorem finrank_dual_origin [Fintype σ] (h0 : MvPolynomial.aeval (0 : σ → k) f = 0)
    (hf : ∀ w : σ → k, MvPolynomial.aeval (fun i ↦ (.inr (w i) : DualNumber k)) f = 0) :
    Module.finrank k (Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing f)))
      (origin h0).kernelPoint)) = Fintype.card σ := by
  have hspan : Submodule.span k
      (Set.range fun i ↦ (origin h0).kernelPointDifferential (coord f i)) = ⊤ := by
    by_contra h
    obtain ⟨v, hv, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    exact hv (dual_ext_coord fun i ↦ hle (Submodule.subset_span (Set.mem_range_self i)))
  rw [Subspace.dual_finrank_eq, Module.finrank_eq_card_basis
    (.mk (linearIndependent_kernelPointDifferential_coord h0 hf) hspan.ge)]

end Hypersurface

/-! ### The node -/

section Node

variable (k : Type u) [Field k]

/-- The `k`-points of the tangent cone of the node at the origin are the union of the two axes. -/
theorem mem_tangentConePoints_node_iff
    {v : Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing (node k))))
      (nodeOrigin k).kernelPoint)} :
    v ∈ tangentConePoints k (Spec (.of (HypersurfaceRing (node k)))) (nodeOrigin k).kernelPoint ↔
      v ((nodeOrigin k).kernelPointDifferential (coord _ 0)) = 0 ∨
        v ((nodeOrigin k).kernelPointDifferential (coord _ 1)) = 0 := by
  have hn : (node k).orderAt 0 = (2 : ℕ) := by
    classical
    rw [MvPolynomial.orderAt_mul]
    simp [one_add_one_eq_two]
  have hP : (node k).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X k 0).mul (MvPolynomial.isHomogeneous_X k 1)
  rw [mem_tangentConePoints_origin_iff _ hn, MvPolynomial.homogeneousComponent_eq_self hP]
  simp

end Node

/-! ### The surface `x ^ 2 + x * y * z = 0` -/

section Surface

variable (k : Type u) [Field k]

/-- The equation of the surface is the product of `x` and `x + y * z`. -/
private theorem surface_eq_mul : surface k = MvPolynomial.X 0 *
    (MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 2) := by ring

/-- The equation of the surface has order two at the origin. -/
private theorem orderAt_surface : (surface k).orderAt 0 = (2 : ℕ) := by
  classical
  have h : (MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) k).orderAt 0 = 1 :=
    MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero (i := 0) (by simp) (by simp)
  rw [surface_eq_mul, MvPolynomial.orderAt_mul, h]
  simp [one_add_one_eq_two]

/-- The initial form of `x ^ 2 + x * y * z` at the origin is `x ^ 2`, so the `k`-points of the
tangent cone of the surface there are the plane `x = 0`. -/
theorem mem_tangentConePoints_surface_iff
    {v : Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint)} :
    v ∈ tangentConePoints k (Spec (.of (HypersurfaceRing (surface k))))
        (surfaceOrigin k).kernelPoint ↔
      v ((surfaceOrigin k).kernelPointDifferential (coord _ 0)) = 0 := by
  have h2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) k).IsHomogeneous 2 :=
    MvPolynomial.isHomogeneous_X_pow 0 2
  have h3 : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) k).IsHomogeneous 3 :=
    ((MvPolynomial.isHomogeneous_X k 0).mul (MvPolynomial.isHomogeneous_X k 1)).mul
      (MvPolynomial.isHomogeneous_X k 2)
  rw [mem_tangentConePoints_origin_iff _ (orderAt_surface k), map_add,
    MvPolynomial.homogeneousComponent_eq_self h2, MvPolynomial.homogeneousComponent_of_mem h3]
  simp

/-- At the origin of the surface `x ^ 2 + x * y * z = 0` the curve span is the set of `k`-points of
the tangent cone. -/
theorem coe_formalCurveSpan_surface :
    (formalCurveSpan k (Spec (.of (HypersurfaceRing (surface k)))) (surfaceOrigin k).kernelPoint :
      Set (Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing (surface k))))
        (surfaceOrigin k).kernelPoint))) =
      tangentConePoints k (Spec (.of (HypersurfaceRing (surface k))))
        (surfaceOrigin k).kernelPoint :=
  Set.ext fun _ ↦
    (mem_formalCurveSpan_surface_iff k).trans (mem_tangentConePoints_surface_iff k).symm

/-- The `k`-points of the reduced tangent cone at the origin of the surface do not span the tangent
space. This detects that the surface is not curve-spanned there. -/
theorem span_tangentConePoints_surface_ne_top :
    Submodule.span k (tangentConePoints k (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint) ≠ ⊤ := by
  rw [← coe_formalCurveSpan_surface, Submodule.span_eq]
  exact formalCurveSpan_surface_ne_top k

/-- Every vector `w ε` satisfies the equation of the surface. -/
private theorem aeval_inr_surface (w : Fin 3 → k) :
    MvPolynomial.aeval (fun i ↦ (.inr (w i) : DualNumber k)) (surface k) = 0 := by
  simp only [map_add, map_mul, MvPolynomial.aeval_X, pow_two, TrivSqZeroExt.inr_mul_inr,
    zero_mul, add_zero]

/-- The function `x` on the surface has a nonzero differential at the origin. -/
private theorem kernelPointDifferential_coord_surface_ne_zero :
    (surfaceOrigin k).kernelPointDifferential (coord _ 0) ≠ 0 :=
  (linearIndependent_kernelPointDifferential_coord _ (aeval_inr_surface k)).ne_zero 0

/-- The tangent space at the origin of the surface has dimension three. -/
theorem finrank_dual_surface :
    Module.finrank k (Module.Dual k
      (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing (surface k))))
        (surfaceOrigin k).kernelPoint)) = 3 :=
  finrank_dual_origin _ (aeval_inr_surface k)

/-- The curve span at the origin of the surface has dimension two. -/
theorem finrank_formalCurveSpan_surface :
    Module.finrank k (formalCurveSpan k (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint) = 2 := by
  have hx := kernelPointDifferential_coord_surface_ne_zero k
  have hker : formalCurveSpan k (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint = LinearMap.ker (Module.Dual.eval k _
        ((surfaceOrigin k).kernelPointDifferential (coord _ 0))) :=
    Submodule.ext fun v ↦ mem_formalCurveSpan_surface_iff k
  have : FiniteDimensional k (Module.Dual k (ZariskiCotangentSpace
      (Spec (.of (HypersurfaceRing (surface k)))) (surfaceOrigin k).kernelPoint)) :=
    .of_finrank_pos (by rw [finrank_dual_surface]; exact three_pos)
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero
    ((Module.eval_apply_eq_zero_iff k _).not.mpr hx)
  rw [finrank_dual_surface] at h
  rw [hker]
  exact Nat.add_right_cancel (m := 1) h

/-- The surface is reduced. -/
theorem isReduced_surface : IsReduced (Spec (.of (HypersurfaceRing (surface k)))) := by
  have hy : Irreducible (MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) k) := by
    simpa using MvPolynomial.irreducible_mul_X_add (1 : MvPolynomial (Fin 3) k)
      (MvPolynomial.X 1 * MvPolynomial.X 2) 0 one_ne_zero (by simp) (fun h ↦ by
        classical
        have := MvPolynomial.vars_mul _ _ h
        simp at this) isRelPrime_one_left
  have hx : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) := MvPolynomial.prime_X
  have hxy : ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ∣
      MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 2 := fun h ↦ by
    simpa using map_dvd (MvPolynomial.eval ![(0 : k), 1, 1]) h
  have hsq : Squarefree (surface k) := by
    rw [surface_eq_mul, squarefree_mul_iff]
    exact ⟨hx.irreducible.isRelPrime_iff_not_dvd.mpr hxy, hx.squarefree, hy.squarefree⟩
  have : _root_.IsReduced (HypersurfaceRing (surface k)) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_iff_span_singleton.mp hsq.isRadical)
  infer_instance

/-- On the surface the product of the functions `x` and `x + y * z` is zero. -/
private theorem coord_mul_eq_zero_surface :
    coord (surface k) 0 * (coord _ 0 + coord _ 1 * coord _ 2) = 0 := by
  simp only [← map_mul, ← map_add, ← surface_eq_mul, Ideal.Quotient.mk_singleton_self]

/-- The local ring of the surface at the origin is not a domain. -/
theorem not_isDomain_stalk_surface :
    ¬ IsDomain ((Spec (.of (HypersurfaceRing (surface k)))).presheaf.stalk
      (surfaceOrigin k).kernelPoint) := by
  intro _
  have hx := kernelPointDifferential_coord_surface_ne_zero k
  have hx' : (surfaceOrigin k).kernelPointDifferential
      (coord _ 0 + coord _ 1 * coord _ 2) ≠ 0 := by
    simpa [AlgHom.kernelPointDifferential_mul] using hx
  -- A function vanishing at the origin whose differential is not zero has a nonzero germ.
  have hg (a : HypersurfaceRing (surface k)) (ha : surfaceOrigin k a = 0)
      (hd : (surfaceOrigin k).kernelPointDifferential a ≠ 0) :
      StructureSheaf.toStalkAlgHom k (.of _) (surfaceOrigin k).kernelPoint a ≠ 0 := by
    contrapose hd
    rw [AlgHom.kernelPointDifferential_apply, Ideal.toCotangent_eq_zero]
    simp [ha, hd]
  refine mul_ne_zero (hg _ (by simp) hx) (hg _ (by simp) hx') ?_
  rw [← map_mul, coord_mul_eq_zero_surface, map_zero]

/-- The surface is not irreducible. -/
theorem not_irreducibleSpace_surface :
    ¬ IrreducibleSpace (Spec (.of (HypersurfaceRing (surface k)))) := by
  intro _
  have := isReduced_surface k
  have := isIntegral_of_irreducibleSpace_of_isReduced (Spec (.of (HypersurfaceRing (surface k))))
  exact not_isDomain_stalk_surface k inferInstance

/-- The surface is not normal. -/
theorem not_isNormalScheme_surface :
    ¬ IsNormalScheme (Spec (.of (HypersurfaceRing (surface k)))) :=
  fun _ ↦ not_isDomain_stalk_surface k inferInstance

end Surface

end TauCeti.FormalCurveExamples
