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
  plane is the curve span. It is not the whole tangent space, so the surface is not curve-spanned at
  the origin.
* The class of `x` in the associated graded ring of the local ring of this surface at the origin has
  square zero, because `x ^ 2 = -(x * y * z)`. It is not zero, so the tangent cone is not reduced.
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
    funext fun i ↦ by rw [Ideal.Quotient.mkₐ_eq_mk, solution_coord]
  have h := mem_tangentConePoints_kernelPoint_iff_of_ker_eq_span_singleton (ρ := origin h0) (v := v)
    (Ideal.Quotient.mkₐ_surjective k _) (Ideal.Quotient.mkₐ_ker k (Ideal.span {f})) (hc ▸ hn)
  rwa [hc, MvPolynomial.taylor_zero, Ideal.Quotient.mkₐ_eq_mk] at h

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

/-- The degree-one class of `x` has square zero in the tangent cone because
`x ^ 2 = -(x * y * z)`. -/
@[simp]
theorem ofCotangent_kernelPointDifferential_coord_surface_sq :
    Ideal.AssociatedGraded.ofCotangent
      (IsLocalRing.maximalIdeal ((Spec (.of (HypersurfaceRing (surface k)))).presheaf.stalk
        (surfaceOrigin k).kernelPoint))
      ((surfaceOrigin k).kernelPointDifferential (coord _ 0)) ^ 2 = 0 := by
  let g := StructureSheaf.toStalkAlgHom k (.of (HypersurfaceRing (surface k)))
    (surfaceOrigin k).kernelPoint
  have hm (i : Fin 3) : g (coord _ i) ∈ IsLocalRing.maximalIdeal _ :=
    ((surfaceOrigin k).toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff _).mpr (by simp)
  have hrel : coord (surface k) 0 ^ 2 = -(coord _ 0 * coord _ 1 * coord _ 2) := by
    linear_combination coord_mul_eq_zero_surface k
  rw [AlgHom.kernelPointDifferential_apply, Ideal.AssociatedGraded.ofCotangent_toCotangent,
    Ideal.AssociatedGraded.mk_pow, Ideal.AssociatedGraded.mk_eq_zero_iff]
  dsimp only
  simp only [surfaceOrigin, origin, solution_coord, Pi.zero_apply, map_zero, sub_zero]
  rw [← map_pow, hrel, map_neg, map_mul, map_mul, neg_mem_iff, Nat.mul_one, pow_succ, pow_two]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (hm 0) (hm 1)) (hm 2)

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
