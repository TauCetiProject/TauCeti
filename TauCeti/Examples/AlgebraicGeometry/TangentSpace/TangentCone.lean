/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.TangentSpace.FormalCurve.TangentCone
public import TauCeti.Examples.AlgebraicGeometry.TangentSpace.FormalCurve
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.Algebra.Squarefree

/-!
# A tangent cone obstruction on a reduced surface

At the origin of `x² + xyz = 0`, the two components `x = 0` and `x + yz = 0` have a
common tangent plane. The surface is reduced, but its tangent cone has a nonzero
square-zero linear form. Its rational points are precisely the plane `x = 0`, and
each is the derivative of a line. We also show that the surface is reducible and
is not normal over any field.

This continues the computation in `TauCeti.Examples.AlgebraicGeometry.TangentSpace.FormalCurve`.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric
  level structure, II*, Forum of Mathematics, Pi 14 (2026), e14, Remark 4.1.5.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.FormalCurveExamples

variable (k : Type u) [Field k]

local notation "S" => Spec (CommRingCat.of (HypersurfaceRing (surface k)))
local notation "o" => AlgHom.kernelPoint (surfaceOrigin k)
local notation "d" => AlgHom.kernelPointDifferential (surfaceOrigin k)
local notation "T" => Module.Dual k (ZariskiCotangentSpace S o)

/-- The polynomial cuts out a reduced scheme, in all characteristics. -/
theorem isReduced_surface : AlgebraicGeometry.IsReduced S := by
  apply (affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced (Ideal.span {surface k})).mp
  apply isRadical_iff_span_singleton.mp
  apply Squarefree.isRadical
  let e := MvPolynomial.finSuccEquiv k 2
  let b := (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
  -- Express the last two indices as successors for the coordinate formulas of finSuccEquiv.
  have he : e (surface k) = Polynomial.X * (Polynomial.X - Polynomial.C (-b)) := by
    simp only [e, surface, map_add, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero,
      show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl, MvPolynomial.finSuccEquiv_X_succ,
      b, map_neg]
    ring
  rw [← TauCeti.squarefree_map_iff e, he, squarefree_mul_iff]
  refine ⟨Polynomial.irreducible_X.isRelPrime_iff_not_dvd.mpr ?_,
    Polynomial.irreducible_X.squarefree, (Polynomial.prime_X_sub_C _).irreducible.squarefree⟩
  simp [Polynomial.X_dvd_iff, b, MvPolynomial.X_ne_zero]

private theorem surface_relation :
    coord (surface k) 0 ^ 2 + coord (surface k) 0 * coord (surface k) 1 *
      coord (surface k) 2 = 0 := by
  simpa only [surface, map_add, map_mul, map_pow] using Ideal.Quotient.mk_singleton_self (surface k)

/-- The local ring of the surface at the origin is not a domain. The germs of
`x` and `x + yz` are nonzero and their product is zero. -/
theorem not_isDomain_stalk_surface : ¬ IsDomain ((S).presheaf.stalk o) := by
  intro h
  let g := StructureSheaf.toStalkAlgHom k (.of (HypersurfaceRing (surface k))) o
  -- Both factors vanish at the origin and have the same nonzero differential.
  have hg {a} (ha : surfaceOrigin k a = 0) (hda : d a ≠ 0) : g a ≠ 0 := by
    intro hz
    apply hda
    rw [AlgHom.kernelPointDifferential_apply, Ideal.toCotangent_eq_zero]
    dsimp only [g] at hz
    simp [ha, hz]
  have hmul : g (coord _ 0) * g (coord _ 0 + coord _ 1 * coord _ 2) = 0 := by
    rw [← map_mul, mul_add, ← pow_two, ← mul_assoc, surface_relation, map_zero]
  refine mul_ne_zero (hg (by simp) (kernelPointDifferential_surface_coord_zero_ne_zero k))
    (hg ?_ ?_) hmul
  · simp
  · simp [AlgHom.kernelPointDifferential_mul]

/-- The reduced surface is reducible. -/
theorem not_irreducibleSpace_surface : ¬ IrreducibleSpace S := by
  intro h
  have : AlgebraicGeometry.IsIntegral S :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨h, isReduced_surface k⟩
  exact not_isDomain_stalk_surface k inferInstance

/-- The surface is not normal. -/
theorem not_isNormalScheme_surface : ¬ IsNormalScheme S := by
  intro h
  exact not_isDomain_stalk_surface k inferInstance

/-- The degree-one class of `x` has square zero in the tangent cone because `x² = -xyz`. -/
@[simp]
theorem ofCotangent_kernelPointDifferential_surface_coord_zero_sq :
    Ideal.AssociatedGraded.ofCotangent (maximalIdeal ((S).presheaf.stalk o)) (d (coord _ 0)) ^ 2 =
      0 := by
  let g := StructureSheaf.toStalkAlgHom k (.of (HypersurfaceRing (surface k))) o
  have hm (i : Fin 3) : g (coord _ i) ∈ maximalIdeal ((S).presheaf.stalk o) :=
    ((surfaceOrigin k).toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff _).mpr
      (by simp)
  rw [AlgHom.kernelPointDifferential_apply, Ideal.AssociatedGraded.ofCotangent_toCotangent,
    Ideal.AssociatedGraded.mk_pow, Ideal.AssociatedGraded.mk_eq_zero_iff]
  dsimp only
  simp only [surfaceOrigin, origin, solution_coord, Pi.zero_apply, map_zero, sub_zero]
  rw [← map_pow,
    eq_neg_of_add_eq_zero_left (surface_relation k), map_neg, map_mul, map_mul]
  rw [neg_mem_iff, Nat.mul_one, pow_succ, pow_two]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (hm 0) (hm 1)) (hm 2)

/-- The reduced tangent cone has exactly the points of the plane `x = 0`. -/
@[simp]
theorem mem_tangentConePoints_surface_iff {v : T} :
    v ∈ tangentConePoints k ((S).presheaf.stalk o) ↔ v (d (coord _ 0)) = 0 := by
  refine ⟨fun hv ↦ apply_eq_zero_of_mem_tangentConePoints_of_isNilpotent hv
    ⟨2, ofCotangent_kernelPointDifferential_surface_coord_zero_sq k⟩, fun hv ↦ ?_⟩
  apply formalCurveDerivatives_subset_tangentConePoints (X := S) (x := o)
  rw [formalCurveDerivatives_surface_eq_formalCurveSpan]
  exact (mem_formalCurveSpan_surface_iff k).mpr hv

end TauCeti.FormalCurveExamples
