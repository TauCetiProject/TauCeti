/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Translation
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points

/-!
# Rational points of a projective orbit and the stabilizer of a line

Let `G` be an affine group over a field `k` and `m` a unimodular vector of a finite-dimensional
representation. The stabilizer of the line `k ∙ m` is a closed subgroup of `G`. This file expresses
the equalities between rational points of the orbit of `[m]` in projective space through the
rational points of that subgroup. No smoothness, reducedness or finite-type hypothesis is required.

## Main results

* `TauCeti.Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff`: the rational points
  of the stabilizer of `k ∙ m` are the rational points fixing the orbit base point `[m]`.
* `TauCeti.Comodule.projectiveOrbitMap_kernelPoint_eq_iff_inv_mul_mem`: two rational points give the
  same point of the orbit exactly when they lie in one left coset of the stabilizer.
* `TauCeti.Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint_eq_self_iff`: a
  rational point fixes a point of the orbit exactly when its conjugate lies in the stabilizer.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
-/

public section

open CategoryTheory AlgebraicGeometry WithConv

namespace TauCeti.Comodule

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The rational points of the stabilizer of the line `k ∙ m` are exactly the rational points
fixing the base point `[m]` of its projective orbit. -/
theorem mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m) (g : WithConv (H →ₐ[k] k)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
        ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k) ↔
      projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) =
        projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) := by
  rw [Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff,
    projectiveOrbitMap_kernelPoint_eq_one_iff]

/-- Two rational points `g` and `h` give the same point `g • [m] = h • [m]` of the orbit of `[m]`
exactly when `g⁻¹ * h` lies in the stabilizer of the line `k ∙ m`. -/
theorem projectiveOrbitMap_kernelPoint_eq_iff_inv_mul_mem
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m) (g h : WithConv (H →ₐ[k] k)) :
    projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) =
        projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint h.ofConv) ↔
      g⁻¹ * h ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
        ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k) :=
  (projectiveOrbitMap_kernelPoint_eq_iff m hm g h).trans
    (mem_quotientPointsSubgroup_stabilizerHopfIdeal_span_iff m hm (g⁻¹ * h)).symm

/-- A rational point `s` fixes the point `g • [m]` of the orbit of `[m]` exactly when its conjugate
`g⁻¹ * s * g` lies in the stabilizer of the line `k ∙ m`. -/
theorem projectivePointTranslation_projectiveOrbitMap_kernelPoint_eq_self_iff
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]
    (m : M) (hm : Module.IsUnimodular k m) (s g : WithConv (H →ₐ[k] k)) :
    (projectivePointTranslation (M := M) s).hom
        (projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv)) =
        projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) ↔
      g⁻¹ * s * g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
        ((k ∙ m).stabilizerHopfIdeal H) (CommAlgCat.of k k) := by
  rw [projectivePointTranslation_projectiveOrbitMap_kernelPoint, mul_assoc,
    ← projectiveOrbitMap_kernelPoint_eq_iff_inv_mul_mem m hm g (s * g)]
  exact eq_comm

end TauCeti.Comodule
