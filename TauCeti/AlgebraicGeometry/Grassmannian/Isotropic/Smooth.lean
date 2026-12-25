/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Basic
import TauCeti.AlgebraicGeometry.Grassmannian.Arnold
import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Chart
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# The Lagrangian Grassmannian is smooth

Let `B` be a bilinear form on an `R`-module `M` with a basis `b` indexed by `Fin d ⊕ Fin d` in which
`B` has Gram matrix `Matrix.J`, that is, a symplectic basis. The isotropic Grassmannian of `B` of
quotient rank `d` (`Module.Grassmannian.schemeIsotropicLocus`) is the Lagrangian Grassmannian of
`M`. This file proves that it is smooth over `Spec R` of relative dimension `d (d + 1) / 2`, over
every commutative ring `R`, including those in which `2` is not invertible.

The proof glues the Arnold charts. For each set `I` of indices, the open where the vectors
`b (inl i)` for `i ∈ I` and `b (inr i)` for `i ∉ I` span the quotient is an affine space over the
base with one coordinate for each unordered pair of indices
(`Module.Grassmannian.lagrangianChartIso`), and these `2^d` opens cover the Lagrangian Grassmannian
(`Module.Grassmannian.iSup_preimage_opensRange_chartι_piecewise_eq_top_of_toMatrix_eq_J`).

## Main results

* `Module.Grassmannian.smoothOfRelativeDimension_schemeIsotropicLocus_of_toMatrix_eq_J`: the
  Lagrangian Grassmannian of a module with a symplectic basis is smooth over the base of relative
  dimension `d (d + 1) / 2`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Chapter 8, for the charts
  given by transversality to the coordinate Lagrangians.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {d : ℕ}
  {B : LinearMap.BilinForm R M}

/-- The spectrum of a polynomial ring in finitely many variables is smooth over the base, of
relative dimension the number of variables. Mathlib's `AffineSpace.smoothOfRelativeDimension`
states this for affine space, whose variables must live in the universe of the base. -/
private theorem smoothOfRelativeDimension_specMap_mvPolynomial (σ : Type) [Finite σ] :
    SmoothOfRelativeDimension (Nat.card σ)
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension _)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial _ _

/-- **The Lagrangian Grassmannian is smooth.** If `B` has Gram matrix `Matrix.J` in a basis of `M`
indexed by `Fin d ⊕ Fin d`, then the isotropic Grassmannian of `B` of quotient rank `d`, the
Lagrangian Grassmannian of `M`, is smooth over `Spec R` of relative dimension `d (d + 1) / 2`. -/
theorem smoothOfRelativeDimension_schemeIsotropicLocus_of_toMatrix_eq_J
    {b : Basis (Fin d ⊕ Fin d) R M} (hb : B.toMatrix b = Matrix.J (Fin d) R) :
    SmoothOfRelativeDimension (d * (d + 1) / 2)
      ((schemeIsotropicLocus d B).subschemeι ≫ toSpec R M d) := by
  classical
  have hcard : Nat.card (Sym2 (Fin d)) = d * (d + 1) / 2 := by
    rw [Nat.card_eq_fintype_card, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
      Nat.add_sub_cancel, mul_comm]
  -- the Arnold charts cover the Lagrangian Grassmannian, and each of them is an affine space
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension _)
    (Scheme.openCoverOfIsOpenCover _ _
      (iSup_preimage_opensRange_chartι_piecewise_eq_top_of_toMatrix_eq_J hb))
    fun (I : Set (Fin d)) ↦ ?_
  have h : SmoothOfRelativeDimension (d * (d + 1) / 2) ((lagrangianChartIso b hb I).hom ≫
      ((schemeIsotropicLocus d B).subschemeι ⁻¹ᵁ
        (chartι R (I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr))).opensRange).ι ≫
        (schemeIsotropicLocus d B).subschemeι ≫ toSpec R M d) := by
    rw [lagrangianChartIso_hom_ι_subschemeι_toSpec, ← hcard]
    exact smoothOfRelativeDimension_specMap_mvPolynomial _
  -- the member of the cover at `I` is the inclusion of the chart open
  exact (MorphismProperty.cancel_left_of_respectsIso _ (lagrangianChartIso b hb I).hom _).mp h

end Module.Grassmannian
