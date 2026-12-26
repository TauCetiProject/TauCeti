/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Demazure.DeterminantLine
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Basic

/-!
# Sections of the determinant line on the Demazure resolution

Let `p` be a prime and `μ : Fin n → ℕ`. A point `x` of the Demazure resolution `D_μ` over a reduced
ring `A` with `p = 0` is a chain `W(A)ⁿ = L 0 ⊇ L 1 ⊇ ⋯ ⊇ Λ`, and it carries the determinant line
`⨂ i, det (L i ⧸ L (i + 1))`, an invertible module over `W(A) ⧸ p`, which is `A` when `A` is
perfect. For every choice of `#{j | i < μ j}` standard basis vectors `e (J i k)` of `W(A)ⁿ` for each
`i` below the largest part of `μ`, the wedges of the classes of the vectors `p ^ i • e (J i k)` give
a section of this line (`TauCeti.ProjectiveLattice.DemazureSublattice.standardWedge`). There are
finitely many such sections, and they are compatible with ring maps `A → A'`
(`TauCeti.ProjectiveLattice.DemazureSublattice.detLineAwayNatCastBaseChangeEquiv_standardWedge`).

This file shows that the open locus `Gr_μ` of exact type is the locus where these sections do not
all vanish. A point of `D_μ` lies over `Gr_μ` exactly when the sections generate its determinant
line, over every reduced ring `A` with `p = 0`
(`TauCeti.AffineGrassmannian.lattice_mem_schubertCellWittLatticeSubfunctor_iff_span_eq_top`),
and a point over a perfect field lies over `Gr_μ` exactly when one of the sections is nonzero there.
So among the points over perfect fields, the common zeros of the sections are those of the boundary,
where the lattice has a lower type.

## Main results

* `TauCeti.AffineGrassmannian.lattice_mem_schubertCellWittLatticeSubfunctor_iff_span_eq_top`:
  a point lies over `Gr_μ` exactly when the standard sections generate its determinant line.
* `TauCeti.AffineGrassmannian.lattice_mem_schubertCellWittLatticeSubfunctor_iff_exists_ne_zero`:
  a point over a perfect field lies over `Gr_μ` exactly when some standard section is nonzero.
* `TauCeti.AffineGrassmannian.lattice_map_mem_schubertCellWittLatticeSubfunctor_iff_exists_ne_zero`:
  for a point `x` over `A` and a map from `A` to a perfect field `k`, the image of `x` over `k` lies
  over `Gr_μ` exactly when some standard section of the line of `x` is nonzero in its base change to
  `k`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p n : ℕ} [Fact p.Prime] {μ : Fin n → ℕ} {A : (isReducedFpAlgebra.{u} p).FullSubcategory}

local notation "𝕎" => WittVector p

/-- **The locus of exact type is where the standard sections generate the determinant line.** Over a
reduced ring `A` with `p = 0`, a point of the Demazure resolution lies over `Gr_μ` exactly when the
sections of its determinant line given by the vectors `p ^ i • e j` generate the line. -/
theorem lattice_mem_schubertCellWittLatticeSubfunctor_iff_span_eq_top
    {x : (wittDemazureResolution p n μ).obj A} :
    x.lattice ∈ (schubertCellWittLatticeSubfunctor p n μ).obj A ↔
      Submodule.span (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)})
        (Set.range (x.standardWedge (Ideal.mem_span_singleton_self _))) = ⊤ := by
  rw [lattice_mem_schubertCellWittLatticeSubfunctor_iff_forall_step_eq,
    x.span_standardWedge_eq_top_iff _ rfl]

section Field

variable {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  (hk : isReducedFpAlgebra p (CommRingCat.of k))

/-- **The locus of exact type is where some standard section does not vanish.** A point of the
Demazure resolution over a perfect field lies over `Gr_μ` exactly when one of the standard sections
of its determinant line is nonzero. -/
theorem lattice_mem_schubertCellWittLatticeSubfunctor_iff_exists_ne_zero
    {x : (wittDemazureResolution p n μ).obj ⟨CommRingCat.of k, hk⟩} :
    x.lattice ∈ (schubertCellWittLatticeSubfunctor p n μ).obj ⟨CommRingCat.of k, hk⟩ ↔
      ∃ J, x.standardWedge (Ideal.mem_span_singleton_self _) J ≠ 0 := by
  have : (Ideal.span {(p : 𝕎 k)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (WittVector.irreducible p)
  rw [lattice_mem_schubertCellWittLatticeSubfunctor_iff_forall_step_eq]
  exact (x.exists_standardWedge_ne_zero_iff _ rfl).symm

/-- **The nonvanishing locus of the standard sections.** Let `x` be a point of the Demazure
resolution over `A`, and let `φ` be a map from `A` to a perfect field `k`. The image of `x` over `k`
lies over `Gr_μ` exactly when some standard section of the determinant line of `x` is nonzero in the
base change of the line along `W(A) ⧸ p → W(k) ⧸ p`. -/
theorem lattice_map_mem_schubertCellWittLatticeSubfunctor_iff_exists_ne_zero
    (x : (wittDemazureResolution p n μ).obj A) (φ : A ⟶ ⟨CommRingCat.of k, hk⟩) :
    letI := (Ideal.quotientMap (Ideal.span {(p : 𝕎 k)}) (WittVector.map φ.hom.hom)
      Ideal.span_natCast_le_comap).toAlgebra
    ((wittDemazureResolution p n μ).map φ x).lattice ∈
        (schubertCellWittLatticeSubfunctor p n μ).obj ⟨CommRingCat.of k, hk⟩ ↔
      ∃ J, (1 ⊗ₜ x.standardWedge (Ideal.mem_span_singleton_self _) J :
        (𝕎 k ⧸ Ideal.span {(p : 𝕎 k)}) ⊗[𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)}]
          x.filtration.detLine) ≠ 0 := by
  have : (Ideal.span {(p : 𝕎 k)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (WittVector.irreducible p)
  rw [lattice_mem_schubertCellWittLatticeSubfunctor_iff_forall_step_eq,
    wittDemazureResolution_map_apply]
  exact (x.exists_one_tmul_standardWedge_ne_zero_iff (WittVector.map φ.hom.hom)).symm

end Field

end TauCeti.AffineGrassmannian
