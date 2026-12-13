/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Projection.Lazard.Product
public import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.SquarefreeBasis
public import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Lifting
public import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Product

/-!
# Lazard lifting of squarefree bases and families

On a preconnected analytic submanifold, invariance of the Lazard projection gives a common
Lazard delineation of any subfamily of a squarefree basis. The original fibers may be nullified,
and the formal projection polynomials may vanish everywhere on the base.

The projection controls the leading coefficient, trailing coefficient and discriminant of the
subfamily product. Single-polynomial analytic lifting applies to this product, and recovering
its factors gives simultaneous root membership, multiplicities and removed base exponents.
Pairwise resultants enter through the discriminant of the product; separate delineations of
the members would not by themselves supply this common stack. A member divisible by the
distinguished coordinate needs no separate treatment: the single-polynomial lifting theorem
splits off the coordinate factor of the product.

Discarding the basis members that divide no nonzero member of the family only shrinks the
projection, and the contents of the family lie in the projection, so the family itself has a
Lazard delineation. Irreducibility of the basis is not needed.

## Main results

* `TauCeti.nonempty_lazardDelineation_subfamily_of_lazardProjection`: a common Lazard
  delineation of any subfamily of a squarefree basis.
* `TauCeti.nonempty_lazardDelineation_basis_of_lazardProjection`: a Lazard delineation of the
  whole squarefree basis.
* `TauCeti.nonempty_lazardDelineation_of_lazardProjection`: a Lazard delineation of the family.

## References

S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
construction*, Journal of Symbolic Computation 92 (2019), 52–69, Section 5.3.
-/

public section

open MvPolynomial Polynomial Set

namespace TauCeti

variable {n d : ℕ} [NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ)]
  {F B A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} {S : Set (Fin n → ℝ)}

/-- Any subfamily of a squarefree basis has a common Lazard delineation over a preconnected
analytic submanifold on which the full Lazard projection is valuation-invariant. No
nonnullification or preservation of fiber degrees is required, and members may be divisible by
the distinguished coordinate. -/
theorem nonempty_lazardDelineation_subfamily_of_lazardProjection
    (hB : F.IsSquarefreeBasis B) (hAB : A ⊆ B)
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hproj : ∀ q ∈ F.lazardProjection B, ∀ x ∈ S, ∀ y ∈ S,
      q.lazardValuation x = q.lazardValuation y) :
    Nonempty (LazardDelineation
      (fun b : A ↦ rename finSuccEquivLast.symm ((optionEquivLeft ℝ (Fin n)).symm b.val)) S) := by
  classical
  let p : Polynomial (MvPolynomial (Fin n) ℝ) := ∏ b ∈ A, b
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb ↦ (hB.squarefree b (hAB hb)).ne_zero
  obtain ⟨D⟩ := p.nonempty_lazardDelineation_of_lazardValuation_eq hS hconn
    hp (hB.discr_prod_ne_zero hAB)
    (fun x hx y hy ↦ Finset.lazardValuation_leadingCoeff_prod_eq_of_lazardProjection hAB x y
      (fun q hq ↦ hproj q hq x hx y hy))
    (fun x hx y hy ↦ Finset.lazardValuation_trailingCoeff_prod_eq_of_lazardProjection hAB x y
      (fun q hq ↦ hproj q hq x hx y hy))
    (fun x hx y hy ↦ hB.lazardValuation_discr_prod_eq_of_lazardProjection hAB x y
      (fun q hq ↦ hproj q hq x hx y hy))
  -- The two equivalences and renaming preserve products. Restate the singleton product
  -- family extensionally before transporting its dependent delineation type.
  have hfamily :
      (fun _ : Unit ↦ rename finSuccEquivLast.symm ((optionEquivLeft ℝ (Fin n)).symm p)) =
        (fun _ : Unit ↦ ∏ b : A,
          rename finSuccEquivLast.symm ((optionEquivLeft ℝ (Fin n)).symm b.val)) := by
    funext _
    simp only [p, map_prod]
    exact (Finset.prod_coe_sort A _).symm
  rw [hfamily] at D
  exact ⟨D.ofProd hconn (by
    rw [← congrFun hfamily ()]
    exact (map_ne_zero_iff _ (rename_injective _ finSuccEquivLast.symm.injective)).mpr
      (EmbeddingLike.map_ne_zero_iff.mpr hp))⟩

/-- **Lazard lifting of a squarefree basis.** Over a preconnected analytic submanifold on which
the Lazard projection is valuation-invariant, a squarefree basis has a Lazard delineation. -/
theorem nonempty_lazardDelineation_basis_of_lazardProjection (hB : F.IsSquarefreeBasis B)
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hproj : ∀ q ∈ F.lazardProjection B, ∀ x ∈ S, ∀ y ∈ S,
      q.lazardValuation x = q.lazardValuation y) :
    Nonempty (LazardDelineation
      (fun b : B ↦ rename finSuccEquivLast.symm ((optionEquivLeft ℝ (Fin n)).symm b.val)) S) :=
  nonempty_lazardDelineation_subfamily_of_lazardProjection hB subset_rfl hS hconn hproj

/-- **Lazard lifting of a family.** Over a preconnected analytic submanifold on which the Lazard
projection of a family with respect to a squarefree basis is valuation-invariant, the family has
a Lazard delineation. Its members may be nullified at points of the base. -/
theorem nonempty_lazardDelineation_of_lazardProjection (hB : F.IsSquarefreeBasis B)
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hproj : ∀ q ∈ F.lazardProjection B, ∀ x ∈ S, ∀ y ∈ S,
      q.lazardValuation x = q.lazardValuation y) :
    Nonempty (LazardDelineation
      (fun f : F ↦ rename finSuccEquivLast.symm ((optionEquivLeft ℝ (Fin n)).symm f.val)) S) := by
  -- Basis members dividing no nonzero input contribute nothing; discarding them shrinks the
  -- projection.
  obtain ⟨B', hB'B, hB', hdvd⟩ := hB.exists_subset_forall_exists_dvd
  have hproj' : ∀ q ∈ F.lazardProjection B', ∀ x ∈ S, ∀ y ∈ S,
      q.lazardValuation x = q.lazardValuation y := fun q hq ↦
    hproj q (Finset.lazardProjection_mono subset_rfl hB'B hq)
  exact (nonempty_lazardDelineation_basis_of_lazardProjection hB' hS hconn hproj').map fun D ↦
    D.ofSquarefreeBasis hB' hdvd fun _ hf ↦ hproj' _ (Finset.content_mem_lazardProjection hf)

end TauCeti
