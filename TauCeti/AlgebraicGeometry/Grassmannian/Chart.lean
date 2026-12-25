/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Basic
public import TauCeti.RingTheory.Grassmannian.Chart.Polynomial

/-!
# Affine spaces in the Grassmannian

Let `b` be a basis of an `R`-module `M`, indexed by `ι ⊕ Fin k`. This file identifies the chart of
the Grassmannian `G(k, M)` at the last `k` vectors of `b` with the affine space over `Spec R` whose
coordinates are the entries of an `ι × k` matrix. The index type `ι` may be infinite.

## Main definitions

* `Module.Grassmannian.chartIsoAffineSpace b`: the isomorphism of the chart with
  `𝔸(ι × Fin k; Spec R)`.

## Main results

* `Module.Grassmannian.chartIsoAffineSpace_hom`: the isomorphism is the morphism given by the
  entries of the universal matrix of the chart.
* `Module.Grassmannian.chartIsoAffineSpace_hom_over` and
  `Module.Grassmannian.chartIsoAffineSpace_inv_specMap_algebraMap`: the isomorphism lies over
  `Spec R`.
* `Module.Grassmannian.chartIsoAffineSpace_hom_appTop_coord` and
  `Module.Grassmannian.chartIsoAffineSpace_inv_appTop_universalLinearMap_inl`: the coordinates are
  the entries of the universal matrix of the chart.

## References

* N. Nitsure, *Construction of Hilbert and Quot schemes* (2005),
  [arXiv:math/0504590](https://arxiv.org/abs/math/0504590), §1, "Construction by gluing together
  affine patches", p. 8, over `ℤ`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {k : ℕ}
variable {ι : Type u} (b : Basis (ι ⊕ Fin k) R M)

/-- **A basis chart of the Grassmannian is an affine space.** For a basis `b` of `M` indexed by
`ι ⊕ Fin k`, the chart of `G(k, M)` at the vectors `b (inr j)` is the affine space over `Spec R`
whose coordinates are the entries of an `ι × k` matrix. -/
noncomputable def chartIsoAffineSpace :
    Spec (.of (ChartAlgebra R fun j ↦ b (Sum.inr j))) ≅ 𝔸(ι × Fin k; Spec (.of R)) :=
  Scheme.Spec.mapIso (ChartAlgebra.equivMvPolynomial b).symm.toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso (ι × Fin k) (.of R)).symm

/-- The isomorphism of a basis chart with the affine space is the morphism whose coordinates are the
entries of the universal matrix of the chart. -/
theorem chartIsoAffineSpace_hom :
    (chartIsoAffineSpace b).hom = AffineSpace.homOfAlgebra R fun p : ι × Fin k ↦
      ChartAlgebra.universalLinearMap R (fun j ↦ b (Sum.inr j)) (b (Sum.inl p.1)) p.2 := by
  have h : (ChartAlgebra.equivMvPolynomial b).symm.toAlgHom = MvPolynomial.aeval fun p ↦
      ChartAlgebra.universalLinearMap R (fun j ↦ b (Sum.inr j)) (b (Sum.inl p.1)) p.2 :=
    MvPolynomial.algHom_ext fun p ↦ by simp
  -- both sides are `Spec` of the inverse equivalence followed by `(AffineSpace.SpecIso _ _).inv`
  simp only [chartIsoAffineSpace, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
    Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_hom, Iso.symm_hom,
    AffineSpace.homOfAlgebra_def, ← h, AlgHom.toRingHom_eq_coe, AlgEquiv.toRingHom_toAlgHom]

/-- The isomorphism of a basis chart with the affine space lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem chartIsoAffineSpace_hom_over :
    (chartIsoAffineSpace b).hom ≫ 𝔸(ι × Fin k; Spec (.of R)) ↘ Spec (.of R) =
      Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R fun j ↦ b (Sum.inr j)))) := by
  rw [chartIsoAffineSpace_hom, AffineSpace.homOfAlgebra_over]

/-- The inverse isomorphism, from the affine space to a basis chart, lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem chartIsoAffineSpace_inv_specMap_algebraMap :
    (chartIsoAffineSpace b).inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R fun j ↦ b (Sum.inr j)))) =
      𝔸(ι × Fin k; Spec (.of R)) ↘ Spec (.of R) := by
  rw [← chartIsoAffineSpace_hom_over, Iso.inv_hom_id_assoc]

/-- The coordinate `(i, j)` of the affine space pulls back to the `(i, j)` entry of the universal
matrix of the chart. -/
@[simp]
theorem chartIsoAffineSpace_hom_appTop_coord (p : ι × Fin k) :
    (chartIsoAffineSpace b).hom.appTop (AffineSpace.coord _ p) =
      (Scheme.ΓSpecIso (.of (ChartAlgebra R fun j ↦ b (Sum.inr j)))).inv
        (ChartAlgebra.universalLinearMap R _ (b (Sum.inl p.1)) p.2) := by
  rw [chartIsoAffineSpace_hom, AffineSpace.homOfAlgebra_appTop_coord]

/-- The `(i, j)` entry of the universal matrix of the chart pulls back to the coordinate `(i, j)` of
the affine space. -/
@[simp]
theorem chartIsoAffineSpace_inv_appTop_universalLinearMap_inl (i : ι) (j : Fin k) :
    (chartIsoAffineSpace b).inv.appTop
        ((Scheme.ΓSpecIso (.of (ChartAlgebra R fun j ↦ b (Sum.inr j)))).inv
          (ChartAlgebra.universalLinearMap R _ (b (Sum.inl i)) j)) =
      AffineSpace.coord _ (i, j) := by
  rw [← chartIsoAffineSpace_hom_appTop_coord b (i, j), ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
  simp

end Module.Grassmannian
