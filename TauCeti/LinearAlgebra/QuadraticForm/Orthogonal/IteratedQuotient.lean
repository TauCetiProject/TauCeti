/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Orthogonal.Quotient
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Iterated orthogonal quotients

For totally isotropic submodules `X ≤ Y`, passing from `Yᗮ / Y` to the quotient in two
steps sends the class of `v` to the class of `v + X` modulo `Y / X`. This is a quadratic
isometry over any commutative ring. It identifies the two images of *every* submodule,
not just submodules containing `Y`. This distinction matters for reduction of a varying
maximal isotropic subspace along a flag.

## References

* B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*,
  J. Amer. Math. Soc. 25 (2012), §2.1, Remark 2.4.
-/

public section

namespace QuadraticMap.IsTotallyIsotropic

open Submodule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V} {X Y : Submodule R V} (hY : Q.IsTotallyIsotropic Y) (hXY : X ≤ Y)

/-- A representative in `Xᗮ` is orthogonal to `Y / X` modulo `X` exactly when it is
orthogonal to `Y` in the original space. -/
theorem mk_mem_orthogonalBilin_symplecticNormalSubmodule_iff (v : X.orthogonalBilin Q.polarBilin) :
    Submodule.Quotient.mk v ∈ (Q.polarBilin.symplecticNormalSubmodule X Y).orthogonalBilin
      (Q.orthogonalQuotientForm X (hY.mono hXY)).polarBilin ↔
        (v : V) ∈ Y.orthogonalBilin Q.polarBilin := by
  have h := comap_orthogonal_orthogonalQuotientForm (hY.mono hXY)
    (Q.polarBilin.symplecticNormalSubmodule X Y)
  rw [hY.map_comap_symplecticNormalSubmodule_of_le hXY] at h
  simpa only [mem_comap, mkQ_apply, subtype_apply] using SetLike.ext_iff.mp h v

/-- Projection from `Yᗮ` onto the orthogonal of `Y / X` in the first quotient. -/
noncomputable def orthogonalQuotientProjection : Y.orthogonalBilin Q.polarBilin →ₗ[R]
    (Q.polarBilin.symplecticNormalSubmodule X Y).orthogonalBilin
      (Q.orthogonalQuotientForm X (hY.mono hXY)).polarBilin :=
  LinearMap.codRestrict _
    ((X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ.comp
      (inclusion (orthogonalBilin_le (B := Q.polarBilin) hXY)))
    fun v ↦ (hY.mk_mem_orthogonalBilin_symplecticNormalSubmodule_iff hXY _).mpr v.property

/-- The projection takes the class modulo `X`. -/
@[simp]
theorem coe_orthogonalQuotientProjection (v : Y.orthogonalBilin Q.polarBilin) :
    (hY.orthogonalQuotientProjection hXY v : Q.polarBilin.SymplecticNormal X) =
      Submodule.Quotient.mk (inclusion (orthogonalBilin_le hXY) v) := (rfl)

/-- Every vector orthogonal to `Y / X` has a representative in `Yᗮ`. -/
theorem orthogonalQuotientProjection_surjective :
    Function.Surjective (hY.orthogonalQuotientProjection hXY) := by
  rintro ⟨u, hu⟩
  induction u using Submodule.Quotient.induction_on with
  | H v =>
    refine ⟨⟨v, (hY.mk_mem_orthogonalBilin_symplecticNormalSubmodule_iff hXY v).mp hu⟩, ?_⟩
    exact Subtype.ext (hY.coe_orthogonalQuotientProjection hXY _)

/-- The preimage of `Y / X` under the projection from `Yᗮ` is `Y`. -/
@[simp]
theorem comap_orthogonalQuotientProjection :
    ((Q.polarBilin.symplecticNormalSubmodule X Y).comap
      ((Q.polarBilin.symplecticNormalSubmodule X Y).orthogonalBilin
        (Q.orthogonalQuotientForm X (hY.mono hXY)).polarBilin).subtype).comap
          (hY.orthogonalQuotientProjection hXY) =
      Y.comap (Y.orthogonalBilin Q.polarBilin).subtype := by
  ext v
  simp only [mem_comap, subtype_apply, coe_orthogonalQuotientProjection,
    LinearMap.mk_mem_symplecticNormalSubmodule_iff_of_le (hY.mono hXY).le_orthogonal_polarBilin,
    sup_eq_left.mpr hXY, coe_inclusion]

/-- The canonical isometry from `Yᗮ / Y` to the orthogonal quotient by `Y / X` in `Xᗮ / X`. -/
noncomputable def orthogonalQuotientTowerIsometry :
    (Q.orthogonalQuotientForm Y hY).IsometryEquiv
      ((Q.orthogonalQuotientForm X (hY.mono hXY)).orthogonalQuotientForm _
        (hY.symplecticNormalSubmodule (hY.mono hXY))) where
  toLinearEquiv := LinearEquiv.ofBijective
    (mapQ _ _ (hY.orthogonalQuotientProjection hXY)
      (hY.comap_orthogonalQuotientProjection hXY).ge)
    ⟨(mapQ_injective_iff _ _ _ _).mpr (hY.comap_orthogonalQuotientProjection hXY).le,
      mapQ_surjective _ _ _ _ (hY.orthogonalQuotientProjection_surjective hXY)⟩
  map_app' u := by
    induction u using Submodule.Quotient.induction_on with
    | H v =>
      refine (orthogonalQuotientForm_mk _ _ (hY.symplecticNormalSubmodule (hY.mono hXY))
        (hY.orthogonalQuotientProjection hXY v)).trans ?_
      simp only [coe_orthogonalQuotientProjection, orthogonalQuotientForm_mk, coe_inclusion]

/-- On representatives the tower isometry takes the two successive quotient classes. -/
@[simp]
theorem orthogonalQuotientTowerIsometry_mk (v : Y.orthogonalBilin Q.polarBilin) :
    hY.orthogonalQuotientTowerIsometry hXY (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (hY.orthogonalQuotientProjection hXY v) := (rfl)

/-- The inverse isometry sends a doubly projected representative back to its class modulo `Y`. -/
@[simp]
theorem orthogonalQuotientTowerIsometry_symm_mk (v : Y.orthogonalBilin Q.polarBilin) :
    (hY.orthogonalQuotientTowerIsometry hXY).symm
      (Submodule.Quotient.mk (hY.orthogonalQuotientProjection hXY v)) =
        Submodule.Quotient.mk v := by
  rw [← hY.orthogonalQuotientTowerIsometry_mk hXY, IsometryEquiv.symm_apply_apply]

/-- The tower isometry carries the image of `W ∩ Yᗮ` to the successive images of `W`
under orthogonal reduction by `X` and `Y / X`. -/
theorem map_orthogonalQuotientTowerIsometry_symplecticNormalSubmodule (W : Submodule R V) :
    (Q.polarBilin.symplecticNormalSubmodule Y W).map
      (hY.orthogonalQuotientTowerIsometry hXY).toLinearMap =
      (Q.orthogonalQuotientForm X (hY.mono hXY)).polarBilin.symplecticNormalSubmodule
        (Q.polarBilin.symplecticNormalSubmodule X Y)
        (Q.polarBilin.symplecticNormalSubmodule X W) := by
  have hX := hY.mono hXY
  have hle : Y ≤ X.orthogonalBilin Q.polarBilin :=
    hY.le_orthogonal_polarBilin.trans (orthogonalBilin_le hXY)
  have hsup : Q.polarBilin.symplecticNormalSubmodule X W ⊔
      Q.polarBilin.symplecticNormalSubmodule X Y =
        Q.polarBilin.symplecticNormalSubmodule X (Y ⊔ W) := by
    rw [sup_comm]
    simp only [LinearMap.symplecticNormalSubmodule_eq_map, Submodule.map_sup,
      comap_sup_eq_of_le_range (by rwa [range_subtype] : Y ≤ LinearMap.range
        (X.orthogonalBilin Q.polarBilin).subtype)]
  ext u
  obtain ⟨u, rfl⟩ := (hY.orthogonalQuotientTowerIsometry hXY).toLinearEquiv.surjective u
  rw [mem_map_equiv, LinearEquiv.symm_apply_apply, IsometryEquiv.coe_toLinearEquiv]
  induction u using Submodule.Quotient.induction_on with
  | H v =>
    -- The two tests reduce to membership in `W ⊔ Y` and `(Y ⊔ W) ⊔ X` respectively.
    simp only [orthogonalQuotientTowerIsometry_mk, coe_orthogonalQuotientProjection,
      LinearMap.mk_mem_symplecticNormalSubmodule_iff_of_le hY.le_orthogonal_polarBilin,
      LinearMap.mk_mem_symplecticNormalSubmodule_iff_of_le
        (hY.symplecticNormalSubmodule hX).le_orthogonal_polarBilin,
      hsup, LinearMap.mk_mem_symplecticNormalSubmodule_iff_of_le hX.le_orthogonal_polarBilin,
      coe_inclusion]
    rw [sup_eq_left.mpr (hXY.trans le_sup_left), sup_comm]

end QuadraticMap.IsTotallyIsotropic
