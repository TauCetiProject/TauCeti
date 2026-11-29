/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Orthogonal quotients of quadratic spaces

Write `Xᗮ` for the orthogonal of a submodule `X` under the polar form of `Q`. When
`Q` vanishes on `X`, it induces a quadratic form on `Xᗮ / X` with the same values on
representatives, including in characteristic two. A submodule `W` reduces to the image
of `W ∩ Xᗮ` under the quotient projection.

For any `X`, the quotient carrier is `LinearMap.SymplecticNormal Q.polarBilin X`, namely
`Xᗮ / (X ∩ Xᗮ)`. When `X ≤ Xᗮ`, this is `Xᗮ / X`. The quotient quadratic form uses Mathlib's
`QuadraticMap.lift`. The nondegeneracy proof
uses Tau Ceti's polar-kernel computation `QuadraticMap.ker_polarBilin_lift` through
`QuadraticMap.nondegenerate_polarBilin_lift_ker_polarBilin`.

## References

* B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*,
  J. Amer. Math. Soc. 25 (2012), §2.1, Remark 2.4.
-/

public section

open Module LinearMap.BilinForm

namespace QuadraticMap

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (Q : QuadraticForm R V) (X : Submodule R V)

/-- An isotropic submodule lies in the quadratic radical of the form restricted to its
polar orthogonal. -/
theorem IsTotallyIsotropic.comap_le_radical_restrict_orthogonal
    {Q : QuadraticForm R V} {X : Submodule R V} (hX : Q.IsTotallyIsotropic X) :
    X.comap (X.orthogonalBilin Q.polarBilin).subtype ≤
      (Q.restrict (X.orthogonalBilin Q.polarBilin)).radical := by
  intro x hx
  refine ⟨hX.apply_eq_zero hx, LinearMap.ext fun y ↦ ?_⟩
  simpa only [polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
    polarBilin_apply_apply, LinearMap.zero_apply] using y.property x hx

/-- The quadratic form on the orthogonal quotient of a totally isotropic submodule. -/
noncomputable def orthogonalQuotientForm (hX : Q.IsTotallyIsotropic X) :
    QuadraticForm R (Q.polarBilin.SymplecticNormal X) :=
  (Q.restrict (X.orthogonalBilin Q.polarBilin)).lift _
    hX.comap_le_radical_restrict_orthogonal

/-- On representatives, the reduced quadratic form is the original quadratic form. -/
@[simp]
theorem orthogonalQuotientForm_mk (hX : Q.IsTotallyIsotropic X)
    (x : X.orthogonalBilin Q.polarBilin) :
    Q.orthogonalQuotientForm X hX (Submodule.Quotient.mk x) = Q x := by
  rw [orthogonalQuotientForm, lift_mk, restrict_apply]

/-- Pulling the quotient form back along the projection recovers the restriction to `Xᗮ`. -/
@[simp]
theorem orthogonalQuotientForm_comp_mkQ (hX : Q.IsTotallyIsotropic X) :
    (Q.orthogonalQuotientForm X hX).comp (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ =
      Q.restrict (X.orthogonalBilin Q.polarBilin) := by
  ext v
  rw [comp_apply, Submodule.mkQ_apply, orthogonalQuotientForm_mk, restrict_apply]

/-- A quadratic form on the orthogonal quotient is determined by its pullback to `Xᗮ`. -/
theorem eq_orthogonalQuotientForm_of_comp_mkQ_eq (hX : Q.IsTotallyIsotropic X)
    {P : QuadraticForm R (Q.polarBilin.SymplecticNormal X)}
    (hP : P.comp (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ =
      Q.restrict (X.orthogonalBilin Q.polarBilin)) :
    P = Q.orthogonalQuotientForm X hX := by
  ext v
  obtain ⟨x, rfl⟩ := (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ_surjective v
  rw [← Q.orthogonalQuotientForm_comp_mkQ X hX] at hP
  exact DFunLike.congr_fun hP x

/-- The polar pairing on representatives of the orthogonal quotient is the original pairing. -/
@[simp]
theorem polar_orthogonalQuotientForm_mk (hX : Q.IsTotallyIsotropic X)
    (x y : X.orthogonalBilin Q.polarBilin) :
    polar (Q.orthogonalQuotientForm X hX) (Submodule.Quotient.mk x)
      (Submodule.Quotient.mk y) = polar Q (x : V) (y : V) := by
  rw [orthogonalQuotientForm, polar_lift_mk]
  simp only [polar, restrict_apply, Submodule.coe_add]

/-- The image of `W ∩ Xᗮ` in the orthogonal quotient. For maximal isotropic `W` and
isotropic `X`, this is the isotropic reduction of `W`. -/
def isotropicReductionSubspace (W : Submodule R V) :
    Submodule R (Q.polarBilin.SymplecticNormal X) :=
  (W.comap (X.orthogonalBilin Q.polarBilin).subtype).map
    (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ

/-- A class belongs to the reduced subspace exactly when it has a representative in `W ∩ Xᗮ`. -/
theorem mem_isotropicReductionSubspace_iff (W : Submodule R V)
    (u : Q.polarBilin.SymplecticNormal X) :
    u ∈ Q.isotropicReductionSubspace X W ↔
      ∃ v : X.orthogonalBilin Q.polarBilin, (v : V) ∈ W ∧ Submodule.Quotient.mk v = u :=
  Submodule.mem_map

/-- In the original space the preimage of the reduced subspace is
`(W ∩ Xᗮ) + (X ∩ Xᗮ)`. When `X ≤ Xᗮ`, this is `(W ∩ Xᗮ) + X`. -/
theorem map_comap_isotropicReductionSubspace (W : Submodule R V) :
    ((Q.isotropicReductionSubspace X W).comap
      (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ).map
        (X.orthogonalBilin Q.polarBilin).subtype =
      (W ⊓ X.orthogonalBilin Q.polarBilin) ⊔ (X ⊓ X.orthogonalBilin Q.polarBilin) := by
  rw [isotropicReductionSubspace, Submodule.comap_map_mkQ, Submodule.map_sup]
  simp only [Submodule.map_comap_subtype, inf_comm, sup_comm]

/-- A representative `v ∈ Xᗮ` reduces into the image of `W` exactly when
`v ∈ (W ∩ Xᗮ) + X`. Its membership in `Xᗮ` lets us use `X` in the sum for arbitrary `X`. -/
@[simp]
theorem mk_mem_isotropicReductionSubspace_iff (W : Submodule R V)
    (v : X.orthogonalBilin Q.polarBilin) :
    Submodule.Quotient.mk v ∈ Q.isotropicReductionSubspace X W ↔
      (v : V) ∈ (W ⊓ X.orthogonalBilin Q.polarBilin) ⊔ X := by
  let Y := X.orthogonalBilin Q.polarBilin
  change v ∈ (Q.isotropicReductionSubspace X W).comap (X.comap Y.subtype).mkQ ↔ _
  rw [← Submodule.comap_map_eq_of_injective Y.subtype_injective
    ((Q.isotropicReductionSubspace X W).comap (X.comap Y.subtype).mkQ), Submodule.mem_comap]
  rw [map_comap_isotropicReductionSubspace, ← sup_inf_assoc_of_le X inf_le_right,
    Submodule.mem_inf]
  exact and_iff_left v.property

/-- If `X ≤ Xᗮ`, the pullback of any submodule of the orthogonal quotient contains `X`. -/
theorem le_map_comap_orthogonalQuotient {Q : QuadraticForm R V} {X : Submodule R V}
    (hX : X ≤ X.orthogonalBilin Q.polarBilin) (U : Submodule R (Q.polarBilin.SymplecticNormal X)) :
    X ≤ (U.comap (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ).map
      (X.orthogonalBilin Q.polarBilin).subtype := by
  simpa only [Submodule.map_comap_subtype, inf_eq_right.mpr hX] using
    Submodule.map_mono (f := (X.orthogonalBilin Q.polarBilin).subtype)
      (Submodule.le_comap_mkQ (X.comap (X.orthogonalBilin Q.polarBilin).subtype) U)

/-- If `X ≤ W ≤ Xᗮ`, reduction is the ordinary quotient `W / X`, characterized by
its preimage in the original space. -/
theorem map_comap_isotropicReductionSubspace_of_le {Q : QuadraticForm R V} {X W : Submodule R V}
    (hXW : X ≤ W) (hWX : W ≤ X.orthogonalBilin Q.polarBilin) :
    ((Q.isotropicReductionSubspace X W).comap
      (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ).map
        (X.orthogonalBilin Q.polarBilin).subtype = W := by
  rw [map_comap_isotropicReductionSubspace, inf_eq_left.mpr hWX,
    sup_eq_left.mpr (inf_le_left.trans hXW)]

/-- For a totally isotropic `W` containing `X`, the preimage of its reduction is `W`. -/
theorem IsTotallyIsotropic.map_comap_isotropicReductionSubspace_of_le
    {Q : QuadraticForm R V} {X W : Submodule R V} (hW : Q.IsTotallyIsotropic W) (hXW : X ≤ W) :
    ((Q.isotropicReductionSubspace X W).comap
      (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ).map
        (X.orthogonalBilin Q.polarBilin).subtype = W :=
  QuadraticMap.map_comap_isotropicReductionSubspace_of_le hXW
    (hW.le_orthogonal_polarBilin.trans (orthogonal_le hXW))

-- Simplify the outer preimage before comap_bot changes the quotient presentation.
/-- Reduction by zero is the identity, read through the quotient preimage. -/
@[simp↓]
theorem map_comap_isotropicReductionSubspace_bot (W : Submodule R V) :
    ((Q.isotropicReductionSubspace ⊥ W).comap
      ((⊥ : Submodule R V).comap
        ((⊥ : Submodule R V).orthogonalBilin Q.polarBilin).subtype).mkQ).map
        ((⊥ : Submodule R V).orthogonalBilin Q.polarBilin).subtype = W := by
  exact map_comap_isotropicReductionSubspace_of_le bot_le (by simp)

/-- Reduction preserves quadratic isotropy. -/
theorem IsTotallyIsotropic.isotropicReductionSubspace {Q : QuadraticForm R V}
    {W X : Submodule R V} (hW : Q.IsTotallyIsotropic W) (hX : Q.IsTotallyIsotropic X) :
    (Q.orthogonalQuotientForm X hX).IsTotallyIsotropic (Q.isotropicReductionSubspace X W) := by
  apply isTotallyIsotropic_iff.mpr
  intro u hu
  obtain ⟨v, hv, rfl⟩ := (Q.mem_isotropicReductionSubspace_iff X W u).mp hu
  exact (Q.orthogonalQuotientForm_mk X hX v).trans (hW.apply_eq_zero hv)

/-- Reducing the pullback of any quotient submodule recovers that submodule. -/
@[simp]
theorem isotropicReductionSubspace_map_comap (U : Submodule R (Q.polarBilin.SymplecticNormal X)) :
    Q.isotropicReductionSubspace X
      ((U.comap (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ).map
        (X.orthogonalBilin Q.polarBilin).subtype) = U := by
  rw [isotropicReductionSubspace,
    Submodule.comap_map_eq_of_injective (X.orthogonalBilin Q.polarBilin).subtype_injective,
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]

/-- A representative is orthogonal to a quotient submodule precisely when its ambient
vector is orthogonal to the pullback of that submodule. -/
theorem comap_orthogonal_orthogonalQuotientForm {Q : QuadraticForm R V} {X : Submodule R V}
    (hX : Q.IsTotallyIsotropic X) (U : Submodule R (Q.polarBilin.SymplecticNormal X)) :
    (U.orthogonalBilin (Q.orthogonalQuotientForm X hX).polarBilin).comap
      (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ =
      (((U.comap (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ).map
        (X.orthogonalBilin Q.polarBilin).subtype).orthogonalBilin Q.polarBilin).comap
          (X.orthogonalBilin Q.polarBilin).subtype := by
  let p := (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ
  have hU : (U.comap p).map p = U := Submodule.map_comap_eq_of_surjective
    (Submodule.mkQ_surjective _) _
  conv_lhs => rw [← hU, Submodule.orthogonalBilin_map]
  rw [Submodule.orthogonalBilin_map]
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_orthogonalBilin, LinearMap.comp_apply, p,
    Submodule.mkQ_apply, Submodule.coe_subtype, polarBilin_apply_apply,
    polar_orthogonalQuotientForm_mk]

section Field

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} {X : Submodule K M}

/-- If the ambient polar form is nondegenerate and `X` is finite-dimensional, the polar
kernel on `Xᗮ` is `X ∩ Xᗮ`, viewed as a subspace of `Xᗮ`. -/
theorem ker_polarBilin_restrict_orthogonal (hQ : Q.polarBilin.Nondegenerate)
    (X : Submodule K M) [FiniteDimensional K X] :
    (Q.restrict (X.orthogonalBilin Q.polarBilin)).polarBilin.ker =
      X.comap (X.orthogonalBilin Q.polarBilin).subtype := by
  let D := X.orthogonalBilin Q.polarBilin
  have hflip := LinearMap.isSymm_iff_eq_flip.mp (isSymm_iff.mp Q.isSymm_polarBilin)
  have hdouble : D.orthogonalBilin Q.polarBilin = X := by
    simpa only [← hflip, top_inf_eq, Submodule.orthogonalBilin_top_eq_ker,
      LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ.1, bot_sup_eq] using
      (⊤ : Submodule K M).orthogonalBilin_inf_orthogonalBilin_flip Q.polarBilin X
  rw [← orthogonal_top_eq_ker (Q.restrict D).isRefl_polarBilin]
  have hmap : ((⊤ : Submodule K D).map D.subtype).orthogonalBilin Q.polarBilin = X := by
    rwa [Submodule.map_top, Submodule.range_subtype]
  refine Eq.trans ?_ (congrArg (Submodule.comap D.subtype) hmap)
  rw [Submodule.orthogonalBilin_map, polarBilin_restrict]
  rfl

/-- Reduction by a finite-dimensional totally isotropic subspace preserves nondegeneracy
of the polar form in every characteristic. -/
theorem nondegenerate_polarBilin_orthogonalQuotientForm [FiniteDimensional K X]
    (hQ : Q.polarBilin.Nondegenerate) (hX : Q.IsTotallyIsotropic X) :
    (Q.orthogonalQuotientForm X hX).polarBilin.Nondegenerate := by
  let F := Q.restrict (X.orthogonalBilin Q.polarBilin)
  suffices ∀ h : X.comap (X.orthogonalBilin Q.polarBilin).subtype ≤ F.radical,
      (F.lift _ h).polarBilin.Nondegenerate from this hX.comap_le_radical_restrict_orthogonal
  rw [← ker_polarBilin_restrict_orthogonal hQ]
  exact nondegenerate_polarBilin_lift_ker_polarBilin

end Field

end QuadraticMap
