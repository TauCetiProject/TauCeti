/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Orthogonal quotients of quadratic spaces

Write `Xᗮ` for the orthogonal of a submodule `X` under the polar form of `Q`. When
`Q` vanishes on `X`, it induces a quadratic form on `Xᗮ / X` with the same values on
representatives, including in characteristic two. A submodule `W` reduces to the image
of `W ∩ Xᗮ` under the quotient projection. Reduction preserves total isotropy, and so does
pulling a submodule of `Xᗮ / X` back to the original space.

For any `X`, the quotient carrier is `LinearMap.SymplecticNormal Q.polarBilin X`, namely
`Xᗮ / (X ∩ Xᗮ)`. When `X ≤ Xᗮ`, this is `Xᗮ / X`, and the restriction of `Q` descends
exactly when `Q` vanishes on `X`. Over a field, reduction by a finite-dimensional totally
isotropic `X` has nondegenerate polar form exactly when `X` contains the ambient polar kernel.
In particular, reduction preserves polar nondegeneracy.

The quotient quadratic form uses Mathlib's `QuadraticMap.lift`. Its polar form is Tau Ceti's
`LinearMap.IsRefl.symplecticNormalForm`, with kernel given by `QuadraticMap.ker_polarBilin_lift`.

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

/-- If `X ≤ Xᗮ`, the restriction to `Xᗮ` descends to its quotient by `X` exactly when
the quadratic form vanishes on `X`. -/
theorem exists_comp_mkQ_eq_restrict_iff_isTotallyIsotropic
    (hX : X ≤ X.orthogonalBilin Q.polarBilin) :
    (∃ P : QuadraticForm R (Q.polarBilin.SymplecticNormal X),
      P.comp (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ =
        Q.restrict (X.orthogonalBilin Q.polarBilin)) ↔ Q.IsTotallyIsotropic X := by
  constructor
  · rintro ⟨P, hP⟩
    apply isTotallyIsotropic_iff.mpr
    intro x hx
    let v : X.orthogonalBilin Q.polarBilin := ⟨x, hX hx⟩
    have hv : (Submodule.Quotient.mk v : Q.polarBilin.SymplecticNormal X) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hx
    simpa only [comp_apply, Submodule.mkQ_apply, hv, map_zero, restrict_apply] using
      (DFunLike.congr_fun hP v).symm
  · exact fun h ↦ ⟨Q.orthogonalQuotientForm X h, Q.orthogonalQuotientForm_comp_mkQ X h⟩

/-- Reduction by the zero submodule is canonically isometric to the original quadratic space. -/
noncomputable def orthogonalQuotientBotIsometry :
    (Q.orthogonalQuotientForm ⊥ isTotallyIsotropic_bot).IsometryEquiv Q where
  toLinearEquiv :=
    (Submodule.quotEquivOfEqBot _ (by simp)).trans
      (LinearEquiv.ofTop _ Submodule.orthogonalBilin_bot)
  map_app' u := by
    induction u using Submodule.Quotient.induction_on with
    | H v =>
      rw [orthogonalQuotientForm_mk]
      exact congrArg Q (congrArg Subtype.val (Submodule.quotEquivOfEqBot_apply_mk _ _ v))

/-- The isometry for reduction by zero sends each class to its representative. -/
@[simp]
theorem orthogonalQuotientBotIsometry_mk
    (x : (⊥ : Submodule R V).orthogonalBilin Q.polarBilin) :
    Q.orthogonalQuotientBotIsometry (Submodule.Quotient.mk x) = (x : V) := by
  exact congrArg Subtype.val (Submodule.quotEquivOfEqBot_apply_mk _ _ x)

/-- The polar pairing on representatives of the orthogonal quotient is the original pairing. -/
@[simp]
theorem polar_orthogonalQuotientForm_mk (hX : Q.IsTotallyIsotropic X)
    (x y : X.orthogonalBilin Q.polarBilin) :
    polar (Q.orthogonalQuotientForm X hX) (Submodule.Quotient.mk x)
      (Submodule.Quotient.mk y) = polar Q (x : V) (y : V) := by
  rw [orthogonalQuotientForm, polar_lift_mk]
  simp only [polar, restrict_apply, Submodule.coe_add]

/-- For a totally isotropic `W` containing `X`, the preimage of its reduction is `W`. -/
theorem IsTotallyIsotropic.map_comap_symplecticNormalSubmodule_of_le
    {Q : QuadraticForm R V} {X W : Submodule R V} (hW : Q.IsTotallyIsotropic W) (hXW : X ≤ W) :
    ((Q.polarBilin.symplecticNormalSubmodule X W).comap
      (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ).map
        (X.orthogonalBilin Q.polarBilin).subtype = W :=
  LinearMap.map_comap_symplecticNormalSubmodule_of_le hXW
    (hW.le_orthogonal_polarBilin.trans (orthogonal_le hXW))

/-- Reduction preserves quadratic isotropy. -/
theorem IsTotallyIsotropic.symplecticNormalSubmodule {Q : QuadraticForm R V}
    {W X : Submodule R V} (hW : Q.IsTotallyIsotropic W) (hX : Q.IsTotallyIsotropic X) :
    (Q.orthogonalQuotientForm X hX).IsTotallyIsotropic
      (Q.polarBilin.symplecticNormalSubmodule X W) := by
  rw [LinearMap.symplecticNormalSubmodule_eq_map, ← isTotallyIsotropic_comp_iff,
    orthogonalQuotientForm_comp_mkQ]
  exact hW.restrict _

/-- A totally isotropic submodule of the orthogonal quotient pulls back to a totally isotropic
submodule of the original space. -/
theorem isTotallyIsotropic_map_comap_orthogonalQuotient {Q : QuadraticForm R V}
    {X : Submodule R V} {hX : Q.IsTotallyIsotropic X}
    {U : Submodule R (Q.polarBilin.SymplecticNormal X)}
    (hU : (Q.orthogonalQuotientForm X hX).IsTotallyIsotropic U) :
    Q.IsTotallyIsotropic ((U.comap (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ).map
      (X.orthogonalBilin Q.polarBilin).subtype) := by
  apply isTotallyIsotropic_restrict_iff.mp
  rw [← Q.orthogonalQuotientForm_comp_mkQ X hX]
  exact hU.comap _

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

/-- The polar form of the orthogonal quotient is the pairing descended to the symplectic
normal space. -/
theorem polarBilin_orthogonalQuotientForm (hX : Q.IsTotallyIsotropic X) :
    (Q.orthogonalQuotientForm X hX).polarBilin = Q.isRefl_polarBilin.symplecticNormalForm X := by
  apply LinearMap.ext₂
  intro u v
  obtain ⟨x, rfl⟩ := (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ_surjective u
  obtain ⟨y, rfl⟩ := (X.comap (X.orthogonalBilin Q.polarBilin).subtype).mkQ_surjective v
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, LinearMap.IsRefl.symplecticNormalForm_mk,
    polarBilin_apply_apply, polar_orthogonalQuotientForm_mk, polarBilin_apply_apply]

section Field

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} {X : Submodule K M}

/-- The polar form on the quotient by a finite-dimensional totally isotropic subspace is
nondegenerate exactly when that subspace contains the ambient polar kernel. -/
theorem nondegenerate_polarBilin_orthogonalQuotientForm_iff [FiniteDimensional K X]
    (hX : Q.IsTotallyIsotropic X) :
    (Q.orthogonalQuotientForm X hX).polarBilin.Nondegenerate ↔ Q.polarBilin.ker ≤ X := by
  constructor
  · intro h
    have hk := LinearMap.separatingLeft_iff_ker_eq_bot.mp h.1
    rw [orthogonalQuotientForm, ker_polarBilin_lift, ker_polarBilin_restrict_orthogonal,
      eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ] at hk
    have hD : Q.polarBilin.ker ≤ X.orthogonalBilin Q.polarBilin := by
      simpa only [Q.flip_polarBilin] using
        Submodule.ker_le_orthogonalBilin_flip (B := Q.polarBilin) X
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_comap_subtype] at hk
    exact (le_inf hD le_sup_right).trans hk
  · intro hker
    have hdouble := X.orthogonalBilin_flip_orthogonalBilin Q.polarBilin
    rw [Q.flip_polarBilin, sup_eq_left.mpr hker] at hdouble
    rw [Q.polarBilin_orthogonalQuotientForm, LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      Q.isRefl_polarBilin.isRefl_symplecticNormalForm, LinearMap.separatingLeft_iff_ker_eq_bot,
      LinearMap.ker_eq_bot]
    exact Q.isRefl_polarBilin.injective_symplecticNormalForm_of_orthogonalBilin_orthogonalBilin_eq
      hdouble

end Field

end QuadraticMap
