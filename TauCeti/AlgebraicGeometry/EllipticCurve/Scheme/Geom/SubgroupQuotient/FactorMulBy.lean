/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.EllipticCurve
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Kernel
import TauCeti.AlgebraicGeometry.IdealSheaf.FaithfullyFlat

/-!
# The kernel of the complementary isogeny of a quotient

Let `C` be a closed subgroup scheme of an elliptic curve `E` over `S`, killed by an integer `n`, and
let `π : E ⟶ E/C` be a quotient. Multiplication by `n` on `E` factors as `π` followed by a
homomorphism `E/C ⟶ E` (`EllipticCurveGeom.SubgroupQuotient.factorMulBy`). This file studies the
kernel of this second homomorphism, as a closed subscheme of the elliptic curve `E/C`
(`EllipticCurveGeom.SubgroupQuotient.kerFactorMulBy`). Its inverse image in `E` is `E[n]`, and it is
characterised by this property (`EllipticCurveGeom.SubgroupQuotient.eq_kerFactorMulBy_iff`), so it
is the subgroup scheme `E[n]/C` of `E/C`. If `C` has constant rank `n`, then the second homomorphism
is the dual isogeny of `π`
(`EllipticCurveGeom.SubgroupQuotient.factorisationDual_ellipticProjectionHom_left`), and the kernel
is the one appearing in the definition of balanced level structures.

The kernel is a subgroup scheme of `E/C`, flat and locally of finite presentation over `S`. For
`n ≠ 0` it is finite locally free over `S`, since the homomorphism `E/C ⟶ E` is finite locally
free. Its formation commutes with base change
(`EllipticCurveGeom.SubgroupQuotient.comap_baseChangeHom_kerFactorMulBy`).

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient.kerFactorMulBy`: the ideal sheaf on
  `E/C` of the kernel of the homomorphism `E/C ⟶ E` through which `[n]` factors.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient.eq_kerFactorMulBy_iff`: a closed
  subscheme of `E/C` is this kernel exactly when its inverse image in `E` is `E[n]`.
* `EllipticCurveGeom.SubgroupQuotient.exists_grpObj_isMonHom_kerFactorMulBy`:
  the kernel is a subgroup scheme.
* `EllipticCurveGeom.SubgroupQuotient.factorisationDual_ellipticProjectionHom_left`: the
  homomorphism `E/C ⟶ E` is the dual isogeny of the projection when `C` has rank `n`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient.comap_baseChangeHom_kerFactorMulBy`:
  the kernel commutes with base change.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §2.6 (dual isogenies) and §3.3 (the exact sequence
  `0 ⟶ K ⟶ E[N] ⟶ K' ⟶ 0` of a balanced `Γ₁(N)`-structure).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData}
  (Q : E.SubgroupQuotient I) {n : ℤ}
  (h : I.subschemeι ≫ (E.mulBy n).left = I.subschemeι ≫ E.structureMap ≫ E.zero)

/-- The ideal sheaf on `E/C` of the kernel of the homomorphism `E/C ⟶ E` through which
multiplication by `n`, an integer killing `C`, factors: the inverse image of the zero section of
`E`. It cuts out `E[n]/C` (`eq_kerFactorMulBy_iff`). -/
noncomputable def kerFactorMulBy : Q.toEllipticCurveGeom.carrier.IdealSheafData :=
  E.zero.ker.comap (Q.factorMulBy h)

/-- The kernel is the inverse image of the zero section of `E`. -/
theorem kerFactorMulBy_def : Q.kerFactorMulBy h = E.zero.ker.comap (Q.factorMulBy h) :=
  (rfl)

/-- The inverse image in `E` of the kernel of `E/C ⟶ E` is `E[n]`. -/
@[simp]
theorem comap_π_kerFactorMulBy : (Q.kerFactorMulBy h).comap Q.π = (E.torsionι n).left.ker := by
  rw [kerFactorMulBy_def, ker_torsionι_left, ← Q.π_factorMulBy h]
  exact (comap_comp _ _ _).symm

/-- **The kernel of `E/C ⟶ E` is `E[n]/C`**: it is the only closed subscheme of `E/C` whose inverse
image in `E` is `E[n]`. -/
theorem eq_kerFactorMulBy_iff {J : Q.toEllipticCurveGeom.carrier.IdealSheafData} :
    J = Q.kerFactorMulBy h ↔ J.comap Q.π = (E.torsionι n).left.ker := by
  rw [← Q.comap_π_kerFactorMulBy h]
  exact (comap_inj_of_flat_of_surjective Q.π).symm

/-- On the quotient of `E` by a subgroup killed by `1`, the zero section generates the kernel of the
dual isogeny. -/
theorem multiplesDivisor_one_one_eq_kerFactorMulBy
    (h : I.subschemeι ≫ (E.mulBy (1 : ℕ)).left =
      I.subschemeι ≫ E.structureMap ≫ E.zero) :
    Q.toEllipticCurveGeom.multiplesDivisor 1 1 = Q.kerFactorMulBy h := by
  rw [eq_kerFactorMulBy_iff, multiplesDivisor_one_left, pow_one]
  -- the inverse image in `E` of the zero section of the quotient is `V(I)`, which contains the zero
  -- section of `E` and is contained in `E[1]`
  refine Q.comap_π_ker_zero.trans (le_antisymm ?_ (ker_torsionι_le_of_subschemeι_comp_mulBy h))
  have hI : I ≤ E.zero.ker := by
    rw [← Q.comap_π_ker_zero, ← le_map_iff_comap_le,
      map_ker, Q.zero_π]
  simpa [ker_torsionι_left] using hI

/-- The kernel of `E/C ⟶ E` is a subgroup scheme of `E/C`. -/
theorem exists_grpObj_isMonHom_kerFactorMulBy :
    ∃ _ : GrpObj (Over.mk ((Q.kerFactorMulBy h).subschemeι ≫ Q.toEllipticCurveGeom.structureMap)),
      IsMonHom (Over.homMk (Q.kerFactorMulBy h).subschemeι :
        Over.mk ((Q.kerFactorMulBy h).subschemeι ≫ Q.toEllipticCurveGeom.structureMap) ⟶
          Over.mk Q.toEllipticCurveGeom.structureMap) :=
  -- `kerFactorMulBy` is the kernel of the pointed morphism `Q.factorMulBy h`, by definition; `rw`
  -- cannot use `kerFactorMulBy_def`, because the types depend on the closed subscheme
  exists_grpObj_isMonHom_comap_ker_zero (E := Q.toEllipticCurveGeom)
    (Q.factorMulBy_structureMap h) (Q.zero_factorMulBy h)

/-- **The homomorphism `E/C ⟶ E` is the dual isogeny** of the projection `E ⟶ E/C` when `C` has
constant rank `n = N`: it is the factorisation dual of the projection, an isogeny of degree `N`. -/
theorem factorisationDual_ellipticProjectionHom_left {N : ℕ}
    (hN : GroupScheme.IsogenyOfDegree Q.ellipticProjectionHom.hom N)
    (h : I.subschemeι ≫ (E.mulBy N).left = I.subschemeι ≫ E.structureMap ≫ E.zero) :
    (GroupScheme.factorisationDual Q.ellipticProjectionHom hN).hom.hom.hom.left =
      Q.factorMulBy h := by
  -- both sides become multiplication by `N` after the projection
  apply (cancel_epi Q.π).mp
  have hd := congrArg (·.hom.hom.hom.left)
    (GroupScheme.comp_factorisationDual Q.ellipticProjectionHom hN)
  simp only [natCast_hom_hom_hom, CommGrp.comp_hom, Grp.comp_hom_hom, Over.comp_left,
    ellipticProjectionHom_left] at hd
  rw [π_factorMulBy]
  exact hd

/-! ### Finiteness and flatness -/

/-- The structure morphism of the kernel of `E/C ⟶ E` has every property of morphisms stable under
base change which `E/C ⟶ E` has. -/
private theorem kerFactorMulBy_structureMap_mem {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderBaseChange] (hW : W (Q.factorMulBy h)) :
    W ((Q.kerFactorMulBy h).subschemeι ≫ Q.toEllipticCurveGeom.structureMap) := by
  rw [kerFactorMulBy_def]
  exact comap_ker_zero_subschemeι_comp_structureMap_mem (E := Q.toEllipticCurveGeom)
    (Q.factorMulBy_structureMap h) hW

/-- For `n ≠ 0`, the kernel of `E/C ⟶ E` is finite over the base. -/
instance isFinite_kerFactorMulBy [NeZero n] :
    IsFinite ((Q.kerFactorMulBy h).subschemeι ≫ Q.toEllipticCurveGeom.structureMap) :=
  Q.kerFactorMulBy_structureMap_mem h (W := @IsFinite) inferInstance

/-- The kernel of `E/C ⟶ E` is flat over the base. For `n = 0` it is all of `E/C`. -/
instance flat_kerFactorMulBy :
    Flat ((Q.kerFactorMulBy h).subschemeι ≫ Q.toEllipticCurveGeom.structureMap) := by
  obtain rfl | hn := eq_or_ne n 0
  · have hz : Q.factorMulBy h = Q.structureMap ≫ E.zero := by
      apply (cancel_epi Q.π).mp
      rw [π_factorMulBy, π_structureMap_assoc, mulBy_zero_left]
    have hk : Q.kerFactorMulBy h = ⊥ := by
      rw [kerFactorMulBy_def, hz]
      exact (le_ker_iff_comap_eq_bot _ _).mp (Scheme.Hom.le_ker_comp _ _)
    rw [hk]
    have : Smooth Q.toEllipticCurveGeom.structureMap := Q.smooth_structureMap
    infer_instance
  · have : NeZero n := ⟨hn⟩
    exact Q.kerFactorMulBy_structureMap_mem h (W := @Flat) inferInstance

/-- The kernel of `E/C ⟶ E` is locally of finite presentation over the base. -/
instance locallyOfFinitePresentation_kerFactorMulBy :
    LocallyOfFinitePresentation
      ((Q.kerFactorMulBy h).subschemeι ≫ Q.toEllipticCurveGeom.structureMap) :=
  Q.kerFactorMulBy_structureMap_mem h (W := @LocallyOfFinitePresentation) inferInstance

/-! ### Base change -/

/-- **The kernel of `E/C ⟶ E` commutes with base change**: its inverse image under the morphism from
the quotient of a base change `E'` of `E` is the corresponding kernel for `E'`. -/
theorem comap_baseChangeHom_kerFactorMulBy {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
    (hg : IsPullback g E'.structureMap E.structureMap f) (h₀ : E'.zero ≫ g = f ≫ E.zero)
    {I' : E'.carrier.IdealSheafData} (hI : I' = I.comap g) (Q' : E'.SubgroupQuotient I')
    (h' : I'.subschemeι ≫ (E'.mulBy n).left = I'.subschemeι ≫ E'.structureMap ≫ E'.zero) :
    (Q.kerFactorMulBy h).comap (Q.baseChangeHom hg h₀ hI Q') = Q'.kerFactorMulBy h' := by
  rw [kerFactorMulBy_def, kerFactorMulBy_def]
  exact comap_comap_ker_zero_of_isPullback (E := Q.toEllipticCurveGeom)
    (E₁ := Q'.toEllipticCurveGeom) hg h₀ (Q.baseChangeHom_factorMulBy hg h₀ hI Q' h h')

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
