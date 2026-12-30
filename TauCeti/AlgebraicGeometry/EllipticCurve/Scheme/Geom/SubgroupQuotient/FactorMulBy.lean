/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.EllipticCurve
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Pointed
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.OfIsogeny
import TauCeti.AlgebraicGeometry.IdealSheaf.FaithfullyFlat

/-!
# The complementary isogeny of a quotient and its kernel

Let `C` be a closed subgroup scheme of an elliptic curve `E` over `S`, killed by an integer `n`, and
let `π : E ⟶ E/C` be a quotient. Multiplication by `n` on `E` factors as `π` followed by a
homomorphism `E/C ⟶ E` (`EllipticCurveGeom.SubgroupQuotient.factorMulByHom`), with underlying
morphism `EllipticCurveGeom.SubgroupQuotient.factorMulBy`. This file studies its kernel
`kernelIdeal (Q.factorMulByHom h)`, a closed subgroup scheme of the elliptic curve `E/C`. The
inverse image of the kernel in `E` is `E[n]`, and the kernel is characterised by this property
(`EllipticCurveGeom.SubgroupQuotient.eq_kernelIdeal_factorMulByHom_iff`), so it is the subgroup
scheme `E[n]/C` of `E/C`. If `C` has constant rank `n`, then the homomorphism is the dual isogeny of
`π` (`EllipticCurveGeom.SubgroupQuotient.factorMulByHom_eq_factorisationDual`), and the kernel is
the one appearing in the definition of balanced level structures.

The kernel is flat and locally of finite presentation over `S`. For `n ≠ 0` it is finite locally
free over `S`, since the homomorphism `E/C ⟶ E` is finite locally free. Its formation commutes with
base change (`EllipticCurveGeom.SubgroupQuotient.comap_baseChangeHom_kernelIdeal_factorMulByHom`).

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient.factorMulByHom`: the homomorphism
  `E/C ⟶ E` through which `[n]` factors.

## Main results

* `EllipticCurveGeom.SubgroupQuotient.eq_kernelIdeal_factorMulByHom_iff`: a closed subscheme of
  `E/C` is the kernel of this homomorphism exactly when its inverse image in `E` is `E[n]`.
* `EllipticCurveGeom.SubgroupQuotient.factorMulByHom_eq_factorisationDual`: the homomorphism
  `E/C ⟶ E` is the dual isogeny of the projection when `C` has rank `n`.
* `EllipticCurveGeom.SubgroupQuotient.comap_baseChangeHom_kernelIdeal_factorMulByHom`: the kernel
  commutes with base change.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §2.6 (dual isogenies) and §3.3 (the exact sequence
  `0 ⟶ K ⟶ E[N] ⟶ K' ⟶ 0` of a balanced `Γ₁(N)`-structure).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData}
  (Q : E.SubgroupQuotient I) {n : ℤ}
  (h : I.subschemeι ≫ (E.mulBy n).left = I.subschemeι ≫ E.structureMap ≫ E.zero)

/-- The homomorphism `E/C ⟶ E` of elliptic curves through which multiplication by `n`, an integer
killing `C`, factors (`ellipticProjectionHom_comp_factorMulByHom`). Its kernel is `E[n]/C`
(`eq_kernelIdeal_factorMulByHom_iff`). -/
noncomputable def factorMulByHom : Q.toEllipticCurveGeom.toCommGrp ⟶ E.toCommGrp :=
  homOfMapsZero (Q.factorMulBy h) (Q.factorMulBy_structureMap h) (Q.zero_factorMulBy h)

/-- The morphism of schemes underlying `factorMulByHom` is `factorMulBy`. -/
@[simp]
theorem factorMulByHom_left : (Q.factorMulByHom h).hom.hom.hom.left = Q.factorMulBy h :=
  homOfMapsZero_hom_hom_hom_left _ _ _

/-- The projection `E ⟶ E/C` followed by `factorMulByHom` is multiplication by `n`. -/
@[reassoc (attr := simp)]
theorem ellipticProjectionHom_comp_factorMulByHom :
    Q.ellipticProjectionHom ≫ Q.factorMulByHom h = (n : End E.toCommGrp).asHom := by
  refine hom_ext_left _ ?_
  simp only [CommGrp.comp_hom, Grp.comp_hom_hom, Over.comp_left, ellipticProjectionHom_left,
    factorMulByHom_left, intCast_hom_hom_hom]
  exact Q.π_factorMulBy h

/-- **The homomorphism `E/C ⟶ E` is the dual isogeny** of the projection `E ⟶ E/C` when `C` has
constant rank `n = N`: it is the factorisation dual of the projection, an isogeny of degree `N`. -/
theorem factorMulByHom_eq_factorisationDual {N : ℕ}
    (hN : GroupScheme.IsogenyOfDegree Q.ellipticProjectionHom.hom N)
    (h : I.subschemeι ≫ (E.mulBy N).left = I.subschemeι ≫ E.structureMap ≫ E.zero) :
    Q.factorMulByHom h = GroupScheme.factorisationDual Q.ellipticProjectionHom hN :=
  GroupScheme.eq_factorisationDual _ _ _ (by simp)

/-! ### The kernel -/

/-- The inverse image in `E` of the kernel of `E/C ⟶ E` is `E[n]`. -/
@[simp]
theorem comap_π_kernelIdeal_factorMulByHom :
    (kernelIdeal (Q.factorMulByHom h)).comap Q.π = (E.torsionι n).left.ker := by
  rw [← kernelIdeal_intCast, ← Q.ellipticProjectionHom_comp_factorMulByHom h, kernelIdeal_comp,
    ellipticProjectionHom_left]

/-- **The kernel of `E/C ⟶ E` is `E[n]/C`**: it is the only closed subscheme of `E/C` whose inverse
image in `E` is `E[n]`. -/
theorem eq_kernelIdeal_factorMulByHom_iff {J : Q.toEllipticCurveGeom.carrier.IdealSheafData} :
    J = kernelIdeal (Q.factorMulByHom h) ↔ J.comap Q.π = (E.torsionι n).left.ker := by
  rw [← Q.comap_π_kernelIdeal_factorMulByHom h]
  exact (comap_inj_of_flat_of_surjective Q.π).symm

/-- On the quotient of `E` by a subgroup killed by `1`, the zero section generates the kernel of the
dual isogeny. -/
theorem multiplesDivisor_one_one_eq_kernelIdeal_factorMulByHom
    (h : I.subschemeι ≫ (E.mulBy (1 : ℕ)).left =
      I.subschemeι ≫ E.structureMap ≫ E.zero) :
    Q.toEllipticCurveGeom.multiplesDivisor 1 1 = kernelIdeal (Q.factorMulByHom h) := by
  rw [eq_kernelIdeal_factorMulByHom_iff, multiplesDivisor_one_left, pow_one]
  -- the inverse image in `E` of the zero section of the quotient is `V(I)`, which contains the zero
  -- section of `E` and is contained in `E[1]`
  have hπ : Q.zero.ker.comap Q.π = I := by
    have hk := Q.kernelIdeal_ellipticProjectionHom
    rw [kernelIdeal_def, ellipticProjectionHom_left] at hk
    -- the carrier and zero section of `Q.toEllipticCurveGeom` are those of `Q`, by definition
    exact hk
  refine hπ.trans (le_antisymm ?_ (ker_torsionι_le_of_subschemeι_comp_mulBy h))
  have hI : I ≤ E.zero.ker := by
    rw [← hπ, ← le_map_iff_comap_le, map_ker, Q.zero_π]
  simpa [ker_torsionι_left] using hI

/-- For `n ≠ 0`, the kernel of `E/C ⟶ E` is finite over the base. -/
instance isFinite_kernelIdeal_factorMulByHom [NeZero n] :
    IsFinite ((kernelIdeal (Q.factorMulByHom h)).subschemeι ≫
      Q.toEllipticCurveGeom.structureMap) := by
  have : IsFinite (Q.factorMulByHom h).hom.hom.hom.left := by
    rw [factorMulByHom_left]
    exact Q.isFinite_factorMulBy h
  infer_instance

/-- The kernel of `E/C ⟶ E` is flat over the base. For `n = 0` it is all of `E/C`. -/
instance flat_kernelIdeal_factorMulByHom :
    Flat ((kernelIdeal (Q.factorMulByHom h)).subschemeι ≫
      Q.toEllipticCurveGeom.structureMap) := by
  obtain rfl | hn := eq_or_ne n 0
  · have hz : Q.factorMulBy h = Q.structureMap ≫ E.zero := by
      apply (cancel_epi Q.π).mp
      rw [π_factorMulBy, π_structureMap_assoc, mulBy_zero_left]
    have hk : kernelIdeal (Q.factorMulByHom h) = ⊥ := by
      rw [kernelIdeal_def, factorMulByHom_left, hz]
      exact (le_ker_iff_comap_eq_bot _ _).mp (Scheme.Hom.le_ker_comp _ _)
    rw [hk]
    have : Smooth Q.toEllipticCurveGeom.structureMap := Q.smooth_structureMap
    infer_instance
  · have : NeZero n := ⟨hn⟩
    have : Flat (Q.factorMulByHom h).hom.hom.hom.left := by
      rw [factorMulByHom_left]
      exact Q.flat_factorMulBy h
    infer_instance

/-- **The kernel of `E/C ⟶ E` commutes with base change**: its inverse image under the morphism from
the quotient of a base change `E'` of `E` is the corresponding kernel for `E'`. -/
theorem comap_baseChangeHom_kernelIdeal_factorMulByHom {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
    (hg : IsPullback g E'.structureMap E.structureMap f) (h₀ : E'.zero ≫ g = f ≫ E.zero)
    {I' : E'.carrier.IdealSheafData} (hI : I' = I.comap g) (Q' : E'.SubgroupQuotient I')
    (h' : I'.subschemeι ≫ (E'.mulBy n).left = I'.subschemeι ≫ E'.structureMap ≫ E'.zero) :
    (kernelIdeal (Q.factorMulByHom h)).comap (Q.baseChangeHom hg h₀ hI Q') =
      kernelIdeal (Q'.factorMulByHom h') := by
  refine comap_kernelIdeal hg h₀ (Q.factorMulByHom h) (Q'.factorMulByHom h') ?_
  rw [factorMulByHom_left, factorMulByHom_left]
  exact (Q.baseChangeHom_factorMulBy hg h₀ hI Q' h h').symm

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
