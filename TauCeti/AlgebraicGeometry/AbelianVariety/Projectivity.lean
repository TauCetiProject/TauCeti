/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineComplement
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineCoverProjectivity
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Translation
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.Topology.JacobsonSpace

/-!
# Projectivity from an affine Cartier complement on an abelian variety

Over an algebraically closed field, the intersections of opposite translates of any nonempty
affine open cover an abelian variety. If the ideal sheaf of its reduced boundary has trivial
cube, the translated sums supply affine Cartier complements of one line-bundle class. The
divisor line bundle of twice the original boundary is then ample.

## References

* J. S. Milne, *Abelian Varieties*, I §6, Theorem 6.4.
* D. Mumford, *Abelian Varieties*, §6, Application 1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj TopologicalSpace
open _root_.AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {k : Type u} [Field k] (A : AbelianVariety k)

/-- The reduced complement of a nonempty affine open in an abelian variety is an effective
Cartier divisor. -/
theorem isEffectiveCartier_vanishingIdeal_compl {U : A.toScheme.Opens} (hU : IsAffineOpen U)
    (hU₀ : (U : Set A.toScheme).Nonempty) :
    (vanishingIdeal ⟨(U : Set A.toScheme)ᶜ, U.isOpen.isClosed_compl⟩).IsEffectiveCartier := by
  have := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  refine A.toScheme.isEffectiveCartier_vanishingIdeal_compl_of_isAffineOpen hU
    (U.isOpen.dense hU₀) fun x _ ↦ ?_
  have := isRegularLocalRing_stalk_of_smooth A.toOver.hom x
  exact IsRegularLocalRing.uniqueFactorizationMonoid

variable [IsAlgClosed k]

private theorem iSup_preimage_mulRight_inf_preimage_mulRight_inv
    {U : A.toScheme.Opens} (hU : (U : Set A.toScheme).Nonempty) :
    (⨆ a : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver,
      ((mulRight a).hom.left ⁻¹ᵁ U) ⊓ ((mulRight a⁻¹).hom.left ⁻¹ᵁ U)) = ⊤ := by
  have : JacobsonSpace A.toScheme := LocallyOfFiniteType.jacobsonSpace A.toOver.hom
  apply top_unique
  apply Opens.le_of_forall_closedPoints
  intro x hx _
  let p := RationalPoint.pointOfClosedPoint x hx
  let f := (TauCeti.leftTranslation p).hom
  let g := ι[A.toOver] ≫ f
  have : IsIso f.left := (Over.forget (Spec (.of k))).map_isIso f
  have : IsIso g.left := (Over.forget (Spec (.of k))).map_isIso g
  have hne : ((f.left ⁻¹ᵁ U : A.toScheme.Opens) ⊓
      (g.left ⁻¹ᵁ U : A.toScheme.Opens) : Set A.toScheme).Nonempty := by
    exact nonempty_preirreducible_inter (f.left ⁻¹ᵁ U).isOpen (g.left ⁻¹ᵁ U).isOpen
      (hU.preimage f.left.surjective) (hU.preimage g.left.surjective)
  obtain ⟨a, ha, hamem⟩ := IsLocallyClosed.exists_rationalPoint_mem
    ((f.left ⁻¹ᵁ U) ⊓ (g.left ⁻¹ᵁ U)).isOpen.isLocallyClosed A.toOver.hom hne
  let q : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver := Over.homMk a ha
  have hp : p.left (IsLocalRing.closedPoint k) = x :=
    RationalPoint.pointOfClosedPoint_apply x hx _
  have hpoint (r : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver) :
      f.left (r.left (IsLocalRing.closedPoint k)) = (mulRight r).hom.left x := by
    rw [← hp]
    exact Over.Hom.leftTranslation_apply_point p r
  have hinv : g.left (q.left (IsLocalRing.closedPoint k)) =
      f.left ((q⁻¹).left (IsLocalRing.closedPoint k)) := by
    have hcomp : q ≫ g = q⁻¹ ≫ f := by
      dsimp only [g]
      rw [Hom.inv_def, Category.assoc]
    rw [← Over.Hom.point_comp_apply g q, hcomp, Over.Hom.point_comp_apply]
  apply Opens.mem_iSup.mpr
  refine ⟨q, ?_, ?_⟩
  · exact (mulRight q).hom.left.mem_preimage.mpr (hpoint q ▸ hamem.1)
  · exact (mulRight q⁻¹).hom.left.mem_preimage.mpr (hpoint q⁻¹ ▸ hinv ▸ hamem.2)

open LineBundleClass hiding mk in
private theorem isAmple_sq_and_isProjectiveOver_of_isAffineOpen_support_compl
    {I : A.toScheme.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hU : IsAffineOpen I.support.compl)
    (hc : cubeClass (G := A.toOver) (LineBundleClass.mk hI.toInvertibleSheaf) = 1) :
    let : A.toScheme.Over (Spec (.of k)) := OverClass.fromOver A.toOver
    ((LineBundleClass.mk hI.toInvertibleSheaf.dual) ^ 2).IsAmple ∧
      A.toScheme.IsProjectiveOver k := by
  let P := 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver
  let J (a : P) := I.comap (mulRight a).hom.left
  have (a : P) : IsIso (mulRight a).hom.left :=
    (Over.forget (Spec (.of k))).map_isIso (mulRight a).hom
  have := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  have hJ (a : P) : (J a).IsEffectiveCartier := hI.comap _
  have hD (a : P) : (J a * J a⁻¹).IsEffectiveCartier :=
    isEffectiveCartier_mul (hJ a) (hJ a⁻¹)
  have hL (a : P) : LineBundleClass.mk (hD a).toInvertibleSheaf.dual =
      LineBundleClass.mk (hI.toInvertibleSheaf.dual.tensorProduct hI.toInvertibleSheaf.dual) := by
    have hclass : LineBundleClass.mk (hD a).toInvertibleSheaf =
        LineBundleClass.mk hI.toInvertibleSheaf ^ 2 := by
      rw [mk_toInvertibleSheaf_mul (hJ a) (hJ a⁻¹),
        ← hI.pullback_mk_toInvertibleSheaf (hJ a),
        ← hI.pullback_mk_toInvertibleSheaf (hJ a⁻¹),
        pullback_mulRight_mul_pullback_mulRight_inv hc a]
    rw [← inv_mk, hclass, mk_tensorProduct, ← inv_mk, pow_two, _root_.mul_inv_rev]
  have hcompl (a : P) : (J a * J a⁻¹).support.compl =
      ((mulRight a).hom.left ⁻¹ᵁ I.support.compl) ⊓
      ((mulRight a⁻¹).hom.left ⁻¹ᵁ I.support.compl) := by
    rw [support_mul, ← compl_support_comap, ← compl_support_comap]
    exact (Closeds.complOrderIso A.toScheme).map_sup _ _
  have hA (a : P) : IsAffineOpen (J a * J a⁻¹).support.compl := by
    rw [hcompl]
    exact (hU.preimage _).inf (hU.preimage _)
  have hcover : (⨆ a, (J a * J a⁻¹).support.compl) = ⊤ := by
    have hU₀ : (I.support.compl : Set A.toScheme).Nonempty :=
      ⟨genericPoint A.toScheme, hI.genericPoint_notMem_support⟩
    simpa only [hcompl] using A.iSup_preimage_mulRight_inf_preimage_mulRight_inv hU₀
  let L := hI.toInvertibleSheaf.dual.tensorProduct hI.toInvertibleSheaf.dual
  let : A.toScheme.Over (Spec (.of k)) := OverClass.fromOver A.toOver
  have : IsProper (A.toScheme ↘ Spec (.of k)) := A.isProper
  constructor
  · simpa only [L, mk_tensorProduct, pow_two] using
      L.isAmple_of_isAffineOpen_support_compl (fun a ↦ J a * J a⁻¹) hD hL hA hcover
  · exact L.isProjectiveOver_of_isAffineOpen_support_compl
      (fun a ↦ J a * J a⁻¹) hD hL hA hcover

open LineBundleClass hiding mk in
/-- An affine Cartier complement on an abelian variety over an algebraically closed field
has ample divisor line bundle if its ideal sheaf has trivial cube. -/
theorem isAmple_of_isAffineOpen_support_compl_of_cubeClass_eq_one {I : A.toScheme.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hU : IsAffineOpen I.support.compl)
    (hc : cubeClass (G := A.toOver) (LineBundleClass.mk hI.toInvertibleSheaf) = 1) :
    (LineBundleClass.mk hI.toInvertibleSheaf.dual).IsAmple :=
  (isAmple_pow_iff (by decide : 0 < 2)).mp
    (A.isAmple_sq_and_isProjectiveOver_of_isAffineOpen_support_compl hI hU hc).1

open LineBundleClass hiding mk in
/-- Over an algebraically closed field, an abelian variety is projective if the ideal of the
reduced boundary of a nonempty affine open has trivial cube. -/
theorem isProjectiveOver_of_cubeClass_vanishingIdeal_compl_eq_one {U : A.toScheme.Opens}
    (hU : IsAffineOpen U) (hU₀ : (U : Set A.toScheme).Nonempty)
    (hc : cubeClass (G := A.toOver)
      (LineBundleClass.mk (A.isEffectiveCartier_vanishingIdeal_compl hU hU₀).toInvertibleSheaf) =
      1) :
    let : A.toScheme.Over (Spec (.of k)) := OverClass.fromOver A.toOver
    A.toScheme.IsProjectiveOver k := by
  let I : A.toScheme.IdealSheafData :=
    vanishingIdeal ⟨(U : Set A.toScheme)ᶜ, U.isOpen.isClosed_compl⟩
  have hI : I.IsEffectiveCartier := A.isEffectiveCartier_vanishingIdeal_compl hU hU₀
  have hcom : I.support.compl = U := by
    dsimp only [I]
    rw [support_vanishingIdeal]
    ext x
    simp
  exact (A.isAmple_sq_and_isProjectiveOver_of_isAffineOpen_support_compl hI
    (hcom.symm ▸ hU) hc).2

open LineBundleClass in
/-- The cube theorem for line-bundle classes on an abelian variety implies its projectivity
over an algebraically closed field. -/
theorem isProjectiveOver_of_forall_cubeClass_eq_one
    (hc : ∀ c : LineBundleClass A.toScheme, cubeClass (G := A.toOver) c = 1) :
    let : A.toScheme.Over (Spec (.of k)) := OverClass.fromOver A.toOver
    A.toScheme.IsProjectiveOver k := by
  obtain ⟨U, hU, h₀, -⟩ := exists_isAffineOpen_mem_and_subset
    (Opens.mem_top A.zeroPoint)
  exact A.isProjectiveOver_of_cubeClass_vanishingIdeal_compl_eq_one hU ⟨A.zeroPoint, h₀⟩ (hc _)

end TauCeti.AlgebraicGeometry.AbelianVariety
