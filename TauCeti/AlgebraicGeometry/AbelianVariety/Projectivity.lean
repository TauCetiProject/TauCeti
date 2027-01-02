/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineCoverProjectivity
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Translation
import TauCeti.AlgebraicGeometry.Descent.Ample
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineComplement
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.Topology.JacobsonSpace

/-!
# Projectivity of abelian varieties

Every abelian variety over a field is projective. Over an algebraically closed field, the
intersections of opposite translates of any nonempty affine open cover an abelian variety. By the
theorem of the cube, the translated sums of its reduced boundary supply affine Cartier complements
of one line-bundle class, so the divisor line bundle of the boundary is ample.

Over an arbitrary field `k` there may be too few rational points to translate by, and the argument
is run after extending scalars to an algebraic closure `K` of `k`. The pullback of an effective
Cartier divisor with affine complement along the flat affine projection `A_K ⟶ A` is again an
effective Cartier divisor with affine complement, so its divisor line bundle is ample on `A_K`;
ampleness descends along the faithfully flat extension `k → K`
(`TauCeti.AlgebraicGeometry.AbelianVariety.isAmple_pullback_baseChangeπ_iff`). Hence the divisor
line bundle of an affine Cartier complement is ample on `A` itself
(`TauCeti.AlgebraicGeometry.AbelianVariety.isAmple_of_isAffineOpen_support_compl`). The reduced
complement of an affine open neighbourhood of the identity is such a divisor, because `A` is smooth,
separated and integral, so every abelian variety carries an ample line bundle
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isAmple`) and is projective
(`TauCeti.AlgebraicGeometry.AbelianVariety.isProjectiveOver`). Multiplying an ample class by its
pullback along `[-1]` gives a symmetric one
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isAmple_and_pullback_inv_eq`). No rational point
beyond the identity and no perfectness of `k` is used.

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

open LineBundleClass hiding mk in
/-- Let `D` be an effective Cartier divisor on an abelian variety over a field, with ideal sheaf
`I`, and let `a` be a rational point. There is an effective Cartier divisor linearly equivalent to
`2D` whose complement is the intersection of the preimages of the complement of `D` under
translation by `a` and by `a⁻¹`. -/
theorem exists_isEffectiveCartier_mk_dual_eq_mk_tensorProduct {I : A.toScheme.IdealSheafData}
    (hI : I.IsEffectiveCartier) (a : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver) :
    ∃ (J : A.toScheme.IdealSheafData) (hJ : J.IsEffectiveCartier),
      LineBundleClass.mk hJ.toInvertibleSheaf.dual =
        LineBundleClass.mk (hI.toInvertibleSheaf.dual.tensorProduct hI.toInvertibleSheaf.dual) ∧
      J.support.compl = ((mulRight a).hom.left ⁻¹ᵁ I.support.compl) ⊓
        ((mulRight a⁻¹).hom.left ⁻¹ᵁ I.support.compl) := by
  have (a : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver) : IsIso (mulRight a).hom.left :=
    (Over.forget (Spec (.of k))).map_isIso (mulRight a).hom
  have hJ (a : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver) :
      (I.comap (mulRight a).hom.left).IsEffectiveCartier := hI.comap _
  refine ⟨_, isEffectiveCartier_mul (hJ a) (hJ a⁻¹), ?_, ?_⟩
  · rw [← inv_mk, mk_tensorProduct, ← inv_mk, ← _root_.mul_inv_rev, ← pow_two,
      mk_toInvertibleSheaf_mul (hJ a) (hJ a⁻¹), ← hI.pullback_mk_toInvertibleSheaf (hJ a),
      ← hI.pullback_mk_toInvertibleSheaf (hJ a⁻¹),
      pullback_mulRight_mul_pullback_mulRight_inv (cubeClass_eq_one _) a]
  · rw [support_mul, ← compl_support_comap, ← compl_support_comap]
    exact (Closeds.complOrderIso A.toScheme).map_sup _ _

section IsAlgClosed

variable [IsAlgClosed k]

/-- Over an algebraically closed field, the intersections of the preimages of a nonempty open subset
of an abelian variety under translation by a point and by its inverse cover the abelian
variety. -/
theorem iSup_preimage_mulRight_inf_preimage_mulRight_inv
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
    rw [← Over.pointValue_comp q g, hcomp, Over.pointValue_comp]
  apply Opens.mem_iSup.mpr
  refine ⟨q, ?_, ?_⟩
  · exact (mulRight q).hom.left.mem_preimage.mpr (hpoint q ▸ hamem.1)
  · exact (mulRight q⁻¹).hom.left.mem_preimage.mpr (hpoint q⁻¹ ▸ hinv ▸ hamem.2)

/-- **The divisors `(D - a) + (D + a)`, for all rational points `a`, have no common point.** Let
`D` be an effective Cartier divisor on an abelian variety over an algebraically closed field. There
is a family of effective Cartier divisors linearly equivalent to `2D`, indexed by the rational
points, whose complements cover the abelian variety. The complement of the divisor at `a` is the
intersection of the preimages of the complement of `D` under translation by `a` and by `a⁻¹`. -/
theorem exists_isEffectiveCartier_iSup_compl_support_eq_top {I : A.toScheme.IdealSheafData}
    (hI : I.IsEffectiveCartier) :
    ∃ (J : (𝟙_ (Over (Spec (.of k))) ⟶ A.toOver) → A.toScheme.IdealSheafData)
      (hJ : ∀ a, (J a).IsEffectiveCartier),
      (∀ a, LineBundleClass.mk (hJ a).toInvertibleSheaf.dual =
        LineBundleClass.mk (hI.toInvertibleSheaf.dual.tensorProduct hI.toInvertibleSheaf.dual)) ∧
      (∀ a, (J a).support.compl = ((mulRight a).hom.left ⁻¹ᵁ I.support.compl) ⊓
        ((mulRight a⁻¹).hom.left ⁻¹ᵁ I.support.compl)) ∧
      ⨆ a, (J a).support.compl = ⊤ := by
  choose J hJ hL hcompl using A.exists_isEffectiveCartier_mk_dual_eq_mk_tensorProduct hI
  refine ⟨J, hJ, hL, hcompl, ?_⟩
  simpa only [hcompl] using A.iSup_preimage_mulRight_inf_preimage_mulRight_inv
    ⟨genericPoint A.toScheme, hI.genericPoint_notMem_support⟩

open LineBundleClass hiding mk in
private theorem isAmple_sq_of_isAffineOpen_support_compl {I : A.toScheme.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hU : IsAffineOpen I.support.compl) :
    ((LineBundleClass.mk hI.toInvertibleSheaf.dual) ^ 2).IsAmple := by
  have (a : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver) : IsIso (mulRight a).hom.left :=
    (Over.forget (Spec (.of k))).map_isIso (mulRight a).hom
  have := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  obtain ⟨J, hJ, hL, hcompl, hcover⟩ := A.exists_isEffectiveCartier_iSup_compl_support_eq_top hI
  have hA (a : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver) : IsAffineOpen (J a).support.compl := by
    rw [hcompl]
    exact (hU.preimage _).inf (hU.preimage _)
  have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  simpa only [mk_tensorProduct, pow_two] using
    (hI.toInvertibleSheaf.dual.tensorProduct
      hI.toInvertibleSheaf.dual).isAmple_of_isAffineOpen_support_compl J hJ hL hA hcover

open LineBundleClass hiding mk in
/-- Over an algebraically closed field, an affine Cartier complement on an abelian variety has
ample divisor line bundle. -/
private theorem isAmple_of_isAffineOpen_support_compl_of_isAlgClosed
    {I : A.toScheme.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hU : IsAffineOpen I.support.compl) :
    (LineBundleClass.mk hI.toInvertibleSheaf.dual).IsAmple :=
  (isAmple_pow_iff (by decide : 0 < 2)).mp
    (A.isAmple_sq_of_isAffineOpen_support_compl hI hU)

end IsAlgClosed

/-- **Ampleness on an abelian variety can be checked after extending the base field**: the pullback
of a line-bundle class to `A_K` is ample exactly when the class is. -/
@[simp]
theorem isAmple_pullback_baseChangeπ_iff (K : Type u) [Field K] [Algebra k K]
    {c : LineBundleClass A.toScheme} :
    (LineBundleClass.pullback (A.baseChangeπ K) c).IsAmple ↔ c.IsAmple :=
  (A.isPullback_baseChangeπ K).isAmple_pullback_iff_of_faithfullyFlat

open LineBundleClass hiding mk in
/-- **An affine Cartier complement on an abelian variety has ample divisor line bundle.** If an
effective Cartier divisor on an abelian variety over any field has affine complement, then its
divisor line bundle is ample. -/
theorem isAmple_of_isAffineOpen_support_compl {I : A.toScheme.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hU : IsAffineOpen I.support.compl) :
    (LineBundleClass.mk hI.toInvertibleSheaf.dual).IsAmple := by
  let K := AlgebraicClosure k
  let g := A.baseChangeπ K
  have hI' : (I.comap g).IsEffectiveCartier := hI.comap g
  have hU' : IsAffineOpen (I.comap g).support.compl := by
    rw [compl_support_comap]
    exact hU.preimage g
  rw [← A.isAmple_pullback_baseChangeπ_iff K, hI.pullback_mk_toInvertibleSheaf_dual hI']
  exact (A.baseChange K).isAmple_of_isAffineOpen_support_compl_of_isAlgClosed hI' hU'

/-- **Every abelian variety carries an ample line bundle**, over any field. -/
theorem exists_isAmple : ∃ c : LineBundleClass A.toScheme, c.IsAmple := by
  obtain ⟨U, hU, h₀, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top A.zeroPoint)
  have hcom : (vanishingIdeal U.compl).support.compl = U := support_compl_vanishingIdeal_compl U
  exact ⟨_, A.isAmple_of_isAffineOpen_support_compl
    (A.toOver.hom.isEffectiveCartier_vanishingIdeal_compl_of_isAffineOpen hU ⟨A.zeroPoint, h₀⟩)
    (hcom.symm ▸ hU)⟩

/-- **Every abelian variety carries a symmetric ample line bundle**, over any field: there is an
ample class `c` with `[-1]^* c = c`. -/
theorem exists_isAmple_and_pullback_inv_eq :
    ∃ c : LineBundleClass A.toScheme, c.IsAmple ∧
      LineBundleClass.pullback ι[A.toOver].left c = c := by
  obtain ⟨c, hc⟩ := A.exists_isAmple
  exact ⟨_, hc.mul_pullback hc, LineBundleClass.pullback_inv_left_mul_pullback_inv_left c⟩

/-- **Every abelian variety is projective**, over any field. -/
theorem isProjectiveOver :
    let : A.toScheme.Over (Spec (.of k)) := OverClass.fromOver A.toOver
    A.toScheme.IsProjectiveOver k := by
  let : A.toScheme.Over (Spec (.of k)) := OverClass.fromOver A.toOver
  have : IsProper (A.toScheme ↘ Spec (.of k)) := A.isProper
  obtain ⟨c, hc⟩ := A.exists_isAmple
  exact Scheme.IsProjectiveOver.of_isAmple k hc

end TauCeti.AlgebraicGeometry.AbelianVariety
