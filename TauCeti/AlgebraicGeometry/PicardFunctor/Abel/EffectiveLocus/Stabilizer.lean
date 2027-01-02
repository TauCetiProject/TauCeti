/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Translation.Stabilizer
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.EffectiveLocus.Translate
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Curves.Nonspecial.EffectiveTwist
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.CanonicalSection
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.AlgebraicGeometry.Pullback.FieldValued
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# No translation preserves the locus of effective classes

Let `X` be a smooth proper geometrically connected curve of genus `g` over a field `k`, and let
`W_d - x ⊆ J` be a translate to degree zero of the locus of effective classes of degree `d < g`. If
translation by a geometric point `a` of `J` carries the geometric points of `W_d - x` into
`W_d - x`, then `a` is the unit point
(`TauCeti.AlgebraicGeometry.eq_one_of_forall_exists_comp_subschemeι_effectivePicardLocusTranslate`).
In terms of the Jacobian over an algebraically closed extension of `k`, the translation stabilizer
of `W_d - x` is trivial
(`TauCeti.AlgebraicGeometry.translationStabilizer_effectivePicardLocusTranslate_eq_bot`).

Let `L` be a line bundle of degree zero in the class of `a`. If `L` is not trivial, it has no
nonzero sections, and as `d < g` there is an effective divisor `D` of degree `d` such that `L(D)`
has no nonzero sections either. So the class of `D` lies on `W_d`, and its translate by `a` does
not.

## References

* J. S. Milne, *Abelian varieties* (2008), Part III, *Jacobian varieties*, Section 5 for the
  subvarieties `W^r` of the Jacobian and Section 6 for the theta divisor `W^{g-1}`.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry GroupScheme
open _root_.TauCeti.AlgebraicGeometry.Scheme.Modules
open _root_.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))] {d : ℕ}

open scoped PullbackFirstProjection FieldValuedPullback in
/-- Let `a` be a nontrivial class of degree zero on a geometric fibre of a curve of genus `g`, and
let `d < g`. There is a class `b` of degree `d` with a nonzero section such that `a * b` has no
nonzero section. -/
private theorem exists_nontrivial_and_not_nontrivial_sections {K : Type u} [Field K]
    [IsAlgClosed K] (g : Spec (.of K) ⟶ Spec (.of k)) (hd : d < X.genus k)
    {a : LineBundleClass (pullback g (X ↘ Spec (.of k)))}
    (hdeg : LineBundleClass.eulerDegree K a = 0) (ha : a ≠ 1) :
    ∃ N : InvertibleSheaf (pullback g (X ↘ Spec (.of k))), N.eulerDegree K = d ∧
      Nontrivial Γ(N.obj, ⊤) ∧
      ∀ M : InvertibleSheaf (pullback g (X ↘ Spec (.of k))),
        LineBundleClass.mk M = a * LineBundleClass.mk N → ¬ Nontrivial Γ(M.obj, ⊤) := by
  have H : IsPullback (pullback.snd g (X ↘ Spec (.of k)))
      (pullback g (X ↘ Spec (.of k)) ↘ Spec (.of K)) (X ↘ Spec (.of k)) g :=
    (IsPullback.of_hasPullback g (X ↘ Spec (.of k))).flip
  have : GeometricallyConnected (pullback g (X ↘ Spec (.of k)) ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) H inferInstance
  have := SmoothOfRelativeDimension.smooth 1 (pullback g (X ↘ Spec (.of k)) ↘ Spec (.of K))
  have : IsIntegral (pullback g (X ↘ Spec (.of k))) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback g (X ↘ Spec (.of k)) ↘ Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.eulerDegree_mk] at hdeg
  have hpos (M : InvertibleSheaf (pullback g (X ↘ Spec (.of k)))) :
      Nontrivial Γ(M.obj, ⊤) ↔ 0 < Module.finrank K (Cohomology M.obj 0) := by
    rw [finrank_cohomology_zero_pos_iff_of_isProper, nontrivial_iff_exists_ne 0]
  -- A nontrivial line bundle of degree zero has no nonzero section.
  have h₀ : Module.finrank K (Cohomology L.obj 0) = 0 := by
    by_contra h
    obtain ⟨s, hs⟩ := (finrank_cohomology_zero_pos_iff_of_isProper K L.obj).mp
      (Nat.pos_of_ne_zero h)
    exact ha ((L.eulerDegree_eq_zero_iff_of_ne_zero K s hs).mp hdeg)
  have hgenus : (pullback g (X ↘ Spec (.of k))).genus K = X.genus k := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective g
    let : Algebra k K := φ.hom.toAlgebra
    exact genus_eq_of_isPullback_of_smooth H
  obtain ⟨I, hI, hIdeg, hIL⟩ := L.exists_isEffectiveCartier_finrank_cohomology_zero_eq_zero
    h₀ d (by rw [hdeg, hgenus]; omega)
  refine ⟨hI.toInvertibleSheaf.dual, ?_, ?_, fun M hM ↦ ?_⟩
  · rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.inv_mk, hIdeg]
  · obtain ⟨s, hs⟩ := hI.exists_nonvanishingLocus_eq_support_compl _ rfl
    refine (nontrivial_iff_exists_ne 0).mpr ⟨s, fun h ↦ ?_⟩
    have hmem : genericPoint _ ∈ I.support.compl := hI.genericPoint_notMem_support
    rwa [← hs, h, Scheme.Modules.nonvanishingLocus_zero] at hmem
  · rw [hpos, hIL M (by rw [hM, LineBundleClass.inv_mk])]
    exact lt_irrefl 0

variable (x : 𝟙_ (Over (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) d)
  {J : Over (Spec (.of k))} (hPic : ((relativePicardDegreeZeroFppfSheaf (X ↘ Spec (.of k))).obj ⋙
    forget AddCommGrpCat).RepresentableBy J)

open scoped PullbackFirstProjection FieldValuedPullback in
/-- A nontrivial geometric point of a scheme representing the degree-zero Picard sheaf of a curve
is the class of a nontrivial line bundle of degree zero. -/
private theorem exists_class_of_ne_one [MonObj J]
    (hmul : ∀ {T : Over (Spec (.of k))} (φ ψ : T ⟶ J),
      hPic.homEquiv (φ * ψ) = hPic.homEquiv φ + hPic.homEquiv ψ)
    {K : Type u} [Field K] [IsAlgClosed K] {g : Spec (.of K) ⟶ Spec (.of k)}
    (a : Over.mk g ⟶ J) (ha : a ≠ 1) :
    ∃ c : LineBundleClass (pullback g (X ↘ Spec (.of k))),
      (relativePicardToFppfSheaf (X ↘ Spec (.of k))).app (op (Over.mk g))
          (relativePicardAddPresheafMk _ _ c) =
        (relativePicardDegreeZeroFppfSheafι (X ↘ Spec (.of k))).hom.app (op (Over.mk g))
          (hPic.homEquiv a) ∧
      LineBundleClass.eulerDegree K c = 0 ∧ c ≠ 1 := by
  let f := X ↘ Spec (.of k)
  let incl := (relativePicardDegreeZeroFppfSheafι f).hom.app (op (Over.mk g))
  have hincl : Function.Injective incl := by
    have : Mono (relativePicardDegreeZeroFppfSheafι f).hom :=
      (sheafToPresheaf _ _).map_mono (relativePicardDegreeZeroFppfSheafι f)
    exact (AddCommGrpCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp this _)
  obtain ⟨c, hc⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f g
    (incl (hPic.homEquiv a))
  have hc₁ : c ≠ 1 := by
    rintro rfl
    refine ha (hPic.homEquiv.injective (hincl ?_))
    rw [hPic.homEquiv_one_of_map_mul hmul, ← hc, relativePicardAddPresheafMk_one, map_zero]
    exact (map_zero incl.hom).symm
  have hdeg : LineBundleClass.eulerDegree K c = 0 := by
    refine (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
      f g c).mp ?_
    rw [hc, ← range_relativePicardDegreeZeroFppfSheafι f]
    exact ⟨hPic.homEquiv a, rfl⟩
  exact ⟨c, hc, hdeg, hc₁⟩

open scoped PullbackFirstProjection FieldValuedPullback in
/-- **No translation preserves the locus of effective classes.** Let `X` be a curve of genus `g`
over `k`, let `d < g`, and let `a` be a point of `J`, which represents the degree-zero Picard sheaf,
with values in an algebraically closed field `K`. If `a * b` lies on the translate `W_d - x` for
every `K`-point `b` of `W_d - x`, then `a` is the unit point. The hypothesis `hmul` says that the
multiplication of `J` is the sum of classes, as for the Jacobian. -/
theorem eq_one_of_forall_exists_comp_subschemeι_effectivePicardLocusTranslate [MonObj J]
    (hmul : ∀ {T : Over (Spec (.of k))} (φ ψ : T ⟶ J),
      hPic.homEquiv (φ * ψ) = hPic.homEquiv φ + hPic.homEquiv ψ)
    (hd : d < X.genus k) {K : Type u} [Field K] [IsAlgClosed K]
    {g : Spec (.of K) ⟶ Spec (.of k)} (a : Over.mk g ⟶ J)
    (h : ∀ b : Over.mk g ⟶ J,
      (∃ p : Spec (.of K) ⟶ (effectivePicardLocusTranslate x hPic).subscheme,
        p ≫ (effectivePicardLocusTranslate x hPic).subschemeι = b.left) →
      ∃ p : Spec (.of K) ⟶ (effectivePicardLocusTranslate x hPic).subscheme,
        p ≫ (effectivePicardLocusTranslate x hPic).subschemeι = (a * b).left) :
    a = 1 := by
  let f := X ↘ Spec (.of k)
  let incl := (relativePicardDegreeZeroFppfSheafι f).hom.app (op (Over.mk g))
  let cl (c : LineBundleClass (pullback g f)) :=
    (relativePicardToFppfSheaf f).app (op (Over.mk g)) (relativePicardAddPresheafMk f _ c)
  have hcl (c c' : LineBundleClass (pullback g f)) : cl (c * c') = cl c + cl c' :=
    (congrArg ((relativePicardToFppfSheaf f).app (op (Over.mk g))).hom
      (relativePicardAddPresheafMk_mul f (op (Over.mk g)) c c')).trans (AddMonoidHom.map_add _ _ _)
  by_contra ha
  obtain ⟨c, hc, hdeg, hc₁⟩ := exists_class_of_ne_one hPic hmul a ha
  obtain ⟨N, hNdeg, hN, hcN⟩ := exists_nontrivial_and_not_nontrivial_sections g hd hdeg hc₁
  -- The class of `N` is `b + x` for a point `b` of `W_d - x`.
  have hNmem : cl (LineBundleClass.mk N) ∈
      (relativePicardDegreeFppfSubfunctor f d).obj (op (Over.mk g)) :=
    (relativePicardToFppfSheaf_app_mem_relativePicardDegreeFppfSubfunctor_iff_eulerDegree_eq
      f g _).mpr ((LineBundleClass.eulerDegree_mk K N).trans hNdeg)
  let b : Over.mk g ⟶ J := (picardComponentRepresentableBy f d).homEquiv.symm ⟨_, hNmem⟩ ≫
    (picardComponentIsoOfSection x hPic).hom
  have hb := picardComponentRepresentableBy_homEquiv_comp_picardComponentIsoOfSection_inv_val
    x hPic b
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.apply_symm_apply] at hb
  obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective (c * LineBundleClass.mk N)
  refine hcN M hM ((exists_comp_subschemeι_effectivePicardLocusTranslate_eq_iff
    (x := x) (hPic := hPic) (a := a * b) ?_).mp (h b
      ((exists_comp_subschemeι_effectivePicardLocusTranslate_eq_iff hb).mpr hN)))
  -- The sections below are elements of values of the sheaves and of the same values under
  -- `forget AddCommGrpCat`. The ascriptions put them in the former, where addition is found.
  let α : (relativePicardDegreeZeroFppfSheaf f).obj.obj (op (Over.mk g)) := hPic.homEquiv a
  let β : (relativePicardDegreeZeroFppfSheaf f).obj.obj (op (Over.mk g)) := hPic.homEquiv b
  let ξ : (relativePicardFppfSheaf f).obj.obj (op (Over.mk g)) :=
    ((picardComponentRepresentableBy f d).homEquiv (toUnit (Over.mk g) ≫ x)).val
  have hc' : cl c = incl α := hc
  have hb' : cl (LineBundleClass.mk N) = incl β + ξ := hb
  have key : cl (LineBundleClass.mk M) = incl (α + β) + ξ := by
    rw [hM, hcl, hc', hb', map_add, add_assoc]
  rw [hmul]
  exact key

/-- **Translates of `W_d` have trivial stabilizer.** Let `X` be a curve of genus `g` over `k`, let
`d < g`, and let `K` be an algebraically closed extension of `k`. Only the unit point of the
Jacobian over `K` translates the locus `W_d - x` to itself. -/
theorem translationStabilizer_effectivePicardLocusTranslate_eq_bot (hd : d < X.genus k)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) d)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] :
    translationStabilizer (G := ((jacobian (X ↘ Spec (.of k))).baseChange K).toOver)
      ((effectivePicardLocusTranslate x (jacobianRepresentableBy (X ↘ Spec (.of k)))).comap
        ((jacobian (X ↘ Spec (.of k))).baseChangeπ K)).support = ⊥ := by
  let A := jacobian (X ↘ Spec (.of k))
  let I := effectivePicardLocusTranslate x (jacobianRepresentableBy (X ↘ Spec (.of k)))
  let e := A.baseChangePointMulEquiv K (𝟙_ (Over (Spec (.of K))))
  have hmem (y : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange K).toOver) :
      (∃ p : Spec (.of K) ⟶ I.subscheme, p ≫ I.subschemeι = (e y).left) ↔
        Over.pointValue y ∈ (I.comap (A.baseChangeπ K)).support := by
    have hy : (e y).left = y.left ≫ A.baseChangeπ K := Over.homMulEquivOfIsPullback_apply_left ..
    have hpt : (y.left ≫ A.baseChangeπ K) (IsLocalRing.closedPoint K) =
        A.baseChangeπ K (Over.pointValue y) := Scheme.Hom.comp_apply ..
    rw [hy, I.subschemeι.exists_comp_eq_iff_mem_range, I.range_subschemeι, hpt,
      Scheme.IdealSheafData.support_comap, ← SetLike.mem_coe, TopologicalSpace.Closeds.coe_preimage,
      Set.mem_preimage]
  refine (Subgroup.eq_bot_iff_forall _).mpr fun a ha ↦ ?_
  have ha' := (mem_translationStabilizer_iff_forall_pointValue
    (I.comap (A.baseChangeπ K)).support.isClosed).mp ha
  refine e.map_eq_one_iff.mp
    (eq_one_of_forall_exists_comp_subschemeι_effectivePicardLocusTranslate x _
      (jacobianRepresentableBy_homEquiv_mul _) hd (e a) fun b hb ↦ ?_)
  obtain ⟨y, rfl⟩ := e.surjective b
  rw [← map_mul]
  exact (hmem _).mpr ((ha' y).mpr ((hmem y).mp hb))

end

end TauCeti.AlgebraicGeometry
