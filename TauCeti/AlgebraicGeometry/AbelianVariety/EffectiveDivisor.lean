/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.GroupScheme.Translation.Stabilizer
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.IntersectionNumber
import TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.AbelianVariety.TranslationStabilizer
import TauCeti.AlgebraicGeometry.Descent.Ample
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.CanonicalSection
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IntersectionNumber.Ample
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.FlatBaseChange
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.RationalPoint.Infinite

/-!
# Ample effective divisors on abelian varieties

Let `D` be an effective Cartier divisor on an abelian variety `A` over an algebraically closed
field `K`. Then `D` is ample if and only if only finitely many points `x` of `A(K)` satisfy
`x + D = D` as sets
(`TauCeti.AlgebraicGeometry.AbelianVariety.isAmple_iff_finite_translationStabilizer`). Over an
arbitrary field `k` the same holds with the stabilizer of the inverse image of `D` over an
algebraically closed extension of `k`
(`TauCeti.AlgebraicGeometry.AbelianVariety.isAmple_iff_finite_translationStabilizer_baseChange`).

For the main implication, the theorem of the square shows that `2D` is linearly equivalent to
`(D - a) + (D + a)` for each point `a`, and these divisors have no common point. So `2D` is globally
generated, over any field
(`TauCeti.AlgebraicGeometry.AbelianVariety.isGloballyGenerated_tensorProduct_dual`), and it is ample
as soon as `(D · C) > 0` for every integral closed curve `C` in `A`. Suppose `(D · C) ≤ 0`. The
degree of a line bundle on `C` does not change under translation, so every translate of `D` has
nonpositive degree on `C`, and therefore contains `C` or is disjoint from `C`. It follows that
`x - y` stabilizes `D` for all points `x` and `y` of `C`, and there are infinitely many of these.

Conversely, if infinitely many points stabilize `D`, then there is an abelian subvariety `B` of
positive dimension such that every translate of `B` through a point of `D` lies in `D`. A translate
of `B` through a point outside `D` is disjoint from `D`, so `𝒪(D)` is trivial on it and cannot be
ample.

## References

* D. Mumford, *Abelian Varieties*, §6, Application 1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory GrpObj
open _root_.AlgebraicGeometry Scheme.IdealSheafData
open scoped MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open GroupScheme

universe u

section IsAlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] (A : AbelianVariety K)
  {I : A.toScheme.IdealSheafData}

open LineBundleClass hiding mk in
/-- Over an algebraically closed field, twice an effective divisor is globally generated. -/
private theorem isGloballyGenerated_tensorProduct_dual_of_isAlgClosed (hI : I.IsEffectiveCartier) :
    (hI.toInvertibleSheaf.dual.tensorProduct hI.toInvertibleSheaf.dual).IsGloballyGenerated := by
  choose J hJ hclass hcompl using A.exists_isEffectiveCartier_mk_eq_sq hI
  have hL (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
      LineBundleClass.mk (hJ a).toInvertibleSheaf.dual =
        LineBundleClass.mk (hI.toInvertibleSheaf.dual.tensorProduct hI.toInvertibleSheaf.dual) := by
    rw [← inv_mk, hclass, mk_tensorProduct, ← inv_mk, pow_two, _root_.mul_inv_rev]
  have hU₀ : (I.support.compl : Set A.toScheme).Nonempty :=
    ⟨genericPoint A.toScheme, hI.genericPoint_notMem_support⟩
  refine InvertibleSheaf.isGloballyGenerated_iff.mpr fun x ↦ ?_
  have hx : x ∈ ⨆ a, (J a).support.compl := by
    simpa only [hcompl, A.iSup_preimage_mulRight_inf_preimage_mulRight_inv hU₀] using
      TopologicalSpace.Opens.mem_top x
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨s, hs⟩ := (hJ a).exists_nonvanishingLocus_eq_support_compl _ (hL a)
  exact ⟨s, hs ▸ ha⟩

/-- Let `C` be a proper integral curve over an algebraically closed field `K` in an abelian
variety `A`, and let `D` be an effective Cartier divisor on `A` with `(D · C) ≤ 0`. If `a` and `b`
are points of `C`, then `a * b⁻¹` lies in the translation stabilizer of `D`. -/
private theorem mul_inv_mem_translationStabilizer_of_intersectionNumber_nonpos
    (hI : I.IsEffectiveCartier) {C : Scheme.{u}} [IsIntegral C]
    [C.Over (Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
    [RelativeDimensionLE 1 (C ↘ Spec (.of K))] (i : Over.mk (C ↘ Spec (.of K)) ⟶ A.toOver)
    (hd : LineBundleClass.intersectionNumber (C := C) K i.left
      (LineBundleClass.mk hI.toInvertibleSheaf.dual) ≤ 0)
    (a b : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))) :
    (a ≫ i) * (b ≫ i)⁻¹ ∈ translationStabilizer (G := A.toOver) I.support := by
  have hconst (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
      Over.pointValue ((a ≫ i) * x) ∈ I.support ↔ Over.pointValue ((b ≫ i) * x) ∈ I.support := by
    let f : C ⟶ A.toScheme := i.left ≫ (mulRight x).hom.left
    -- The translate of `D` by `x` has nonpositive degree on `C`, so it contains or avoids `C`.
    obtain ⟨s, hs⟩ := hI.exists_nonvanishingLocus_eq_support_compl _ rfl
    have hdeg : ((InvertibleSheaf.pullback f).obj hI.toInvertibleSheaf.dual).eulerDegree K ≤ 0 := by
      rw [← LineBundleClass.intersectionNumber_mk, ← LineBundleClass.intersectionNumber_pullback,
        intersectionNumber_pullback_mulRight]
      exact hd
    have hmem (c : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))) :
        Over.pointValue ((c ≫ i) * x) ∈ I.support ↔
          Over.pointValue c ∉ f ⁻¹ᵁ hI.toInvertibleSheaf.dual.obj.nonvanishingLocus s := by
      have hcomp : (c ≫ i) * x = c ≫ i ≫ (mulRight x).hom := by
        rw [← Category.assoc, comp_mulRight_hom, toUnit_unit, Category.id_comp]
      rw [hcomp, Over.pointValue_comp, hs]
      exact not_not.symm
    rw [hmem, hmem]
    open InvertibleSheaf in
    rcases preimage_nonvanishingLocus_eq_bot_or_eq_top_of_eulerDegree_pullback_nonpos
      K f hI.toInvertibleSheaf.dual hdeg s with h | h
    · simp only [h, TopologicalSpace.Opens.mem_bot]
    · simp only [h, TopologicalSpace.Opens.mem_top]
  refine (mem_translationStabilizer_iff_forall_pointValue I.support.isClosed).mpr fun y ↦ ?_
  simpa only [_root_.mul_assoc, mul_inv_cancel_left, SetLike.mem_coe] using hconst ((b ≫ i)⁻¹ * y)

/-- **An effective divisor with finite stabilizer is ample.** Let `D` be an effective Cartier
divisor on an abelian variety over an algebraically closed field such that only finitely many
points translate the support of `D` to itself. Then `𝒪(D)` is ample. -/
private theorem isAmple_of_finite_translationStabilizer (hI : I.IsEffectiveCartier)
    (hfin : Finite (translationStabilizer (G := A.toOver) I.support)) :
    (LineBundleClass.mk hI.toInvertibleSheaf.dual).IsAmple := by
  let : A.toScheme.Over (Spec (.of K)) := OverClass.fromOver A.toOver
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have hsq : LineBundleClass.mk hI.toInvertibleSheaf.dual ^ 2 =
      LineBundleClass.mk (hI.toInvertibleSheaf.dual.tensorProduct hI.toInvertibleSheaf.dual) := by
    rw [LineBundleClass.mk_tensorProduct, pow_two]
  refine (LineBundleClass.isAmple_iff_intersectionNumber_pos_of_pow_eq_mk (k := K) two_pos hsq
    (A.isGloballyGenerated_tensorProduct_dual_of_isAlgClosed hI)).mpr fun C _ _ _ i _ hi hC ↦ ?_
  by_contra! hd
  have : RelativeDimensionLE 1 (C ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr hC.le
  let X : Over (Spec (.of K)) := Over.mk (C ↘ Spec (.of K))
  let j : X ⟶ A.toOver := Over.homMk i hi.symm
  have : IsProper X.hom := ‹IsProper (C ↘ Spec (.of K))›
  have : Mono j.left := inferInstanceAs (Mono i)
  have : Mono j := (Over.forget _).mono_of_mono_map this
  have : Infinite (𝟙_ (Over (Spec (.of K))) ⟶ X) :=
    Over.infinite_of_topologicalKrullDim_pos X (by
      rw [show topologicalKrullDim X.left = 1 from hC]
      exact zero_lt_one)
  let b : 𝟙_ (Over (Spec (.of K))) ⟶ X := Classical.arbitrary _
  -- The points `a * b⁻¹`, for `a` in `C(K)`, are infinitely many points of the stabilizer.
  exact (Infinite.of_injective (fun a ↦ (⟨(a ≫ j) * (b ≫ j)⁻¹,
    A.mul_inv_mem_translationStabilizer_of_intersectionNumber_nonpos hI j hd a b⟩ :
      translationStabilizer (G := A.toOver) I.support)) fun a a' h ↦ (cancel_mono j).mp
        (mul_right_cancel (congrArg Subtype.val h))).not_finite hfin

/-- **The translation stabilizer of an ample effective divisor is finite.** -/
private theorem finite_translationStabilizer_of_isAmple (hI : I.IsEffectiveCartier)
    (ha : (LineBundleClass.mk hI.toInvertibleSheaf.dual).IsAmple) :
    Finite (translationStabilizer (G := A.toOver) I.support) := by
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  obtain ⟨B, i, hi, hB, hsub⟩ :=
    exists_range_subset_of_infinite_translationStabilizer A I.support.isClosed hfin
  -- Translate `B` by a point `x` outside the divisor.
  obtain ⟨p, hp, hpI⟩ := I.support.compl.isOpen.isLocallyClosed.exists_rationalPoint_mem
    A.toOver.hom ⟨genericPoint A.toScheme, hI.genericPoint_notMem_support⟩
  let x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := Over.homMk p hp
  have : IsIso (mulRight x).hom.left := (Over.forget (Spec (.of K))).map_isIso (mulRight x).hom
  let f : B.toScheme ⟶ A.toScheme := Hom.toSchemeHom i ≫ (mulRight x).hom.left
  have hdisj : I.comap f = ⊤ := by
    rw [comap_eq_top_iff]
    refine top_unique fun z _ ↦ by_contra fun hz ↦ ?_
    -- Otherwise `b * x` lies in `D` for some point `b` of `B`, and then so does `x`.
    obtain ⟨b, hb, hbI⟩ := (I.support.isClosed.preimage f.continuous).isLocallyClosed
      |>.exists_rationalPoint_mem B.toOver.hom ⟨z, not_not.mp hz⟩
    let b' : 𝟙_ (Over (Spec (.of K))) ⟶ B.toOver := Over.homMk b hb
    let y : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver := (b' ≫ Hom.toOverHom i) * x
    have hy : Over.pointValue y ∈ I.support := by
      have : y = b' ≫ Hom.toOverHom i ≫ (mulRight x).hom := by
        rw [← Category.assoc, comp_mulRight_hom, toUnit_unit, Category.id_comp]
      rw [this, Over.pointValue_comp]
      exact hbI
    have hx : (b'⁻¹ ≫ Hom.toOverHom i) * y = x := by
      rw [GrpObj.inv_comp, inv_mul_cancel_left]
    refine hpI (hsub y hy ⟨Over.pointValue b'⁻¹, ?_⟩)
    have : Over.pointValue x = Over.pointValue (b'⁻¹ ≫ Hom.toOverHom i ≫ (mulRight y).hom) := by
      rw [← Category.assoc, comp_mulRight_hom, toUnit_unit, Category.id_comp, hx]
    exact (this.trans (Over.pointValue_comp _ _)).symm
  refine not_isAmple_one hB ?_
  have h := ha.pullback f
  rwa [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
    hI.pullback_mk_toInvertibleSheaf_eq_one hdisj, inv_one] at h

/-- **Ampleness criterion for effective divisors.** An effective Cartier divisor on an abelian
variety over an algebraically closed field is ample if and only if only finitely many points
translate its support to itself. -/
theorem isAmple_iff_finite_translationStabilizer (hI : I.IsEffectiveCartier) :
    (LineBundleClass.mk hI.toInvertibleSheaf.dual).IsAmple ↔
      Finite (translationStabilizer (G := A.toOver) I.support) :=
  ⟨A.finite_translationStabilizer_of_isAmple hI, A.isAmple_of_finite_translationStabilizer hI⟩

end IsAlgClosed

section Field

variable {k : Type u} [Field k] (A : AbelianVariety k) (K : Type u) [Field K] [Algebra k K]
  {I : A.toScheme.IdealSheafData}

/-- The divisor line bundle of the inverse image of an effective Cartier divisor under a field
extension is the pullback of the divisor line bundle. -/
private theorem pullback_baseChangeπ_mk_dual (hI : I.IsEffectiveCartier)
    (hI' : (I.comap (A.baseChangeπ K)).IsEffectiveCartier) :
    LineBundleClass.pullback (A.baseChangeπ K) (LineBundleClass.mk hI.toInvertibleSheaf.dual) =
      LineBundleClass.mk hI'.toInvertibleSheaf.dual := by
  rw [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
    hI.pullback_mk_toInvertibleSheaf hI', LineBundleClass.inv_mk]

private theorem flat_baseChangeπ : Flat (A.baseChangeπ K) :=
  MorphismProperty.of_isPullback (P := @Flat) (A.isPullback_baseChangeπ K).flip inferInstance

/-- **Twice an effective divisor is globally generated.** If `D` is an effective Cartier divisor on
an abelian variety over a field, then `𝒪(D) ⊗ 𝒪(D)` is globally generated. -/
theorem isGloballyGenerated_tensorProduct_dual (hI : I.IsEffectiveCartier) :
    (hI.toInvertibleSheaf.dual.tensorProduct hI.toInvertibleSheaf.dual).IsGloballyGenerated := by
  let K := AlgebraicClosure k
  let g := A.baseChangeπ K
  have H := A.isPullback_baseChangeπ K
  have := A.flat_baseChangeπ K
  have : Surjective g :=
    MorphismProperty.of_isPullback (P := @Surjective) H.flip inferInstance
  have hI' : (I.comap g).IsEffectiveCartier := hI.comap g
  have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have : QuasiSeparatedSpace A.toScheme := quasiSeparatedSpace_of_quasiSeparated A.toOver.hom
  let L := hI.toInvertibleSheaf.dual.tensorProduct hI.toInvertibleSheaf.dual
  -- The pullback of `𝒪(D) ⊗ 𝒪(D)` to the algebraic closure is globally generated.
  have hL : ((InvertibleSheaf.pullback g).obj L).IsGloballyGenerated := by
    rw [← LineBundleClass.isGloballyGenerated_mk_iff, ← LineBundleClass.pullback_mk,
      LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul,
      A.pullback_baseChangeπ_mk_dual K hI hI', ← LineBundleClass.mk_tensorProduct,
      LineBundleClass.isGloballyGenerated_mk_iff]
    exact (A.baseChange K).isGloballyGenerated_tensorProduct_dual_of_isAlgClosed hI'
  refine InvertibleSheaf.isGloballyGenerated_iff.mpr fun x ↦ ?_
  obtain ⟨y, rfl⟩ := g.surjective x
  obtain ⟨t, ht⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hL y
  obtain ⟨s, hs⟩ := InvertibleSheaf.exists_mem_nonvanishingLocus_pullbackSections H L t ht
  rw [g.nonvanishingLocus_pullbackSections] at hs
  exact ⟨s, hs⟩

/-- **Ampleness criterion for effective divisors over any field.** Let `D` be an effective Cartier
divisor on an abelian variety `A` over a field `k`, and let `K` be an algebraically closed
extension of `k`. Then `𝒪(D)` is ample if and only if only finitely many points of `A_K` translate
the support of `D_K` to itself. -/
theorem isAmple_iff_finite_translationStabilizer_baseChange [IsAlgClosed K]
    (hI : I.IsEffectiveCartier) :
    (LineBundleClass.mk hI.toInvertibleSheaf.dual).IsAmple ↔
      Finite (translationStabilizer (G := (A.baseChange K).toOver)
        (I.comap (A.baseChangeπ K)).support) := by
  have H := A.isPullback_baseChangeπ K
  have := A.flat_baseChangeπ K
  have : IsAffineHom (A.baseChangeπ K) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip (isAffineHom_of_isAffine _)
  have hI' : (I.comap (A.baseChangeπ K)).IsEffectiveCartier := hI.comap _
  rw [← (A.baseChange K).isAmple_iff_finite_translationStabilizer hI',
    ← A.pullback_baseChangeπ_mk_dual K hI hI']
  exact ⟨fun h ↦ h.pullback _, fun h ↦ .of_isPullback_of_faithfullyFlat H h⟩

end Field

end TauCeti.AlgebraicGeometry.AbelianVariety
