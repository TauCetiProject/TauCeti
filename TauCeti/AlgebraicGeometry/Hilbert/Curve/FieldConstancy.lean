/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Ordered.SymmetricPower
public import TauCeti.AlgebraicGeometry.Hilbert.BaseChange
public import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
public import TauCeti.AlgebraicGeometry.Hilbert.SectionPencil
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fppf
public import TauCeti.AlgebraicGeometry.Pullback.FieldValued
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Constancy on complete linear systems

An abelian-variety-valued morphism from the Hilbert scheme of a smooth proper
geometrically integral curve is constant on complete linear systems. Independent sections
lie on a pencil, while proportional nonzero sections give the same divisor.

Over arbitrary field extensions this gives constancy on the field-valued fibres of the
normalized Abel–Jacobi morphism. In particular, the sum of the values of a map from the curve
to an abelian variety descends uniquely from ordered tuples to effective divisors and is
constant on these fibres.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

variable [hP : IsProper (X ↘ Spec (.of k))]
  [hS : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [hG : GeometricallyIntegral (X ↘ Spec (.of k))]

include hP hS hG

/-- The two zero schemes of independent sections give the same value under a morphism
from the Hilbert scheme to an abelian variety. -/
theorem homEquiv_comp_eq_of_independent_sections (L : InvertibleSheaf X)
    {H : Over (Spec (.of k))}
    (e : (hilbertFunctor f (L.eulerDegree k).toNat).RepresentableBy H)
    (A : AbelianVariety k) (a : H ⟶ A.toOver)
    (s : Fin 2 → Γ(L.obj, ⊤)) (hs : LinearIndependent k s)
    (x y : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (hx : (e.homEquiv x).val = (L.zeroIdealSheaf (s 0)).comap (pullback.snd (𝟙 _) f))
    (hy : (e.homEquiv y).val = (L.zeroIdealSheaf (s 1)).comap (pullback.snd (𝟙 _) f)) :
    x ≫ a = y ≫ a := by
  let P := L.pencilHilbertPoint s hs
  have h₀ : (hilbertFunctor f (L.eulerDegree k).toNat).map
      (projectiveLine.chartOrigin k 0).op P = e.homEquiv x := by
    apply Subtype.ext
    rw [L.pencilHilbertPoint_map_chartOrigin_val, hx]
  have h₁ : (hilbertFunctor f (L.eulerDegree k).toNat).map
      (projectiveLine.chartOrigin k 1).op P = e.homEquiv y := by
    apply Subtype.ext
    rw [L.pencilHilbertPoint_map_chartOrigin_val, hy]
  simpa only [h₀, h₁, Equiv.symm_apply_apply] using
    projectiveLine.homEquiv_symm_map_comp_eq e A a P
      (projectiveLine.chartOrigin k 0) (projectiveLine.chartOrigin k 1)

/-- The zero schemes of any two nonzero sections of a line bundle give the same value under
a morphism from the Hilbert scheme to an abelian variety. The field may be finite, and the
space of global sections may have dimension one. -/
theorem homEquiv_comp_eq_of_sections (L : InvertibleSheaf X)
    {H : Over (Spec (.of k))}
    (e : (hilbertFunctor f (L.eulerDegree k).toNat).RepresentableBy H)
    (A : AbelianVariety k) (a : H ⟶ A.toOver)
    {s t : Γ(L.obj, ⊤)} (hs : s ≠ 0) (ht : t ≠ 0)
    (x y : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (hx : (e.homEquiv x).val = (L.zeroIdealSheaf s).comap (pullback.snd (𝟙 _) f))
    (hy : (e.homEquiv y).val = (L.zeroIdealSheaf t).comap (pullback.snd (𝟙 _) f)) :
    x ≫ a = y ≫ a := by
  by_cases h : LinearIndependent k ![s, t]
  · exact homEquiv_comp_eq_of_independent_sections L e A a ![s, t] h x y hx hy
  rw [LinearIndependent.pair_iff' hs, not_forall] at h
  obtain ⟨c, hc⟩ := h
  have hct : c • s = t := not_ne_iff.mp hc
  have hc₀ : c ≠ 0 := by
    intro hc₀
    exact ht (by rw [← hct, hc₀, zero_smul])
  let v : Γ(X, ⊤)ˣ := Units.map (baseRingToGlobalSections k X).toMonoidHom (Units.mk0 c hc₀)
  have hv : L.zeroIdealSheaf t = L.zeroIdealSheaf s := by
    rw [← hct, base_smul_globalSections]
    exact L.zeroIdealSheaf_units_smul v s
  have hxy : x = y := e.homEquiv.injective (Subtype.ext (by rw [hx, hy, hv]))
  rw [hxy]

section FieldExtension

variable {K : Type u} [Field K] [Algebra k K]

local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "Y" => pullback g f
local notation "p" => pullback.fst g f

open scoped FieldValuedPullback

local instance : GeometricallyIntegral (Y ↘ Spec (.of K)) :=
  inferInstanceAs (GeometricallyIntegral p)

local instance : IsIntegral Y := GeometricallyIntegral.isIntegral_pullback f g

omit hG in
/-- A field-valued Hilbert point determines an effective Cartier ideal on the extended curve. -/
theorem hilbertFunctor_field_isEffectiveCartier (d : ℕ)
    (D : (hilbertFunctor f d).obj (op (Over.mk g))) : D.val.IsEffectiveCartier := by
  let E := (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d).hom.app _ D
  have h :=
    ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp E.val.property).isEffectiveCartier
  rw [hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor_hom_app_val f d D] at h
  exact h

omit hP hS hG in
private theorem hilbertBaseChange_homEquiv_unit_val (d : ℕ)
    {H : Over (Spec (.of k))} (e : (hilbertFunctor f d).RepresentableBy H)
    (x : Over.mk g ⟶ H) :
    ((e.hilbertBaseChange g).homEquiv
      ((Over.mapPullbackAdj g).homEquiv (𝟙_ (Over (Spec (.of K)))) H
        (Over.homMk x.left (by simp [Over.w x])))).val =
      (e.homEquiv x).val.comap (pullback.snd (𝟙 _) p) := by
  let T := 𝟙_ (Over (Spec (.of K)))
  let i : (Over.map g).obj T ⟶ Over.mk g := Over.homMk (𝟙 _) (by simp [T])
  rw [e.hilbertBaseChange_homEquiv_val, Equiv.symm_apply_apply]
  have h : (Over.homMk x.left (by simp [T, Over.w x]) : (Over.map g).obj T ⟶ H) =
      i ≫ x := by ext; simp [i]
  rw [h, e.homEquiv_comp, hilbertFunctor_map_val, ← Scheme.IdealSheafData.comap_comp]
  congr 1
  apply pullback.hom_ext
  · simp [i, T, ← pullback.condition]
  · simp [i, T]

/-- Linearly equivalent effective divisors on a field extension of a smooth proper
geometrically integral curve have the same image under any abelian-valued morphism
from its Hilbert scheme. This holds in every degree. -/
theorem comp_eq_of_idealClass_eq (d : ℕ)
    {H : Over (Spec (.of k))} (e : (hilbertFunctor f d).RepresentableBy H)
    (A : AbelianVariety k) (a : H ⟶ A.toOver)
    (x y : Over.mk g ⟶ H)
    (h : LineBundleClass.mk
        (hilbertFunctor_field_isEffectiveCartier d (e.homEquiv x)).toInvertibleSheaf =
      LineBundleClass.mk
        (hilbertFunctor_field_isEffectiveCartier d (e.homEquiv y)).toInvertibleSheaf) :
    x ≫ a = y ≫ a := by
  let I : Scheme.IdealSheafData Y := (e.homEquiv x).val
  let J : Scheme.IdealSheafData Y := (e.homEquiv y).val
  let hI : I.IsEffectiveCartier := hilbertFunctor_field_isEffectiveCartier d (e.homEquiv x)
  let hJ : J.IsEffectiveCartier := hilbertFunctor_field_isEffectiveCartier d (e.homEquiv y)
  let L := InvertibleSheaf.dual hI.toInvertibleSheaf
  have hL : LineBundleClass.mk L = (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ :=
    (LineBundleClass.inv_mk _).symm
  obtain ⟨s, hs, hsi⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff I).mpr
    ⟨hI, by rw [hL, inv_inv]⟩
  obtain ⟨t, ht, htj⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff J).mpr
    ⟨hJ, by rw [hL, inv_inv]; exact h.symm⟩
  have hdeg : L.eulerDegree K = (d : ℤ) := by
    rw [← LineBundleClass.eulerDegree_mk, hL,
      hI.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth K I (IsLocalRing.closedPoint _)]
    exact_mod_cast ((mem_hilbertSubfunctor_obj_iff f d).mp (e.homEquiv x).property).finrank
      (IsLocalRing.closedPoint (CommRingCat.of K))
  let T := 𝟙_ (Over (Spec (.of K)))
  let i : (Over.map g).obj T ⟶ Over.mk g := Over.homMk (𝟙 _) (by simp [T])
  let F := Over.pullback g
  let x' := (Over.mapPullbackAdj g).homEquiv T H (i ≫ x)
  let y' := (Over.mapPullbackAdj g).homEquiv T H (i ≫ y)
  have hx' : ((e.hilbertBaseChange g).homEquiv x').val =
      (L.zeroIdealSheaf s).comap (pullback.snd (𝟙 _) p) := by
    rw [hsi]
    apply hilbertBaseChange_homEquiv_unit_val
  have hy' : ((e.hilbertBaseChange g).homEquiv y').val =
      (L.zeroIdealSheaf t).comap (pullback.snd (𝟙 _) p) := by
    rw [htj]
    apply hilbertBaseChange_homEquiv_unit_val
  let a' : F.obj H ⟶ (A.baseChange K).toOver :=
    F.map a ≫ eqToHom (A.baseChange_toOver K).symm
  have h' : x' ≫ a' = y' ≫ a' := by
    have hd : (L.eulerDegree K).toNat = d := by rw [hdeg, Int.toNat_natCast]
    -- Transport only the degree index of the Hilbert representation.
    have haux (n : ℕ) (en : (hilbertFunctor p n).RepresentableBy (F.obj H))
        (hn : n = (L.eulerDegree K).toNat)
        (hx : (en.homEquiv x').val = (L.zeroIdealSheaf s).comap (pullback.snd (𝟙 _) p))
        (hy : (en.homEquiv y').val = (L.zeroIdealSheaf t).comap (pullback.snd (𝟙 _) p)) :
        x' ≫ a' = y' ≫ a' := by
      subst n
      exact homEquiv_comp_eq_of_sections L en (A.baseChange K) a' hs ht x' y' hx hy
    exact haux d (e.hilbertBaseChange g) hd.symm hx' hy'
  have ha : x' ≫ F.map a = y' ≫ F.map a :=
    (cancel_mono (eqToHom (A.baseChange_toOver K).symm)).mp
      (by simpa only [a', ← Category.assoc] using h')
  have hb := congrArg (((Over.mapPullbackAdj g).homEquiv T A.toOver).symm) ha
  rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_right_symm,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hb
  apply Over.OverMorphism.ext
  simpa [i] using congrArg Over.Hom.left hb

end FieldExtension

section AbelJacobi

variable {H : Over (Spec (.of k))} {d : ℕ}
  (e : (hilbertFunctor (X ↘ Spec (.of k)) d).RepresentableBy H)
  {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)

/-- At a field-valued point, two degree-`d` Cartier divisors with equal normalized Picard
fppf classes have isomorphic invertible ideal sheaves. -/
theorem idealClass_eq_of_abelJacobiMapOfDegreeToPicZeroFppf_eq
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ Spec (.of k))
    (D E : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op (Over.mk g)))
    (h : (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op (Over.mk g)) (ULift.up D) =
      (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op (Over.mk g)) (ULift.up E)) :
    LineBundleClass.mk ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
      D.val.property).isEffectiveCartier.toInvertibleSheaf =
    LineBundleClass.mk ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp
      E.val.property).isEffectiveCartier.toInvertibleSheaf := by
  let T := op (Over.mk g)
  let c (F : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
      (relativePicardDegreeZeroFunctor f).obj T :=
    (relativePicardDegreeZeroSubfunctorIsoFunctor f).hom.app T
      ((abelJacobiMapOfDegreeToPicZero f hx₀ d).app T (ULift.up F))
  let v := relativePicardDegreeZeroAddPresheafAddEquiv f T
  have hv : (relativePicardDegreeZeroToFppfSheaf f).app T (v (Additive.ofMul (c D))) =
      (relativePicardDegreeZeroToFppfSheaf f).app T (v (Additive.ofMul (c E))) := by
    rw [← relativePicardDegreeZeroToFppfSheafAddHom_apply,
      ← relativePicardDegreeZeroToFppfSheafAddHom_apply]
    have hD := relativePicardDegreeZeroToFppfSheafAddHom_abelJacobiMapOfDegreeToPicZero f hx₀ d D
    have hE := relativePicardDegreeZeroToFppfSheafAddHom_abelJacobiMapOfDegreeToPicZero f hx₀ d E
    exact hD.trans (h.trans hE.symm)
  have hi := congrArg ((relativePicardDegreeZeroFppfSheafι f).hom.app T) hv
  rw [relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf,
    relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf] at hi
  have : IsIntegral (pullback g f) := GeometricallyIntegral.isIntegral_pullback f g
  have hi' := relativePicardToFppfSheaf_app_injective f g hi
  have : Subsingleton (LineBundleClass T.unop.left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of K))))
  let q := relativePicardPresheafObjMulEquiv f T
  let b (F : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :=
    q ((relativePicardDegreeZeroFunctorι f).app T (c F))
  have hb (F : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj T) :
      (relativePicardDegreeZeroAddPresheafι f).app T (v (Additive.ofMul (c F))) =
        relativePicardAddPresheafMk f T (b F) :=
    relativePicardDegreeZeroAddPresheafι_app_addEquiv_ofMul f _ _ (by
      rw [← relativePicardPresheafObjMulEquiv_symm_apply]
      exact (q.symm_apply_apply _).symm)
  rw [hb D, hb E, relativePicardAddPresheafMk_eq_iff] at hi'
  have he : (relativePicardDegreeZeroFunctorι f).app T (c D) =
      (relativePicardDegreeZeroFunctorι f).app T (c E) := by
    rw [← relativePicardPresheafObjMulEquiv_symm_apply,
      ← relativePicardPresheafObjMulEquiv_symm_apply] at hi'
    -- Use the same named equivalence for both directions before cancelling it.
    change q.symm (q _) = q.symm (q _) at hi'
    simpa only [MulEquiv.symm_apply_apply] using hi'
  simp only [c, relativePicardDegreeZeroFunctorι_app_abelJacobiMapOfDegreeToPicZero] at he
  have ha := (abelJacobiMapOfDegree_app_apply f hx₀ d D).symm.trans
    (he.trans (abelJacobiMapOfDegree_app_apply f hx₀ d E))
  have ha' := div_left_injective ha
  have hb' := (abelMap_app_apply f D.val).symm.trans
    (ha'.trans (abelMap_app_apply f E.val))
  rw [← relativePicardPresheafObjMulEquiv_symm_apply,
    ← relativePicardPresheafObjMulEquiv_symm_apply] at hb'
  exact inv_injective (q.symm.injective hb')

local notation "divRep" "[" n "," r "]" =>
  (Functor.RepresentableBy.ofIso r (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f n))

/-- Every abelian-valued morphism from the Hilbert scheme is constant on field points whose
divisors give the same normalized Abel–Jacobi class. -/
theorem comp_eq_of_abelJacobiMapOfDegreeToPicZeroFppf_eq
    (A : AbelianVariety k) (a : H ⟶ A.toOver)
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ Spec (.of k))
    (x y : Over.mk g ⟶ H)
    (h : (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op (Over.mk g))
        (ULift.up ((divRep[d,e]).homEquiv x)) =
      (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op (Over.mk g))
        (ULift.up ((divRep[d,e]).homEquiv y))) :
    x ≫ a = y ≫ a := by
  let : Algebra k K := (Spec.preimage g).hom.toAlgebra
  let g₀ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have aux (g' : Spec (.of K) ⟶ Spec (.of k)) (hg' : g' = g₀)
      (x' y' : Over.mk g' ⟶ H)
      (h' : (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op (Over.mk g'))
          (ULift.up ((divRep[d,e]).homEquiv x')) =
        (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op (Over.mk g'))
          (ULift.up ((divRep[d,e]).homEquiv y'))) :
      x' ≫ a = y' ≫ a := by
    subst g'
    apply comp_eq_of_idealClass_eq d e A a x' y'
    let τ := hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d
    let D := τ.hom.app _ (e.homEquiv x')
    let E := τ.hom.app _ (e.homEquiv y')
    have hclass := idealClass_eq_of_abelJacobiMapOfDegreeToPicZeroFppf_eq hx₀ g₀ D E h'
    refine (LineBundleClass.mk_toInvertibleSheaf_congr _ _ ?_).trans
      (hclass.trans (LineBundleClass.mk_toInvertibleSheaf_congr _ _ ?_))
    · exact (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor_hom_app_val f d
        (e.homEquiv x')).symm
    · exact hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor_hom_app_val f d
        (e.homEquiv y')
  exact aux g (Spec.map_preimage g).symm x y h

end AbelJacobi

section OrderedSums

variable {H : ℕ → Over (Spec (.of k))}
  (e : ∀ d, (hilbertFunctor (X ↘ Spec (.of k)) d).RepresentableBy (H d))
  {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)

local notation "divRep" "[" n "," r "]" =>
  (Functor.RepresentableBy.ofIso r (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f n))

/-- The ordered sum of the values of any map from the curve to an abelian variety descends
uniquely to the Hilbert scheme of effective divisors. The descended map is constant on field
fibres of the normalized Abel–Jacobi morphism. -/
theorem existsUnique_hilbertAbelJacobi_field_constancy (n : ℕ)
    (A : AbelianVariety k) (a : Over.mk f ⟶ A.toOver) :
    ∃! b : H n ⟶ A.toOver,
      orderedDivisorCover f (fun d ↦ divRep[d,e d]) n ≫ b =
        ∏ i : Fin n, tensorPow.π (Over.mk f) n i ≫ a ∧
      ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ Spec (.of k))
        (x y : Over.mk g ⟶ H n),
        (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ n).app (op (Over.mk g))
            (ULift.up ((divRep[n,e n]).homEquiv x)) =
          (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ n).app (op (Over.mk g))
            (ULift.up ((divRep[n,e n]).homEquiv y)) →
        x ≫ b = y ≫ b := by
  let s : tensorPow (Over.mk f) n ⟶ A.toOver := ∏ i : Fin n, tensorPow.π (Over.mk f) n i ≫ a
  have hs (σ : Equiv.Perm (Fin n)) : tensorPow.perm (Over.mk f) σ ≫ s = s := by
    let pre : (tensorPow (Over.mk f) n ⟶ A.toOver) →* (tensorPow (Over.mk f) n ⟶ A.toOver) :=
      ((yonedaMonObj A.toOver).map (tensorPow.perm (Over.mk f) σ).op).hom
    -- The Yoneda reindexing homomorphism is precomposition, so it distributes over the product.
    change pre (∏ i : Fin n, tensorPow.π (Over.mk f) n i ≫ a) = _
    rw [map_prod]
    have hp (i : Fin n) : pre (tensorPow.π (Over.mk f) n i ≫ a) =
        tensorPow.π (Over.mk f) n (σ i) ≫ a := by
      -- Unfold the homomorphism on each factor to use the permutation projection law.
      change tensorPow.perm (Over.mk f) σ ≫ tensorPow.π (Over.mk f) n i ≫ a = _
      rw [tensorPow.perm_comp_π_assoc]
    simp only [hp, s]
    exact Equiv.prod_comp σ (fun i ↦ tensorPow.π (Over.mk f) n i ≫ a)
  obtain ⟨b, hb, hu⟩ := existsUnique_orderedDivisorCover_desc f
    (fun d ↦ divRep[d,e d]) s hs
  exact ⟨b, ⟨hb, fun K _ g x y h ↦ comp_eq_of_abelJacobiMapOfDegreeToPicZeroFppf_eq
    (e n) hx₀ A b g x y h⟩, fun c hc ↦ hu c hc.1⟩

end OrderedSums

end

end TauCeti.AlgebraicGeometry
