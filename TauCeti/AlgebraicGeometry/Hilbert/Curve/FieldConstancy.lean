/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.BaseChange
public import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
public import TauCeti.AlgebraicGeometry.Hilbert.SectionPencil
public import TauCeti.AlgebraicGeometry.Pullback.FieldValued
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.CategoryTheory.Adjunction.Naturality
import TauCeti.CategoryTheory.Comma.Over.Pullback
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Constancy on complete linear systems

An abelian-variety-valued morphism from the Hilbert scheme of a smooth proper
geometrically integral curve is constant on complete linear systems. Independent sections
lie on a pencil, while proportional nonzero sections give the same divisor.

The same constancy holds for linearly equivalent divisors over each field extension.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Hilbert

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
private theorem comp_eq_of_linearIndependent (L : InvertibleSheaf X)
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
theorem comp_eq_of_zeroIdealSheaf_of_ne_zero (L : InvertibleSheaf X)
    {H : Over (Spec (.of k))}
    (e : (hilbertFunctor f (L.eulerDegree k).toNat).RepresentableBy H)
    (A : AbelianVariety k) (a : H ⟶ A.toOver)
    {s t : Γ(L.obj, ⊤)} (hs : s ≠ 0) (ht : t ≠ 0)
    (x y : 𝟙_ (Over (Spec (.of k))) ⟶ H)
    (hx : (e.homEquiv x).val = (L.zeroIdealSheaf s).comap (pullback.snd (𝟙 _) f))
    (hy : (e.homEquiv y).val = (L.zeroIdealSheaf t).comap (pullback.snd (𝟙 _) f)) :
    x ≫ a = y ≫ a := by
  by_cases h : LinearIndependent k ![s, t]
  · exact comp_eq_of_linearIndependent L e A a ![s, t] h x y hx hy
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

open scoped PullbackFirstProjection FieldValuedPullback

local instance : GeometricallyIntegral (Y ↘ Spec (.of K)) :=
  inferInstanceAs (GeometricallyIntegral p)

local instance : IsIntegral Y := GeometricallyIntegral.isIntegral_pullback f g

omit hP hS hG in
private theorem hilbertBaseChange_homEquiv_unit_val (d : ℕ)
    {H : Over (Spec (.of k))} (e : (hilbertFunctor f d).RepresentableBy H)
    (x : Over.mk g ⟶ H) :
    let T := 𝟙_ (Over (Spec (.of K)))
    let i : (Over.map g).obj T ⟶ Over.mk g := Over.homMk (𝟙 _) (by simp [T])
    ((e.hilbertBaseChange g).homEquiv ((Over.mapPullbackAdj g).homEquiv T H (i ≫ x))).val =
      (e.homEquiv x).val.comap (pullback.snd (𝟙 _) p) := by
  intro T i
  rw [e.hilbertBaseChange_homEquiv_val, Equiv.symm_apply_apply]
  rw [e.homEquiv_comp, hilbertFunctor_map_val, ← Scheme.IdealSheafData.comap_comp]
  congr 1
  apply pullback.hom_ext
  · simp [i, T, ← pullback.condition]
  · simp [i, T]

private theorem comp_eq_of_lineBundleClass_mk_eq_algebraMap (d : ℕ)
    {H : Over (Spec (.of k))} (e : (hilbertFunctor f d).RepresentableBy H)
    (A : AbelianVariety k) (a : H ⟶ A.toOver)
    (x y : Over.mk g ⟶ H)
    (h : LineBundleClass.mk
      (isEffectiveCartier_of_hilbertFunctor f d (e.homEquiv x)).toInvertibleSheaf =
      LineBundleClass.mk
      (isEffectiveCartier_of_hilbertFunctor f d (e.homEquiv y)).toInvertibleSheaf) :
    x ≫ a = y ≫ a := by
  -- Realize the two divisors as zeros of sections of the same line bundle.
  let I : Scheme.IdealSheafData Y := (e.homEquiv x).val
  let J : Scheme.IdealSheafData Y := (e.homEquiv y).val
  let hI : I.IsEffectiveCartier := isEffectiveCartier_of_hilbertFunctor f d (e.homEquiv x)
  let hJ : J.IsEffectiveCartier := isEffectiveCartier_of_hilbertFunctor f d (e.homEquiv y)
  let L := InvertibleSheaf.dual hI.toInvertibleSheaf
  have hL : LineBundleClass.mk L = (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ :=
    (LineBundleClass.inv_mk _).symm
  obtain ⟨s, hs, hsi⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff I).mpr
    ⟨hI, by rw [hL, inv_inv]⟩
  obtain ⟨t, ht, htj⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff J).mpr
    ⟨hJ, by rw [hL, inv_inv]; exact h.symm⟩
  -- Recover the degree from the Hilbert point so the pencil lies on the correct Hilbert scheme.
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
  -- The pencil argument gives equality after base change, where the sections are defined.
  have h' : x' ≫ a' = y' ≫ a' := by
    have hd : (L.eulerDegree K).toNat = d := by rw [hdeg, Int.toNat_natCast]
    -- Transport only the degree index of the Hilbert representation.
    have haux (n : ℕ) (en : (hilbertFunctor p n).RepresentableBy (F.obj H))
        (hn : n = (L.eulerDegree K).toNat)
        (hx : (en.homEquiv x').val = (L.zeroIdealSheaf s).comap (pullback.snd (𝟙 _) p))
        (hy : (en.homEquiv y').val = (L.zeroIdealSheaf t).comap (pullback.snd (𝟙 _) p)) :
        x' ≫ a' = y' ≫ a' := by
      subst n
      exact comp_eq_of_zeroIdealSheaf_of_ne_zero L en (A.baseChange K) a' hs ht x' y' hx hy
    exact haux d (e.hilbertBaseChange g) hd.symm hx' hy'
  have hcomp : x' ≫ F.map a = y' ≫ F.map a :=
    (cancel_mono (eqToHom (A.baseChange_toOver K).symm)).mp
    (by simpa only [a', ← Category.assoc] using h')
  have hpre := ((Over.mapPullbackAdj g).homEquiv_comp_map_eq_iff (i ≫ x) (i ≫ y) a).mp hcomp
  apply Over.OverMorphism.ext
  have hleft := congrArg Over.Hom.left hpre
  -- The comparison map `i` has identity as its underlying scheme morphism.
  change (𝟙 _ ≫ x.left) ≫ a.left = (𝟙 _ ≫ y.left) ≫ a.left at hleft
  simpa only [Over.comp_left, Category.id_comp] using hleft

end FieldExtension

/-- Linearly equivalent effective divisors on the base change of a smooth proper
geometrically integral curve along `g` have the same image under any abelian-valued
morphism from its Hilbert scheme. This holds in every degree. -/
theorem comp_eq_of_lineBundleClass_mk_eq (d : ℕ)
    {H : Over (Spec (.of k))} (e : (hilbertFunctor f d).RepresentableBy H)
    (A : AbelianVariety k) (a : H ⟶ A.toOver)
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ Spec (.of k))
    (x y : Over.mk g ⟶ H)
    (h : LineBundleClass.mk
      (isEffectiveCartier_of_hilbertFunctor f d (e.homEquiv x)).toInvertibleSheaf =
      LineBundleClass.mk
      (isEffectiveCartier_of_hilbertFunctor f d (e.homEquiv y)).toInvertibleSheaf) :
    x ≫ a = y ≫ a := by
  let : Algebra k K := (Spec.preimage g).hom.toAlgebra
  have hg : g = Spec.map (CommRingCat.ofHom (algebraMap k K)) := (Spec.map_preimage g).symm
  revert x y h
  rw [hg]
  exact comp_eq_of_lineBundleClass_mk_eq_algebraMap d e A a

end

end TauCeti.AlgebraicGeometry.Hilbert
