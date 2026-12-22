/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle.LocalDescent
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.PicardFunctor.Relative
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Comma.Over

/-!
# Fpqc local equality of Picard classes

Let `X ⟶ S` preserve global functions after every base change through `T`. If two line-bundle
classes on `T ×[S] X` agree over the pullback of an fpqc cover of `T`, then they differ by the
pullback of a line-bundle class on `T`. Apply descent of the unit cocycle of their quotient to
prove the claim. No section of `X ⟶ S` is required.

The proof adapts `AlgebraicGeometry.exists_iso_tensorObj_of_pic_map_eq` from the Jacobian
formalization.

Consequently the relative Picard presheaf `T ↦ Pic(X_T) / Pic(T)` of such an `f` is separated for
the Zariski topology on `T`: classes which agree on an open neighbourhood of every point are equal
(`TauCeti.AlgebraicGeometry.relativePicardPresheaf_eq_of_forall_exists_map_eq`).
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {S X : Scheme.{u}} (f : X ⟶ S) {T : Over S} {ι : Type*} {U : ι → Over S}
  (g : ∀ i, U i ⟶ T)

/-- If `f` preserves global functions after every base change through `T`, a line-bundle class
trivial on the pullback of an fpqc cover of `T` comes from a class on `T`. -/
theorem exists_pullback_eq_of_fpqc_locally_trivial
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (Limits.pullback.fst (p ≫ T.hom) f).appTop)
    (hg : Sieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈
      Scheme.fpqcTopology T.left)
    (a : AlgebraicGeometry.LineBundleClass (Limits.pullback T.hom f))
    (ha : ∀ i, pullback ((Over.pullback f).map (g i)).left a = 1) :
    ∃ n : AlgebraicGeometry.LineBundleClass T.left,
      pullback (Limits.pullback.fst T.hom f) n = a := by
  obtain ⟨K, rfl⟩ := mk_surjective a
  let K' := (InvertibleSheaf.toQuasicoherent _).obj K
  have hK (i : ι) :
      Nonempty ((QuasicoherentSheaf.pullback ((Over.pullback f).map (g i)).left).obj K' ≅
        𝟙_ (QuasicoherentSheaf ((Over.pullback f).obj (U i)).left)) := by
    let d := ((Over.pullback f).map (g i)).left
    have he : mk ((InvertibleSheaf.pullback d).obj K) = 1 :=
      (pullback_mk d K).symm.trans (ha i)
    obtain ⟨e⟩ := mk_eq_one_iff.mp he
    exact ⟨ObjectProperty.isoMk _ (eqToIso (QuasicoherentSheaf.pullback_obj_obj d K') ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj d K).symm ≪≫ e)⟩
  obtain ⟨N, hN, ⟨e⟩⟩ := f.exists_pullback_iso_of_locally_trivial g hf hg K' hK
  let L : InvertibleSheaf T.left := ⟨N.obj, hN⟩
  refine ⟨mk L, ?_⟩
  rw [pullback_mk, mk_eq_mk_iff]
  let p := Limits.pullback.fst T.hom f
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj p L) ≪≫
    eqToIso (QuasicoherentSheaf.pullback_obj_obj p N).symm ≪≫
      (ObjectProperty.ι _).mapIso e⟩

/-- If `f` preserves global functions after every base change through `T`, two line-bundle
classes that agree on the pullback of an fpqc cover of `T` differ by a pullback from `T`. -/
theorem exists_eq_mul_pullback_of_fpqc_locally_eq
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (Limits.pullback.fst (p ≫ T.hom) f).appTop)
    (hg : Sieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈
      Scheme.fpqcTopology T.left)
    (a b : AlgebraicGeometry.LineBundleClass (Limits.pullback T.hom f))
    (hab : ∀ i, pullback ((Over.pullback f).map (g i)).left a =
      pullback ((Over.pullback f).map (g i)).left b) :
    ∃ n : AlgebraicGeometry.LineBundleClass T.left,
      a = b * pullback (Limits.pullback.fst T.hom f) n := by
  obtain ⟨n, hn⟩ := exists_pullback_eq_of_fpqc_locally_trivial f g hf hg (a / b) (fun i ↦ by
    rw [pullback_div, hab i, div_self'])
  refine ⟨n, ?_⟩
  rw [hn, mul_comm, div_mul_cancel]

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry

open Opposite

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- Line-bundle classes with the same relative Picard class over an open subscheme `U` of the base
agree over a smaller neighbourhood of each point of `U`, on which the twist by the base is
trivial. -/
theorem exists_opens_pullback_eq_of_relativePicardPresheaf_map_mk_eq {T : Over S}
    {a b : LineBundleClass (pullback T.hom f)} {t : T.left} {U : T.left.Opens} (htU : t ∈ U)
    (hU : (relativePicardPresheaf f).map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op
        (QuotientGroup.mk a : (relativePicardPresheaf f).obj (op T)) =
      (relativePicardPresheaf f).map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op
        (QuotientGroup.mk b : (relativePicardPresheaf f).obj (op T))) :
    ∃ V : T.left.Opens, t ∈ V ∧
      LineBundleClass.pullback ((Over.pullback f).map
        (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T)).left a =
      LineBundleClass.pullback ((Over.pullback f).map
        (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T)).left b := by
  let jU : Over.mk (U.ι ≫ T.hom) ⟶ T := Over.homMk U.ι
  rw [relativePicardPresheaf_map_mk, relativePicardPresheaf_map_mk] at hU
  obtain ⟨n, hn⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hU)
  rw [LineBundleClass.pullbackHom_apply] at hn
  obtain ⟨N, rfl⟩ := LineBundleClass.mk_surjective n
  obtain ⟨W, e, htW⟩ := Scheme.Modules.exists_mem_trivialization N.obj (⟨t, htU⟩ : U)
  let V : T.left.Opens := U.ι ''ᵁ W
  have hVU : V ≤ U := U.ι_image_le W
  let i : Over.mk (V.ι ≫ T.hom) ⟶ Over.mk (U.ι ≫ T.hom) :=
    Over.homMk (T.left.homOfLE hVU) (Scheme.homOfLE_ι_assoc _ hVU _)
  have hi : i ≫ jU = Over.homMk V.ι := by
    ext1
    exact Scheme.homOfLE_ι _ hVU
  have hiW : Set.range i.left ⊆ Set.range W.ι := by
    rw [W.range_ι]
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, hwz⟩ := z.property
    have : i.left z = w := U.ι.isOpenEmbedding.injective
      ((congrArg (fun φ : Over.mk (V.ι ≫ T.hom) ⟶ T ↦ φ.left z) hi).trans hwz.symm)
    exact this ▸ hw
  have hiN : LineBundleClass.pullback i.left (LineBundleClass.mk N) = 1 := by
    rw [← IsOpenImmersion.lift_fac W.ι i.left hiW, ← LineBundleClass.pullback_comp,
      LineBundleClass.pullback_ι_mk_eq_one e, LineBundleClass.pullback_one]
  refine ⟨V, ⟨⟨t, htU⟩, htW, rfl⟩, ?_⟩
  have hcomp : ((Over.pullback f).map (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T)).left =
      ((Over.pullback f).map i).left ≫ ((Over.pullback f).map jU).left := by
    rw [← hi, Functor.map_comp, Over.comp_left]
  have h1 := congrArg (LineBundleClass.pullback ((Over.pullback f).map i).left) hn
  -- The class `N` from the base becomes trivial over `V`.
  rw [LineBundleClass.pullback_comp, (Over.isPullback_pullback_map_left f i).w,
    ← LineBundleClass.pullback_comp, hiN, LineBundleClass.pullback_one] at h1
  -- What remains says that the pullbacks of `a` and `b` to `V` have trivial quotient.
  rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, eq_comm, inv_mul_eq_one] at h1
  rw [hcomp, ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp]
  exact h1

/-- If `f` preserves global functions after every base change through `T`, its relative Picard
presheaf is separated for the Zariski topology on `T`: classes which agree on an open neighbourhood
of every point of `T` are equal. -/
theorem relativePicardPresheaf_eq_of_forall_exists_map_eq {T : Over S}
    (hf : ∀ {Y : Scheme.{u}} (p : Y ⟶ T.left),
      Function.Bijective (Limits.pullback.fst (p ≫ T.hom) f).appTop)
    {x y : (relativePicardPresheaf f).obj (op T)}
    (h : ∀ t : T.left, ∃ U : T.left.Opens, t ∈ U ∧
      (relativePicardPresheaf f).map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op x =
        (relativePicardPresheaf f).map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op y) :
    x = y := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  choose V htV hV using fun t ↦ (h t).elim fun U hU ↦
    exists_opens_pullback_eq_of_relativePicardPresheaf_map_mk_eq f hU.1 hU.2
  have hcov : ⨆ t, V t = ⊤ :=
    eq_top_iff.mpr fun t _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨t, htV t⟩
  obtain ⟨n, hn⟩ := LineBundleClass.exists_eq_mul_pullback_of_fpqc_locally_eq f
    (fun t ↦ (Over.homMk (V t).ι : Over.mk ((V t).ι ≫ T.hom) ⟶ T)) hf
    (Scheme.ofArrows_opens_mem_fpqcTopology V hcov) a b hV
  refine QuotientGroup.eq.mpr (MonoidHom.mem_range.mpr ⟨n⁻¹, ?_⟩)
  rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_inv, hn, mul_inv_rev,
    inv_mul_cancel_right]

end TauCeti.AlgebraicGeometry
