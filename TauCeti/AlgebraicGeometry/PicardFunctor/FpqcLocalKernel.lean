/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle.LocalDescent
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# Fpqc local equality of Picard classes

Let `X ⟶ S` preserve global functions after every base change through `T`. If two line-bundle
classes on `T ×[S] X` agree over the pullback of an fpqc cover of `T`, then they differ by the
pullback of a line-bundle class on `T`. Apply descent of the unit cocycle of their quotient to
prove the claim. No section of `X ⟶ S` is required.

The proof adapts `AlgebraicGeometry.exists_iso_tensorObj_of_pic_map_eq` from the Jacobian
formalization.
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
