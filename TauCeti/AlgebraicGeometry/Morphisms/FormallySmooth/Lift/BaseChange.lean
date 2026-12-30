/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.RingTheory.RingHom.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Torsor
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Local lifts of morphisms on a nilpotent base change

A map from the base change of `A` to that of `W` along a nilpotent closed immersion
lifts over every member of some Zariski cover of `A` when the maps on affine opens induced
by `W ⟶ S` are formally smooth.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {S : Scheme.{u}}

/-- Let `i : S₀ ⟶ S` be a nilpotent closed immersion and let the maps on affine opens
induced by `W ⟶ S` be formally smooth. Given a morphism `e` from the base change of `A` along
`i` to that of `W`, there is a Zariski cover of `A`. Each member `g : T ⟶ A` admits an
`S`-morphism `x : T ⟶ W` whose base change equals the base change of `g` followed by `e`. -/
theorem exists_mem_zariskiPrecoverage_forall_exists_pullback_map_eq
    {S₀ : Scheme.{u}} (i : S₀ ⟶ S) [IsClosedImmersion i] (hi : IsNilpotent i.ker) {A W : Over S}
    (hW : ∀ (U : S.Opens) (V : W.left.Opens), IsAffineOpen U → IsAffineOpen V →
      ∀ hUV : V ≤ W.hom ⁻¹ᵁ U, (W.hom.appLE U V hUV).hom.FormallySmooth)
    (e : (Over.pullback i).obj A ⟶ (Over.pullback i).obj W) :
    ∃ (P : Presieve A.left), P ∈ Scheme.zariskiPrecoverage A.left ∧
      ∀ (T : Scheme.{u}) (g : T ⟶ A.left), P g →
        ∃ x : Over.mk (g ≫ A.hom) ⟶ W,
          (Over.pullback i).map x = (Over.pullback i).map (Over.homMk g) ≫ e := by
  let j := pullback.fst A.hom i
  let a := e.left ≫ pullback.fst W.hom i
  have ha : a ≫ W.hom = j ≫ A.hom := by
    dsimp only [a, j]
    rw [Category.assoc, pullback.condition, pullback.condition]
    exact Over.w_assoc e i
  have hj : IsNilpotent j.ker :=
    Scheme.IdealSheafData.isNilpotent_ker_of_isPullback i (IsPullback.of_hasPullback A.hom i) hi
  -- Lift the point on the base change locally along its projection to `A`.
  choose U hU hL using fun t ↦
    exists_thickeningLift_restrict_of_formallySmooth_appLE (i := j) (a := a)
      (f := W.hom) hj hW A.hom ha t
  let cover : A.left.OpenCover := A.left.openCoverOfIsOpenCover U
    (TopologicalSpace.IsOpenCover.mk (top_le_iff.mp fun t _ ↦
      TopologicalSpace.Opens.mem_iSup.mpr ⟨t, hU t⟩))
  refine ⟨Presieve.ofArrows (fun t : A.left ↦ (U t : Scheme)) (fun t ↦ (U t).ι),
    cover.mem₀, ?_⟩
  rintro _ _ ⟨t⟩
  obtain ⟨l⟩ := hL t
  let y : Over.mk ((U t).ι ≫ A.hom) ⟶ A := Over.homMk (U t).ι
  let x : Over.mk ((U t).ι ≫ A.hom) ⟶ W := Over.homMk l.hom l.hom_comp
  refine ⟨x, show (Over.pullback i).map x = (Over.pullback i).map y ≫ e from ?_⟩
  let r := ((Over.pullback i).map y).left
  let jU := pullback.fst ((U t).ι ≫ A.hom) i
  have hr : jU ≫ (U t).ι = r ≫ j := by
    simp only [r, j, jU, Over.pullback_map_left, pullback.lift_fst, y, Over.mk_hom, Over.homMk_left]
  let z := (isPullback_morphismRestrict j (U t)).lift jU r hr
  have hz₁ : z ≫ (j ∣_ U t) = jU := IsPullback.lift_fst _ _ _ _
  have hz₂ : z ≫ (j ⁻¹ᵁ U t).ι = r := IsPullback.lift_snd _ _ _ _
  have hl : (j ∣_ U t) ≫ l.hom = (j ⁻¹ᵁ U t).ι ≫ a := l.comp_hom
  apply Over.hom_ext_of_isPullback (G := W) (IsPullback.of_hasPullback W.hom i)
  calc
    ((Over.pullback i).map x).left ≫ pullback.fst W.hom i = jU ≫ l.hom := by
      simp only [Over.pullback_map_left, pullback.lift_fst, x, Over.mk_hom, Over.homMk_left, jU]
    _ = r ≫ a := by rw [← hz₁, Category.assoc, hl, ← Category.assoc, hz₂]
    _ = (((Over.pullback i).map y) ≫ e).left ≫ pullback.fst W.hom i := by
      simp only [r, a, Over.comp_left, Category.assoc]

end TauCeti.AlgebraicGeometry
