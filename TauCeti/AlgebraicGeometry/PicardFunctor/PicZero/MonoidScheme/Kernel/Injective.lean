/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Character.Descent
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Kernel.PicZero
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# The character obstruction to injectivity of isogeny pullback

For an isogeny of abelian varieties, injectivity of Picard-zero pullback on a test scheme
forces every character of the base-changed kernel to vanish. Descent and the Mumford
criterion turn each character into a Picard-zero class killed by pullback. This is the
direction of the dual exact sequence in Milne, *Abelian Varieties*, I, Theorem 9.1
used to test the universal character.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
  TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable {k : Type u} [Field k] {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]
  [IsProper G.hom] [GeometricallyIntegral G.hom] [IsProper H.hom] [GeometricallyIntegral H.hom]
  {f : G ⟶ H} [IsMonHom f]

private theorem lineBundleClass_eq_one_of_picardZeroPullback_injective
    (hf : IsIsogeny (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f))
    {T : Over (Spec (.of k))}
    (hinj : Function.Injective ((f.rigidifiedPicardZeroFunctorPullback).app (op T)))
    (c : LineBundleClass (pullback T.hom H.hom))
    (hc : LineBundleClass.pullback (Over.pullbackLeftMap T.hom f) c = 1) : c = 1 := by
  have hz : baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T ≫
      Over.pullbackLeftMap T.hom f =
      baseChangeSection H.hom η[H].left (η[H].w.trans Over.tensorUnit_hom) T := by
    apply pullback.hom_ext <;> simp [Over.one_hom_left f]
  obtain ⟨a, ha⟩ : c ∈ Set.range (RigidifiedLineBundleClass.toLineBundleClass :
      RigidifiedLineBundleClass
        (baseChangeSection H.hom η[H].left (η[H].w.trans Over.tensorUnit_hom) T) → _) := by
    rw [RigidifiedLineBundleClass.range_toLineBundleClass, Set.mem_ofPred_eq, ← hz,
      ← LineBundleClass.pullback_comp, hc, LineBundleClass.pullback_one]
  let b := rigidifiedPicardZeroFunctor.mk H a
    (mem_rigidifiedPicardZeroSubgroup_of_isIsogeny_of_pullback_eq_one hf (ha.symm ▸ hc))
  have hb : RigidifiedLineBundleClass.toLineBundleClass
      ((rigidifiedPicardZeroFunctorι H).app (op T) b) = c := by
    dsimp only [b]
    rw [rigidifiedPicardZeroFunctorι_app_mk]
    exact ha
  have hpb : (f.rigidifiedPicardZeroFunctorPullback.app (op T)) b = 1 := by
    apply toLineBundleClass_ι_injective G T
    -- Evaluate the forgetful composite so the multiplicative map lemmas match its arguments.
    change RigidifiedLineBundleClass.toLineBundleClass ((rigidifiedPicardZeroFunctorι G).app
        (op T) ((f.rigidifiedPicardZeroFunctorPullback.app (op T)) b)) =
      RigidifiedLineBundleClass.toLineBundleClass ((rigidifiedPicardZeroFunctorι G).app (op T) 1)
    rw [map_one]
    refine (Over.Hom.toLineBundleClass_rigidifiedPicardZeroFunctorPullback_app f (op T) b).trans ?_
    refine Eq.trans ?_ RigidifiedLineBundleClass.toLineBundleClass_one.symm
    exact (congrArg (LineBundleClass.pullback (Over.pullbackLeftMap T.hom f)) hb).trans hc
  have hb' : b = 1 := hinj (hpb.trans (map_one _).symm)
  rw [← hb, hb', map_one]
  exact RigidifiedLineBundleClass.toLineBundleClass_one

/-- If Picard-zero pullback along an isogeny of abelian varieties is injective at `T`, every
character of its kernel over `T` is trivial. -/
theorem kernelCharacter_eq_zero_of_picardZeroPullback_injective
    (hf : IsIsogeny (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f))
    (T : Over (Spec (.of k)))
    (hinj : Function.Injective ((f.rigidifiedPicardZeroFunctorPullback).app (op T)))
    (χ : kernel ((Over.pullback T.hom).mapGrp.map
      (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f)) ⟶ Gm T.left) : χ = 0 := by
  let g := (Over.pullback T.hom).mapGrp.map (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f)
  have hg : IsIsogeny g := hf.baseChange T.hom
  have : IsFinite g.hom.hom.left := hg.isFinite
  have : Flat g.hom.hom.left := hg.flat
  have : Surjective g.hom.hom.left := hg.surjective
  have : IsIso ((pullback.snd G.hom T.hom).app ⊤) :=
    isIso_app_pullback_snd_of_flat G.hom T.hom
      (fun V ↦ G.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral V) ⊤
  have hΓ : Function.Surjective ((Over.pullback T.hom).obj G).hom.appTop :=
    (ConcreteCategory.bijective_of_isIso ((pullback.snd G.hom T.hom).app ⊤)).2
  let eG := pullbackSymmetry T.hom G.hom
  let eH := pullbackSymmetry T.hom H.hom
  obtain ⟨L, hL, hχ⟩ := exists_lineBundle_of_kernelCharacter g χ hΓ
  let a : LineBundleClass (pullback H.hom T.hom) := LineBundleClass.mk L
  let c := LineBundleClass.pullback eH.hom a
  have hs : Over.pullbackLeftMap T.hom f ≫ eH.hom = eG.hom ≫ g.hom.hom.left := by
    exact pullbackLeftMap_comp_pullbackSymmetry_hom T f
  have hc : LineBundleClass.pullback (Over.pullbackLeftMap T.hom f) c = 1 := by
    dsimp only [c]
    rw [LineBundleClass.pullback_comp, hs]
    exact (LineBundleClass.pullback_comp eG.hom g.hom.hom.left (LineBundleClass.mk L)).symm.trans
      ((congrArg (LineBundleClass.pullback eG.hom) hL).trans (LineBundleClass.pullback_one _))
  have hc' := lineBundleClass_eq_one_of_picardZeroPullback_injective hf hinj c hc
  exact hχ ((LineBundleClass.pullbackEquiv eH).map_eq_one_iff.mp
    ((LineBundleClass.pullbackEquiv_apply eH a).trans hc'))

end TauCeti.GroupScheme
