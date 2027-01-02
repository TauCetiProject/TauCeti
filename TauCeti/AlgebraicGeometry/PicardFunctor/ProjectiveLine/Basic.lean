/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Relative
public import TauCeti.AlgebraicGeometry.PicardFunctor.Coproduct
public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Relative Picard classes of the projective line

The integer-indexed copies of the base are mapped to the relative Picard sheaf by
the twisting sheaves. The local classification over an affine test scheme makes
this family locally exhaustive.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

variable (k : Type u) [Field k]

local notation "S₀" => Spec (CommRingCat.of k)
local notation "f₀" => projectiveLine k ↘ S₀

/-- The degree-indexed copies of the base classify the twists of the projective line in its
relative Picard sheaf. -/
def relativePicardCoproductMap :
    uliftYoneda.{u + 1}.obj (sigmaConstOver (S := S₀) ℤ) ⟶
      (relativePicardFppfSheaf f₀).obj ⋙ forget AddCommGrpCat :=
  picardSectionCoproductMap f₀
    (fun n ↦ picardSheafPoints.ofLineBundleClass f₀ (Additive.ofMul (twistingSheafClass k n)))

/-- The degree-indexed map glues the Picard sections of the twists. -/
theorem relativePicardCoproductMap_eq_picardSectionCoproductMap :
    relativePicardCoproductMap k =
      picardSectionCoproductMap f₀ (fun n ↦
        picardSheafPoints.ofLineBundleClass f₀ (Additive.ofMul (twistingSheafClass k n))) := by
  unfold relativePicardCoproductMap
  rfl

private theorem exists_affineTest_open_twist {R : Type u} [CommRing R]
    (φ : Spec (.of R) ⟶ S₀) (p : (Spec (.of R) : Scheme.{u}))
    (a : LineBundleClass (pullback φ f₀)) :
    ∃ (U : (Spec (.of R)).Opens) (n : ℤ), p ∈ U ∧
      let m : Over.mk (U.ι ≫ φ) ⟶ Over.mk φ := Over.homMk U.ι rfl
      LineBundleClass.pullback ((Over.pullback f₀).map m).left a =
        LineBundleClass.pullback (pullback.snd (U.ι ≫ φ) f₀) (twistingSheafClass k n) := by
  let : Algebra k R := (Spec.preimage φ).hom.toAlgebra
  let X := projectiveLine R
  let f : X ⟶ Spec (.of R) := X ↘ Spec (.of R)
  let g := baseChangeProjection k R
  have H : IsPullback f g φ f₀ := isPullback_baseChangeProjection_of_spec k φ
  let e := H.isoPullback
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (LineBundleClass.pullback e.hom a)
  let p' : PrimeSpectrum R := p
  obtain ⟨U, hp, ht⟩ := exists_mem_pullback_mk_eq_pullback_twistingSheafClass R p' L
  let n := LineBundleClass.eulerDegree p'.asIdeal.ResidueField (LineBundleClass.pullback
    (baseChangeProjection R p'.asIdeal.ResidueField) (LineBundleClass.mk L))
  refine ⟨U, n, hp, ?_⟩
  let m : Over.mk (U.ι ≫ φ) ⟶ Over.mk φ := Over.homMk U.ι rfl
  let j := (f ⁻¹ᵁ U).ι
  have HU := ((isPullback_morphismRestrict f U).flip.paste_horiz H.flip).flip
  let eU := HU.isoPullback
  have hfst : ((Over.pullback f₀).map m).left ≫ pullback.fst φ f₀ =
      pullback.fst (U.ι ≫ φ) f₀ ≫ U.ι := by
    -- The underlying map of the chosen over-category morphism is the open inclusion.
    have hm : m.left = U.ι := rfl
    simp only [Over.Hom.left, Over.pullback_map_left, Over.mk_hom, pullback.lift_fst]
    exact congrArg (pullback.fst (U.ι ≫ φ) f₀ ≫ ·) hm
  have hsnd : ((Over.pullback f₀).map m).left ≫ pullback.snd φ f₀ =
      pullback.snd (U.ι ≫ φ) f₀ :=
    Over.w ((Over.pullback f₀).map m)
  have hq : eU.hom ≫ ((Over.pullback f₀).map m).left = j ≫ e.hom := by
    apply pullback.hom_ext <;> simp only [Over.mk_hom]
    · rw [Category.assoc, hfst, ← Category.assoc, HU.isoPullback_hom_fst,
        Category.assoc, H.isoPullback_hom_fst]
      exact morphismRestrict_ι f U
    · rw [Category.assoc, hsnd, HU.isoPullback_hom_snd,
        Category.assoc, H.isoPullback_hom_snd]
  apply (LineBundleClass.pullbackEquiv eU).injective
  simp only [LineBundleClass.pullbackEquiv_apply]
  rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hq,
    ← LineBundleClass.pullback_comp, ← hL, ht]
  rw [← pullback_twistingSheafClass_baseChangeProjection k R, LineBundleClass.pullback_comp]
  congr 1
  exact HU.isoPullback_hom_snd.symm

private theorem exists_test_neighborhood_twist (T : Over S₀) (t : T.left)
    (a : LineBundleClass (pullback T.hom f₀)) :
    ∃ (U : Over S₀) (j : U ⟶ T) (n : ℤ), IsOpenImmersion j.left ∧
      t ∈ Set.range j.left ∧
        LineBundleClass.pullback ((Over.pullback f₀).map j).left a =
          LineBundleClass.pullback (pullback.snd U.hom f₀) (twistingSheafClass k n) := by
  let A := T.left.affineOpenCover
  obtain ⟨i, y, hy⟩ := A.openCover.exists_eq t
  let y' : Spec (A.X i) := y
  have hy' : A.f i y' = t := hy
  have hi : IsOpenImmersion (A.f i) := A.map_prop i
  let φ := A.f i ≫ T.hom
  let b : Over.mk φ ⟶ T := Over.homMk (A.f i) rfl
  let a' := LineBundleClass.pullback ((Over.pullback f₀).map b).left a
  obtain ⟨V, n, hyV, hn⟩ := exists_affineTest_open_twist k φ y' a'
  let c : Over.mk (V.ι ≫ φ) ⟶ Over.mk φ := Over.homMk V.ι rfl
  have hbc : (c ≫ b).left = V.ι ≫ A.f i := rfl
  refine ⟨Over.mk (V.ι ≫ φ), c ≫ b, n, ?_, ?_, ?_⟩
  · rw [hbc]
    exact MorphismProperty.comp_mem @IsOpenImmersion _ _ inferInstance hi
  · let x : (Over.mk (V.ι ≫ φ)).left := ⟨y', hyV⟩
    refine ⟨x, ?_⟩
    exact (congrArg (fun m : (Over.mk (V.ι ≫ φ)).left ⟶ T.left ↦ m x) hbc).trans
      ((Scheme.Hom.comp_apply V.ι (A.f i) x).trans hy')
  · rw [LineBundleClass.pullback_overPullback_map_comp]
    exact hn

private theorem imageSieve_relativePicardCoproductMap_mem_of_representative (T : Over S₀)
    (a : (relativePicardAddPresheaf f₀).obj (op T)) :
    Presheaf.imageSieve (relativePicardCoproductMap k)
      ((relativePicardToFppfSheaf f₀).app (op T) a) ∈ (Scheme.zariskiTopology.over S₀) T := by
  obtain ⟨L, rfl⟩ := relativePicardAddPresheafMk_surjective f₀ (op T) a
  choose U j n hj ht hL using fun t ↦ exists_test_neighborhood_twist k T t L
  let 𝒰 : T.left.OpenCover := Scheme.Cover.mkOfCovers T.left (fun t ↦ (U t).left)
    (fun t ↦ (j t).left) (fun t ↦ ⟨t, ht t⟩) hj
  rw [GrothendieckTopology.mem_over_iff, Scheme.mem_grothendieckTopology_iff]
  refine ⟨𝒰, ?_⟩
  rintro _ _ ⟨t⟩
  let t' : T.left := t
  let R := Presheaf.imageSieve (relativePicardCoproductMap k)
    ((relativePicardToFppfSheaf f₀).app (op T) (relativePicardAddPresheafMk f₀ (op T) L))
  have hR : R (j t') := by
    let g := Over.mkIdTerminal.from (U t')
    refine ⟨⟨g ≫ sigmaConstOverι (n t')⟩, ?_⟩
    -- A lift into the chosen summand represents the restriction of the original class.
    change (relativePicardCoproductMap k).app (op (U t')) ⟨g ≫ sigmaConstOverι (n t')⟩ =
      (relativePicardFppfSheaf f₀).obj.map (j t').op
        ((relativePicardToFppfSheaf f₀).app (op T) (relativePicardAddPresheafMk f₀ (op T) L))
    rw [relativePicardCoproductMap_eq_picardSectionCoproductMap]
    refine (picardSectionCoproductMap_app_comp_ι f₀
      (fun n ↦ picardSheafPoints.ofLineBundleClass f₀ (Additive.ofMul (twistingSheafClass k n)))
      g (n t')).trans ((picardSheafPoints.map_ofLineBundleClass f₀ g.op
        (Additive.ofMul (twistingSheafClass k (n t')))).trans ?_)
    rw [← NatTrans.naturality_apply, relativePicardAddPresheaf_map_mk]
    exact congrArg (fun a ↦ (relativePicardToFppfSheaf f₀).app (op (U t'))
      (relativePicardAddPresheafMk f₀ (op (U t')) a)) (hL t').symm
  have hR' : ((Sieve.overEquiv T).symm (Sieve.overEquiv T R)) = R :=
    (Sieve.overEquiv T).symm_apply_apply R
  exact (Sieve.overEquiv_symm_iff (Sieve.overEquiv T R) (j t')).mp
    (hR'.symm ▸ hR)

/-- The twisting-sheaf coproduct map is locally surjective on the fppf site. -/
theorem isLocallySurjective_relativePicardCoproductMap :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S₀) (relativePicardCoproductMap k) := by
  constructor
  intro T s
  let J := Scheme.fppfTopology.over S₀
  let P := relativePicardAddPresheaf f₀
  let Q := (relativePicardFppfSheaf f₀).obj
  let ρ : P ⋙ forget AddCommGrpCat ⟶ Q ⋙ forget AddCommGrpCat :=
    Functor.whiskerRight (relativePicardToFppfSheaf f₀) (forget _)
  have hρ : Presheaf.IsLocallySurjective J ρ :=
    (Presheaf.isLocallySurjective_iff_whisker_forget J
      (relativePicardToFppfSheaf f₀)).1 inferInstance
  refine J.transitive (hρ.imageSieve_mem s) _ ?_
  intro U j h
  obtain ⟨a, ha⟩ := h
  rw [Presheaf.pullback_imageSieve, ← ha]
  exact GrothendieckTopology.over_mono
    (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) _
    _ (imageSieve_relativePicardCoproductMap_mem_of_representative k U a)

end

end TauCeti.AlgebraicGeometry.projectiveLine
