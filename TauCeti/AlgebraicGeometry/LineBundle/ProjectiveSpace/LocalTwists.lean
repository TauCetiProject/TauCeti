/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveSpace.Relative
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Local classification of relative line bundles on split projective space

A line-bundle class on an affine test over a Noetherian ring descends to a Noetherian affine test.
The neighbourhoods on which that class is a twist pull back along the approximation map.
Apply this to an affine open cover and use the integral model of split projective space to
obtain the classification over arbitrary commutative rings.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Proj CategoryTheory Limits TauCeti.SymmetricAlgebra
open scoped TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (k ι : Type u) [CommRing k] [Finite ι] [Nontrivial ι]

local notation "S₀" => Spec (CommRingCat.of k)
local notation "π(" A ")" => projToSpec A (ι → A)
local notation "F₀" => Over.pullback π(k)

private theorem exists_spec_open_twist {R : Type u} [CommRing R] [IsNoetherianRing R]
    (φ : Spec (.of R) ⟶ S₀) (p : Spec (.of R)) (a : LineBundleClass (pullback φ π(k))) :
    ∃ (U : (Spec (.of R)).Opens) (n : ℤ), p ∈ U ∧
      let m : Over.mk (U.ι ≫ φ) ⟶ Over.mk φ := Over.homMk U.ι rfl
      LineBundleClass.pullback ((F₀).map m).left a =
        LineBundleClass.pullback (pullback.snd (U.ι ≫ φ) π(k)) (projectiveSpaceTwist k ι n) := by
  let : Algebra k R := (Spec.preimage φ).hom.toAlgebra
  let g := symmetricAlgebraPiBaseChangeMap k R ι ι (Equiv.refl ι)
  have H : IsPullback π(R) g φ π(k) := by
    rw [← Spec.map_preimage φ]
    exact (isPullback_symmetricAlgebraPiBaseChangeMap k R ι ι (Equiv.refl ι)).flip
  let e := H.isoPullback
  let q : PrimeSpectrum R := p
  obtain ⟨U, n, hp, ht⟩ := exists_mem_pullback_eq_projectiveSpaceTwist q
    (LineBundleClass.pullback e.hom a)
  refine ⟨U, n, hp, ?_⟩
  let m : Over.mk (U.ι ≫ φ) ⟶ Over.mk φ := Over.homMk U.ι rfl
  let j := (π(R) ⁻¹ᵁ U).ι
  have HU := ((isPullback_morphismRestrict π(R) U).flip.paste_horiz H.flip).flip
  let eU := HU.isoPullback
  have hq : eU.hom ≫ ((F₀).map m).left = j ≫ e.hom := by
    have hfst : ((F₀).map m).left ≫ pullback.fst φ π(k) =
        pullback.fst (U.ι ≫ φ) π(k) ≫ U.ι :=
      (Over.isPullback_pullback_map_left π(k) m).w
    have hsnd : ((F₀).map m).left ≫ pullback.snd φ π(k) =
        pullback.snd (U.ι ≫ φ) π(k) := Over.w ((F₀).map m)
    apply pullback.hom_ext <;> simp only [Over.mk_hom]
    · rw [Category.assoc, hfst, ← Category.assoc, HU.isoPullback_hom_fst,
        Category.assoc, H.isoPullback_hom_fst]
      exact morphismRestrict_ι π(R) U
    · rw [Category.assoc, hsnd, HU.isoPullback_hom_snd,
        Category.assoc, H.isoPullback_hom_snd]
  apply (LineBundleClass.pullbackEquiv eU).injective
  simp only [LineBundleClass.pullbackEquiv_apply]
  rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hq,
    ← LineBundleClass.pullback_comp, ht,
    ← pullback_projectiveSpaceTwist k ι (Equiv.refl ι) n, LineBundleClass.pullback_comp]
  congr 1
  exact HU.isoPullback_hom_snd.symm

private theorem exists_noetherian_affineTest_neighborhood_twist (T : Over S₀)
    [IsAffine T.left] [IsLocallyNoetherian T.left] (p : T.left)
    (a : LineBundleClass ((F₀).obj T).left) :
    ∃ (U : Over S₀) (j : U ⟶ T) (n : ℤ), IsOpenImmersion j.left ∧
      p ∈ Set.range j.left ∧
        LineBundleClass.pullback ((F₀).map j).left a =
          LineBundleClass.pullback ((F₀).obj U).hom (projectiveSpaceTwist k ι n) := by
  let e := T.left.isoSpec
  let R := Γ(T.left, ⊤)
  let φ := e.inv ≫ T.hom
  let j : Over.mk φ ⟶ T := Over.homMk e.inv rfl
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian
    ⟨⊤, isAffineOpen_top T.left⟩
  obtain ⟨U, n, hp, hU⟩ := exists_spec_open_twist k ι φ (e.hom p)
    (LineBundleClass.pullback ((F₀).map j).left a)
  let m : Over.mk (U.ι ≫ φ) ⟶ Over.mk φ := Over.homMk U.ι rfl
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion e.inv)
  have : IsOpenImmersion m.left := inferInstanceAs (IsOpenImmersion U.ι)
  refine ⟨_, m ≫ j, n, inferInstanceAs (IsOpenImmersion (m.left ≫ j.left)), ?_, ?_⟩
  · refine ⟨⟨e.hom p, hp⟩, ?_⟩
    -- The open inclusion sends the subtype point to its underlying point in the spectrum.
    change e.inv (e.hom p) = p
    rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  · rw [Functor.map_comp, Over.comp_left, ← LineBundleClass.pullback_comp]
    exact hU

section

variable [IsNoetherianRing k]

private theorem exists_affineTest_neighborhood_twist (T : Over S₀) [IsAffine T.left]
    (p : T.left) (a : LineBundleClass ((F₀).obj T).left) :
    ∃ (U : Over S₀) (j : U ⟶ T) (n : ℤ), IsOpenImmersion j.left ∧
      p ∈ Set.range j.left ∧
        LineBundleClass.pullback ((F₀).map j).left a =
          LineBundleClass.pullback ((F₀).obj U).hom (projectiveSpaceTwist k ι n) := by
  have : IsAffineHom T.hom := isAffineHom_of_isAffine _
  obtain ⟨V, _, _, d, b, hb⟩ := exists_lineBundleClass_pullback_finiteType π(k) T.hom a
  have : IsAffine V.left := isAffine_of_isAffineHom V.hom
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian V.hom
  obtain ⟨U, j, n, hj, hp, hclass⟩ :=
    exists_noetherian_affineTest_neighborhood_twist k ι V (d.left p) b
  let W := Over.mk (pullback.fst d.left j.left ≫ T.hom)
  let r : W ⟶ T := Over.homMk (pullback.fst d.left j.left) rfl
  let s : W ⟶ U := Over.homMk (pullback.snd d.left j.left) (by
    -- Unfold the structure map of the pullback object W.
    change pullback.snd d.left j.left ≫ U.hom = pullback.fst d.left j.left ≫ T.hom
    have hd : d.left ≫ V.hom = T.hom := Over.w d
    rw [← Over.w j, ← Category.assoc, ← pullback.condition, Category.assoc]
    exact congrArg (pullback.fst d.left j.left ≫ ·) hd)
  have hcomm : r ≫ d = s ≫ j := Over.OverMorphism.ext (pullback.condition)
  have hcomp : ((F₀).map r).left ≫ ((F₀).map d).left =
      ((F₀).map s).left ≫ ((F₀).map j).left := by
    rw [← Over.comp_left, ← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp, hcomm]
  refine ⟨W, r, n, MorphismProperty.pullback_fst _ _ hj, ?_, ?_⟩
  · -- The underlying map of r is the first projection.
    change p ∈ Set.range (pullback.fst d.left j.left)
    rw [Scheme.Pullback.range_fst]
    exact hp
  · rw [← hb, LineBundleClass.pullback_comp, hcomp, ← LineBundleClass.pullback_comp,
      hclass, LineBundleClass.pullback_comp, Over.w]

private theorem exists_neighborhood_twist_of_noetherian_base (T : Over S₀) (t : T.left)
    (a : LineBundleClass ((F₀).obj T).left) :
    ∃ (U : Over S₀) (j : U ⟶ T) (n : ℤ), IsOpenImmersion j.left ∧
      t ∈ Set.range j.left ∧
        LineBundleClass.pullback ((F₀).map j).left a =
          LineBundleClass.pullback ((F₀).obj U).hom (projectiveSpaceTwist k ι n) := by
  let A := T.left.affineOpenCover
  obtain ⟨i, y, hy⟩ := A.openCover.exists_eq t
  let b : Over.mk (A.f i ≫ T.hom) ⟶ T := Over.homMk (A.f i) rfl
  have : IsAffine (Over.mk (A.f i ≫ T.hom)).left := inferInstanceAs (IsAffine (Spec (A.X i)))
  obtain ⟨U, j, n, hj, ht, hn⟩ := exists_affineTest_neighborhood_twist k ι _ y
    (LineBundleClass.pullback ((F₀).map b).left a)
  refine ⟨U, j ≫ b, n, MorphismProperty.comp_mem @IsOpenImmersion _ _ hj (A.map_prop i), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := ht
    exact ⟨x, (Scheme.Hom.comp_apply j.left (A.f i) x).trans ((congrArg (A.f i) hx).trans hy)⟩
  · rw [Functor.map_comp, Over.comp_left, ← LineBundleClass.pullback_comp]
    exact hn

end

section

local notation "Z" => ULift ℤ

/-- The canonical algebra on the coefficient ring from the lifted integers. -/
local instance integralModelAlgebra : Algebra (ULift.{u} ℤ) k := ULift.algebra' ℤ k

local notation "α" => Spec.map (CommRingCat.ofHom (algebraMap Z k))
local notation "g" => symmetricAlgebraPiBaseChangeMap Z k ι ι (Equiv.refl ι)
local notation "Fℤ" => Over.pullback π(Z)

private def integralModelIso (T : Over S₀) :
    ((F₀).obj T).left ≅ ((Fℤ).obj ((Over.map α).obj T)).left :=
  ((IsPullback.of_hasPullback T.hom π(k)).paste_vert
    (isPullback_symmetricAlgebraPiBaseChangeMap Z k ι ι (Equiv.refl ι)).flip).isoPullback

omit [Nontrivial ι] in
private theorem integralModelIso_hom_fst (T : Over S₀) :
    (integralModelIso k ι T).hom ≫ pullback.fst (T.hom ≫ α) π(Z) =
      pullback.fst T.hom π(k) :=
  IsPullback.isoPullback_hom_fst _

omit [Nontrivial ι] in
private theorem integralModelIso_hom_snd (T : Over S₀) :
    (integralModelIso k ι T).hom ≫ pullback.snd (T.hom ≫ α) π(Z) =
      pullback.snd T.hom π(k) ≫ g :=
  IsPullback.isoPullback_hom_snd _

omit [Nontrivial ι] in
private theorem integralModelIso_naturality {U T : Over S₀} (j : U ⟶ T) :
    (integralModelIso k ι U).hom ≫ ((Fℤ).map ((Over.map α).map j)).left =
      ((F₀).map j).left ≫ (integralModelIso k ι T).hom := by
  apply pullback.hom_ext
  · -- The structure map of the postcomposed slice object is T.hom ≫ α.
    change ((integralModelIso k ι U).hom ≫ ((Fℤ).map ((Over.map α).map j)).left) ≫
        pullback.fst (T.hom ≫ α) π(Z) =
      (((F₀).map j).left ≫ (integralModelIso k ι T).hom) ≫ pullback.fst (T.hom ≫ α) π(Z)
    have hZ : ((Fℤ).map ((Over.map α).map j)).left ≫ pullback.fst (T.hom ≫ α) π(Z) =
        pullback.fst (U.hom ≫ α) π(Z) ≫ j.left :=
      (Over.isPullback_pullback_map_left π(Z) ((Over.map α).map j)).w
    rw [Category.assoc, hZ, ← Category.assoc, integralModelIso_hom_fst,
      Category.assoc, integralModelIso_hom_fst]
    exact (Over.isPullback_pullback_map_left π(k) j).w.symm
  · -- Write the second projection using the same postcomposed structure map.
    change ((integralModelIso k ι U).hom ≫ ((Fℤ).map ((Over.map α).map j)).left) ≫
        pullback.snd (T.hom ≫ α) π(Z) =
      (((F₀).map j).left ≫ (integralModelIso k ι T).hom) ≫ pullback.snd (T.hom ≫ α) π(Z)
    have hZ : ((Fℤ).map ((Over.map α).map j)).left ≫ pullback.snd (T.hom ≫ α) π(Z) =
        pullback.snd (U.hom ≫ α) π(Z) := Over.w ((Fℤ).map ((Over.map α).map j))
    have hk : ((F₀).map j).left ≫ pullback.snd T.hom π(k) = pullback.snd U.hom π(k) :=
      Over.w ((F₀).map j)
    rw [Category.assoc, hZ, integralModelIso_hom_snd,
      Category.assoc, integralModelIso_hom_snd, ← Category.assoc, hk]

/-- Near each point of a test scheme for split projective space, every line-bundle class
on the base change is the pullback of one of the twists. -/
theorem exists_neighborhood_pullback_eq_projectiveSpaceTwist (T : Over S₀) (t : T.left)
    (a : LineBundleClass ((F₀).obj T).left) :
    ∃ (U : Over S₀) (j : U ⟶ T) (n : ℤ), IsOpenImmersion j.left ∧
      t ∈ Set.range j.left ∧
        LineBundleClass.pullback ((F₀).map j).left a =
          LineBundleClass.pullback ((F₀).obj U).hom (projectiveSpaceTwist k ι n) := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  let T' := (Over.map α).obj T
  let e := integralModelIso k ι T
  obtain ⟨V, j, n, hj, ht, h⟩ := exists_neighborhood_twist_of_noetherian_base Z ι T' t
    (LineBundleClass.pullback e.inv a)
  let U := Over.mk (j.left ≫ T.hom)
  let m : U ⟶ T := Over.homMk j.left rfl
  let d : (Over.map α).obj U ≅ V := Over.isoMk (Iso.refl _) (by
    -- The two integral tests have the same underlying open and structure maps by Over.w.
    change 𝟙 _ ≫ V.hom = (j.left ≫ T.hom) ≫ α
    rw [Category.id_comp, Category.assoc]
    exact (Over.w j).symm)
  have hd : (Over.map α).map m = d.hom ≫ j := Over.OverMorphism.ext (Category.id_comp _).symm
  have hm : ((F₀).map m).left =
      (integralModelIso k ι U).hom ≫ ((Fℤ).map ((Over.map α).map m)).left ≫ e.inv := by
    rw [← Category.assoc, integralModelIso_naturality, Category.assoc, e.hom_inv_id,
      Category.comp_id]
  refine ⟨U, m, n, hj, ht, ?_⟩
  rw [hm, hd, Functor.map_comp, Over.comp_left, ← LineBundleClass.pullback_comp,
    ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp, h,
    LineBundleClass.pullback_comp ((Fℤ).map d.hom).left, Over.w ((Fℤ).map d.hom),
    LineBundleClass.pullback_comp]
  -- Express the slice structure map as the second projection of the base change.
  change LineBundleClass.pullback ((integralModelIso k ι U).hom ≫
      pullback.snd (U.hom ≫ α) π(Z)) (projectiveSpaceTwist Z ι n) = _
  rw [integralModelIso_hom_snd, ← LineBundleClass.pullback_comp, pullback_projectiveSpaceTwist]
  rfl

end

/-- Every relative line-bundle class on positive-dimensional split projective space
over a commutative ring is a twist on each member of a Zariski open cover of the test scheme. -/
theorem exists_openCover_pullback_eq_projectiveSpaceTwist (T : Over S₀)
    (a : LineBundleClass ((F₀).obj T).left) :
    ∃ (U : Scheme.OpenCover.{u} T.left) (n : U.I₀ → ℤ), ∀ i : U.I₀,
      let j : Over.mk (U.f i ≫ T.hom) ⟶ T := Over.homMk (U.f i) rfl
      LineBundleClass.pullback ((F₀).map j).left a =
        LineBundleClass.pullback ((F₀).obj (Over.mk (U.f i ≫ T.hom))).hom
          (projectiveSpaceTwist k ι (n i)) := by
  choose V j n hj ht h using fun t ↦
    exists_neighborhood_pullback_eq_projectiveSpaceTwist k ι T t a
  let U : T.left.OpenCover := Scheme.Cover.mkOfCovers T.left (fun t ↦ (V t).left)
    (fun t ↦ (j t).left) (fun t ↦ ⟨t, ht t⟩) hj
  refine ⟨U, n, fun i ↦ ?_⟩
  let t : T.left := i
  let V' := Over.mk ((j t).left ≫ T.hom)
  let e : V' ≅ V t := Over.isoMk (Iso.refl _) (by
    -- V' and V t have the same scheme; their structure maps agree by the slice condition.
    change 𝟙 _ ≫ (V t).hom = (j t).left ≫ T.hom
    rw [Category.id_comp, Over.w])
  let q : V' ⟶ T := Over.homMk (j t).left rfl
  have hq : q = e.hom ≫ j t := Over.OverMorphism.ext (by
    -- On the underlying scheme, e.hom acts by the identity.
    change (j t).left = 𝟙 _ ≫ (j t).left
    rw [Category.id_comp])
  -- The cover map at i is the underlying map of j t.
  change LineBundleClass.pullback ((F₀).map q).left a =
    LineBundleClass.pullback ((F₀).obj V').hom (projectiveSpaceTwist k ι (n t))
  rw [hq, Functor.map_comp, Over.comp_left, ← LineBundleClass.pullback_comp, h t,
    LineBundleClass.pullback_comp, Over.w]

end

end TauCeti.AlgebraicGeometry
