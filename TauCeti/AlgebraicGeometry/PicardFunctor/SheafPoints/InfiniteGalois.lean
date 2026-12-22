/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints.Galois
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.CategoryTheory.Comma.Over
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.AlgebraicGeometry.Curves.SeparablePoint

/-!
# Points of the relative Picard sheaf as invariant classes over an infinite Galois extension

Let `p : Y ⟶ Spec k` be geometrically integral, universally closed and quasi-separated, and let
`K / k` be a Galois extension, possibly infinite, such as a separable closure `k^s` of `k`. The
group `Gal(K/k)` acts on the base change `Y_K = Spec K ×_k Y` over `Y`, hence on `Pic(Y_K)`.

**If `Y` has a rational point over a finite subextension of `K / k`, then the `k`-points
`Pic_{Y/k}(k)` of the relative Picard sheaf, the `k`-rational divisor classes, are the
`Gal(K/k)`-invariant line-bundle classes on `Y_K`**
(`TauCeti.AlgebraicGeometry.picardSheafPointsMulEquivGaloisInvariantsOfIsGalois`):
`Pic_{Y/k}(k) ≅ Pic(Y_K)^{Gal(K/k)}`. A `k`-point is sent to the class on `Y_K` representing its
restriction to `Spec K`. A smooth proper geometrically integral curve always has such a point over
a separable closure `K` of `k`
(`TauCeti.AlgebraicGeometry.exists_finiteDimensional_section_of_isSepClosure`), so for such a
curve `Pic_{Y/k}(k) = Pic(Y_{k^s})^{Gal(k^s/k)}` holds without any hypothesis on rational points
(`TauCeti.AlgebraicGeometry.picardSheafPointsMulEquivSepClosureInvariants`), although `Y` need not
have a `k`-rational point.

For a finite Galois extension this is
`TauCeti.AlgebraicGeometry.picardSheafPointsMulEquivGaloisInvariants`, and the infinite case is
reduced to it. The restriction to `Spec K` factors through every finite Galois stage `L` over which
`Y` has a rational point, as pullback along the morphism of fibres `Y_K ⟶ Y_L`
(`TauCeti.AlgebraicGeometry.fibreTowerMap`), and this pullback is injective because `Y_L` is
integral, universally closed and quasi-separated over `L`
(`TauCeti.AlgebraicGeometry.pullback_fibreTowerMap_injective`). So the
restriction is injective, and its image is invariant because each element of `Gal(K/k)` restricts
to `Gal(L/k)`. For surjectivity, `Spec K` is the limit of the spectra of the finite subextensions
of `K / k`, so every line-bundle class on `Y_K` comes from one on some `Y_F` with `F` finite
(`TauCeti.AlgebraicGeometry.exists_pullback_fibreTowerMap_eq`); pulled back to the normal closure
`L` of `F`, it is `Gal(L/k)`-invariant, since every element of `Gal(L/k)` extends to `K` and
pullback to `Y_K` is injective, and so it comes from a `k`-point by the finite case.

## Main declarations

* `TauCeti.AlgebraicGeometry.fibreTowerMap`: the morphism of fibres `Y_K ⟶ Y_L` of a tower
  `k → L → K`;
* `TauCeti.AlgebraicGeometry.exists_pullback_fibreTowerMap_eq`: for an algebraic extension `K / k`,
  every line-bundle class on `Y_K` is pulled back from a finite subextension;
* `TauCeti.AlgebraicGeometry.picardSheafPointsMulEquivGaloisInvariantsOfIsGalois`: the `k`-points
  `Pic_{Y/k}(k)` form the group `Pic(Y_K)^{Gal(K/k)}`;
* `TauCeti.AlgebraicGeometry.picardSheafPointsMulEquivSepClosureInvariants`: for a smooth proper
  geometrically integral curve and a separable closure `K` of `k`, the same without a rational
  point hypothesis.

## References

* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Section 2.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
* The Stacks Project, [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR), for line bundles on
  limits of schemes.
-/

public section

open CategoryTheory Limits Opposite TauCeti.IntermediateField

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))

section Tower

variable (L K : Type u) [Field L] [Field K] [Algebra k L] [Algebra k K] [Algebra L K]
  [IsScalarTower k L K]

/-- The morphism `Spec K ⟶ Spec L` of a tower `k → L → K`, over `Spec k`. The structure
morphisms are written `Spec K ⟶ Spec k ⟶ Spec k`, the form in which the fibres of `p` appear as
the line-bundle classes of `lineBundleClassGaloisInvariants p K G (𝟙 _)`. -/
abbrev specTowerOverHom :
    Over.mk (Spec.algebraMap k K ≫ 𝟙 (Spec (.of k))) ⟶
      Over.mk (Spec.algebraMap k L ≫ 𝟙 (Spec (.of k))) :=
  Over.homMk (Spec.algebraMap L K) (by
    simp only [Over.mk_hom, Category.comp_id]
    exact Spec.algebraMap_comp_algebraMap k L K)

/-- The morphism of fibres `Y_K ⟶ Y_L` of `p : Y ⟶ Spec k` for a tower `k → L → K`. -/
abbrev fibreTowerMap :
    pullback (Spec.algebraMap k K ≫ 𝟙 (Spec (.of k))) p ⟶
      pullback (Spec.algebraMap k L ≫ 𝟙 (Spec (.of k))) p :=
  ((Over.pullback p).map (specTowerOverHom L K)).left

/-- The fibre `Y_K` is the base change of `Y_L` along `Spec K ⟶ Spec L`. -/
lemma isPullback_fibreTowerMap :
    IsPullback (fibreTowerMap p L K) (pullback.fst _ p) (pullback.fst _ p) (Spec.algebraMap L K) :=
  Over.isPullback_pullback_map_left p (specTowerOverHom L K)

variable {L} in
/-- An `L`-point of the fibre `Y_L` gives a `K`-point of `Y_K`. -/
private def sectionOfTower (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L) p)
    (hs : s ≫ pullback.fst _ p = 𝟙 _) :
    Spec (.of K) ⟶ pullback (Spec.algebraMap k K) p :=
  pullback.lift (𝟙 _) (Spec.algebraMap L K ≫ s ≫ pullback.snd _ p) (by
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hs, Category.id_comp]
    exact (Spec.algebraMap_comp_algebraMap k L K).symm)

variable {L} in
private lemma sectionOfTower_fst (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L) p)
    (hs : s ≫ pullback.fst _ p = 𝟙 _) :
    sectionOfTower p K s hs ≫ pullback.fst _ p = 𝟙 _ :=
  pullback.lift_fst _ _ _

/-- If the fibre `Y_L` is integral, universally closed and quasi-separated over `L`, then pulling
back line-bundle classes along `Y_K ⟶ Y_L` is injective. -/
lemma pullback_fibreTowerMap_injective
    [IsIntegral (pullback (Spec.algebraMap k L ≫ 𝟙 (Spec (.of k))) p)]
    [UniversallyClosed (pullback.fst (Spec.algebraMap k L ≫ 𝟙 (Spec (.of k))) p)]
    [QuasiSeparated (pullback.fst (Spec.algebraMap k L ≫ 𝟙 (Spec (.of k))) p)] :
    Function.Injective (LineBundleClass.pullback (fibreTowerMap p L K)) :=
  LineBundleClass.pullback_injective (isPullback_fibreTowerMap p L K)

/-- The morphisms of fibres compose along a tower `k → L → M → K`. -/
lemma fibreTowerMap_comp_fibreTowerMap (M : Type u) [Field M] [Algebra k M] [Algebra L M]
    [Algebra M K] [IsScalarTower k L M] [IsScalarTower k M K] [IsScalarTower L M K] :
    fibreTowerMap p M K ≫ fibreTowerMap p L M = fibreTowerMap p L K := by
  rw [← Over.comp_left, ← Functor.map_comp]
  congr 2
  ext
  simp only [Over.comp_left, Over.homMk_left]
  exact Spec.algebraMap_comp_algebraMap L M K

/-- The Galois actions on `Spec K` and `Spec L` commute with `Spec K ⟶ Spec L`, for `σ` on `K`
extending `τ` on `L`. -/
private lemma specComapOverHom_comp_specTowerOverHom (σ : K ≃ₐ[k] K) (τ : L ≃ₐ[k] L)
    (h : ∀ x : L, σ (algebraMap L K x) = algebraMap L K (τ x)) :
    Scheme.specComapOverHom (𝟙 (Spec (.of k))) σ ≫ specTowerOverHom L K =
      specTowerOverHom L K ≫ Scheme.specComapOverHom (𝟙 (Spec (.of k))) τ := by
  ext
  simp only [Over.comp_left, Over.homMk_left, Scheme.specComapOverHom_left,
    TauCeti.AffineInvariantQuotient.specComap_def]
  simp only [← Spec.map_comp]
  congr 1
  ext x
  simpa using h x

/-- Pulling back along `Y_K ⟶ Y_L` intertwines the actions of `σ ∈ Gal(K/k)` on `Pic(Y_K)` and of
`τ ∈ Gal(L/k)` on `Pic(Y_L)`, when `σ` extends `τ`. -/
lemma pullback_specComapOverHom_pullback_fibreTowerMap (σ : K ≃ₐ[k] K) (τ : L ≃ₐ[k] L)
    (h : ∀ x : L, σ (algebraMap L K x) = algebraMap L K (τ x))
    (a : LineBundleClass (pullback (Spec.algebraMap k L ≫ 𝟙 (Spec (.of k))) p)) :
    LineBundleClass.pullback ((Over.pullback p).map (Scheme.specComapOverHom _ σ)).left
        (LineBundleClass.pullback (fibreTowerMap p L K) a) =
      LineBundleClass.pullback (fibreTowerMap p L K)
        (LineBundleClass.pullback ((Over.pullback p).map (Scheme.specComapOverHom _ τ)).left
          a) := by
  rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, ← Over.comp_left,
    ← Functor.map_comp, specComapOverHom_comp_specTowerOverHom L K σ τ h, Functor.map_comp,
    Over.comp_left]

end Tower

section Limit

variable (K : Type u) [Field K] [Algebra k K]

/-- The structure morphisms `Spec F ⟶ Spec k` of the stages of the diagram of spectra of the
finite subextensions `F` of `K / k`. -/
private def finiteSubextensionSpecToBase :
    (finiteSubextensionDiagram k K).op ⋙ Scheme.Spec ⟶
      (Functor.const (FiniteSubextension k K)ᵒᵖ).obj (Spec (.of k)) where
  app F := Spec.map (CommRingCat.ofHom (algebraMap k F.unop.val) ≫
    eqToHom (finiteSubextensionDiagram_obj k K F.unop).symm)
  naturality F G t := by
    -- Transport the transition map to the explicit inclusion of intermediate fields.
    have h : (finiteSubextensionDiagram k K).map t.unop =
        eqToHom (finiteSubextensionDiagram_obj k K G.unop) ≫
          (eqToHom (finiteSubextensionDiagram_obj k K G.unop).symm ≫
            (finiteSubextensionDiagram k K).map t.unop ≫
              eqToHom (finiteSubextensionDiagram_obj k K F.unop)) ≫
            eqToHom (finiteSubextensionDiagram_obj k K F.unop).symm := by
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    rw [finiteSubextensionDiagram_map] at h
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id, Functor.comp_map,
      Functor.op_map, Scheme.Spec_map, Quiver.Hom.unop_op, ← Spec.map_comp, h]
    congr 1
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    -- The inclusion of intermediate fields commutes with the structure maps from `k`.
    rfl

/-- The spectrum of an algebraic extension `K / k`, as a scheme over `Spec k`, is the limit of the
spectra of its finite subextensions `F`, with cone point `Spec K` and stages `Spec F` up to
isomorphism, and the legs `Spec K ⟶ Spec F`. -/
private lemma exists_isLimit_liftCone [Algebra.IsAlgebraic k K] :
    ∃ (c : Cone (Over.lift ((finiteSubextensionDiagram k K).op ⋙ Scheme.Spec)
        (finiteSubextensionSpecToBase (k := k) K))) (_ : Nonempty (IsLimit c))
      (iK : c.pt ≅ Over.mk (Spec.algebraMap k K ≫ 𝟙 (Spec (.of k))))
      (iF : ∀ F : (FiniteSubextension k K)ᵒᵖ, (Over.lift ((finiteSubextensionDiagram k K).op ⋙
          Scheme.Spec)
          (finiteSubextensionSpecToBase (k := k) K)).obj F ≅
        Over.mk (Spec.algebraMap k F.unop.val ≫ 𝟙 (Spec (.of k)))),
      ∀ F : (FiniteSubextension k K)ᵒᵖ,
        specTowerOverHom F.unop.val K ≫ (iF F).inv = iK.inv ≫ c.π.app F := by
  let I := (FiniteSubextension k K)ᵒᵖ
  let D : I ⥤ Scheme.{u} := (finiteSubextensionDiagram k K).op ⋙ Scheme.Spec
  have hobj (F : I) := finiteSubextensionDiagram_obj k K F.unop
  let s := finiteSubextensionSpecToBase (k := k) K
  -- Up to `Spec F ≅ D.obj F`, `s` is the structure morphism `Spec F ⟶ Spec k`.
  let e (F : I) : D.obj F ≅ Spec (.of F.unop.val) := asIso (Spec.map (eqToHom (hobj F).symm))
  have he (F : I) : (e F).hom ≫ Spec.algebraMap k F.unop.val ≫ 𝟙 (Spec (.of k)) = s.app F := by
    simp only [e, asIso_hom, Category.comp_id, s, finiteSubextensionSpecToBase, Spec.map_comp]
  -- Lift the limit cone `Spec K` of the `Spec F` to schemes over `Spec k`.
  let c := finiteSubextensionSpecCone k K
  have hpt : c.pt = Spec (.of K) := finiteSubextensionSpecCone_pt k K
  have hc (F : I) : eqToHom hpt.symm ≫ c.π.app F ≫ (e F).hom = Spec.algebraMap F.unop.val K := by
    simpa only [e, asIso_hom, Spec.map_eqToHom] using finiteSubextensionSpecCone_π_app k K F.unop
  let p' : c.pt ⟶ Spec (.of k) := eqToHom hpt ≫ Spec.algebraMap k K ≫ 𝟙 (Spec (.of k))
  have hp : ∀ j, c.π.app j ≫ s.app j = p' := by
    intro j
    rw [← he, ← cancel_epi (eqToHom hpt.symm), reassoc_of% hc j]
    simp only [p', eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Spec.algebraMap_comp_algebraMap k _ K
  refine ⟨Over.liftCone D s c p' hp,
    ⟨Over.isLimitLiftCone D s c p' hp (isLimitFiniteSubextensionSpecCone k K)⟩,
    Over.isoMk (eqToIso hpt) (by simp [p']), fun F ↦ Over.isoMk (e F) (he F), fun F ↦ ?_⟩
  ext
  simp only [Over.comp_left, Over.homMk_left, Over.isoMk_inv_left, eqToIso.inv,
    Over.liftCone_π_app]
  rw [← hc F]
  simp

variable {K}

/-- **Line-bundle classes on `Y_K` descend to a finite subextension.** For `p : Y ⟶ Spec k`
quasi-compact and quasi-separated and an algebraic extension `K / k`, every line-bundle class on
`Y_K` is pulled back from `Y_F` for some finite subextension `F` of `K / k`. Indeed `Spec K` is the
limit of the spectra of the finite subextensions, and so is `Y_K` of the fibres `Y_F`, whose
Picard groups have colimit `Pic(Y_K)`. -/
theorem exists_pullback_fibreTowerMap_eq [Algebra.IsAlgebraic k K] [QuasiCompact p]
    [QuasiSeparated p] (b : LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 (Spec (.of k))) p)) :
    ∃ (F : IntermediateField k K) (_ : FiniteDimensional k F)
      (c : LineBundleClass (pullback (Spec.algebraMap k F ≫ 𝟙 (Spec (.of k))) p)),
      LineBundleClass.pullback (fibreTowerMap p F K) c = b := by
  let I := (FiniteSubextension k K)ᵒᵖ
  let D' := Over.lift ((finiteSubextensionDiagram k K).op ⋙ Scheme.Spec)
    (finiteSubextensionSpecToBase (k := k) K)
  obtain ⟨c₁, ⟨hc₁⟩, iK, iF, key⟩ := exists_isLimit_liftCone (k := k) K
  -- Base change along `p` preserves the limit, since `I` is connected.
  have : IsConnected I := IsCofiltered.isConnected I
  let hY := isLimitOfPreserves (Over.pullback p ⋙ Over.forget Y) hc₁
  -- The stages are quasi-compact and quasi-separated, with affine transition morphisms.
  have (i : I) : IsAffine (D'.obj i).left := inferInstanceAs (IsAffine (Spec _))
  have (i : I) : CompactSpace ((D' ⋙ Over.pullback p ⋙ Over.forget Y).obj i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (D'.obj i).hom p)
  have (i : I) : QuasiSeparatedSpace ((D' ⋙ Over.pullback p ⋙ Over.forget Y).obj i) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (D'.obj i).hom p)
  have {i j : I} (t : i ⟶ j) : IsAffineHom ((D' ⋙ Over.pullback p ⋙ Over.forget Y).map t) :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left p (D'.map t)).flip
      (isAffineHom_of_isAffine (D'.map t).left)
  -- Descend the class to a stage and transport it to the fibre `Y_F`.
  obtain ⟨i, c', hc'⟩ := hY.exists_lineBundleClass_pullback_eq (op ⟨⊥, inferInstance⟩)
    (LineBundleClass.pullback ((Over.pullback p).map iK.hom).left b)
  refine ⟨i.unop.val, i.unop.property,
    LineBundleClass.pullback ((Over.pullback p).map (iF i).inv).left c', ?_⟩
  -- The legs of the mapped cone are the base changes of the legs of `c₁`.
  have hc'' : LineBundleClass.pullback ((Over.pullback p).map (c₁.π.app i)).left c' =
      LineBundleClass.pullback ((Over.pullback p).map iK.hom).left b := hc'
  rw [LineBundleClass.pullback_comp, ← Over.comp_left, ← Functor.map_comp, key, Functor.map_comp,
    Over.comp_left, ← LineBundleClass.pullback_comp, hc'', LineBundleClass.pullback_comp,
    ← Over.comp_left, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Over.id_left]
  exact LineBundleClass.pullback_id b

end Limit

section Restriction

variable (L K : Type u) [Field L] [Field K] [Algebra k L] [Algebra k K] [Algebra L K]
  [IsScalarTower k L K] [GeometricallyIntegral p] [UniversallyClosed p] [QuasiSeparated p]

/-- Restricting a `k`-point of the relative Picard sheaf to `Spec K` and to `Spec L`, for a tower
`k → L → K` over which `Y` has rational points, the line-bundle class on `Y_K` representing the
first is the pullback of the one on `Y_L` representing the second. -/
private lemma relativePicardFppfSheafObjMulEquivOfSection_map_eq_pullback
    (sL : Spec (.of L) ⟶ pullback (Spec.algebraMap k L) p) (hsL : sL ≫ pullback.fst _ p = 𝟙 _)
    (sK : Spec (.of K) ⟶ pullback (Spec.algebraMap k K) p) (hsK : sK ≫ pullback.fst _ p = 𝟙 _)
    (x : Multiplicative (picardSheafPoints p)) :
    relativePicardFppfSheafObjMulEquivOfSection p (Spec.algebraMap k K ≫ 𝟙 _) sK hsK
        (.ofAdd ((relativePicardFppfSheaf p).obj.map (Over.homMk (Spec.algebraMap k K) :
          Over.mk (Spec.algebraMap k K ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op x.toAdd)) =
      LineBundleClass.pullback (fibreTowerMap p L K)
        (relativePicardFppfSheafObjMulEquivOfSection p (Spec.algebraMap k L ≫ 𝟙 _) sL hsL
          (.ofAdd ((relativePicardFppfSheaf p).obj.map (Over.homMk (Spec.algebraMap k L) :
            Over.mk (Spec.algebraMap k L ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op x.toAdd))) := by
  have h : (Over.homMk (Spec.algebraMap k K) :
      Over.mk (Spec.algebraMap k K ≫ 𝟙 _) ⟶ Over.mk (𝟙 (Spec (.of k)))) =
        specTowerOverHom L K ≫ (Over.homMk (Spec.algebraMap k L) :
          Over.mk (Spec.algebraMap k L ≫ 𝟙 _) ⟶ Over.mk (𝟙 (Spec (.of k)))) := by
    ext
    exact (Spec.algebraMap_comp_algebraMap k L K).symm
  rw [h, op_comp, Functor.map_comp]
  exact relativePicardFppfSheafObjMulEquivOfSection_map p (Spec.algebraMap k L ≫ 𝟙 _) sL hsL sK hsK
    (specTowerOverHom L K)
    (.ofAdd ((relativePicardFppfSheaf p).obj.map (Over.homMk (Spec.algebraMap k L) :
      Over.mk (Spec.algebraMap k L ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op x.toAdd))

end Restriction

section Galois

variable {K : Type u} [Field K] [Algebra k K] {E₀ : IntermediateField k K}
  (s₀ : Spec (.of E₀) ⟶ pullback (Spec.algebraMap k E₀) p)
  (hs₀ : s₀ ≫ pullback.fst (Spec.algebraMap k E₀) p = 𝟙 _)

/-- The `L`-point of `Y_L` given by an `E₀`-point, for intermediate fields `E₀ ≤ L`. -/
private def sectionOfLE {L : IntermediateField k K} (h : E₀ ≤ L) :
    Spec (.of L) ⟶ pullback (Spec.algebraMap k L) p :=
  letI : Algebra E₀ L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower k E₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  sectionOfTower p L s₀ hs₀

private lemma sectionOfLE_fst {L : IntermediateField k K} (h : E₀ ≤ L) :
    sectionOfLE p s₀ hs₀ h ≫ pullback.fst _ p = 𝟙 _ :=
  letI : Algebra E₀ L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower k E₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  sectionOfTower_fst p L s₀ hs₀

variable [GeometricallyIntegral p] [UniversallyClosed p] [QuasiSeparated p]

/-- The class on `Y_K` representing the restriction of a `k`-point of the relative Picard sheaf to
`Spec K`. -/
private def toLineBundleClass :
    Multiplicative (picardSheafPoints p) →*
      LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 (Spec (.of k))) p) :=
  (relativePicardFppfSheafObjMulEquivOfSection p (Spec.algebraMap k K ≫ 𝟙 _)
    (sectionOfTower p K s₀ hs₀) (sectionOfTower_fst p K s₀ hs₀)).toMonoidHom.comp
    (AddMonoidHom.toMultiplicative ((relativePicardFppfSheaf p).obj.map
      (Over.homMk (Spec.algebraMap k K) :
        Over.mk (Spec.algebraMap k K ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op).hom)

private lemma toLineBundleClass_eq (L : IntermediateField k K) [FiniteDimensional k L]
    [IsGalois k L] (h : E₀ ≤ L) (x : Multiplicative (picardSheafPoints p)) :
    toLineBundleClass p s₀ hs₀ x = LineBundleClass.pullback (fibreTowerMap p L K)
      (picardSheafPointsMulEquivGaloisInvariants L (L ≃ₐ[k] L) p (sectionOfLE p s₀ hs₀ h)
        (sectionOfLE_fst p s₀ hs₀ h) x) := by
  rw [coe_picardSheafPointsMulEquivGaloisInvariants_apply]
  exact relativePicardFppfSheafObjMulEquivOfSection_map_eq_pullback p L K _ _ _ _ x

variable [IsGalois k K] [FiniteDimensional k E₀]

private lemma toLineBundleClass_mem (x : Multiplicative (picardSheafPoints p)) :
    toLineBundleClass p s₀ hs₀ x ∈ lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _) := by
  let L := IntermediateField.normalClosure k E₀ K
  refine mem_lineBundleClassGaloisInvariants.2 fun σ ↦ ?_
  rw [toLineBundleClass_eq p s₀ hs₀ L (IntermediateField.le_normalClosure E₀),
    pullback_specComapOverHom_pullback_fibreTowerMap p L K σ (σ.restrictNormal L)
      (fun y ↦ (AlgEquiv.restrictNormal_commutes σ L y).symm),
    mem_lineBundleClassGaloisInvariants.1
      (picardSheafPointsMulEquivGaloisInvariants L (L ≃ₐ[k] L) p _ _ x).property]

/-- The restriction `Pic_{Y/k}(k) → Pic(Y_K)^{Gal(K/k)}`, as a homomorphism. -/
private def toGaloisInvariants :
    Multiplicative (picardSheafPoints p) →* lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _) :=
  (toLineBundleClass p s₀ hs₀).codRestrict _ (toLineBundleClass_mem p s₀ hs₀)

private lemma injective_toGaloisInvariants :
    Function.Injective (toGaloisInvariants p s₀ hs₀) := by
  let L := IntermediateField.normalClosure k E₀ K
  have h := IntermediateField.le_normalClosure E₀
  intro x y hxy
  have hxy' := congrArg Subtype.val hxy
  simp only [toGaloisInvariants, MonoidHom.codRestrict_apply,
    toLineBundleClass_eq p s₀ hs₀ L h] at hxy'
  exact (picardSheafPointsMulEquivGaloisInvariants L (L ≃ₐ[k] L) p _ _).injective
    (Subtype.ext (pullback_fibreTowerMap_injective p L K hxy'))

private lemma surjective_toGaloisInvariants :
    Function.Surjective (toGaloisInvariants p s₀ hs₀) := by
  intro b
  obtain ⟨F, _, c, hc⟩ := exists_pullback_fibreTowerMap_eq p b.val
  let L := IntermediateField.normalClosure k (F ⊔ E₀ : IntermediateField k K) K
  have hFL : F ≤ L := le_sup_left.trans (IntermediateField.le_normalClosure _)
  have hEL : E₀ ≤ L := le_sup_right.trans (IntermediateField.le_normalClosure _)
  let : Algebra F L := (IntermediateField.inclusion hFL).toRingHom.toAlgebra
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- The class `c` on `Y_F`, pulled back to the Galois stage `Y_L`, is `Gal(L/k)`-invariant,
  -- because its pullback `b` to `Y_K` is `Gal(K/k)`-invariant and every element of `Gal(L/k)`
  -- extends to `K`.
  let cL := LineBundleClass.pullback (fibreTowerMap p F L) c
  have hcL : LineBundleClass.pullback (fibreTowerMap p L K) cL = b.val := by
    rw [LineBundleClass.pullback_comp, fibreTowerMap_comp_fibreTowerMap, hc]
  have hmem : cL ∈ lineBundleClassGaloisInvariants p L (L ≃ₐ[k] L) (𝟙 _) :=
    mem_lineBundleClassGaloisInvariants.2 fun τ ↦ pullback_fibreTowerMap_injective p L K (by
      rw [← pullback_specComapOverHom_pullback_fibreTowerMap p L K (τ.liftNormal K) τ
        (fun y ↦ AlgEquiv.liftNormal_commutes τ K y), hcL]
      exact mem_lineBundleClassGaloisInvariants.1 b.property _)
  let e := picardSheafPointsMulEquivGaloisInvariants L (L ≃ₐ[k] L) p (sectionOfLE p s₀ hs₀ hEL)
    (sectionOfLE_fst p s₀ hs₀ hEL)
  refine ⟨e.symm ⟨cL, hmem⟩, Subtype.ext ?_⟩
  simp only [toGaloisInvariants, MonoidHom.codRestrict_apply,
    toLineBundleClass_eq p s₀ hs₀ L hEL]
  rw [show e (e.symm ⟨cL, hmem⟩) = ⟨cL, hmem⟩ from e.apply_symm_apply _]
  exact hcL

/-- **The `k`-points of the relative Picard sheaf as Galois-invariant classes over a Galois
extension.** Let `p : Y ⟶ Spec k` be geometrically integral, universally closed and
quasi-separated, and let `K / k` be a Galois extension, possibly infinite, such as a separable
closure of `k`. If `Y` has a rational point over some finite subextension `E₀` of `K / k`, then the
`k`-points `picardSheafPoints p = Pic_{Y/k}(k)`, the `k`-rational divisor classes, written
multiplicatively, form the group `Pic(Y_K)^{Gal(K/k)}` of `Gal(K/k)`-invariant line-bundle classes
on `Y_K = Spec K ×_k Y`. A `k`-point is sent to the class on `Y_K` representing its restriction to
`Spec K` (`coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_apply`).

For a finite Galois extension this is `picardSheafPointsMulEquivGaloisInvariants`. -/
def picardSheafPointsMulEquivGaloisInvariantsOfIsGalois :
    Multiplicative (picardSheafPoints p) ≃* lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _) :=
  MulEquiv.ofBijective (toGaloisInvariants p s₀ hs₀)
    ⟨injective_toGaloisInvariants p s₀ hs₀, surjective_toGaloisInvariants p s₀ hs₀⟩

/-- `picardSheafPointsMulEquivGaloisInvariantsOfIsGalois` sends a `k`-point of the relative
Picard sheaf to the line-bundle class on `Y_K` representing its restriction to `Spec K`, read
through any `K`-rational point `s` of `Y_K`. -/
lemma coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_apply
    (s : Spec (.of K) ⟶ pullback (Spec.algebraMap k K) p) (hs : s ≫ pullback.fst _ p = 𝟙 _)
    (x : Multiplicative (picardSheafPoints p)) :
    (picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₀ hs₀ x :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 _) p)) =
      relativePicardFppfSheafObjMulEquivOfSection p (Spec.algebraMap k K ≫ 𝟙 _) s hs
        (.ofAdd ((relativePicardFppfSheaf p).obj.map (Over.homMk (Spec.algebraMap k K) :
          Over.mk (Spec.algebraMap k K ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op x.toAdd)) := by
  rw [relativePicardFppfSheafObjMulEquivOfSection_eq p (Spec.algebraMap k K ≫ 𝟙 _) s hs
    (sectionOfTower p K s₀ hs₀) (sectionOfTower_fst p K s₀ hs₀)]
  -- Both sides are the restriction to `Spec K` read through the same rational point.
  rfl

/-- The class `picardSheafPointsMulEquivGaloisInvariantsOfIsGalois` attaches to a `k`-point is the
pullback along `Y_K ⟶ Y_L` of the class the finite Galois stage `L` attaches to it, for every
finite Galois extension `L / k` inside `K` over which `Y` has a rational point. -/
lemma coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_eq_pullback (L : Type u) [Field L]
    [Algebra k L] [Algebra L K] [IsScalarTower k L K] [FiniteDimensional k L] [IsGalois k L]
    (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L) p) (hs : s ≫ pullback.fst _ p = 𝟙 _)
    (x : Multiplicative (picardSheafPoints p)) :
    (picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₀ hs₀ x :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 _) p)) =
      LineBundleClass.pullback (fibreTowerMap p L K)
        (picardSheafPointsMulEquivGaloisInvariants L (L ≃ₐ[k] L) p s hs x) := by
  rw [coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_apply p s₀ hs₀
    (sectionOfTower p K s hs) (sectionOfTower_fst p K s hs),
    coe_picardSheafPointsMulEquivGaloisInvariants_apply]
  exact relativePicardFppfSheafObjMulEquivOfSection_map_eq_pullback p L K _ _ _ _ x

/-- The `k`-point of the relative Picard sheaf corresponding to a `Gal(K/k)`-invariant
line-bundle class `a` on `Y_K` restricts over `Spec K` to the section represented by `a`. -/
@[simp]
lemma map_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_symm_apply
    (a : lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _)) :
    (relativePicardFppfSheaf p).obj.map
        (Over.homMk (Spec.algebraMap k K) :
          Over.mk (Spec.algebraMap k K ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op
        ((picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₀ hs₀).symm a).toAdd =
      (relativePicardToFppfSheaf p).app (op (Over.mk (Spec.algebraMap k K ≫ 𝟙 _)))
        (relativePicardAddPresheafMk p _ a.val) := by
  have h := coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_apply p s₀ hs₀
    (sectionOfTower p K s₀ hs₀) (sectionOfTower_fst p K s₀ hs₀)
    ((picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₀ hs₀).symm a)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]
  exact (relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection p
    (Spec.algebraMap k K ≫ 𝟙 _) (sectionOfTower p K s₀ hs₀) (sectionOfTower_fst p K s₀ hs₀) _).symm

/-- **Line bundles on `Y` go to their pullbacks.** Under
`picardSheafPointsMulEquivGaloisInvariantsOfIsGalois`, the `k`-point given by a line-bundle class
`a` on `Y` corresponds to the pullback of `a` to `Y_K`. So the inclusion `Pic(Y) ⊆ Pic_{Y/k}(k)`
becomes pullback `Pic(Y) → Pic(Y_K)^{Gal(K/k)}`. -/
lemma coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_ofLineBundleClass
    (a : LineBundleClass Y) :
    (picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p s₀ hs₀
        (.ofAdd (picardSheafPoints.ofLineBundleClass p (.ofMul a))) :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 _) p)) =
      LineBundleClass.pullback (pullback.snd (Spec.algebraMap k K ≫ 𝟙 _) p) a := by
  rw [coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_apply p s₀ hs₀
      (sectionOfTower p K s₀ hs₀) (sectionOfTower_fst p K s₀ hs₀), toAdd_ofAdd,
    picardSheafPoints.map_ofLineBundleClass, toMul_ofMul,
    ← relativePicardFppfSheafObjMulEquivOfSection_symm_apply p (Spec.algebraMap k K ≫ 𝟙 _)
      (sectionOfTower p K s₀ hs₀) (sectionOfTower_fst p K s₀ hs₀),
    MulEquiv.apply_symm_apply]
  dsimp only [unop_op, Over.mk_hom]

end Galois

section SeparableClosure

variable (K : Type u) [Field K] [Algebra k K] [IsSepClosure k K] [IsProper p]
  [SmoothOfRelativeDimension 1 p] [GeometricallyIntegral p]

/-- A smooth proper geometrically integral curve over `k` has a rational point over some finite
subextension of a separable closure `K` of `k`. -/
theorem exists_finiteDimensional_section_of_isSepClosure :
    ∃ (E : IntermediateField k K) (_ : FiniteDimensional k E)
      (s : Spec (.of E) ⟶ pullback (Spec.algebraMap k E) p), s ≫ pullback.fst _ p = 𝟙 _ := by
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : IsProper (Y ↘ Spec (.of k)) := ‹IsProper p›
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 p›
  -- A closed point `x` with residue field finite and separable over `k` embeds into `K`.
  obtain ⟨x, _, _⟩ := Y.exists_finiteDimensional_residueField_and_isSeparable (k := k)
  have : IsSepClosed K := IsSepClosure.sep_closed k
  let φ : Y.residueField x →ₐ[k] K := IsSepClosed.lift
  let ψ := φ.equivFieldRange
  have hψ : Spec.map (CommRingCat.ofHom ψ.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Y.residueField x))) =
        Spec.algebraMap k φ.fieldRange := by
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact congrArg Subtype.val (ψ.commutes a)
  refine ⟨φ.fieldRange, ψ.toLinearEquiv.finiteDimensional,
    pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom ψ.toAlgHom.toRingHom) ≫
      Y.fromSpecResidueField x) ?_, pullback.lift_fst _ _ _⟩
  rw [Category.id_comp, Category.assoc, ← hψ]
  congr 1
  exact (Y.fromSpecResidueField_comp_over (k := k) x).symm

/-- **The `k`-points of the relative Picard sheaf of a curve as invariant classes over a separable
closure.** For a smooth proper geometrically integral curve `p : Y ⟶ Spec k` and a separable
closure `K` of `k`, the `k`-points `picardSheafPoints p = Pic_{Y/k}(k)`, the `k`-rational divisor
classes, written multiplicatively, form the group `Pic(Y_K)^{Gal(K/k)}` of Galois-invariant
line-bundle classes on `Y_K`, although `Y` need not have a `k`-rational point. This is
`picardSheafPointsMulEquivGaloisInvariantsOfIsGalois` at a rational point of `Y` over a finite
subextension of `K` (`exists_finiteDimensional_section_of_isSepClosure`); its characteristic
lemmas apply to it. -/
def picardSheafPointsMulEquivSepClosureInvariants :
    Multiplicative (picardSheafPoints p) ≃* lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _) :=
  have h := exists_finiteDimensional_section_of_isSepClosure p K
  have := h.choose_spec.choose
  picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec

/-- `picardSheafPointsMulEquivSepClosureInvariants` sends a `k`-point of the relative Picard
sheaf to the line-bundle class on `Y_K` representing its restriction to `Spec K`, read through any
`K`-rational point `s` of `Y_K`. -/
lemma coe_picardSheafPointsMulEquivSepClosureInvariants_apply
    (s : Spec (.of K) ⟶ pullback (Spec.algebraMap k K) p) (hs : s ≫ pullback.fst _ p = 𝟙 _)
    (x : Multiplicative (picardSheafPoints p)) :
    (picardSheafPointsMulEquivSepClosureInvariants p K x :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 _) p)) =
      relativePicardFppfSheafObjMulEquivOfSection p (Spec.algebraMap k K ≫ 𝟙 _) s hs
        (.ofAdd ((relativePicardFppfSheaf p).obj.map (Over.homMk (Spec.algebraMap k K) :
          Over.mk (Spec.algebraMap k K ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)).op x.toAdd)) :=
  have h := exists_finiteDimensional_section_of_isSepClosure p K
  have := h.choose_spec.choose
  coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_apply p
    h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec s hs x

end SeparableClosure

end

end TauCeti.AlgebraicGeometry
