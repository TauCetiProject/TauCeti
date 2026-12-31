/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Basic
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.RingTheory.WeilRestriction.Smooth
public import TauCeti.RingTheory.LocalRing.ResidueField.BaseChange

/-!
# Weil restriction of smooth integral models

Let `O → O'` be a finite projective extension of commutative rings, let `K` be a commutative
`O`-algebra, and let `K' = K ⊗[O] O'`, as expressed by `Algebra.IsPushout O O' K K'`. The basic
example is a finite extension `O ⊆ O'` of discrete valuation rings with fraction fields `K ⊆ K'`.
Let `𝒢` be a smooth affine `O'`-model of an affine group `G` of finite type over `K'`. Then
`Res_{O'/O} 𝒢` is a smooth affine `O`-model of `Res_{K'/K} G`: Weil restriction preserves
smoothness and finite type, and it commutes with the base change along `O → K`
(`TauCeti.Algebra.WeilRestriction.baseChangeBialgEquiv`).

Under the identification `(Res_{K'/K} G)(K) = G(K')` of rational points, the integral points
`(Res_{O'/O} 𝒢)(O)` of the restricted model are the integral points `𝒢(O')` of the given one. This
allows questions about the subgroup `𝒢(O') ≤ G(K')` to be treated over the smaller base `O`.

When `O` and `O'` are local and `O'` is unramified over `O`, the residue field `κ'` of `O'` is the
base change of `O'` along the residue field `κ` of `O`, so the special fiber of `Res_{O'/O} 𝒢` is
`Res_{κ'/κ}` of the special fiber of `𝒢`. For a general extension `κ ⊗[O] O'` need not be reduced,
and the special fiber is the Weil restriction along `κ → κ ⊗[O] O'`.

## Main declarations

* `TauCeti.IntegralModel.SmoothModel.weilRestriction`: the model `Res_{O'/O} 𝒢` of `Res_{K'/K} G`,
  functorial in `𝒢` by `SmoothModel.Hom.weilRestriction`.
* `TauCeti.IntegralModel.SmoothModel.basePointsMulEquiv_integralPointsHom`: the homomorphism
  `(Res_{O'/O} 𝒢)(O) → (Res_{K'/K} G)(K)` is `𝒢(O') → G(K')`.
* `TauCeti.IntegralModel.SmoothModel.mem_integralPoints_weilRestriction_iff`: a rational point of
  `Res_{K'/K} G` is integral for `Res_{O'/O} 𝒢` exactly when the corresponding point of `G(K')` is
  integral for `𝒢`.
* `TauCeti.IntegralModel.SmoothModel.specialFiberWeilRestrictionIso`: the special fiber of
  `Res_{O'/O} 𝒢` for an unramified extension of local rings.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984),
  §1.5.
* B. Edixhoven, *Néron models and tame ramification*, Compositio Math. 81 (1992),
  2.4, p. 292.
* M. Kisin, G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), proof of Proposition 1.3.3 and Proposition 1.3.9,
  pp. 142–143.
-/

public section

open CategoryTheory TauCeti.Algebra
open scoped TensorProduct

namespace TauCeti.IntegralModel

universe u

variable {O O' K K' : Type u} [CommRing O] [CommRing O'] [CommRing K] [CommRing K']
  [Algebra O O'] [Algebra O K] [Algebra O' K'] [Algebra K K'] [Algebra O K']
  [IsScalarTower O O' K'] [IsScalarTower O K K'] [Algebra.IsPushout O O' K K']
  [Module.Finite O O'] [Module.Projective O O']

namespace SmoothModel

section Def

variable (O K) [hfin : Module.Finite K K'] [hproj : Module.Projective K K']
  {H : FiniteTypeCommHopfAlgCat.{u, u} K'} (𝒢 : SmoothModel O' K' H)

/-- **The Weil restriction of a smooth integral model.** For a finite projective extension `O → O'`
with `K' = K ⊗[O] O'` and a smooth affine `O'`-model `𝒢` of `G`, this is the smooth affine
`O`-model `Res_{O'/O} 𝒢` of `Res_{K'/K} G`. Its generic fiber is identified by the base change
isomorphism `K ⊗[O] Res_{O'/O} O'[𝒢] ≅ Res_{K'/K} (K' ⊗[O'] O'[𝒢])`, followed by `Res_{K'/K}` of the
generic fiber isomorphism of `𝒢`. The hypotheses on `K → K'` follow from those on `O → O'`; they
are needed to state that `Res_{K'/K} G` is a group. -/
@[expose] noncomputable def weilRestriction :
    SmoothModel O K (.of K (WeilRestriction K K' H)) where
  coord := .of O (WeilRestriction O O' 𝒢.coord)
  smooth := inferInstanceAs (Algebra.Smooth O (WeilRestriction O O' 𝒢.coord))
  genericFiberIso := ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk
    ((WeilRestriction.baseChangeBialgEquiv O O' 𝒢.coord K K' hfin hproj).trans
      (WeilRestriction.mapBialgEquiv K K'
        (_root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)))))

/-- The coordinate algebra of `Res_{O'/O} 𝒢` is the Weil restriction of that of `𝒢`. -/
@[simp]
theorem weilRestriction_coord :
    (𝒢.weilRestriction O K).coord = .of O (WeilRestriction O O' 𝒢.coord) := rfl

/-- The generic fiber isomorphism of `Res_{O'/O} 𝒢` is the base change isomorphism
`WeilRestriction.baseChangeBialgEquiv` followed by the Weil restriction of the generic fiber
isomorphism of `𝒢`. -/
theorem toBialgHom_weilRestriction_genericFiberIso_hom :
    FiniteTypeCommHopfAlgCat.toBialgHom (𝒢.weilRestriction O K).genericFiberIso.hom =
      (WeilRestriction.mapBialgHom K K'
        (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom)).comp
        (WeilRestriction.baseChangeBialgEquiv O O' 𝒢.coord K K' hfin hproj).toBialgHom := by
  -- the morphism underlying the isomorphism built from a bialgebra equivalence is that equivalence
  refine BialgEquiv.trans_toBialgHom.trans ?_
  rw [WeilRestriction.mapBialgEquiv_toBialgHom,
    FiniteTypeCommHopfAlgCat.toBialgHom_ofIso_ι_mapIso]

-- The map `O' ⊗[O] O → O' ⊗[O] K ≃ K' ⊗[K] K` induced by `O → K` is `O' → K'`, under the unitors
-- `O' ⊗[O] O ≃ O'` and `K' ⊗[K] K ≃ K'`.
omit hfin hproj [Module.Finite O O'] [Module.Projective O O'] in
private theorem rid_cancelBaseChangeAlg_symm_lTensor_ofId (z : O' ⊗[O] O) :
    Algebra.TensorProduct.rid K K' K' ((Algebra.IsPushout.cancelBaseChangeAlg O O' K K' K).symm
      (Algebra.TensorProduct.lTensor (S := O') O' (Algebra.ofId O K) z)) =
      algebraMap O' K' (Algebra.TensorProduct.rid O O' O' z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b r => simp [Algebra.ofId_apply, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

/-- **Integral points of the Weil restriction.** Under the identifications
`(Res_{O'/O} 𝒢)(O) = 𝒢(O')` and `(Res_{K'/K} G)(K) = G(K')`, the homomorphism
`(Res_{O'/O} 𝒢)(O) → (Res_{K'/K} G)(K)` is `𝒢(O') → G(K')`. -/
theorem basePointsMulEquiv_integralPointsHom (x : WithConv (WeilRestriction O O' 𝒢.coord →ₐ[O] O)) :
    WeilRestriction.basePointsMulEquiv K K' H ((𝒢.weilRestriction O K).integralPointsHom x) =
      𝒢.integralPointsHom (WeilRestriction.basePointsMulEquiv O O' 𝒢.coord x) := by
  -- compare the two points of `G(K')` after pulling them back along the generic fiber isomorphism
  -- `γ` of `𝒢`, where they are determined by their values at the elements `1 ⊗ a`
  let y := (𝒢.weilRestriction O K).integralPointsHom x
  let γ : K' ⊗[O'] 𝒢.coord →ₐc[K'] H := FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom
  let e := WeilRestriction.baseChangeBialgEquiv O O' 𝒢.coord K K' hfin hproj
  -- the point `y` restricts to the base change of `x` on the coordinate algebra of `Res 𝒢`
  have hy : (AlgHom.baseChangePointsMulEquiv (k := O)).symm (BialgHom.mapDomain e.toBialgHom
      (BialgHom.mapDomain (WeilRestriction.mapBialgHom K K' γ) y)) =
        AlgHom.mapValue (Algebra.ofId O K) x := by
    refine WithConv.ofConv_injective (AlgHom.ext fun w ↦ ?_)
    have h := (𝒢.weilRestriction O K).integralPointsHom_apply x w
    rw [toBialgHom_weilRestriction_genericFiberIso_hom] at h
    rw [AlgHom.baseChangePointsMulEquiv_symm_apply, BialgHom.mapDomain_apply,
      BialgHom.mapDomain_apply, AlgHom.mapValue_apply]
    exact h
  have key (a : 𝒢.coord) : (WeilRestriction.basePointsMulEquiv K K' H y).ofConv (γ (1 ⊗ₜ[O'] a)) =
      algebraMap O' K' ((WeilRestriction.basePointsMulEquiv O O' 𝒢.coord x).ofConv a) := by
    have h := WeilRestriction.pointsMulEquiv_mapDomain_baseChangeBialgEquiv (A := O) (B := O')
      (H := 𝒢.coord) (T := K) (hfin := hfin) (hproj := hproj)
      (BialgHom.mapDomain (WeilRestriction.mapBialgHom K K' γ) y) a
    rw [hy, WeilRestriction.pointsMulEquiv_mapValue_apply, ← AlgEquiv.symm_apply_eq,
      WeilRestriction.pointsMulEquiv_mapDomain_mapBialgHom, BialgHom.mapDomain_apply] at h
    rw [WeilRestriction.basePointsMulEquiv_apply, WeilRestriction.basePointsMulEquiv_apply,
      ← rid_cancelBaseChangeAlg_symm_lTensor_ofId (O := O) (K := K), h]
    rfl
  have hγ : (WeilRestriction.basePointsMulEquiv K K' H y).ofConv.comp
        (γ : K' ⊗[O'] 𝒢.coord →ₐ[K'] H) =
      (𝒢.integralPointsHom (WeilRestriction.basePointsMulEquiv O O' 𝒢.coord x)).ofConv.comp
        (γ : K' ⊗[O'] 𝒢.coord →ₐ[K'] H) :=
    Algebra.TensorProduct.ext_ring (AlgHom.ext fun a ↦
      (key a).trans (𝒢.integralPointsHom_apply _ a).symm)
  refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
  obtain ⟨t, rfl⟩ : ∃ t, γ t = h :=
    ⟨_, FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply 𝒢.genericFiberIso h⟩
  exact DFunLike.congr_fun hγ t

/-- **The integral points of `Res_{O'/O} 𝒢` are those of `𝒢`**, under the identification
`(Res_{K'/K} G)(K) = G(K')`. -/
theorem integralPoints_weilRestriction :
    (𝒢.weilRestriction O K).integralPoints =
      𝒢.integralPoints.comap (WeilRestriction.basePointsMulEquiv K K' H).toMonoidHom := by
  rw [← range_integralPointsHom, ← range_integralPointsHom]
  ext g
  simp only [Subgroup.mem_comap, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (𝒢.basePointsMulEquiv_integralPointsHom O K x).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨(WeilRestriction.basePointsMulEquiv O O' 𝒢.coord).symm x,
      (WeilRestriction.basePointsMulEquiv K K' H).injective ?_⟩
    rw [basePointsMulEquiv_integralPointsHom, MulEquiv.apply_symm_apply, hx]

/-- A rational point `g` of `Res_{K'/K} G` is integral for `Res_{O'/O} 𝒢` exactly when the point of
`G(K')` corresponding to `g` is integral for `𝒢`. -/
theorem mem_integralPoints_weilRestriction_iff (g : WithConv (WeilRestriction K K' H →ₐ[K] K)) :
    g ∈ (𝒢.weilRestriction O K).integralPoints ↔
      WeilRestriction.basePointsMulEquiv K K' H g ∈ 𝒢.integralPoints := by
  rw [integralPoints_weilRestriction, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]

/-- The identification `(Res_{K'/K} G)(K) = G(K')` carries the integral points of `Res_{O'/O} 𝒢`
onto those of `𝒢`. -/
theorem map_integralPoints_weilRestriction :
    (𝒢.weilRestriction O K).integralPoints.map
      (WeilRestriction.basePointsMulEquiv K K' H).toMonoidHom = 𝒢.integralPoints := by
  rw [integralPoints_weilRestriction]
  exact Subgroup.map_comap_eq_self_of_surjective
    (WeilRestriction.basePointsMulEquiv K K' H).surjective _

end Def

section Functoriality

variable (O K) [hfin : Module.Finite K K'] [hproj : Module.Projective K K']
  {H : FiniteTypeCommHopfAlgCat.{u, u} K'} {𝒢 𝒢' 𝒢'' : SmoothModel O' K' H}

/-- The Weil restriction of a morphism of smooth models, `Res_{O'/O} 𝒢' → Res_{O'/O} 𝒢` for a
morphism `𝒢' → 𝒢`. On coordinate algebras it is `WeilRestriction.mapBialgHom`. -/
noncomputable def Hom.weilRestriction (f : Hom 𝒢 𝒢') :
    Hom (𝒢.weilRestriction O K) (𝒢'.weilRestriction O K) :=
  CostructuredArrow.homMk
    (FiniteTypeCommHopfAlgCat.ofHom
      (WeilRestriction.mapBialgHom O O' (FiniteTypeCommHopfAlgCat.toBialgHom f.left))) <| by
    -- both sides are the naturality of the two isomorphisms making up the generic fiber isomorphism
    refine FiniteTypeCommHopfAlgCat.hom_ext ?_
    have h := congrArg (WeilRestriction.mapBialgHom K K') f.toBialgHom_genericFiberIso_hom_comp
    rw [WeilRestriction.mapBialgHom_comp] at h
    have h' := WeilRestriction.baseChangeBialgEquiv_naturality (A := O) (A' := K) (B' := K')
      (hfin := hfin) (hproj := hproj) (FiniteTypeCommHopfAlgCat.toBialgHom f.left)
    rw [FiniteTypeCommHopfAlgCat.toBialgHom_comp, FiniteTypeCommHopfAlgCat.baseChangeFunctor_map,
      FiniteTypeCommHopfAlgCat.toBialgHom_baseChangeMap]
    refine Eq.trans ?_ (𝒢.toBialgHom_weilRestriction_genericFiberIso_hom O K).symm
    refine (congrArg (BialgHom.comp · _)
      (𝒢'.toBialgHom_weilRestriction_genericFiberIso_hom O K)).trans ?_
    rw [← h, BialgHom.comp_assoc]
    exact (BialgHom.comp_assoc _ _ _).trans (congrArg _ h')

/-- The Hopf map underlying the Weil restriction of a morphism of models. -/
@[simp]
theorem Hom.toBialgHom_weilRestriction_left (f : Hom 𝒢 𝒢') :
    FiniteTypeCommHopfAlgCat.toBialgHom (f.weilRestriction O K).left =
      WeilRestriction.mapBialgHom O O' (FiniteTypeCommHopfAlgCat.toBialgHom f.left) := (rfl)

/-- The Weil restriction of the identity morphism of a model is the identity. -/
@[simp]
theorem Hom.weilRestriction_id :
    Hom.weilRestriction O K (𝟙 𝒢.toCostructuredArrow) =
      𝟙 (𝒢.weilRestriction O K).toCostructuredArrow :=
  CostructuredArrow.hom_ext _ _ <| FiniteTypeCommHopfAlgCat.hom_ext <| by
    rw [Hom.toBialgHom_weilRestriction_left]
    exact WeilRestriction.mapBialgHom_id

/-- The Weil restriction of morphisms of models respects composition. -/
theorem Hom.weilRestriction_comp (f : Hom 𝒢 𝒢') (g : Hom 𝒢' 𝒢'') :
    Hom.weilRestriction O K (f ≫ g) = f.weilRestriction O K ≫ g.weilRestriction O K :=
  CostructuredArrow.hom_ext _ _ <| FiniteTypeCommHopfAlgCat.hom_ext <| by
    rw [Hom.toBialgHom_weilRestriction_left]
    exact WeilRestriction.mapBialgHom_comp _ _

end Functoriality

section SpecialFiber

variable (O K) [hfin : Module.Finite K K'] [hproj : Module.Projective K K']
  [IsLocalRing O] [IsLocalRing O'] [IsLocalHom (algebraMap O O')] [Algebra.FormallyUnramified O O']
  {H : FiniteTypeCommHopfAlgCat.{u, u} K'} (𝒢 : SmoothModel O' K' H)

/-- **The special fiber of `Res_{O'/O} 𝒢` for an unramified extension.** Let `O → O'` be a finite
projective unramified local extension of local rings, with residue fields `κ` and `κ'`. Then the
special fiber of `Res_{O'/O} 𝒢` is `Res_{κ'/κ}` of the special fiber of `𝒢`. -/
noncomputable def specialFiberWeilRestrictionIso :
    (𝒢.weilRestriction O K).specialFiber ≅
      .of (IsLocalRing.ResidueField O) (WeilRestriction (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField O') 𝒢.specialFiber) :=
  have := Algebra.FormallyUnramified.isPushout_residueField (R := O) (S := O')
  ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk
    (WeilRestriction.baseChangeBialgEquiv O O' 𝒢.coord
      (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O')))

/-- The Hopf map underlying `SmoothModel.specialFiberWeilRestrictionIso` is the base change
isomorphism `WeilRestriction.baseChangeBialgEquiv` along `O → κ`. -/
theorem toBialgHom_specialFiberWeilRestrictionIso_hom :
    have := Algebra.FormallyUnramified.isPushout_residueField (R := O) (S := O')
    FiniteTypeCommHopfAlgCat.toBialgHom (𝒢.specialFiberWeilRestrictionIso O K).hom =
      (WeilRestriction.baseChangeBialgEquiv O O' 𝒢.coord
        (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O')).toBialgHom :=
  (rfl)

end SpecialFiber

end SmoothModel

end TauCeti.IntegralModel
