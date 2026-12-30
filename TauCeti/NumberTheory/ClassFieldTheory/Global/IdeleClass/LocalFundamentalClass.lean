/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Invariant
public import TauCeti.NumberTheory.ClassFieldTheory.Local.FundamentalClass
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
public import TauCeti.RepresentationTheory.Rep.OfMulDistribMulAction
import TauCeti.NumberTheory.ClassFieldTheory.Global.ConcentratedIdele
import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The local and the global fundamental class

Let `L/K` be a finite Galois extension of number fields, `v` a finite place of `K` and `w` a place
of `L` above `v`. The Galois group of `L_w/K_v` acts on the idele class group `C_L` through its
restriction to `L`, which identifies it with the decomposition group of `w`. There are two maps to
`H²(Gal(L_w/K_v), C_L)`:

```text
H²(Gal(L_w/K_v), L_wˣ) → H²(Gal(L_w/K_v), C_L) ← H²(Gal(L/K), C_L)
```

The left one is induced by the map sending a unit of `L_w` to the class of the idele with that
component at `w` and `1` elsewhere, and the right one is restriction. This file proves that the
fundamental classes of `L_w/K_v` and of `L/K` have the same image. It also proves that
`H¹(Γ, C_L) = 0` for every group `Γ` that acts on `C_L` through an injective homomorphism to
`Gal(L/K)`, such as `Gal(L_w/K_v)`.

For the proof, let `M` be the layer of the global class formation whose top field is `L` and whose
Galois group is the decomposition group of `w`. The restriction of the fundamental class of `L/K` is
the fundamental class of `M`. The image of the fundamental class of `L_w/K_v` comes from a class of
ideles concentrated at `w`. The sum of the local invariants of that class is its local invariant
`1/[L_w:K_v]` (`ideleSumLocalInv_eq_subgroupInvMap_of_ofAdicCompletion`), so it is the fundamental
class of `M` as well.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `subsingleton_groupCohomology_one_ideleClassGroup_of_injective`: `H¹(Γ, C_L) = 0` for a group `Γ`
  acting through an injective homomorphism to `Gal(L/K)`.
* `map_unitsFundamentalClass_eq_map_ideleClassFundamentalClass`: the local and the global
  fundamental class agree in `H²(Gal(L_w/K_v), C_L)`.

## References

* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
* E. Artin, J. Tate, *Class Field Theory*, Chapters XIV and XV.
-/

public section

noncomputable section

open IsDedekindDomain NumberField CategoryTheory TauCeti.ContCohomology
  TauCeti.GlobalNumberFields IntermediateField
open scoped AdicCompletionExtension AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-! ### Idele classes and concentrated ideles in the levels of the formations -/

section Level

variable (M : NormalLayer (AbsoluteGaloisGroup K)) (ι : L →ₐ[K] SeparableClosure K)
  (hM : fixedField M.top.toSubgroup = ι.fieldRange)

/-- The idele classes of `L` as the top level of a layer of the idele-class formation whose top
field is `ι(L)`. -/
private def ideleClassLevel :
    Additive (IdeleClassGroup (𝓞 L) L) ≃+ (globalFormation K).level M.top :=
  haveI : NumberField ι.fieldRange := .of_ringEquiv _ _ ι.equivFieldRange.toRingEquiv
  (ideleClassEquiv (ι.equivFieldRange : L ≃+* ι.fieldRange)).toAdditive.trans
    (ideleClassLevelEquiv hM)

private theorem coe_ideleClassLevel_mk (a : IdeleGroup (𝓞 L) L) :
    ((ideleClassLevel M ι hM (.ofMul (a : IdeleClassGroup (𝓞 L) L)) :
      (globalFormation K).level M.top) : (globalFormation K).toRep.V) =
        ideleClassCoeffEquivGlobalFormation K
          (ideleClassMk K (ideleCoeffOfAlgHom ι (.ofMul a))) := by
  have : NumberField ι.fieldRange := .of_ringEquiv _ _ ι.equivFieldRange.toRingEquiv
  rw [ideleCoeffOfAlgHom_eq ι ι.equivFieldRange fun _ ↦ rfl]
  exact (congrArg (fun c ↦ ((ideleClassLevelEquiv hM (.ofMul c) :
    (globalFormation K).level M.top) : (globalFormation K).toRep.V)) (ideleClassEquiv_mk _ a)).trans
      (ideleClassLevelEquiv_mk hM _)

/-- If `g ∈ G_K` restricts to `σ` along `ι`, then `g` acts on the idele classes of `L` as `σ`. -/
private theorem coe_ideleClassLevel_smul (g : AbsoluteGaloisGroup K) (σ : L ≃ₐ[K] L)
    (hσ : ∀ x, ι (σ x) = g (ι x)) (c : IdeleClassGroup (𝓞 L) L) :
    ((ideleClassLevel M ι hM (.ofMul (σ • c)) :
      (globalFormation K).level M.top) : (globalFormation K).toRep.V) =
        (globalFormation K).toRep.ρ g (ideleClassLevel M ι hM (.ofMul c) :
          (globalFormation K).level M.top) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  refine (coe_ideleClassLevel_mk M ι hM (σ • a)).trans ?_
  rw [coe_ideleClassLevel_mk, ← ideleClassCoeffEquivGlobalFormation_smul, ← map_smul,
    smul_ideleCoeffOfAlgHom ι g σ hσ, idele_smul_def]

variable {Γ : Type} [Group Γ] [MulDistribMulAction Γ (IdeleClassGroup (𝓞 L) L)]
  (q : Γ →* (L ≃ₐ[K] L)) (hq : ∀ (γ : Γ) (c : IdeleClassGroup (𝓞 L) L), γ • c = q γ • c)
  (p : M.Gal →* Γ)
  (hp : ∀ (u : M.ground) (x : L), ι (q (p (u : M.Gal)) x) = (u : AbsoluteGaloisGroup K) (ι x))

/-- `ideleClassLevel` as a morphism of representations, for a group `Γ` acting on the idele classes
of `L` through `q : Γ → Gal(L/K)`. -/
private def ideleClassLevelHom :
    Rep.res p (Rep.ofMulDistribMulAction Γ (IdeleClassGroup (𝓞 L) L)) ⟶
      M.rep (globalFormation K) :=
  Rep.ofHom
    { toLinearMap := (ideleClassLevel M ι hM).toIntLinearEquiv.toLinearMap
      isIntertwining' := fun γ ↦ by
        induction γ using QuotientGroup.induction_on with
        | H u =>
          refine LinearMap.ext fun c ↦ Subtype.ext ?_
          refine Eq.trans ?_ ((coe_ideleClassLevel_smul M ι hM (u : AbsoluteGaloisGroup K)
            (q (p (u : M.Gal))) (hp u) (Additive.toMul c)).trans
              (M.rep_ρ_mk_apply_coe _ u _).symm)
          exact congrArg (fun c' ↦ ((ideleClassLevel M ι hM (.ofMul c') :
            (globalFormation K).level M.top) : (globalFormation K).toRep.V)) (hq _ _) }

private theorem ideleClassLevelHom_hom_apply (c : Additive (IdeleClassGroup (𝓞 L) L)) :
    (ideleClassLevelHom M ι hM q hq p hp).hom c = ideleClassLevel M ι hM c :=
  rfl

private theorem ideleClassLevelHom_bijective :
    Function.Bijective (ideleClassLevelHom M ι hM q hq p hp).hom :=
  (ideleClassLevel M ι hM).bijective

end Level

section Local

variable [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]

variable (M : NormalLayer (AbsoluteGaloisGroup K)) (ι : L →ₐ[K] SeparableClosure K)
  (hM : fixedField M.top.toSubgroup = ι.fieldRange)
  (p : M.Gal →* Gal(w.adicCompletion L/v.adicCompletion K))
  (hp : ∀ (u : M.ground) (x : L),
    ι ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) (p (u : M.Gal)) x) =
      (u : AbsoluteGaloisGroup K) (ι x))

/-- The units of `L_w` in the top level of a layer of the idele formation whose top field is
`ι(L)`: a unit is the idele of `L` concentrated at `w`, read along `ι`. -/
private def unitsLevelHom :
    Rep.res p (Rep.ofMulDistribMulAction Gal(w.adicCompletion L/v.adicCompletion K)
      (w.adicCompletion L)ˣ) ⟶ M.rep (ideleFormation K) :=
  Rep.ofHom
    { toLinearMap := ((((ideleCoeffEquivIdeleFormation K).toAddMonoidHom.comp
        (ideleCoeffOfAlgHom ι)).comp
          (IdeleGroup.ofAdicCompletion (𝓞 L) L w).toAdditive).codRestrict
            ((ideleFormation K).level M.top).toAddSubgroup fun b ↦ by
              refine Formation.mem_level _ |>.2 fun u hu ↦ ?_
              have hu' : u ∈ ι.fieldRange.fixingSubgroup :=
                (le_fixedField_iff_le_fixingSubgroup _ _).1 hM.ge hu
              refine (ideleCoeffEquivIdeleFormation_smul K u _).symm.trans (congrArg _ ?_)
              exact (smul_ideleCoeffOfAlgHom ι u 1 (fun x ↦
                (hu' ⟨ι x, x, rfl⟩).symm) _).trans
                  (congrArg (fun a ↦ ideleCoeffOfAlgHom ι (.ofMul a))
                    ((idele_smul_def _ _).symm.trans (one_smul _ _)))).toIntLinearMap
      isIntertwining' := fun γ ↦ by
        induction γ using QuotientGroup.induction_on with
        | H u =>
          refine LinearMap.ext fun b ↦ Subtype.ext ?_
          refine Eq.trans ?_ (M.rep_ρ_mk_apply_coe _ u _).symm
          refine Eq.trans ?_ (ideleCoeffEquivIdeleFormation_smul K (u : AbsoluteGaloisGroup K) _)
          refine congrArg (ideleCoeffEquivIdeleFormation K) (Eq.trans ?_
            (smul_ideleCoeffOfAlgHom ι (u : AbsoluteGaloisGroup K) _ (hp u) _).symm)
          exact congrArg (fun a ↦ ideleCoeffOfAlgHom ι (.ofMul a))
            ((HeightOneSpectrum.restrictNormalHom_smul_ofAdicCompletion w (p (u : M.Gal))
              b.toMul).symm.trans (idele_smul_def _ _)) }

private theorem coe_unitsLevelHom_hom (b : (w.adicCompletion L)ˣ) :
    (((unitsLevelHom w M ι hM p hp).hom (.ofMul b) : (ideleFormation K).level M.top) :
      (ideleFormation K).toRep.V) = ideleCoeffEquivIdeleFormation K
        (ideleCoeffOfAlgHom ι (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 L) L w b))) :=
  rfl

include hp in
/-- `p` carries the class of the image of `g ∈ G_{K_v}` in `G_K` to the restriction of `g` to
`L_w`. -/
private theorem apply_mk_absoluteGaloisGroupMap
    {τ' : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)}
    {τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)}
    (hτ : ∀ x : L, τ (ι x) = τ' (algebraMap L (w.adicCompletion L) x))
    (g : AbsoluteGaloisGroup (v.adicCompletion K)) (u : M.ground)
    (hu : (u : AbsoluteGaloisGroup K) = absoluteGaloisGroupMap τ g) :
    p (u : M.Gal) = τ'.restrictNormalHom g :=
  HeightOneSpectrum.restrictNormalHom_comp_restrictScalarsHom_injective v w (AlgEquiv.ext fun x ↦
    ι.injective ((hp u x).trans ((congrArg (fun σ : AbsoluteGaloisGroup K ↦ σ (ι x)) hu).trans
      (ι.apply_restrictNormalHom_eq_absoluteGaloisGroupMap hτ g x).symm)))

/-- The values of the inflation to the ground of `M` of a cocycle of `Gal(L_w/K_v)` in `L_wˣ`, read
in the ideles, are ideles of `L` concentrated at `w`. -/
private theorem inflCocycle2_mapCocycles₂_unitsLevelHom
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction
      Gal(w.adicCompletion L/v.adicCompletion K) (w.adicCompletion L)ˣ))
    (g h : M.ground.toSubgroup) :
    (M.inflCocycle2 (ideleCoeffEquivIdeleFormation K) (ideleCoeffEquivIdeleFormation_smul K)
      (groupCohomology.mapCocycles₂ p (unitsLevelHom w M ι hM p hp) c) :
        M.ground.toSubgroup × M.ground.toSubgroup → IdeleCoeff K) (g, h) =
      ideleCoeffOfAlgHom ι (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 L) L w
        (Additive.toMul (c (p (g : M.Gal), p (h : M.Gal)))))) :=
  (M.inflCocycle2_apply _ _ _ g h).trans ((AddEquiv.symm_apply_eq _).2
    ((congrArg (fun y : (ideleFormation K).level M.top ↦ (y : (ideleFormation K).toRep.V))
      (TauCeti.groupCohomology.mapCocycles₂_apply p (unitsLevelHom w M ι hM p hp) c
        ((g : M.Gal), (h : M.Gal)))).trans (coe_unitsLevelHom_hom w M ι hM p hp _)))

/-- **The local invariants of a class concentrated at `w`**: the image in the ideles of a class of
`H²(Gal(L_w/K_v), L_wˣ)` has the invariant of that class as the sum of its local invariants. -/
private theorem ideleSumLocalInv_map_unitsLevelHom
    (hground : ∀ g : AbsoluteGaloisGroup K,
      (∃ σ : Gal(w.adicCompletion L/v.adicCompletion K), ∀ x : L,
        ι ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) σ x) = g (ι x)) →
          g ∈ M.ground)
    (x : groupCohomology (Rep.ofMulDistribMulAction Gal(w.adicCompletion L/v.adicCompletion K)
      (w.adicCompletion L)ˣ) 2) :
    ideleSumLocalInv K M (groupCohomology.map p (unitsLevelHom w M ι hM p hp) 2 x) =
      unitsInv (v.adicCompletion K) (w.adicCompletion L) x := by
  let τ' : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K) :=
    IsSepClosed.lift
  obtain ⟨τ, hτ⟩ : ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      ∀ x : L, τ (ι x) = τ' (algebraMap L (w.adicCompletion L) x) :=
    (IsSepClosed.exists_comp_eq_of_isSeparable ι ((τ'.restrictScalars K).comp
      (IsScalarTower.toAlgHom K L (w.adicCompletion L)))).imp fun _ ↦ DFunLike.congr_fun
  -- The image of `G_{K_v}` in `G_K` lies in the ground of the layer.
  have hmem (g : AbsoluteGaloisGroup (v.adicCompletion K)) :
      absoluteGaloisGroupMap τ g ∈ M.ground :=
    hground _ ⟨τ'.restrictNormalHom g, ι.apply_restrictNormalHom_eq_absoluteGaloisGroupMap hτ g⟩
  have hpg (g : M.ground.toSubgroup.comap (absoluteGaloisGroupMap τ :
      AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K)) :
      p (((absoluteGaloisGroupMap τ).subgroupComap M.ground.toSubgroup g : M.ground) : M.Gal) =
        τ'.restrictNormalHom g :=
    apply_mk_absoluteGaloisGroupMap w M ι p hp hτ g _
      (ContinuousMonoidHom.subgroupComap_apply_coe _ _ _)
  have htop : M.ground.toSubgroup.comap (absoluteGaloisGroupMap τ :
      AbsoluteGaloisGroup (v.adicCompletion K) →* AbsoluteGaloisGroup K) = ⊤ :=
    eq_top_iff.2 fun g _ ↦ hmem g
  have hι : ι.fieldRange.fixingSubgroup ≤ M.ground.toSubgroup := fun g hg ↦
    hground g ⟨1, fun x ↦ by rw [map_one]; exact (hg ⟨ι x, x, rfl⟩).symm⟩
  induction x using groupCohomology.H2_induction_on with
  | h c =>
  rw [groupCohomology.H2π_comp_map_apply]
  have hz := inflCocycle2_mapCocycles₂_unitsLevelHom w M ι hM p hp c
  refine (ideleSumLocalInv_eq_subgroupInvMap_of_ofAdicCompletion M ι hι w τ' τ hτ _
    (fun q ↦ ⟨_, hz q.1 q.2⟩) _ (M.explicitInfl2_H2π _ _ _)).trans ?_
  -- The localization along `τ` is the restriction of the class of `c` in `Br K_v`.
  refine (congrArg _ (?_ : _ = explicitRes2 _ _ _ (relBrCocycle (v.adicCompletion K)
    (w.adicCompletion L) τ' c : H2 _ _))).trans ?_
  · rw [explicitMap2_mk, explicitRes2_mk]
    refine congrArg _ (Subtype.ext (funext fun q ↦ ?_))
    obtain ⟨g, h⟩ := q
    refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g h).trans
      (Eq.trans ?_ (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g h).symm)
    refine (congrArg _ (hz _ _)).trans
      ((ideleCoeffComponent_ofAdicCompletion_self ι w _ τ' τ hτ).trans ?_)
    refine Eq.trans ?_ (relBrCocycle_apply _ _ τ' c _ _).symm
    refine Additive.toMul.injective (Units.ext ?_)
    rw [embeddedUnitsEquivInvariants_apply, toMul_coe_embeddedUnitsInvariants]
    exact congrArg₂ (fun σ σ' ↦ τ' ((Additive.toMul (c (σ, σ')) : (w.adicCompletion L)ˣ) :
      w.adicCompletion L)) (hpg g) (hpg h)
  · refine (subgroupInvMap_explicitRes2 _ _ _ _).trans ?_
    rw [Subgroup.index_eq_one.2 htop, one_smul, unitsInv_eq τ', relBrInfl_H2π]

/-- On the cohomology of `L_wˣ`, the map `L_wˣ → C_L` followed by `ideleClassLevelHom` factors
through the ideles: both send a unit to the class of the idele of `L` concentrated at `w`. -/
private theorem map_ideleClassLevelHom_map_toRepHom
    [MulDistribMulAction Gal(w.adicCompletion L/v.adicCompletion K) (IdeleClassGroup (𝓞 L) L)]
    (hq : ∀ (σ : Gal(w.adicCompletion L/v.adicCompletion K)) (c : IdeleClassGroup (𝓞 L) L),
      σ • c = (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) σ • c)
    (l : (w.adicCompletion L)ˣ →*[Gal(w.adicCompletion L/v.adicCompletion K)]
      IdeleClassGroup (𝓞 L) L)
    (hl : ∀ b, l b = IdeleClassGroup.ofAdicCompletion (𝓞 L) L w b)
    (x : groupCohomology (Rep.ofMulDistribMulAction Gal(w.adicCompletion L/v.adicCompletion K)
      (w.adicCompletion L)ˣ) 2) :
    groupCohomology.map p (ideleClassLevelHom M ι hM _ hq p hp) 2
        (groupCohomology.map (MonoidHom.id _)
          (l.toRepHom (M := (w.adicCompletion L)ˣ) (N := IdeleClassGroup (𝓞 L) L)) 2 x) =
      ideleToClassH2 K M (groupCohomology.map p (unitsLevelHom w M ι hM p hp) 2 x) := by
  have hl' (b : Additive (w.adicCompletion L)ˣ) :
      (l.toRepHom (M := (w.adicCompletion L)ˣ) (N := IdeleClassGroup (𝓞 L) L)).hom b =
        .ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 L) L w b.toMul) :=
    (MulDistribMulActionHom.toRepHom_hom_apply (N := IdeleClassGroup (𝓞 L) L) l b).trans
      (congrArg Additive.ofMul (hl b.toMul))
  rw [ideleToClassH2_apply, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (groupCohomology.map_congr (by rw [MonoidHom.id_comp, MonoidHom.comp_id]) ?_ 2)) _
  refine LinearMap.ext fun b ↦ Subtype.ext ?_
  -- Both sides are values at `b` of composites of morphisms of representations.
  refine (congrArg Subtype.val (ideleClassLevelHom_hom_apply M ι hM _ hq p hp _)).trans ?_
  refine (congrArg (fun c ↦ ((ideleClassLevel M ι hM c :
    (globalFormation K).level M.top) : (globalFormation K).toRep.V))
      (hl' b)).trans ?_
  refine (coe_ideleClassLevel_mk M ι hM _).trans ((ideleClassHom_hom_apply K _).symm.trans ?_)
  exact (congrArg (ideleClassHom K).hom (coe_unitsLevelHom_hom w M ι hM p hp b.toMul)).symm.trans
    (M.repMap_hom_apply_coe (ideleClassHom K)
      ((unitsLevelHom w M ι hM p hp).hom (.ofMul b.toMul))).symm

end Local

/-! ### The comparison of the fundamental classes -/

section Fundamental

variable [IsGalois K L]

/-- `ideleClassLevelHom` for the layer of `L/K`. -/
private def layerLevelHom (ι : L →ₐ[K] SeparableClosure K) :
    Rep.res (layerGalEquiv ι).toMonoidHom (ideleClassRep K L) ⟶
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).rep (globalFormation K) :=
  ideleClassLevelHom (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)) ι
    (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι) (MonoidHom.id (L ≃ₐ[K] L))
      (fun _ _ ↦ rfl) (layerGalEquiv ι).toMonoidHom fun u x ↦
        (congrArg (fun σ : L ≃ₐ[K] L ↦ ι (σ x)) (layerGalEquiv_mk ι u)).trans
          (AlgHom.restrictNormalHom_commutes _ _ _)

private theorem layerLevelHom_hom_apply (ι : L →ₐ[K] SeparableClosure K)
    (c : Additive (IdeleClassGroup (𝓞 L) L)) :
    (layerLevelHom ι).hom c = ideleClassLevel _ ι
      (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι) c :=
  ideleClassLevelHom_hom_apply _ _ _ _ _ _ _ _

/-- The identification of `Hⁿ(Gal(L/K), C_L)` with the cohomology of the layer of `L/K`, as a map
induced on cohomology. -/
private theorem map_layerLevelHom (ι : L →ₐ[K] SeparableClosure K) (n : ℕ)
    (x : groupCohomology (ideleClassRep K L) n) :
    groupCohomology.map (layerGalEquiv ι).toMonoidHom (layerLevelHom ι) n x =
      (globalLayerCohomologyEquiv ι n).symm x := by
  have : NumberField ι.fieldRange := .of_ringEquiv _ _ ι.equivFieldRange.toRingEquiv
  have he (u : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ground)
      (x : ι.fieldRange) : (((layerGalEquiv ι).trans ι.equivFieldRange.autCongr
        (u : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).Gal) x : ι.fieldRange) :
          SeparableClosure K) = (u : AbsoluteGaloisGroup K) x :=
    coe_autCongr_layerGalEquiv_mk_apply ι u x
  have h : groupCohomology.map (layerGalEquiv ι).toMonoidHom (layerLevelHom ι) n x =
      ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ideleClassCohomologyEquiv
        (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)
        (e := (layerGalEquiv ι).trans ι.equivFieldRange.autCongr)
        he n).symm (ideleClassCohomologyCongr ι.equivFieldRange n x) := by
    rw [NormalLayer.ideleClassCohomologyEquiv_symm_apply, ideleClassCohomologyCongr_apply,
      groupCohomology.mapIso_hom, groupCohomology.mapIso_hom, ← ModuleCat.comp_apply,
      ← groupCohomology.map_comp]
    refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (groupCohomology.map_congr ?_ ?_ n)) x
    · refine MonoidHom.ext fun γ ↦ ?_
      exact (MulEquiv.symm_apply_apply ι.equivFieldRange.autCongr (layerGalEquiv ι γ)).symm
    · -- Both sides transport `c` along `ι.equivFieldRange` and read it in the top level by
      -- `ideleClassLevelEquiv`: this is the definition of `ideleClassLevel` on the left, and of
      -- the comparison maps composed on the right.
      ext c
      rfl
  rw [AddEquiv.eq_symm_apply, globalLayerCohomologyEquiv_apply, h, AddEquiv.apply_symm_apply,
    ← AddEquiv.trans_apply, ← AlgEquiv.ideleClassCohomologyCongr_trans, AlgEquiv.self_trans_symm,
    ← AlgEquiv.aut_one, AlgEquiv.ideleClassCohomologyCongr_self, AddEquiv.refl_apply]

/-- **The layer of a subgroup of `Gal(L/K)`**, given by an injective homomorphism
`q : Γ → Gal(L/K)`: a restriction of the layer of `L/K` whose Galois group is `Γ`. -/
private theorem exists_layerRestriction {Γ : Type*} [Group Γ] {q : Γ →* (L ≃ₐ[K] L)}
    (hq : Function.Injective q) (ι : L →ₐ[K] SeparableClosure K) :
    ∃ (M : NormalLayer (AbsoluteGaloisGroup K))
      (T : LayerRestriction M (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)))
      (p : M.Gal →* Γ), Function.Bijective p ∧
      (∀ γ, q (p γ) = layerGalEquiv ι (T.galHom γ)) ∧
      fixedField M.top.toSubgroup = ι.fieldRange ∧
      (∀ (u : M.ground) (x : L), ι (q (p (u : M.Gal)) x) = (u : AbsoluteGaloisGroup K) (ι x)) ∧
      ∀ g : AbsoluteGaloisGroup K, (∃ σ : Γ, ∀ x : L, ι (q σ x) = g (ι x)) → g ∈ M.ground := by
  let H := q.range.comap (layerGalEquiv ι).toMonoidHom
  let N := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)
  have hH (γ : (N.subgroupLayer H).Gal) :
      layerGalEquiv ι ((N.subgroupRestriction H).galHom γ) ∈ q.range := by
    rw [← N.subgroupGalEquiv_apply_coe H γ]
    exact (N.subgroupGalEquiv H γ).property
  let p : (N.subgroupLayer H).Gal →* Γ :=
    (MonoidHom.ofInjective hq).symm.toMonoidHom.comp
      (((layerGalEquiv ι).toMonoidHom.comp (N.subgroupRestriction H).galHom).codRestrict _ hH)
  have hp (γ) : q (p γ) = layerGalEquiv ι ((N.subgroupRestriction H).galHom γ) :=
    MonoidHom.apply_ofInjective_symm hq ⟨_, hH γ⟩
  refine ⟨N.subgroupLayer H, N.subgroupRestriction H, p, ⟨fun γ γ' h ↦ ?_, fun σ ↦ ?_⟩, hp, ?_,
    fun u x ↦ ?_, ?_⟩
  · refine (N.subgroupRestriction H).galHom_injective ((layerGalEquiv ι).injective ?_)
    rw [← hp, ← hp, h]
  · obtain ⟨γ, hγ⟩ := (N.subgroupGalEquiv H).surjective
      ⟨(layerGalEquiv ι).symm (q σ), σ, ((layerGalEquiv ι).apply_symm_apply _).symm⟩
    refine ⟨γ, hq ?_⟩
    rw [hp, ← N.subgroupGalEquiv_apply_coe H γ, hγ, MulEquiv.apply_symm_apply]
  · rw [(N.subgroupRestriction H).same_top]
    exact fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι
  · refine (congrArg (fun σ : L ≃ₐ[K] L ↦ ι (σ x)) (hp u)).trans ?_
    rw [(N.subgroupRestriction H).galHom_mk, layerGalEquiv_mk]
    exact AlgHom.restrictNormalHom_commutes _ _ _
  · rintro g ⟨σ, hσ⟩
    have hg : g ∈ N.ground := by rw [NormalLayer.ground_ofOpenNormal]; trivial
    refine (Subgroup.ext_iff.1 (N.ground_subgroupLayer H) g).2
      ((N.mem_subgroupGround H).2 ⟨hg, σ, ?_⟩)
    refine AlgEquiv.ext fun x ↦ ι.injective ((hσ x).trans ?_)
    refine (AlgHom.restrictNormalHom_commutes ι g x).symm.trans ?_
    exact (congrArg (fun σ : L ≃ₐ[K] L ↦ ι (σ x)) (layerGalEquiv_mk ι ⟨g, hg⟩)).symm

/-- **Hilbert 90 for the idele classes over a subgroup of the Galois group**: `H¹(Γ, C_L) = 0` for a
group `Γ` that acts on `C_L` through an injective homomorphism `q : Γ → Gal(L/K)`. -/
theorem subsingleton_groupCohomology_one_ideleClassGroup_of_injective {Γ : Type} [Group Γ]
    [MulDistribMulAction Γ (IdeleClassGroup (𝓞 L) L)] {q : Γ →* (L ≃ₐ[K] L)}
    (hq : Function.Injective q) (hact : ∀ (γ : Γ) (c : IdeleClassGroup (𝓞 L) L), γ • c = q γ • c) :
    Subsingleton
      (groupCohomology (Rep.ofMulDistribMulAction Γ (IdeleClassGroup (𝓞 L) L)) 1) := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  obtain ⟨M, -, p, hpb, -, hM, hp, -⟩ := exists_layerRestriction hq ι
  have := (globalClassFormation K).subsingleton_h1 M
  exact (groupCohomology.map_bijective hpb
    (ideleClassLevelHom_bijective M ι hM q hact p hp) 1).injective.subsingleton

variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
  [MulDistribMulAction Gal(w.adicCompletion L/v.adicCompletion K) (IdeleClassGroup (𝓞 L) L)]
  (hq : ∀ (σ : Gal(w.adicCompletion L/v.adicCompletion K)) (c : IdeleClassGroup (𝓞 L) L),
    σ • c = (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) σ • c)

/-- **The local and the global fundamental class agree.** Let `L/K` be a finite Galois extension of
number fields and `w` a place of `L` above the finite place `v` of `K`. The image of the fundamental
class of `L_w/K_v` in `H²(Gal(L_w/K_v), C_L)`, along the map `L_wˣ → C_L` onto the classes of the
ideles concentrated at `w`, is the restriction of the fundamental class of `L/K` along
`Gal(L_w/K_v) → Gal(L/K)`. -/
theorem map_unitsFundamentalClass_eq_map_ideleClassFundamentalClass
    (l : (w.adicCompletion L)ˣ →*[Gal(w.adicCompletion L/v.adicCompletion K)]
      IdeleClassGroup (𝓞 L) L)
    (hl : ∀ b, l b = IdeleClassGroup.ofAdicCompletion (𝓞 L) L w b) :
    groupCohomology.map (MonoidHom.id _)
        (l.toRepHom (M := (w.adicCompletion L)ˣ) (N := IdeleClassGroup (𝓞 L) L)) 2
        (unitsFundamentalClass (v.adicCompletion K) (w.adicCompletion L)) =
      groupCohomology.map _ (Rep.resOfMulDistribMulActionHom _ hq) 2
        (ideleClassFundamentalClass K L) := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  obtain ⟨M, T, p, hpb, hpq, hM, hp, hground⟩ := exists_layerRestriction
    (HeightOneSpectrum.restrictNormalHom_comp_restrictScalarsHom_injective v w) ι
  refine (groupCohomology.map_bijective hpb
    (ideleClassLevelHom_bijective M ι hM _ hq p hp) 2).injective ?_
  -- Both sides are the fundamental class of the layer `M` in the global class formation.
  trans (globalClassFormation K).fundamentalClass M
  · -- On the left, `L_wˣ → C_L` factors through the ideles.
    refine ((globalClassFormation K).eq_fundamentalClass_iff _).2 ?_
    rw [map_ideleClassLevelHom_map_toRepHom w M ι hM p hp hq l hl, globalClassFormation_inv,
      globalInv_ideleToClassH2, ideleSumLocalInv_map_unitsLevelHom w M ι hM p hp hground,
      unitsInv_unitsFundamentalClass, NormalLayer.degree_eq_natCard_gal,
      Nat.card_congr (Equiv.ofBijective p hpb), IsGalois.card_aut_eq_finrank]
  · -- On the right, restriction to `Gal(L_w/K_v)` is the restriction to the layer `M`.
    have hres (c : Additive (IdeleClassGroup (𝓞 L) L)) :
        (Rep.resOfMulDistribMulActionHom _ hq).hom c = c :=
      Rep.resOfMulDistribMulActionHom_hom_apply _ hq c
    rw [← (globalClassFormation K).fundamentalClass_restrict T, ← AddEquiv.symm_apply_eq _ |>.2
      (AlgHom.globalLayerCohomologyEquiv_fundamentalClass (K := K) (L := L) ι).symm,
      ← map_layerLevelHom, LayerRestriction.cohomologyRes_def, ← ModuleCat.comp_apply,
      ← ModuleCat.comp_apply, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
    refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (groupCohomology.map_congr (MonoidHom.ext fun γ ↦ (hpq γ).symm) ?_ 2)) _
    refine LinearMap.ext fun c ↦ Subtype.ext ?_
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
    obtain rfl : c = .ofMul (a : IdeleClassGroup (𝓞 L) L) := congrArg Additive.ofMul ha.symm
    -- Both sides are values at `c` of composites of morphisms of representations.
    refine ((T.repIso_inv_apply_coe _ _).trans ((congrArg Subtype.val
      (layerLevelHom_hom_apply ι _)).trans (coe_ideleClassLevel_mk _ ι _ a))).trans ?_
    exact (coe_ideleClassLevel_mk M ι hM a).symm.trans
      ((congrArg (fun c ↦ ((ideleClassLevel M ι hM c :
        (globalFormation K).level M.top) : (globalFormation K).toRep.V)) (hres _).symm).trans
          (congrArg Subtype.val (ideleClassLevelHom_hom_apply M ι hM _ hq p hp _)).symm)

end Fundamental

end TauCeti.ClassFieldTheory
