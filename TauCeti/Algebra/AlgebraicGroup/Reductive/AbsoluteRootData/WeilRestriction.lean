/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
public import TauCeti.LinearAlgebra.RootSystem.Pi.Induced

/-!
# The absolute root datum of a Weil restriction

Let `L/K` be a finite separable extension, let `G` be a reductive group over `L`, and let `D` be an
absolute root datum of `G`. An embedding `σ` of `L` in a separable closure of `K` identifies the
absolute Galois group of `L` with an open subgroup `U` of the absolute Galois group `Γ` of `K`. This
file constructs an absolute root datum of the Weil restriction `Res_{L/K} G`:

* its torus is the Weil restriction of the torus of `D`;
* its root datum is the orthogonal sum of copies of the root datum of `D`, indexed by `Γ ⧸ U`, with
  the copies of the base of `D` as its base;
* the Galois actions, both on the root datum of the torus and on the based root datum, are induced
  from the actions of `U` that `D` gives.

The set `Γ ⧸ U` is the set of embeddings of `L` in the separable closure. The identification of the
characters depends on a choice of representatives of the cosets, as does the formula for the induced
action. The dual of the Galois action on the based root datum, which defines the L-group, is induced
too, from the dual of the action for `G`.

## Main definitions

* `TauCeti.AbsoluteRootData.weilRestriction`: the absolute root datum of `Res_{L/K} G`.

## Main results

* `TauCeti.AbsoluteRootData.torusGaloisAction_weilRestriction`: the Galois action on the root datum
  of the torus is the induced action.
* `TauCeti.AbsoluteRootData.galoisAction_weilRestriction`: the Galois action on the based root datum
  is the induced action.
* `TauCeti.AbsoluteRootData.dualGaloisAction_galoisAction_weilRestriction_smul`: the dual Galois
  action on the coweights is the induced action.

## References

* A. Borel, *Automorphic L-functions*, §5.1.
* T. A. Springer, *Reductive groups*, §3.3.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.3.
-/

public section

open Field.absoluteGaloisGroup

namespace TauCeti.AbsoluteRootData

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {H : FiniteTypeCommHopfAlgCat.{u, u} L} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : AbsoluteRootData H ι X Y) (σ : L →ₐ[K] SeparableClosure K)
  {U : Subgroup (Field.absoluteGaloisGroup K)} (hU : (absoluteGaloisGroupExtend K L σ).range = U)
  (s : U.LeftTransversal)
  [Fintype (Field.absoluteGaloisGroup K ⧸ U)] [DecidableEq (Field.absoluteGaloisGroup K ⧸ U)]

omit [Algebra K L] [FiniteDimensional K L] [Fintype (Field.absoluteGaloisGroup K ⧸ U)] in
/-- The characters of a weight concentrated at one coset are concentrated at this coset. -/
private theorem piCongrRight_characterEquiv_single (t : Field.absoluteGaloisGroup K ⧸ U) (x : X) :
    LinearEquiv.piCongrRight (fun _ ↦ D.characterEquiv) (Pi.single t x) =
      Pi.single t (D.characterEquiv x) :=
  funext fun t' ↦ Pi.apply_single (fun _ ↦ D.characterEquiv) (fun _ ↦ map_zero _) t x t'

/-- The roots of the orthogonal sum are the absolute roots of `Res_{L/K} T`. -/
private theorem image_range_root_pi [Algebra.IsSeparable K L] :
    (LinearEquiv.piCongrRight fun _ ↦ D.characterEquiv).trans
        (D.torus.weilRestrictionCharacterEquiv σ hU s) ''
      Set.range (RootPairing.pi fun _ : Field.absoluteGaloisGroup K ⧸ U ↦ D.rootDatum).root =
    HopfIdeal.absoluteRoots (H := .of K (Algebra.WeilRestriction K L H)) (D.torus.weilRestriction K)
      (HopfIdeal.torus_quotient_weilRestriction K D.isTorus) := by
  ext χ
  obtain ⟨x, rfl⟩ := (D.torus.weilRestrictionCharacterEquiv σ hU s).surjective χ
  refine Iff.trans ?_ (HopfIdeal.weilRestrictionCharacterEquiv_mem_absoluteRoots_iff
    σ hU D.isTorus s).symm
  simp [D.mem_absoluteRoots_iff, D.piCongrRight_characterEquiv_single]

/-- The reflections of the orthogonal sum are induced by the absolute Weyl group of
`Res_{L/K} T`. -/
private theorem exists_reflection_pi [Algebra.IsSeparable K L]
    (i : Σ _ : Field.absoluteGaloisGroup K ⧸ U, ι) :
    ∃ w ∈ HopfIdeal.absoluteWeylGroup (H := .of K (Algebra.WeilRestriction K L H))
        (D.torus.weilRestriction K) (HopfIdeal.torus_quotient_weilRestriction K D.isTorus),
      ∀ x, ((LinearEquiv.piCongrRight fun _ ↦ D.characterEquiv).trans
          (D.torus.weilRestrictionCharacterEquiv σ hU s)
          ((RootPairing.pi fun _ ↦ D.rootDatum).reflection i x)).toMul =
        w ((LinearEquiv.piCongrRight fun _ ↦ D.characterEquiv).trans
          (D.torus.weilRestrictionCharacterEquiv σ hU s) x).toMul := by
  obtain ⟨w, hw, h⟩ := D.exists_reflection i.2
  let e := (LinearEquiv.piCongrRight fun _ ↦ D.characterEquiv).trans
    (D.torus.weilRestrictionCharacterEquiv σ hU s)
  let v := (e.symm.trans ((RootPairing.pi fun _ ↦ D.rootDatum).reflection i)).trans e
  have hv (x) : MulEquiv.toAdditive.symm v.toAddEquiv (e x).toMul =
      (e ((RootPairing.pi fun _ ↦ D.rootDatum).reflection i x)).toMul := by simp [v]
  refine ⟨MulEquiv.toAdditive.symm v.toAddEquiv,
    HopfIdeal.mem_absoluteWeylGroup_weilRestriction σ hU D.isTorus s
      (w := Pi.mulSingle i.1 w) (fun t ↦ ?_) fun x ↦ ?_, fun x ↦ (hv x).symm⟩
  · rcases eq_or_ne t i.1 with rfl | ht
    · rwa [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne ht]
      exact one_mem _
  · obtain ⟨x, rfl⟩ := (LinearEquiv.piCongrRight fun _ ↦ D.characterEquiv).surjective x
    refine (hv x).trans (congrArg (fun y ↦ (D.torus.weilRestrictionCharacterEquiv σ hU s y).toMul)
      (funext fun t ↦ ?_))
    rw [RootPairing.reflection_pi_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.piCongrRight_apply, LinearEquiv.piCongrRight_apply]
    rcases eq_or_ne t i.1 with rfl | ht
    · rw [Function.update_self, Pi.mulSingle_eq_same, ← h, ofMul_toMul]
    · rw [Function.update_of_ne ht, Pi.mulSingle_eq_of_ne ht, MulAut.one_apply, ofMul_toMul]

/-- **The absolute root datum of a Weil restriction** `Res_{L/K} G`, for an absolute root datum `D`
of `G`: the torus is the Weil restriction of the torus of `D`, and the based root datum is the
orthogonal sum of copies of that of `D`, indexed by the cosets of the absolute Galois group `U` of
`L`. The representatives `s` of the cosets enter in the identification of the weights with the
characters of the torus. -/
@[expose, implicit_reducible]
noncomputable def weilRestriction :
    AbsoluteRootData (.of K (Algebra.WeilRestriction K L H))
      (Σ _ : Field.absoluteGaloisGroup K ⧸ U, ι) (Field.absoluteGaloisGroup K ⧸ U → X)
      (Field.absoluteGaloisGroup K ⧸ U → Y) :=
  haveI : Algebra.IsSeparable K L := .of_algHom K _ σ
  { reductive := (reductiveCommHopfAlgProperty.weilRestriction_iff H).mpr D.reductive
    torus := D.torus.weilRestriction K
    isMaximalTorus_baseChange := D.isMaximalTorus_baseChange.baseChange_weilRestriction K _
    rootDatum := RootPairing.pi fun _ ↦ D.rootDatum
    isReduced := inferInstance
    base := RootPairing.Base.pi fun _ ↦ D.base
    characterEquiv := (LinearEquiv.piCongrRight fun _ ↦ D.characterEquiv).trans
      (D.torus.weilRestrictionCharacterEquiv σ hU s)
    -- `by exact` keeps the private lemmas out of the exposed body.
    image_range_root := by exact D.image_range_root_pi σ hU s
    exists_reflection := by exact D.exists_reflection_pi σ hU s
    splittingField := (HopfIdeal.torus_quotient_weilRestriction K
      D.isTorus).exists_finiteGalois_split.choose
    split := (HopfIdeal.torus_quotient_weilRestriction K
      D.isTorus).exists_finiteGalois_split.choose_spec }

/-- The torus of the absolute root datum of `Res_{L/K} G` is the Weil restriction of the torus. -/
@[simp]
theorem torus_weilRestriction : (D.weilRestriction σ hU s).torus = D.torus.weilRestriction K :=
  (rfl)

/-- The root datum of `Res_{L/K} G` is an orthogonal sum of copies of the root datum of `G`. -/
@[simp]
theorem rootDatum_weilRestriction :
    (D.weilRestriction σ hU s).rootDatum = RootPairing.pi fun _ ↦ D.rootDatum :=
  (rfl)

/-- The base for `Res_{L/K} G` consists of the copies of the base for `G`. -/
@[simp]
theorem base_weilRestriction :
    (D.weilRestriction σ hU s).base = RootPairing.Base.pi fun _ ↦ D.base :=
  (rfl)

/-- The identification of the weights with the characters of the torus of `Res_{L/K} G`. -/
@[simp]
theorem characterEquiv_weilRestriction_apply (x : Field.absoluteGaloisGroup K ⧸ U → X) :
    (D.weilRestriction σ hU s).characterEquiv x =
      D.torus.weilRestrictionCharacterEquiv σ hU s fun t ↦ D.characterEquiv (x t) :=
  (rfl)

/-- **The Galois action on the root datum of the torus of `Res_{L/K} G` is the induced action.** -/
theorem torusGaloisAction_weilRestriction :
    (D.weilRestriction σ hU s).torusGaloisAction = RootPairing.inducedAction
      (D.torusGaloisAction.comp
        ((absoluteGaloisGroupExtendEquiv K L σ hU).symm : U →* Field.absoluteGaloisGroup L)) s := by
  refine MonoidHom.ext fun γ ↦ RootPairing.Equiv.weightHom_injective _ (LinearEquiv.ext fun x ↦ ?_)
  rw [RootPairing.Equiv.weightHom_apply_eq_smul, RootPairing.Equiv.weightHom_apply_eq_smul]
  refine (D.weilRestriction σ hU s).characterEquiv.injective ?_
  rw [characterEquiv_torusGaloisAction_smul, characterEquiv_weilRestriction_apply,
    characterEquiv_weilRestriction_apply, ← LinearEquiv.symm_apply_eq]
  funext t
  rw [HopfIdeal.weilRestrictionCharacterEquiv_symm_smul, LinearEquiv.symm_apply_apply,
    RootPairing.inducedAction_smul_apply, MonoidHom.comp_apply,
    characterEquiv_torusGaloisAction_smul, MonoidHom.coe_ofClass]

/-- **The Galois action on the based root datum of `Res_{L/K} G` is the induced action.** -/
theorem galoisAction_weilRestriction :
    (D.weilRestriction σ hU s).galoisAction = RootPairing.inducedAction
      (D.galoisAction.comp
        ((absoluteGaloisGroupExtendEquiv K L σ hU).symm : U →* Field.absoluteGaloisGroup L)) s := by
  refine MonoidHom.ext fun γ ↦ ((D.weilRestriction σ hU s).galoisAction_eq_iff
    (RootPairing.Base.inducedAction_mem_basedAut_pi s
      (fun _ ↦ D.galoisAction_mem_basedAut _) γ)).mpr ?_
  rw [torusGaloisAction_weilRestriction]
  exact RootPairing.exists_weylGroup_mul_inducedAction_eq s
    (fun _ ↦ D.exists_weylGroup_mul_eq_galoisAction _) γ

/-- **The dual Galois action of `Res_{L/K} G` is the induced action** of the dual Galois action of
`G`. This is the action on the cocharacters of the torus that defines the L-group. -/
theorem dualGaloisAction_galoisAction_weilRestriction_smul (γ : Field.absoluteGaloisGroup K)
    (y : Field.absoluteGaloisGroup K ⧸ U → Y) :
    RootPairing.dualGaloisAction (D.weilRestriction σ hU s).galoisAction γ • y =
      RootPairing.inducedAction ((RootPairing.dualGaloisAction D.galoisAction).comp
        ((absoluteGaloisGroupExtendEquiv K L σ hU).symm : U →* Field.absoluteGaloisGroup L)) s γ •
          y := by
  rw [galoisAction_weilRestriction, RootPairing.dualGaloisAction_apply,
    ← RootPairing.dualGaloisAction_comp]
  exact RootPairing.autFlip_inducedAction_smul (P := D.rootDatum) _ s γ y

end TauCeti.AbsoluteRootData
