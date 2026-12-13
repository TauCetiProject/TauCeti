/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Derivation.Sheaf
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Sheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.Abelian
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# The obstruction class of a lift along a first-order thickening

Let `f : X ⟶ S` be a smooth morphism of schemes, `i : T ⟶ T'` a first-order thickening, and
`a : T ⟶ X` lying over `h : T' ⟶ S`. The local derivations over an open `U` of `T'` act on the
lifts over `U` (through `TauCeti.AlgebraicGeometry.LocalLiftDerivation.toLiftDerivation` and
`TauCeti.AlgebraicGeometry.ThickeningLift.instAddTorsor`), compatibly with restriction. Since
lifts exist locally on `T'` (`TauCeti.AlgebraicGeometry.exists_thickeningLift_restrict`), the
sheaf of lifts `TauCeti.AlgebraicGeometry.liftSheaf i a f h` is a torsor under the sheaf of
derivations `TauCeti.AlgebraicGeometry.liftDerivationSheaf i a f`
(`TauCeti.AlgebraicGeometry.liftTorsor`). Its class is the **obstruction class**
(`TauCeti.AlgebraicGeometry.liftObstruction`, and in sheaf cohomology `H¹(T', Der)`,
`TauCeti.AlgebraicGeometry.liftObstructionClass`), which vanishes exactly when `a` lifts
(`TauCeti.AlgebraicGeometry.liftObstructionClass_eq_zero_iff`). This is the obstruction of
Stacks, Lemma 37.9.5 (04FJ) and Remark 37.9.6 (04FK), on the underlying space of `T'`, which is
that of `T`; the identification of the sheaf of derivations with `Hom_{𝒪_T}(a^* Ω_{X/S}, I)` is
not formalized here.

## Main definitions

* `TauCeti.AlgebraicGeometry.liftTorsor i a f h ha`: the sheaf of lifts, as a torsor under the
  sheaf of derivations.
* `TauCeti.AlgebraicGeometry.liftObstruction i a f h ha`: its class in `NonabelianH1`.
* `TauCeti.AlgebraicGeometry.liftObstructionClass i a f h ha`: its class in `H¹(T', Der)`.

## Main results

* `TauCeti.AlgebraicGeometry.ThickeningLift.restrictLE_localVAdd`: the action of local
  derivations commutes with restriction.
* `TauCeti.AlgebraicGeometry.ThickeningLift.bijective_localVAdd`: the action of local derivations
  is simply transitive.
* `TauCeti.AlgebraicGeometry.liftTorsor_sheaf` and `TauCeti.AlgebraicGeometry.liftTorsor_smul`:
  the sections of `liftTorsor` and the action on them.
* `TauCeti.AlgebraicGeometry.liftObstruction_eq_one_iff` and
  `TauCeti.AlgebraicGeometry.liftObstructionClass_eq_zero_iff`: the obstruction vanishes if and
  only if `a` lifts.

## References

* [Stacks Project, Lemma 37.9.5](https://stacks.math.columbia.edu/tag/04FJ) and
  [Remark 37.9.6](https://stacks.math.columbia.edu/tag/04FK): the sheaf of lifts is a torsor.
* [Stacks Project, Lemma 21.4.3](https://stacks.math.columbia.edu/tag/03AJ): torsors under an
  abelian sheaf and `H¹`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

variable {X S T T' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ X} {f : X ⟶ S} {h : T' ⟶ S}

namespace ThickeningLift

variable [IsFirstOrderThickening i]

/-- **Local derivations act on local lifts.** A local derivation over an open `U` of `T'` acts on
the lifts over `U` as the corresponding derivation of the data restricted to `U`. -/
noncomputable instance instVAddLocal (U : T'.Opens) :
    VAdd (LocalLiftDerivation i a f U)
      (ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) where
  vadd D b := LocalLiftDerivation.toLiftDerivation D +ᵥ b

/-- The action of a local derivation is that of the corresponding derivation. -/
theorem localVAdd_def {U : T'.Opens} (D : LocalLiftDerivation i a f U)
    (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) :
    D +ᵥ b = LocalLiftDerivation.toLiftDerivation D +ᵥ b :=
  rfl

/-- On sections, `(D +ᵥ b)^* x = b^* x + D x` for a local derivation `D`. -/
theorem hom_localVAdd_appLE {U : T'.Opens} (D : LocalLiftDerivation i a f U)
    (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) {W : X.Opens}
    {U'' : U.toScheme.Opens} (e : U'' ≤ b.hom ⁻¹ᵁ W) (e' : U'' ≤ (D +ᵥ b).hom ⁻¹ᵁ W)
    (x : Γ(X, W)) :
    (D +ᵥ b).hom.appLE W U'' e' x = b.hom.appLE W U'' e x +
      (LocalLiftDerivation.toLiftDerivation D).val W
        ⟨U'', ((i ∣_ U).preimage_mono e).trans (preimage_preimage_le_of_comp_eq b.comp_hom W)⟩ x :=
  hom_vadd_appLE _ _ e e' x

/-- **The action of local derivations commutes with restriction.** -/
@[simp]
theorem restrictLE_localVAdd {U V : T'.Opens} (hVU : V ≤ U) (D : LocalLiftDerivation i a f U)
    (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) :
    restrictLE hVU (D +ᵥ b) = LocalLiftDerivation.restrict hVU D +ᵥ restrictLE hVU b := by
  refine ThickeningLift.ext <| Scheme.Hom.ext_of_appLE_eq_appLE (hom_base_eq _ _)
    fun W U'' e e' x ↦ ?_
  have e₀ : U'' ≤ (restrictLE hVU b).hom ⁻¹ᵁ W := le_preimage_hom _ _ e
  have e₁ : T'.homOfLE hVU ''ᵁ U'' ≤ b.hom ⁻¹ᵁ W := by
    refine ((T'.homOfLE hVU).image_mono e₀).trans ?_
    rw [restrictLE_hom, Scheme.Hom.comp_preimage]
    exact (T'.homOfLE hVU).image_preimage_le _
  rw [restrictLE_hom_appLE hVU _ e (le_preimage_hom _ _ e₁), hom_localVAdd_appLE _ _ e₁,
    hom_localVAdd_appLE _ _ e₀, restrictLE_hom_appLE hVU _ e₀ e₁, map_add]
  simp only [LocalLiftDerivation.toLiftDerivation_apply, Scheme.Opens.ι_appIso, Iso.refl_hom,
    Scheme.homOfLE_appLE, LocalLiftDerivation.restrict_val]
  exact congrArg (_ + ·) (D.apply_map_self _ _ _ x).symm

/-- The zero local derivation acts trivially. -/
theorem zero_localVAdd {U : T'.Opens} (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) :
    (0 : LocalLiftDerivation i a f U) +ᵥ b = b := by
  have : Nonempty (ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) := ⟨b⟩
  rw [localVAdd_def, map_zero, zero_vadd]

/-- The action of a sum of local derivations is the composite of their actions. -/
theorem add_localVAdd {U : T'.Opens} (D D' : LocalLiftDerivation i a f U)
    (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) :
    (D + D') +ᵥ b = D +ᵥ (D' +ᵥ b) := by
  have : Nonempty (ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) := ⟨b⟩
  rw [localVAdd_def, localVAdd_def, localVAdd_def, map_add, add_vadd]

/-- The action of local derivations is free. -/
theorem localVAdd_right_cancel {U : T'.Opens} {D D' : LocalLiftDerivation i a f U}
    (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) (hD : D +ᵥ b = D' +ᵥ b) :
    D = D' := by
  have : Nonempty (ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) := ⟨b⟩
  rw [localVAdd_def, localVAdd_def] at hD
  exact LocalLiftDerivation.toLiftDerivation.injective (vadd_right_cancel b hD)

/-- The action of local derivations is transitive: the local derivation corresponding to `c -ᵥ b`
sends `b` to `c`. -/
theorem toLiftDerivation_symm_vsub_localVAdd {U : T'.Opens}
    (c b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) :
    LocalLiftDerivation.toLiftDerivation.symm (c -ᵥ b) +ᵥ b = c := by
  have : Nonempty (ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) := ⟨b⟩
  rw [localVAdd_def, AddEquiv.apply_symm_apply, vsub_vadd]

/-- The action of local derivations on local lifts is an additive action. -/
noncomputable instance instAddActionLocal (U : T'.Opens) :
    AddAction (LocalLiftDerivation i a f U)
      (ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) where
  zero_vadd := zero_localVAdd
  add_vadd := add_localVAdd

/-- **The action of local derivations is simply transitive.** -/
theorem bijective_localVAdd (U : T'.Opens) :
    Function.Bijective fun x : LocalLiftDerivation i a f U ×
      ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h) ↦ (x.1 +ᵥ x.2, x.2) := by
  refine ⟨fun ⟨D, b⟩ ⟨D', b'⟩ hDb ↦ ?_, fun ⟨c, b⟩ ↦ ?_⟩
  · obtain ⟨hDb, rfl⟩ := Prod.ext_iff.1 hDb
    exact Prod.ext (localVAdd_right_cancel b hDb) rfl
  · exact ⟨⟨LocalLiftDerivation.toLiftDerivation.symm (c -ᵥ b), b⟩,
      Prod.ext (toLiftDerivation_symm_vsub_localVAdd c b) rfl⟩

end ThickeningLift

section Torsor

variable [IsFirstOrderThickening i] [Smooth f]

variable (i a f h) in
/-- **The sheaf of lifts is a torsor under the sheaf of derivations.** For `f` smooth, `i` a
first-order thickening and `a` lying over `h`, local derivations act simply transitively on
local lifts, compatibly with restriction, and lifts exist locally on `T'`. Its sections are,
reducibly, the local lifts (`liftTorsor_sheaf`), on which sections of the sheaf of derivations act
as local derivations (`liftTorsor_smul`). -/
noncomputable abbrev liftTorsor (ha : a ≫ f = i ≫ h) :
    Sheaf.Torsor ((abelianSheafToGrpSheaf (Opens.grothendieckTopology T'.carrier)).obj
      (liftDerivationSheaf i a f)) where
  sheaf := liftSheaf i a f h
  mulAction U := MulAction.compHom _
    (abelianSheafToGrpSheafObjEquiv (liftDerivationSheaf i a f) U).symm.toMonoidHom
  map_smul U V g g' b := by
    obtain ⟨D, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (liftDerivationSheaf i a f) U).surjective g'
    rw [MulAction.compHom_smul_def, MulAction.compHom_smul_def,
      abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply,
      ← toAdd_vadd, toAdd_ofAdd, TypeCat.ofHom_apply, AddCommGrpCat.hom_ofHom]
    exact ThickeningLift.restrictLE_localVAdd g.unop.le _ b
  coversTop := by
    rw [Opens.coversTop_iff]
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨U, hxU, hU⟩ := exists_thickeningLift_restrict h ha x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU⟩, hxU⟩
  bijective U := by
    simp only [MulAction.compHom_smul_def, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      ← toAdd_vadd]
    -- The map is that of `ThickeningLift.bijective_localVAdd` after the bijection
    -- `(g, b) ↦ (((abelianSheafToGrpSheafObjEquiv _ U).symm g).toAdd, b)`.
    exact (ThickeningLift.bijective_localVAdd U.unop).comp
      (((abelianSheafToGrpSheafObjEquiv _ U).symm.toEquiv.trans Multiplicative.toAdd).prodCongr
        (Equiv.refl _)).bijective

variable (i a f h) in
/-- The sheaf of the torsor `liftTorsor` is the sheaf of lifts. -/
theorem liftTorsor_sheaf (ha : a ≫ f = i ≫ h) :
    (liftTorsor i a f h ha).sheaf = liftSheaf i a f h :=
  rfl

/-- A section `g` of the sheaf of derivations over `U` acts on the torsor `liftTorsor` as the
corresponding local derivation. -/
theorem liftTorsor_smul (ha : a ≫ f = i ≫ h) {U : T'.Opensᵒᵖ}
    (g : ((abelianSheafToGrpSheaf (Opens.grothendieckTopology T'.carrier)).obj
      (liftDerivationSheaf i a f)).obj.obj U) (b : (liftTorsor i a f h ha).sheaf.obj.obj U) :
    letI := (liftTorsor i a f h ha).mulAction U
    g • b = ((abelianSheafToGrpSheafObjEquiv (liftDerivationSheaf i a f) U).symm g).toAdd +ᵥ b :=
  rfl

variable (i a f h) in
/-- The **obstruction to lifting** `a` along `i`: the class of the torsor of lifts. -/
noncomputable def liftObstruction (ha : a ≫ f = i ≫ h) :
    Sheaf.NonabelianH1 ((abelianSheafToGrpSheaf (Opens.grothendieckTopology T'.carrier)).obj
      (liftDerivationSheaf i a f)) :=
  Sheaf.NonabelianH1.mk (liftTorsor i a f h ha)

/-- A lift over the open `⊤` of `T'` is a lift. -/
private noncomputable def ofTop
    (c : ThickeningLift (i ∣_ ⊤) ((i ⁻¹ᵁ ⊤).ι ≫ a) f ((⊤ : T'.Opens).ι ≫ h)) :
    ThickeningLift i a f h where
  hom := T'.topIso.inv ≫ c.hom
  comp_hom := by
    have hk : i ≫ T'.topIso.inv = (T.topIso.inv ≫
        T.homOfLE (Scheme.Hom.preimage_top i).ge) ≫ i ∣_ ⊤ := by
      rw [← cancel_mono (⊤ : T'.Opens).ι]
      simp only [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc,
        Scheme.toIso_inv_ι_assoc, Scheme.toIso_inv_ι, Category.comp_id]
    rw [reassoc_of% hk, c.comp_hom, Scheme.homOfLE_ι_assoc, Scheme.toIso_inv_ι_assoc]
  hom_comp := by
    rw [Category.assoc, c.hom_comp]
    simp

variable (i a f h) in
/-- **The obstruction vanishes if and only if `a` lifts.** -/
theorem liftObstruction_eq_one_iff (ha : a ≫ f = i ≫ h) :
    liftObstruction i a f h ha = 1 ↔ Nonempty (ThickeningLift i a f h) := by
  rw [liftObstruction, Sheaf.NonabelianH1.mk_eq_one_iff, liftTorsor_sheaf, liftSheaf_obj]
  refine ⟨fun ⟨s, _⟩ ↦ ⟨ofTop (s (op ⊤))⟩, fun ⟨b⟩ ↦ ⟨fun U ↦ b.restrict U.unop, ?_⟩⟩
  intro U V g
  exact ThickeningLift.restrictLE_restrict g.unop.le b

variable (i a f h) in
/-- The **obstruction class** of `a` in `H¹(T', Der)`, the first sheaf cohomology of the sheaf of
derivations: the image of `liftObstruction` under `Sheaf.NonabelianH1.equivSheafH`. -/
noncomputable def liftObstructionClass (ha : a ≫ f = i ≫ h) :
    Sheaf.H.{u} (liftDerivationSheaf i a f) 1 :=
  Sheaf.NonabelianH1.equivSheafH _ (liftObstruction i a f h ha)

variable (i a f h) in
/-- **The obstruction class vanishes if and only if `a` lifts.** -/
theorem liftObstructionClass_eq_zero_iff (ha : a ≫ f = i ≫ h) :
    liftObstructionClass i a f h ha = 0 ↔ Nonempty (ThickeningLift i a f h) := by
  rw [liftObstructionClass, ← Sheaf.NonabelianH1.equivSheafH_one,
    (Sheaf.NonabelianH1.equivSheafH _).injective.eq_iff, liftObstruction_eq_one_iff]

end Torsor

end TauCeti.AlgebraicGeometry
