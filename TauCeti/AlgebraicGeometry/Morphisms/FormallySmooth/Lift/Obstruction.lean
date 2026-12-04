/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.DerivationSheaf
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

namespace LocalLiftDerivation

/-- The open `U.ι ''ᵁ ((T'.homOfLE hVU) ''ᵁ U'')` of `T'` contains `V.ι ''ᵁ U''`. -/
theorem image_le_image_image {U V : T'.Opens} (hVU : V ≤ U) {U'' : V.toScheme.Opens}
    {U₀ : U.toScheme.Opens} (e : U'' ≤ T'.homOfLE hVU ⁻¹ᵁ U₀) : V.ι ''ᵁ U'' ≤ U.ι ''ᵁ U₀ :=
  (V.ι.image_mono e).trans (Scheme.ι_image_homOfLE_le_ι_image hVU U₀)

/-- On sections, the inclusion of `V ≤ U` is restriction in `T'`. -/
theorem homOfLE_appLE_sectionsEquiv {U V : T'.Opens} (hVU : V ≤ U) {U'' : V.toScheme.Opens}
    {U₀ : U.toScheme.Opens} (e : U'' ≤ T'.homOfLE hVU ⁻¹ᵁ U₀) (z : Γ(T', U.ι ''ᵁ U₀)) :
    (T'.homOfLE hVU).appLE U₀ U'' e (sectionsEquiv U₀ z) =
      sectionsEquiv U'' (T'.presheaf.map (homOfLE (image_le_image_image hVU e)).op z) := by
  rw [Scheme.homOfLE_appLE]
  rfl

end LocalLiftDerivation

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
theorem restrictLE_localVAdd {U V : T'.Opens} (hVU : V ≤ U) (D : LocalLiftDerivation i a f U)
    (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) :
    restrictLE hVU (D +ᵥ b) = LocalLiftDerivation.restrict hVU D +ᵥ restrictLE hVU b := by
  have hb := restrictLE_hom hVU b
  have hDb := restrictLE_hom hVU (D +ᵥ b)
  refine ThickeningLift.ext <| Scheme.Hom.ext_of_appLE_eq_appLE (hom_base_eq _ _)
    fun W U'' e e' x ↦ ?_
  have e₀ : U'' ≤ (restrictLE hVU b).hom ⁻¹ᵁ W := le_preimage_hom _ _ e
  have e₁ : U'' ≤ T'.homOfLE hVU ⁻¹ᵁ (T'.homOfLE hVU ''ᵁ U'') :=
    ((T'.homOfLE hVU).preimage_image_eq U'').ge
  have e₂ : T'.homOfLE hVU ''ᵁ U'' ≤ b.hom ⁻¹ᵁ W := by
    refine ((T'.homOfLE hVU).image_mono e₀).trans ?_
    rw [hb, Scheme.Hom.comp_preimage]
    exact (T'.homOfLE hVU).image_preimage_le _
  have e₃ : T'.homOfLE hVU ''ᵁ U'' ≤ (D +ᵥ b).hom ⁻¹ᵁ W := le_preimage_hom _ _ e₂
  rw [Scheme.Hom.congr_appLE _ hDb W U'' e (by rw [← hDb]; exact e),
    ← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ e₃ e₁, CommRingCat.comp_apply,
    hom_localVAdd_appLE _ _ e₂, map_add, hom_localVAdd_appLE _ _ e₀,
    Scheme.Hom.congr_appLE _ hb W U'' e₀ (by rw [← hb]; exact e₀),
    ← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ e₂ e₁, CommRingCat.comp_apply,
    LocalLiftDerivation.toLiftDerivation_apply, LocalLiftDerivation.toLiftDerivation_apply,
    LocalLiftDerivation.homOfLE_appLE_sectionsEquiv hVU e₁,
    ← LocalLiftDerivation.apply_map_self]
  rfl

end ThickeningLift

section Torsor

variable [IsFirstOrderThickening i]

/-- The action of local derivations over `U`, written multiplicatively, on the lifts over `U`. -/
@[instance_reducible]
private noncomputable def liftMulAction (U : T'.Opens) :
    MulAction (Multiplicative (LocalLiftDerivation i a f U))
      (ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) where
  smul g b := g.toAdd +ᵥ b
  one_smul b := by
    have : Nonempty (ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) := ⟨b⟩
    change (0 : LocalLiftDerivation i a f U) +ᵥ b = b
    rw [ThickeningLift.localVAdd_def, map_zero, zero_vadd]
  mul_smul g g' b := by
    have : Nonempty (ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) := ⟨b⟩
    change (g.toAdd + g'.toAdd : LocalLiftDerivation i a f U) +ᵥ b = g.toAdd +ᵥ (g'.toAdd +ᵥ b)
    rw [ThickeningLift.localVAdd_def, ThickeningLift.localVAdd_def,
      ThickeningLift.localVAdd_def, map_add, add_vadd]

variable [Smooth f]

variable (i a f h) in
/-- **The sheaf of lifts is a torsor under the sheaf of derivations.** For `f` smooth, `i` a
first-order thickening and `a` lying over `h`, local derivations act simply transitively on
local lifts, compatibly with restriction, and lifts exist locally on `T'`. -/
noncomputable def liftTorsor (ha : a ≫ f = i ≫ h) :
    Sheaf.Torsor ((abelianSheafToGrpSheaf (Opens.grothendieckTopology T'.carrier)).obj
      (liftDerivationSheaf i a f)) where
  sheaf := ⟨liftPresheaf i a f h, isSheaf_liftPresheaf i a f h⟩
  mulAction U :=
    letI := liftMulAction (i := i) (a := a) (f := f) (h := h) U.unop
    MulAction.compHom _
      (abelianSheafToGrpSheafObjEquiv (liftDerivationSheaf i a f) U).symm.toMonoidHom
  map_smul U V g g' b := ThickeningLift.restrictLE_localVAdd g.unop.le _ b
  coversTop := by
    rw [Opens.coversTop_iff]
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨U, hxU, hU⟩ := exists_thickeningLift_restrict h ha x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU⟩, hxU⟩
  bijective U := by
    refine ⟨fun ⟨g, b⟩ ⟨g', b'⟩ hgb ↦ ?_, fun ⟨c, b⟩ ↦ ?_⟩
    · obtain ⟨hgb, rfl⟩ := Prod.ext_iff.1 hgb
      have : Nonempty (ThickeningLift (i ∣_ U.unop) ((i ⁻¹ᵁ U.unop).ι ≫ a) f
        (Scheme.Opens.ι U.unop ≫ h)) := ⟨b⟩
      refine Prod.ext ?_ rfl
      change LocalLiftDerivation.toLiftDerivation (Multiplicative.toAdd g) +ᵥ b =
        LocalLiftDerivation.toLiftDerivation (Multiplicative.toAdd g') +ᵥ b at hgb
      exact Multiplicative.toAdd.injective
        (LocalLiftDerivation.toLiftDerivation.injective (vadd_right_cancel b hgb))
    · have : Nonempty (ThickeningLift (i ∣_ U.unop) ((i ⁻¹ᵁ U.unop).ι ≫ a) f
        (Scheme.Opens.ι U.unop ≫ h)) := ⟨b⟩
      refine ⟨⟨Multiplicative.ofAdd (LocalLiftDerivation.toLiftDerivation.symm (c -ᵥ b)), b⟩,
        Prod.ext ?_ rfl⟩
      change LocalLiftDerivation.toLiftDerivation
        (LocalLiftDerivation.toLiftDerivation.symm (c -ᵥ b)) +ᵥ b = c
      rw [AddEquiv.apply_symm_apply, vsub_vadd]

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
  rw [liftObstruction, Sheaf.NonabelianH1.mk_eq_one_iff]
  change (liftPresheaf i a f h).sections.Nonempty ↔ _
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
