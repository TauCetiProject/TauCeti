/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.Devissage

/-!
# Inverse images of coherent modules with formal support

Let `f : X ⟶ Y` be a morphism of formal schemes and `Z = V(𝒥)` a closed formal subscheme of `Y`. The
inverse image of a coherent module formally supported on `Z` is coherent and formally supported on
`f⁻¹ Z = V(𝒥 · 𝒪_X)`, so inverse image restricts to a functor `Coh_Z(Y) ⥤ Coh_{Z'}(X)` for every
closed formal subscheme `Z'` of `X` containing `f⁻¹ Z`
(`TauCeti.FormalScheme.IdealSheafData.cohSupportedPullback`). If `f` is flat, for instance the
inclusion of an open formal subscheme, and the structure sheaf of `Y` is coherent, this functor is
exact. If the structure sheaf of `X` is coherent too, it induces a homomorphism
`f^* : K₀(Coh_Z(Y)) →+ K₀(Coh_{Z'}(X))`
(`TauCeti.FormalScheme.IdealSheafData.cohSupportedK0Pullback`). Both structure sheaves are coherent
if `X` and `Y` are locally noetherian.

By dévissage, `K₀(Coh_Z(Y))` is the group `K′₀(Z)` of coherent modules on `Z` if `Z` is noetherian.
If `f⁻¹ Z` is noetherian as well, then under this identification `f^*` is the inverse image
`K′₀(Z) →+ K′₀(f⁻¹ Z)` along the morphism `f⁻¹ Z ⟶ Z` induced by `f`, which is flat because `f` is
(`TauCeti.FormalScheme.cohSupportedK0Pullback_cohK0EquivCohSupported`).

As for inverse images of strict complexes (`TauCeti.FormalScheme.IdealSheafData.strictK0Pullback`),
allowing `Z'` to be larger than `f⁻¹ Z` lets the functoriality be stated without identifying
`(f ∘ g)⁻¹ Z` and `g⁻¹ (f⁻¹ Z)`.

## Main definitions

* `cohSupportedPullback f h`: the functor `Coh_Z(Y) ⥤ Coh_{Z'}(X)`.
* `cohSupportedK0Pullback f h`: the homomorphism `K₀(Coh_Z(Y)) →+ K₀(Coh_{Z'}(X))` of a flat `f`.

## Main results

* `cohSupportedPullbackId`, `cohSupportedPullbackComp`: functoriality of the functors.
* `cohSupportedK0Pullback_id`, `cohSupportedK0Pullback_comp`: functoriality on `K₀`.
* `map_ιOfLE_cohSupportedK0Pullback`, `cohSupportedK0Pullback_map_ιOfLE`: compatibility with the
  enlargement of supports.
* `map_ιOfLE_isFinitePresentation_cohSupportedK0Pullback`: compatibility with the inverse image
  `K′₀(Y) →+ K′₀(X)` of all coherent modules.
* `cohSupportedK0Pullback_cohK0EquivCohSupported`,
  `cohK0EquivCohSupported_symm_cohSupportedK0Pullback`: compatibility with dévissage.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

universe w w' w'' w₁ w₂ u

open CategoryTheory Limits

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}}

namespace IdealSheafData

variable {𝒥 𝒥' : Y.IdealSheafData} {𝒦 𝒦' : X.IdealSheafData} {ℒ : Z.IdealSheafData}

/-- The inverse image along `f : X ⟶ Y` of a coherent module formally supported on `V(𝒥)` is
coherent and formally supported on the inverse image `V(𝒥 · 𝒪_X)`. No flatness of `f` is needed. -/
theorem cohSupported_extension_pullback {F : Y.Modules} (hF : 𝒥.cohSupported F) (f : X ⟶ Y) :
    (𝒥.extension f).cohSupported ((Modules.pullback f).obj F) :=
  have := (cohSupported_iff.mp hF).1
  cohSupported_iff.mpr ⟨inferInstance,
    formallySupported_extension_pullback (cohSupported_iff.mp hF).2 f⟩

/-- **Inverse image of coherent modules with formal support**: the functor
`f^* : Coh_Z(Y) ⥤ Coh_{Z'}(X)` of a morphism `f : X ⟶ Y`, for closed formal subschemes `Z = V(𝒥)` of
`Y` and `Z' = V(𝒦)` of `X` with `f⁻¹ Z ⊆ Z'`, that is, `𝒦 ≤ 𝒥 · 𝒪_X`. -/
-- The body is exposed so that `cohSupportedPullback_map_hom` typechecks.
@[expose] noncomputable def cohSupportedPullback (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f) :
    𝒥.cohSupported.FullSubcategory ⥤ 𝒦.cohSupported.FullSubcategory :=
  𝒦.cohSupported.lift (𝒥.cohSupported.ι ⋙ Modules.pullback f) fun F ↦
    cohSupported_anti h _ (cohSupported_extension_pullback F.property f)

@[simp]
theorem cohSupportedPullback_obj_obj (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f)
    (F : 𝒥.cohSupported.FullSubcategory) :
    ((cohSupportedPullback f h).obj F).obj = (Modules.pullback f).obj F.obj :=
  (rfl)

@[simp]
theorem cohSupportedPullback_map_hom (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f)
    {F G : 𝒥.cohSupported.FullSubcategory} (φ : F ⟶ G) :
    ((cohSupportedPullback f h).map φ).hom = (Modules.pullback f).map φ.hom :=
  (rfl)

/-- The inverse image of coherent modules with formal support is that of `𝒪_Y`-modules. -/
theorem cohSupportedPullback_comp_ι (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f) :
    cohSupportedPullback f h ⋙ 𝒦.cohSupported.ι = 𝒥.cohSupported.ι ⋙ Modules.pullback f :=
  ObjectProperty.lift_comp_ι _ _ _

/-- The inverse image of coherent modules with formal support along the identity is the enlargement
of supports. -/
noncomputable def cohSupportedPullbackId (h : 𝒥' ≤ 𝒥.extension (𝟙 Y)) :
    cohSupportedPullback (𝟙 Y) h ≅
      ObjectProperty.ιOfLE (cohSupported_anti (h.trans_eq 𝒥.extension_id)) :=
  -- morphisms of supported modules are composed by definition as morphisms of `𝒪_Y`-modules
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ ((Modules.pullbackId Y).app F.obj)) fun φ ↦
    ObjectProperty.hom_ext _ ((Modules.pullbackId Y).hom.naturality φ.hom)

/-- The inverse image of coherent modules with formal support along a composite is the composite of
the inverse images. -/
noncomputable def cohSupportedPullbackComp (g : Z ⟶ X) (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f)
    (h' : ℒ ≤ 𝒦.extension g) :
    cohSupportedPullback f h ⋙ cohSupportedPullback g h' ≅ cohSupportedPullback (g ≫ f)
      (h'.trans ((extension_mono h g).trans_eq (𝒥.extension_comp g f).symm)) :=
  -- morphisms of supported modules are composed by definition as morphisms of `𝒪_Z`-modules
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ ((Modules.pullbackComp g f).app F.obj))
    fun φ ↦ ObjectProperty.hom_ext _ ((Modules.pullbackComp g f).hom.naturality φ.hom)

/-- The isomorphism `cohSupportedPullbackId` is that of `𝒪_Y`-modules. -/
@[simp]
theorem cohSupportedPullbackId_hom_app_hom (h : 𝒥' ≤ 𝒥.extension (𝟙 Y))
    (F : 𝒥.cohSupported.FullSubcategory) :
    ((cohSupportedPullbackId h).hom.app F).hom = (Modules.pullbackId Y).hom.app F.obj :=
  (rfl)

@[simp]
theorem cohSupportedPullbackId_inv_app_hom (h : 𝒥' ≤ 𝒥.extension (𝟙 Y))
    (F : 𝒥.cohSupported.FullSubcategory) :
    ((cohSupportedPullbackId h).inv.app F).hom = (Modules.pullbackId Y).inv.app F.obj :=
  (rfl)

/-- The isomorphism `cohSupportedPullbackComp` is that of `𝒪_Z`-modules. -/
@[simp]
theorem cohSupportedPullbackComp_hom_app_hom (g : Z ⟶ X) (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f)
    (h' : ℒ ≤ 𝒦.extension g) (F : 𝒥.cohSupported.FullSubcategory) :
    ((cohSupportedPullbackComp g f h h').hom.app F).hom =
      (Modules.pullbackComp g f).hom.app F.obj :=
  (rfl)

@[simp]
theorem cohSupportedPullbackComp_inv_app_hom (g : Z ⟶ X) (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f)
    (h' : ℒ ≤ 𝒦.extension g) (F : 𝒥.cohSupported.FullSubcategory) :
    ((cohSupportedPullbackComp g f h h').inv.app F).hom =
      (Modules.pullbackComp g f).inv.app F.obj :=
  (rfl)

instance additive_cohSupportedPullback (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f) :
    (cohSupportedPullback f h).Additive := by
  dsimp only [cohSupportedPullback]
  infer_instance

/-- Inverse image of coherent modules with formal support is right exact. -/
instance preservesFiniteColimits_cohSupportedPullback (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f) :
    PreservesFiniteColimits (cohSupportedPullback f h) :=
  have : PreservesFiniteColimits (𝒥.cohSupported.ι ⋙ Modules.pullback f) :=
    comp_preservesFiniteColimits _ _
  ObjectProperty.preservesFiniteColimits_lift _ _ _

/-- **Inverse image of coherent modules with formal support along a flat morphism `f : X ⟶ Y` is
exact**, if the structure sheaf of `Y` is coherent. -/
instance preservesFiniteLimits_cohSupportedPullback [Y.sheaf.IsCoherentRing] (f : X ⟶ Y) [Flat f]
    (h : 𝒦 ≤ 𝒥.extension f) : PreservesFiniteLimits (cohSupportedPullback f h) :=
  have : PreservesFiniteLimits (𝒥.cohSupported.ι ⋙ Modules.pullback f) :=
    comp_preservesFiniteLimits _ _
  ObjectProperty.preservesFiniteLimits_lift _ _ _

/-! ### The Grothendieck groups -/

section K0

variable [X.sheaf.IsCoherentRing] [Y.sheaf.IsCoherentRing] [Z.sheaf.IsCoherentRing]
  [EssentiallySmall.{w} 𝒥.cohSupported.FullSubcategory]
  [EssentiallySmall.{w₁} 𝒥'.cohSupported.FullSubcategory]
  [EssentiallySmall.{w'} 𝒦.cohSupported.FullSubcategory]
  [EssentiallySmall.{w₂} 𝒦'.cohSupported.FullSubcategory]
  [EssentiallySmall.{w''} ℒ.cohSupported.FullSubcategory]

/-- The homomorphism `f^* : K₀(Coh_Z(Y)) →+ K₀(Coh_{Z'}(X))`, `[F] ↦ [f^* F]`, of a flat morphism
`f : X ⟶ Y` of formal schemes with coherent structure sheaves, for closed formal subschemes
`Z = V(𝒥)` of `Y` and `Z' = V(𝒦)` of `X` with `f⁻¹ Z ⊆ Z'`, that is, `𝒦 ≤ 𝒥 · 𝒪_X`. -/
noncomputable def cohSupportedK0Pullback (f : X ⟶ Y) [Flat f] (h : 𝒦 ≤ 𝒥.extension f) :
    AbelianK0 𝒥.cohSupported.FullSubcategory →+ AbelianK0 𝒦.cohSupported.FullSubcategory :=
  AbelianK0.map (cohSupportedPullback f h)

/-- Inverse image on `K₀` of coherent modules with formal support is the homomorphism induced by the
exact functor `cohSupportedPullback`. -/
theorem cohSupportedK0Pullback_def (f : X ⟶ Y) [Flat f] (h : 𝒦 ≤ 𝒥.extension f) :
    (cohSupportedK0Pullback f h :
      AbelianK0 𝒥.cohSupported.FullSubcategory →+ AbelianK0 𝒦.cohSupported.FullSubcategory) =
      AbelianK0.map (cohSupportedPullback f h) :=
  (rfl)

@[simp]
theorem cohSupportedK0Pullback_of (f : X ⟶ Y) [Flat f] (h : 𝒦 ≤ 𝒥.extension f)
    (F : 𝒥.cohSupported.FullSubcategory) :
    (cohSupportedK0Pullback f h (.of F) : AbelianK0 𝒦.cohSupported.FullSubcategory) =
      .of ((cohSupportedPullback f h).obj F) :=
  AbelianK0.map_of _ F

/-- Inverse image along the identity is the enlargement of supports. -/
@[simp]
theorem cohSupportedK0Pullback_id (h : 𝒥' ≤ 𝒥.extension (𝟙 Y)) :
    (cohSupportedK0Pullback (𝟙 Y) h :
      AbelianK0 𝒥.cohSupported.FullSubcategory →+ AbelianK0 𝒥'.cohSupported.FullSubcategory) =
      AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti (h.trans_eq 𝒥.extension_id))) := by
  rw [cohSupportedK0Pullback_def]
  exact AbelianK0.map_congr _ (cohSupportedPullbackId h)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits in
/-- Inverse images compose: `g^* ∘ f^* = (f ∘ g)^*`, for flat `f` and `g`. -/
@[simp]
theorem cohSupportedK0Pullback_comp (g : Z ⟶ X) (f : X ⟶ Y) [Flat f] [Flat g]
    (h : 𝒦 ≤ 𝒥.extension f) (h' : ℒ ≤ 𝒦.extension g) :
    (cohSupportedK0Pullback g h' :
      AbelianK0 𝒦.cohSupported.FullSubcategory →+ AbelianK0 ℒ.cohSupported.FullSubcategory).comp
        (cohSupportedK0Pullback f h : AbelianK0 𝒥.cohSupported.FullSubcategory →+ _) =
      cohSupportedK0Pullback (g ≫ f)
        (h'.trans ((extension_mono h g).trans_eq (𝒥.extension_comp g f).symm)) := by
  rw [cohSupportedK0Pullback_def, cohSupportedK0Pullback_def, cohSupportedK0Pullback_def,
    ← AbelianK0.map_comp]
  exact AbelianK0.map_congr _ (cohSupportedPullbackComp g f h h')

@[simp]
theorem cohSupportedK0Pullback_cohSupportedK0Pullback (g : Z ⟶ X) (f : X ⟶ Y) [Flat f] [Flat g]
    (h : 𝒦 ≤ 𝒥.extension f) (h' : ℒ ≤ 𝒦.extension g)
    (x : AbelianK0 𝒥.cohSupported.FullSubcategory) :
    (cohSupportedK0Pullback g h'
      (cohSupportedK0Pullback f h x : AbelianK0 𝒦.cohSupported.FullSubcategory) :
        AbelianK0 ℒ.cohSupported.FullSubcategory) =
      cohSupportedK0Pullback (g ≫ f)
        (h'.trans ((extension_mono h g).trans_eq (𝒥.extension_comp g f).symm)) x :=
  DFunLike.congr_fun (cohSupportedK0Pullback_comp g f h h') x

/-! #### Enlargement of supports

The next two lemmas are not tagged `simp`: the inclusion of supports does not occur as data in their
left-hand sides, so `simp` cannot find it.
-/

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits in
/-- Enlarging the supports after an inverse image. -/
theorem map_ιOfLE_cohSupportedK0Pullback (f : X ⟶ Y) [Flat f] (h : 𝒦 ≤ 𝒥.extension f)
    (h' : 𝒦' ≤ 𝒦) (x : AbelianK0 𝒥.cohSupported.FullSubcategory) :
    (AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti h'))
      (cohSupportedK0Pullback f h x : AbelianK0 𝒦.cohSupported.FullSubcategory) :
        AbelianK0 𝒦'.cohSupported.FullSubcategory) = cohSupportedK0Pullback f (h'.trans h) x := by
  rw [cohSupportedK0Pullback_def, cohSupportedK0Pullback_def, ← AddMonoidHom.comp_apply,
    ← AbelianK0.map_comp]
  -- `cohSupportedPullback` is by definition the lift of `Modules.pullback f` to supported modules
  exact DFunLike.congr_fun (AbelianK0.map_congr (cohSupportedPullback f h ⋙ _)
    (ObjectProperty.liftCompιOfLEIso _ _ _ _)) x

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits in
/-- Enlarging the supports before an inverse image. -/
theorem cohSupportedK0Pullback_map_ιOfLE (f : X ⟶ Y) [Flat f] (h : 𝒥' ≤ 𝒥)
    (h' : 𝒦 ≤ 𝒥'.extension f) (x : AbelianK0 𝒥.cohSupported.FullSubcategory) :
    (cohSupportedK0Pullback f h' (AbelianK0.map (ObjectProperty.ιOfLE (cohSupported_anti h)) x :
      AbelianK0 𝒥'.cohSupported.FullSubcategory) : AbelianK0 𝒦.cohSupported.FullSubcategory) =
      cohSupportedK0Pullback f (h'.trans (extension_mono h f)) x := by
  rw [cohSupportedK0Pullback_def, cohSupportedK0Pullback_def, ← AddMonoidHom.comp_apply,
    ← AbelianK0.map_comp]
  -- both underlying modules are `(Modules.pullback f).obj F.obj`, as `ιOfLE` keeps the module
  exact DFunLike.congr_fun (AbelianK0.map_congr _
    (NatIso.ofComponents fun F ↦ ObjectProperty.isoMk _ (Iso.refl _))) x

end K0

section Forget

-- `X` and `Y` have coherent structure sheaves because they are locally noetherian.
variable [X.IsLocallyNoetherian] [Y.IsLocallyNoetherian]
  [EssentiallySmall.{w} 𝒥.cohSupported.FullSubcategory]
  [EssentiallySmall.{w'} 𝒦.cohSupported.FullSubcategory]
  [EssentiallySmall.{w₁} Y.Coh] [EssentiallySmall.{w₂} X.Coh]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits in
/-- Forgetting the supports after an inverse image, for locally noetherian `X` and `Y`: the class of
`f^* F` in `K′₀(X)` is the inverse image of the class of `F` in `K′₀(Y)`. -/
@[simp]
theorem map_ιOfLE_isFinitePresentation_cohSupportedK0Pullback (f : X ⟶ Y) [Flat f]
    (h : 𝒦 ≤ 𝒥.extension f) (x : AbelianK0 𝒥.cohSupported.FullSubcategory) :
    (AbelianK0.map (ObjectProperty.ιOfLE 𝒦.cohSupported_le_isFinitePresentation)
      (cohSupportedK0Pullback f h x : AbelianK0 𝒦.cohSupported.FullSubcategory) : CohK0 X) =
      cohK0Pullback f (AbelianK0.map
        (ObjectProperty.ιOfLE 𝒥.cohSupported_le_isFinitePresentation) x : CohK0 Y) := by
  rw [cohSupportedK0Pullback_def, AbelianK0.map_unique _ _ (cohK0Pullback_of f),
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← AbelianK0.map_comp,
    ← AbelianK0.map_comp]
  -- both underlying modules are `(Modules.pullback f).obj F.obj`, as `ιOfLE` keeps the module
  exact DFunLike.congr_fun (AbelianK0.map_congr _
    (NatIso.ofComponents fun F ↦ ObjectProperty.isoMk _ (Iso.refl _))) x

end Forget

end IdealSheafData

/-! ### Compatibility with dévissage -/

section Devissage

open IdealSheafData

variable {W W' : FormalScheme.{u}} [X.sheaf.IsCoherentRing] [Y.sheaf.IsCoherentRing]
  [W.IsLocallyNoetherian] [CompactSpace W] [W'.IsLocallyNoetherian] [CompactSpace W']
  [EssentiallySmall.{w} W.Coh] [EssentiallySmall.{w'} W'.Coh] {𝒥 : Y.IdealSheafData}
  {𝒦 : X.IdealSheafData} [EssentiallySmall.{w₁} 𝒥.cohSupported.FullSubcategory]
  [EssentiallySmall.{w₂} 𝒦.cohSupported.FullSubcategory]
  (i : W ⟶ Y) (i' : W' ⟶ X) [IsClosedImmersion i] [IsClosedImmersion i']
  (f : X ⟶ Y) (g : W' ⟶ W) [Flat f]

/-- **Flat inverse image is compatible with dévissage.** Let `i : W ⟶ Y` be a noetherian closed
formal subscheme, `f : X ⟶ Y` a flat morphism and `i' : W' ⟶ X` the inverse image of `W`, also
noetherian, where `X` and `Y` have coherent structure sheaves. Then the projection `g : W' ⟶ W` is
flat (`TauCeti.FormalScheme.Flat.of_ker_le_extension`), and under the dévissage isomorphisms
`K′₀(W) ≃+ K₀(Coh_W(Y))` and `K′₀(W') ≃+ K₀(Coh_{W'}(X))`, inverse image along `f` corresponds to
inverse image along `g`. -/
theorem cohSupportedK0Pullback_cohK0EquivCohSupported (hg : i' ≫ f = g ≫ i)
    (hW' : ker i' ≤ (ker i).extension f)
    (hi : (ker i).formallySupported = 𝒥.formallySupported)
    (hi' : (ker i').formallySupported = 𝒦.formallySupported) (h : 𝒦 ≤ 𝒥.extension f)
    (x : CohK0 W) :
    haveI := Flat.of_ker_le_extension hg hW'
    (cohSupportedK0Pullback f h
      (cohK0EquivCohSupported i hi x : AbelianK0 𝒥.cohSupported.FullSubcategory) :
        AbelianK0 𝒦.cohSupported.FullSubcategory) =
      cohK0EquivCohSupported i' hi' (cohK0Pullback g x : CohK0 W') := by
  have := Flat.of_ker_le_extension hg hW'
  refine DFunLike.congr_fun (AbelianK0.hom_ext (f := (cohSupportedK0Pullback f h).comp
    (cohK0EquivCohSupported (𝒥 := 𝒥) i hi).toAddMonoidHom)
    (g := (cohK0EquivCohSupported (𝒥 := 𝒦) i' hi').toAddMonoidHom.comp
      (cohK0Pullback g)) fun G ↦ ?_) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.coe_toAddMonoidHom, ← AddEquiv.symm_apply_eq, cohK0EquivCohSupported_of,
    cohSupportedK0Pullback_of, cohK0Pullback_of,
    -- the ideal sheaf of `W'` kills `f^* i_* G`, so the class of this module is that of
    -- `i'^* f^* i_* G ≅ g^* i^* i_* G ≅ g^* G`
    cohK0EquivCohSupported_symm_of_of_ker_le_annihilator i' hi' _
      (hW'.trans ((extension_mono (ker_le_annihilator_pushforward i G.obj) f).trans
        (extension_annihilator_le f _)))]
  let F := (Coh.pushforward i).obj G
  -- the isomorphism starts at `(Coh.pullback i').obj ((Coh.pullback f).obj F)`. By definition, this
  -- is the module in the goal, as `(Coh.pullback f).obj F` has underlying module `f^* i_* G`
  exact AbelianK0.of_congr ((Coh.pullbackComp i' f).app F ≪≫ eqToIso (by rw [hg]) ≪≫
    ((Coh.pullbackComp g i).app F).symm ≪≫
      (Coh.pullback g).mapIso (asIso ((Coh.pullbackPushforwardAdjunction i).counit.app G)))

/-- The class in `K′₀(W')` of the inverse image along a flat morphism `f : X ⟶ Y` of a coherent
module formally supported on `W` is the inverse image along `g : W' ⟶ W` of its class in `K′₀(W)`.
Here `W` and its inverse image `W'` are noetherian, and `X` and `Y` have coherent structure
sheaves. -/
theorem cohK0EquivCohSupported_symm_cohSupportedK0Pullback (hg : i' ≫ f = g ≫ i)
    (hW' : ker i' ≤ (ker i).extension f)
    (hi : (ker i).formallySupported = 𝒥.formallySupported)
    (hi' : (ker i').formallySupported = 𝒦.formallySupported) (h : 𝒦 ≤ 𝒥.extension f)
    (x : AbelianK0 𝒥.cohSupported.FullSubcategory) :
    haveI := Flat.of_ker_le_extension hg hW'
    (cohK0EquivCohSupported i' hi').symm
        (cohSupportedK0Pullback f h x : AbelianK0 𝒦.cohSupported.FullSubcategory) =
      (cohK0Pullback g ((cohK0EquivCohSupported i hi).symm x : CohK0 W) : CohK0 W') := by
  have := Flat.of_ker_le_extension hg hW'
  rw [AddEquiv.symm_apply_eq, ← cohSupportedK0Pullback_cohK0EquivCohSupported i i' f g hg hW' hi hi'
    h, AddEquiv.apply_symm_apply]

end Devissage

end TauCeti.FormalScheme
