/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Coherent.Pushforward
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.Coherent
public import TauCeti.AlgebraicGeometry.FormalScheme.Noetherian
public import TauCeti.CategoryTheory.GrothendieckGroup.Devissage
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.FormalSupport
import TauCeti.AlgebraicGeometry.FormalScheme.IdealSheaf.Pullback

/-!
# Dévissage for formally supported coherent modules

Let `X` be a noetherian formal scheme, or more generally one whose structure sheaf is a coherent
sheaf of rings, and `i : Y ⟶ X` a closed immersion with ideal sheaf `𝒥` and `Y` quasi-compact and
locally noetherian. A coherent `𝒪_X`-module `F` formally supported on `Y` is killed by a power of
`𝒥`, so it has the finite filtration `F ⊇ 𝒥 F ⊇ 𝒥² F ⊇ ⋯` by coherent submodules, and the factors,
being killed by `𝒥`, are direct images of coherent modules on `Y`. By dévissage, direct image along
`i` is an isomorphism

`K′₀(Y) ≃+ K₀(Coh_Y(X))`

onto the Grothendieck group of the coherent modules formally supported on `Y`
(`TauCeti.FormalScheme.cohK0EquivCohSupported`). Its inverse attaches to every coherent `F` formally
supported on `Y` a class in `K′₀(Y)`, the sum of the classes of the factors of any finite filtration
of `F` whose factors are direct images from `Y`. This class is `[i^* F]` if `𝒥` kills `F`, but not
in general: for `Spec 𝔽_p → Spf ℤ_p` and `F = ℤ/pⁿ` it is `n [𝔽_p]`, while `i^* F = 𝔽_p`.

We write `Y = V(𝒥)` if `Y` is given by a closed immersion into `X` with ideal sheaf `𝒥`. The target
depends only on the class of formally supported modules. So `K′₀(Y)` does not change when `Y = V(𝒥)`
is replaced by a `Y' = V(𝒥ⁿ)` with `n ≠ 0`, or by any closed formal subscheme with the same formally
supported modules (`TauCeti.FormalScheme.cohK0EquivOfFormallySupportedEq`), which on
`Spf A` means an ideal with the same radical (`TauCeti.FormalScheme.cohK0EquivOfRadicalEq`).

The isomorphism is stated for every ideal sheaf `𝒥` with the same formally supported modules as the
ideal sheaf `ker i` of `Y`. For `𝒥 = ker i` the hypothesis is `rfl`, and for `ker i = 𝒥 ^ n` it is
`TauCeti.FormalScheme.IdealSheafData.formallySupported_pow`.

## Main definitions

* `TauCeti.FormalScheme.cohK0EquivCohSupported`: dévissage, `K′₀(Y) ≃+ K₀(Coh_Y(X))`.
* `TauCeti.FormalScheme.cohK0EquivOfFormallySupportedEq` and
  `TauCeti.FormalScheme.cohK0EquivOfRadicalEq`: `K′₀(Y) ≃+ K′₀(Y')` for closed formal subschemes
  with the same formally supported modules.

## Main results

* `TauCeti.FormalScheme.hasFiniteFlag_essImage_pushforward_of_pow_le_annihilator`: the filtration.
* `TauCeti.FormalScheme.cohK0EquivCohSupported_symm_of_eq_sum` and
  `TauCeti.FormalScheme.cohK0EquivCohSupported_symm_of_of_ker_le_annihilator`: the inverse.
* `TauCeti.FormalScheme.cohK0EquivCohSupported_symm_of_cokernel_ker_ι`: the class of `𝒪_X ⧸ ker i`
  is `[𝒪_Y]`.
* `TauCeti.FormalScheme.map_ιOfLE_isFinitePresentation_cohK0EquivCohSupported`: after forgetting the
  support, the dévissage isomorphism is the direct image `K′₀(Y) → K′₀(X)`.
* `TauCeti.FormalScheme.of_mem_range_cohK0Pushforward`: the class in `K′₀(X)` of a coherent module
  formally supported on `Y` comes from `K′₀(Y)`.
* `TauCeti.FormalScheme.map_ιOfLE_cohK0EquivCohSupported`: compatibility with enlarging the support.
* `TauCeti.FormalScheme.cohK0Pushforward_bijective_of_formallySupported_eq` and
  `TauCeti.FormalScheme.cohK0Pushforward_bijective_of_ker_eq_pow`: direct image is an isomorphism on
  `K′₀` between closed formal subschemes with the same formally supported modules, such as `V(𝒥)`
  and `V(𝒥ⁿ)`.

## References

* D. Quillen, *Higher algebraic K-theory: I*, §5, Theorem 4.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

universe w w' w'' w''' u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open TauCeti.ExactStructure

namespace TauCeti.FormalScheme

variable {X Y Y' : FormalScheme.{u}}

/-- **The filtration by powers of an ideal sheaf.** Let `i : Y ⟶ X` be a closed immersion into a
formal scheme whose structure sheaf is a coherent sheaf of rings, for instance a locally noetherian
one. A coherent `𝒪_X`-module killed by a power of the ideal sheaf of
`Y` has a finite filtration whose factors are direct images of coherent modules on `Y`. -/
theorem hasFiniteFlag_essImage_pushforward_of_pow_le_annihilator [X.sheaf.IsCoherentRing]
    (i : Y ⟶ X) [IsClosedImmersion i] {n : ℕ} {F : X.Modules} [hF : F.IsFinitePresentation]
    (h : IdealSheafData.ker i ^ n ≤ SheafOfModules.annihilator (R := X.sheaf) F) :
    (abelian X.Modules).hasFiniteFlag (Coh.ι Y ⋙ Modules.pushforward i).essImage F := by
  induction n generalizing F with
  | zero =>
    rw [pow_zero, SheafOfModules.Submodule.one_eq_top (R := X.sheaf), top_le_iff,
      SheafOfModules.annihilator_eq_top_iff (R := X.sheaf)] at h
    exact (FiniteFlag.nil _ _ h).hasFiniteFlag
  | succ n ih =>
    -- `F ⟶ i_* i^* F` is the quotient by `𝒥 F`, which is killed by `𝒥 ^ n`
    let G : Y.Coh := (Coh.pullback i).obj ⟨F, hF⟩
    let η : F ⟶ (Modules.pushforward i).obj G.obj :=
      (Modules.pullbackPushforwardAdjunction i).unit.app F
    have : Epi η := Modules.epi_pullbackPushforwardAdjunction_unit_app i F
    have : (kernel η).IsFinitePresentation :=
      (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_kernel η hF
        (IsClosedImmersion.isFinitePresentation_pushforward i G.obj)
    exact ((abelian X.Modules).hasFiniteFlag _).prop_X₂_of_shortExact
      (S := ShortComplex.mk (kernel.ι η) η (kernel.condition η)) ⟨ShortComplex.exact_kernel η⟩
      (ih (Modules.le_annihilator_kernel_unit_app i (h.trans' (pow_succ _ _).ge)))
      ((abelian X.Modules).le_hasFiniteFlag _ _
        ((Coh.ι Y ⋙ Modules.pushforward i).obj_mem_essImage G))

/-- Direct images of coherent modules along a closed immersion `i : Y ⟶ X` are coherent and formally
supported on `V(𝒥)`, for every ideal sheaf `𝒥` whose formally supported modules include those of the
ideal sheaf of `Y`. -/
theorem cohSupported_pushforward {𝒥 : X.IdealSheafData} (i : Y ⟶ X) [IsClosedImmersion i]
    (h : (IdealSheafData.ker i).formallySupported ≤ 𝒥.formallySupported) (G : Y.Modules)
    [G.IsFinitePresentation] : 𝒥.cohSupported ((Modules.pushforward i).obj G) :=
  IdealSheafData.cohSupported_iff.mpr
    ⟨inferInstance, h _ <|
      IdealSheafData.formallySupported_pushforward_of_pow_le_ker (n := 1) (pow_one _).le G⟩

/-- The structure sheaf `𝒪_X ⧸ ker i` of a closed formal subscheme `i : Y ⟶ X`, as an `𝒪_X`-module,
is coherent and formally supported on `Y`, and hence on `V(𝒥)` if `𝒥` is as in `h`. -/
theorem cohSupported_cokernel_ker_ι {𝒥 : X.IdealSheafData} (i : Y ⟶ X) [IsClosedImmersion i]
    (h : (IdealSheafData.ker i).formallySupported ≤ 𝒥.formallySupported) :
    𝒥.cohSupported (cokernel (IdealSheafData.ker i).ι) :=
  have := IsClosedImmersion.isFiniteType_ker i
  have hi := IdealSheafData.cohSupported_iff.mp
    (IdealSheafData.cohSupported_cokernel_ι (𝒥 := IdealSheafData.ker i))
  IdealSheafData.cohSupported_iff.mpr ⟨hi.1, h _ hi.2⟩

section Devissage

variable [X.sheaf.IsCoherentRing] [Y.IsLocallyNoetherian] [CompactSpace Y]
  [Y'.IsLocallyNoetherian] [CompactSpace Y'] [EssentiallySmall.{w} Y.Coh]
  [EssentiallySmall.{w''} Y'.Coh] {𝒥 𝒥' : X.IdealSheafData}
  [EssentiallySmall.{w'} 𝒥.cohSupported.FullSubcategory]
  [EssentiallySmall.{w'''} 𝒥'.cohSupported.FullSubcategory]

section

variable (i : Y ⟶ X) [IsClosedImmersion i]
  (h : (IdealSheafData.ker i).formallySupported = 𝒥.formallySupported)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- **Dévissage for formally supported coherent modules.** For a closed immersion `i : Y ⟶ X` of
a noetherian `Y` into a formal scheme whose structure sheaf is coherent, for instance a noetherian
one, direct image induces an isomorphism from `K′₀(Y)` to the Grothendieck group `K₀(Coh_Y(X))` of
the coherent `𝒪_X`-modules formally supported on `Y`. These are the coherent modules formally
supported on `V(𝒥)` for every ideal sheaf `𝒥` as in `h`, such as `𝒥 = ker i`. -/
noncomputable def cohK0EquivCohSupported :
    CohK0 Y ≃+ AbelianK0 𝒥.cohSupported.FullSubcategory :=
  AbelianK0.devissageEquivFullSubcategory (Coh.ι Y ⋙ Modules.pushforward i) 𝒥.cohSupported
    (fun G ↦ cohSupported_pushforward i h.le G.obj) fun F hF ↦ by
      obtain ⟨hF, hs⟩ := IdealSheafData.cohSupported_iff.mp hF
      have hi := LocallyRingedSpace.IsClosedImmersion.isClosedEmbedding i.hom
      -- the underlying space of `Y` is by definition that of its presheafed space
      have : CompactSpace Y.toPresheafedSpace := ‹CompactSpace Y›
      rw [← h, IdealSheafData.formallySupported_iff_exists_pow_le_annihilator_of_isCompact
        (isCompact_range hi.continuous) fun x hx ↦ IdealSheafData.stalkIdeal_ker_eq_top i
          (hi.isClosed_range.closure_eq.symm ▸ hx)] at hs
      exact hasFiniteFlag_essImage_pushforward_of_pow_le_annihilator i hs.choose_spec

/-- The dévissage isomorphism sends `[G]` to `[i_* G]`. -/
@[simp]
theorem cohK0EquivCohSupported_of (G : Y.Coh) :
    (cohK0EquivCohSupported i h (.of G) : AbelianK0 𝒥.cohSupported.FullSubcategory) =
      .of ⟨(Modules.pushforward i).obj G.obj, cohSupported_pushforward i h.le G.obj⟩ := by
  rw [cohK0EquivCohSupported, AbelianK0.devissageEquivFullSubcategory_apply]
  exact AbelianK0.map_of _ G

/-- The inverse of the dévissage isomorphism sends `[i_* G]` to `[G]`. -/
@[simp]
theorem cohK0EquivCohSupported_symm_of_pushforward (G : Y.Coh) :
    (cohK0EquivCohSupported i h).symm
        (.of ⟨(Modules.pushforward i).obj G.obj, cohSupported_pushforward i h.le G.obj⟩) =
      (.of G : CohK0 Y) := by
  rw [AddEquiv.symm_apply_eq, cohK0EquivCohSupported_of]

/-- **The class in `K′₀(Y)` of a coherent module formally supported on `Y`** is the sum of the
classes of the coherent modules `G k` on `Y` whose direct images are the factors of a finite
filtration of the module. -/
theorem cohK0EquivCohSupported_symm_of_eq_sum {F : 𝒥.cohSupported.FullSubcategory}
    {P : ObjectProperty X.Modules} {n : ℕ} (f : FiniteFlag (abelian X.Modules) P F.obj n)
    (G : Fin n → Y.Coh) (e : ∀ k, (Modules.pushforward i).obj (G k).obj ≅ f.piece k) :
    (cohK0EquivCohSupported i h).symm (.of F) = (∑ k, .of (G k) : CohK0 Y) :=
  AbelianK0.devissageEquivFullSubcategory_symm_of_eq_sum _ _ _ _ f G e

/-- If the ideal sheaf of `Y` kills `F`, the class of `F` in `K′₀(Y)` is that of `i^* F`. -/
theorem cohK0EquivCohSupported_symm_of_of_ker_le_annihilator (F : 𝒥.cohSupported.FullSubcategory)
    (hF : IdealSheafData.ker i ≤ SheafOfModules.annihilator (R := X.sheaf) F.obj) :
    (cohK0EquivCohSupported i h).symm (.of F) =
      (.of ((Coh.pullback i).obj ⟨F.obj, (IdealSheafData.cohSupported_iff.mp F.property).1⟩) :
        CohK0 Y) := by
  have : IsIso ((Modules.pullbackPushforwardAdjunction i).unit.app F.obj) :=
    (Modules.pullbackPushforwardAdjunction i).isIso_unit_app_iff_mem_essImage.mpr
      ((Modules.essImage_pushforward_iff i).mpr hF)
  let e := asIso ((Modules.pullbackPushforwardAdjunction i).unit.app F.obj)
  rw [AddEquiv.symm_apply_eq, cohK0EquivCohSupported_of]
  exact AbelianK0.of_congr (ObjectProperty.isoMk _ e)

/-- The class in `K′₀(Y)` of the structure sheaf `𝒪_X ⧸ ker i` of `Y`, as an `𝒪_X`-module, is
`[𝒪_Y]`. -/
@[simp]
theorem cohK0EquivCohSupported_symm_of_cokernel_ker_ι :
    (cohK0EquivCohSupported i h).symm
        (.of ⟨cokernel (IdealSheafData.ker i).ι, cohSupported_cokernel_ker_ι i h.le⟩) =
      (.of (𝟙_ Y.Coh) : CohK0 Y) :=
  -- the module underlying the tensor unit `𝟙_ Y.Coh` is by definition the structure sheaf
  (cohK0EquivCohSupported_symm_of_of_ker_le_annihilator i h ⟨_, cohSupported_cokernel_ker_ι i h.le⟩
    (SheafOfModules.annihilator_cokernel_ι (R := X.sheaf) _).ge).trans <|
      AbelianK0.of_congr (ObjectProperty.isoMk _ (IdealSheafData.pullbackCokernelKerιIso i))

end

/-! ### Changing the closed formal subscheme -/

/-- **Dévissage is compatible with enlarging the support.** For closed immersions `j : Y ⟶ Y'` and
`i : Y' ⟶ X`, the inclusion of `Coh_Y(X)` in `Coh_{Y'}(X)` corresponds on `K′₀` to direct image
along `j`. -/
theorem map_ιOfLE_cohK0EquivCohSupported (j : Y ⟶ Y') (i : Y' ⟶ X) [IsClosedImmersion j]
    [IsClosedImmersion i]
    (h : (IdealSheafData.ker (j ≫ i)).formallySupported = 𝒥.formallySupported)
    (h' : (IdealSheafData.ker i).formallySupported = 𝒥'.formallySupported)
    (hle : 𝒥.cohSupported ≤ 𝒥'.cohSupported) (x : CohK0 Y) :
    (AbelianK0.map (ObjectProperty.ιOfLE hle)
        (cohK0EquivCohSupported (j ≫ i) h x : AbelianK0 𝒥.cohSupported.FullSubcategory) :
      AbelianK0 𝒥'.cohSupported.FullSubcategory) =
      cohK0EquivCohSupported i h' (cohK0Pushforward j x : CohK0 Y') := by
  suffices ((AbelianK0.map (ObjectProperty.ιOfLE hle)).comp
      (cohK0EquivCohSupported (𝒥 := 𝒥) (j ≫ i) h).toAddMonoidHom :
        CohK0 Y →+ AbelianK0 𝒥'.cohSupported.FullSubcategory) =
      (cohK0EquivCohSupported i h').toAddMonoidHom.comp (cohK0Pushforward j : CohK0 Y →+ CohK0 Y')
    from DFunLike.congr_fun this x
  refine AbelianK0.hom_ext fun G ↦ ?_
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, cohK0EquivCohSupported_of,
    AbelianK0.map_of, cohK0Pushforward_of]
  exact AbelianK0.of_congr (ObjectProperty.isoMk _ ((Modules.pushforwardComp j i).app G.obj).symm)

/-- Let `X` be a formal scheme whose structure sheaf is coherent, for instance a noetherian one.
Noetherian closed formal subschemes `Y` and `Y'` of `X` with the same formally supported modules
have isomorphic groups `K′₀`: both are the Grothendieck group of the coherent modules formally
supported on them (`cohK0EquivCohSupported_cohK0EquivOfFormallySupportedEq`). -/
noncomputable def cohK0EquivOfFormallySupportedEq (i : Y ⟶ X) (i' : Y' ⟶ X) [IsClosedImmersion i]
    [IsClosedImmersion i']
    (h : (IdealSheafData.ker i).formallySupported = (IdealSheafData.ker i').formallySupported) :
    CohK0 Y ≃+ CohK0 Y' :=
  (cohK0EquivCohSupported.{w, u + 1} i h).trans (cohK0EquivCohSupported.{w'', u + 1} i' rfl).symm

/-- The isomorphism `K′₀(Y) ≃+ K′₀(Y')` preserves the class of the direct image in the Grothendieck
group of the coherent modules formally supported on `Y'`, or equivalently on `Y`. -/
@[simp]
theorem cohK0EquivCohSupported_cohK0EquivOfFormallySupportedEq (i : Y ⟶ X) (i' : Y' ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion i']
    (h : (IdealSheafData.ker i).formallySupported = (IdealSheafData.ker i').formallySupported)
    (x : CohK0 Y) :
    cohK0EquivCohSupported.{w'', u + 1} i' rfl (cohK0EquivOfFormallySupportedEq i i' h x) =
      cohK0EquivCohSupported.{w, u + 1} i h x :=
  AddEquiv.apply_symm_apply _ _

/-- For `Y ⊆ Y' ⊆ X`, the isomorphism `K′₀(Y) ≃+ K′₀(Y')` is direct image. -/
@[simp]
theorem cohK0EquivOfFormallySupportedEq_comp_eq_cohK0Pushforward (j : Y ⟶ Y') (i : Y' ⟶ X)
    [IsClosedImmersion j] [IsClosedImmersion i]
    (h : (IdealSheafData.ker (j ≫ i)).formallySupported =
      (IdealSheafData.ker i).formallySupported) (x : CohK0 Y) :
    (cohK0EquivOfFormallySupportedEq (j ≫ i) i h x : CohK0 Y') = cohK0Pushforward j x := by
  refine (cohK0EquivCohSupported.{w'', u + 1} i rfl).injective ?_
  rw [cohK0EquivCohSupported_cohK0EquivOfFormallySupportedEq,
    ← map_ιOfLE_cohK0EquivCohSupported j i h rfl le_rfl, AbelianK0.map_ιOfLE_refl,
    AddMonoidHom.id_apply]

omit [CompactSpace Y] in
/-- **`K′₀` does not see nilpotent structure.** Let `Y ⊆ Y'` be noetherian closed formal
subschemes of a formal scheme `X` whose structure sheaf is coherent, for instance a noetherian one,
with the same formally supported modules. Then direct image `K′₀(Y) → K′₀(Y')` is bijective. -/
theorem cohK0Pushforward_bijective_of_formallySupported_eq (j : Y ⟶ Y') (i : Y' ⟶ X)
    [IsClosedImmersion j] [IsClosedImmersion i]
    (h : (IdealSheafData.ker (j ≫ i)).formallySupported =
      (IdealSheafData.ker i).formallySupported) :
    Function.Bijective (cohK0Pushforward j : CohK0 Y →+ CohK0 Y') :=
  -- the underlying space of `Y'` is by definition that of its presheafed space
  have : CompactSpace Y'.toPresheafedSpace := ‹CompactSpace Y'›
  have : CompactSpace Y :=
    (LocallyRingedSpace.IsClosedImmersion.isClosedEmbedding j.hom).compactSpace
  funext (cohK0EquivOfFormallySupportedEq_comp_eq_cohK0Pushforward j i h) ▸
    (cohK0EquivOfFormallySupportedEq (j ≫ i) i h).bijective

omit [CompactSpace Y] in
/-- For noetherian `Y = V(𝒥)` and `Y' = V(𝒥ⁿ)` in a formal scheme `X` whose structure sheaf is
coherent, for instance a noetherian one, direct image `K′₀(V(𝒥)) → K′₀(V(𝒥ⁿ))` is bijective.
For `n = 0` both closed formal subschemes are empty, as `V(𝒥)` lies in `V(𝒥⁰)`. -/
theorem cohK0Pushforward_bijective_of_ker_eq_pow (j : Y ⟶ Y') (i : Y' ⟶ X) [IsClosedImmersion j]
    [IsClosedImmersion i] {n : ℕ}
    (h : IdealSheafData.ker i = IdealSheafData.ker (j ≫ i) ^ n) :
    Function.Bijective (cohK0Pushforward j : CohK0 Y →+ CohK0 Y') :=
  cohK0Pushforward_bijective_of_formallySupported_eq j i <| by
    obtain rfl | hn := eq_or_ne n 0
    · rw [pow_zero, SheafOfModules.Submodule.one_eq_top (R := X.sheaf)] at h
      rw [h, top_le_iff.mp (h.ge.trans (IdealSheafData.ker_le_ker_comp j i))]
    · rw [h, IdealSheafData.formallySupported_pow _ hn]

end Devissage

section ForgetSupport

/-! ### Forgetting the support -/

variable [X.IsLocallyNoetherian] [Y.IsLocallyNoetherian] [CompactSpace Y]
  [EssentiallySmall.{w''} X.Coh] [EssentiallySmall.{w} Y.Coh] (i : Y ⟶ X) [IsClosedImmersion i]

/-- The dévissage isomorphism `K′₀(Y) ≃+ K₀(Coh_Y(X))`, followed by the map to `K′₀(X)` which
forgets the support, is direct image along `i`. -/
@[simp]
theorem map_ιOfLE_isFinitePresentation_cohK0EquivCohSupported {𝒥 : X.IdealSheafData}
    [EssentiallySmall.{w'} 𝒥.cohSupported.FullSubcategory]
    (h : (IdealSheafData.ker i).formallySupported = 𝒥.formallySupported) (x : CohK0 Y) :
    (AbelianK0.map (ObjectProperty.ιOfLE 𝒥.cohSupported_le_isFinitePresentation)
      (cohK0EquivCohSupported i h x : AbelianK0 𝒥.cohSupported.FullSubcategory) : CohK0 X) =
      cohK0Pushforward i x := by
  suffices ((AbelianK0.map (ObjectProperty.ιOfLE 𝒥.cohSupported_le_isFinitePresentation)).comp
      (cohK0EquivCohSupported (𝒥 := 𝒥) i h).toAddMonoidHom : CohK0 Y →+ CohK0 X) =
      cohK0Pushforward i from DFunLike.congr_fun this x
  refine AbelianK0.hom_ext fun G ↦ ?_
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, cohK0EquivCohSupported_of,
    AbelianK0.map_of, cohK0Pushforward_of]
  -- both underlying modules are `(Modules.pushforward i).obj G.obj`: on the left because `ιOfLE`
  -- keeps the underlying object by definition, on the right by `Coh.pushforward_obj_obj`
  exact AbelianK0.of_congr (ObjectProperty.isoMk _ (Iso.refl _))

/-- The class in `K′₀(X)` of a coherent module which is formally supported on a noetherian closed
formal subscheme `Y` is a direct image from `K′₀(Y)`. -/
theorem of_mem_range_cohK0Pushforward (F : X.Coh)
    (hF : (IdealSheafData.ker i).formallySupported F.obj) :
    (.of F : CohK0 X) ∈ (cohK0Pushforward i : CohK0 Y →+ CohK0 X).range := by
  let F' : (IdealSheafData.ker i).cohSupported.FullSubcategory :=
    ⟨F.obj, IdealSheafData.cohSupported_iff.mpr ⟨inferInstance, hF⟩⟩
  refine ⟨(cohK0EquivCohSupported.{w, u + 1} i rfl).symm (.of F'), ?_⟩
  rw [← map_ιOfLE_isFinitePresentation_cohK0EquivCohSupported.{w, u + 1, w''} i rfl,
    AddEquiv.apply_symm_apply, AbelianK0.map_of]
  -- `ιOfLE` keeps the underlying object by definition, so both underlying modules are `F.obj`
  exact AbelianK0.of_congr (ObjectProperty.isoMk _ (Iso.refl _))

end ForgetSupport

section Spf

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [IsNoetherianRing A]

/-- For ideals `I` and `J` with the same radical of a noetherian adic ring `A`, the closed formal
subschemes `Spf (A ⧸ I)` and `Spf (A ⧸ J)` of `Spf A` have isomorphic groups `K′₀`. This is the
isomorphism `cohK0EquivOfFormallySupportedEq` for these subschemes
(`cohK0EquivOfRadicalEq_eq_cohK0EquivOfFormallySupportedEq`). -/
noncomputable def cohK0EquivOfRadicalEq {I J : Ideal A} (h : I.radical = J.radical)
    [EssentiallySmall.{w} (ofSpf (A ⧸ I)).Coh] [EssentiallySmall.{w'} (ofSpf (A ⧸ J)).Coh] :
    CohK0 (ofSpf (A ⧸ I)) ≃+ CohK0 (ofSpf (A ⧸ J)) :=
  cohK0EquivOfFormallySupportedEq (X := ofSpf A)
    (ofSpfMap (Ideal.Quotient.mk I) (QuotientRing.isOpenQuotientMap_mk I).continuous)
    (ofSpfMap (Ideal.Quotient.mk J) (QuotientRing.isOpenQuotientMap_mk J).continuous)
    ((IdealSheafData.formallySupported_ker_ofSpfMap_quotientMk_eq_formallySupported_iff I J).mpr h)

/-- The isomorphism `K′₀(Spf (A ⧸ I)) ≃+ K′₀(Spf (A ⧸ J))` for ideals with the same radical is the
one for closed formal subschemes of `Spf A` with the same formally supported modules. -/
theorem cohK0EquivOfRadicalEq_eq_cohK0EquivOfFormallySupportedEq {I J : Ideal A}
    (h : I.radical = J.radical) [EssentiallySmall.{w} (ofSpf (A ⧸ I)).Coh]
    [EssentiallySmall.{w'} (ofSpf (A ⧸ J)).Coh] :
    (cohK0EquivOfRadicalEq h : CohK0 (ofSpf (A ⧸ I)) ≃+ CohK0 (ofSpf (A ⧸ J))) =
      cohK0EquivOfFormallySupportedEq (X := ofSpf A)
        (ofSpfMap (Ideal.Quotient.mk I) (QuotientRing.isOpenQuotientMap_mk I).continuous)
        (ofSpfMap (Ideal.Quotient.mk J) (QuotientRing.isOpenQuotientMap_mk J).continuous)
        ((IdealSheafData.formallySupported_ker_ofSpfMap_quotientMk_eq_formallySupported_iff I
          J).mpr h) :=
  (rfl)

/-- The isomorphism `K′₀(Spf (A ⧸ I)) ≃+ K′₀(Spf (A ⧸ J))` preserves the class of the direct image
in the Grothendieck group of the coherent modules formally supported on `Spf (A ⧸ J)`, or
equivalently on `Spf (A ⧸ I)`. This determines it. -/
@[simp]
theorem cohK0EquivCohSupported_cohK0EquivOfRadicalEq {I J : Ideal A} (h : I.radical = J.radical)
    [EssentiallySmall.{w} (ofSpf (A ⧸ I)).Coh] [EssentiallySmall.{w'} (ofSpf (A ⧸ J)).Coh]
    (x : CohK0 (ofSpf (A ⧸ I))) :
    cohK0EquivCohSupported.{w', u + 1} (X := ofSpf A)
        (ofSpfMap (Ideal.Quotient.mk J) (QuotientRing.isOpenQuotientMap_mk J).continuous) rfl
        (cohK0EquivOfRadicalEq h x) =
      cohK0EquivCohSupported.{w, u + 1} (X := ofSpf A)
        (ofSpfMap (Ideal.Quotient.mk I) (QuotientRing.isOpenQuotientMap_mk I).continuous)
        ((IdealSheafData.formallySupported_ker_ofSpfMap_quotientMk_eq_formallySupported_iff I
          J).mpr h) x := by
  rw [cohK0EquivOfRadicalEq_eq_cohK0EquivOfFormallySupportedEq,
    cohK0EquivCohSupported_cohK0EquivOfFormallySupportedEq]

end Spf

end TauCeti.FormalScheme
