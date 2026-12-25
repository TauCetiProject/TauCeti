/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.IsBaseChange

/-!
# Flatness over the base in short exact sequences of quasi-coherent sheaves

Let `X` be a scheme over a ring `R`. Flatness over `R` of the stalks of a module sheaf on `X` is
inherited by the left term of a short exact sequence of quasi-coherent sheaves
(`AlgebraicGeometry.Scheme.Modules.flat_stalk_left_of_shortExact`), and by direct images along
affine morphisms (`AlgebraicGeometry.Scheme.Modules.flat_stalk_pushforward_of_isAffineHom`). Both
follow from the corresponding statements for sections over affine opens. If `γ` is an affine section
of a morphism `Z ⟶ S` and `L` is a flat module sheaf on `S`, then `γ_* L` is flat over `S`
(`AlgebraicGeometry.Scheme.Modules.flat_sections_pushforward_of_comp_eq_id`).

Over an arbitrary base `S`, a short exact sequence of quasi-coherent sheaves on `X` whose last term
is flat over `S` stays short exact after pullback to `X ×[S] S'`, for every `S' ⟶ S`
(`AlgebraicGeometry.Scheme.Modules.shortExact_map_pullback_of_isPullback_of_flat_X₃`).
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- In a short exact sequence of quasi-coherent sheaves on a scheme over `R`, if the stalks of the
middle and right terms are flat over `R`, then so are those of the left term. -/
theorem flat_stalk_left_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (h₂ : ∀ x : X, Module.Flat R (S.X₂.presheaf.stalk x))
    (h₃ : ∀ x : X, Module.Flat R (S.X₃.presheaf.stalk x)) (x : X) :
    Module.Flat R (S.X₁.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  let := fun M : X.Modules ↦ sectionsBaseModule R M U
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have (M : X.Modules) : IsScalarTower R Γ(X, U) Γ(M, U) := IsScalarTower.of_compHom _ _ _
  have : S.X₂.IsQuasicoherent := (isQuasicoherent X).prop_X₂_of_shortExact hS ‹_› ‹_›
  have := flat_sections_of_flat_stalk R S.X₂ hU fun x ↦ h₂ x.val
  have := flat_sections_of_flat_stalk R S.X₃ hU fun x ↦ h₃ x.val
  have hΓ := shortExact_map_sectionsFunctor hS hU
  have hf : Function.Injective (S.f.app U) := hΓ.moduleCat_injective_f
  have hg : Function.Surjective (S.g.app U) := hΓ.moduleCat_surjective_g
  have : Module.Flat R Γ(S.X₁, U) := Function.Exact.flat_left_of_injective_of_surjective
    (f := (S.f.appₗ U).restrictScalars R) (g := (S.g.appₗ U).restrictScalars R)
    (by simpa only [LinearMap.coe_restrictScalars, Hom.coe_appₗ] using
      exact_app_of_isAffineOpen hS.exact U hU)
    (by simpa only [LinearMap.coe_restrictScalars, Hom.coe_appₗ] using hf)
    (by simpa only [LinearMap.coe_restrictScalars, Hom.coe_appₗ] using hg)
  exact flat_stalk_of_flat_sections R _ hU ⟨x, hxU⟩

/-- The pushforward along an affine morphism over `R` of a quasi-coherent sheaf with stalks flat
over `R` has stalks flat over `R`. -/
theorem flat_stalk_pushforward_of_isAffineHom {Y : Scheme.{u}} [Y.Over (Spec (.of R))] (f : X ⟶ Y)
    [f.IsOver (Spec (.of R))] [IsAffineHom f] (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) (y : Y) :
    Module.Flat R (((pushforward f).obj M).presheaf.stalk y) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let := sectionsBaseModule R M (f ⁻¹ᵁ U)
  let := sectionsBaseModule R ((pushforward f).obj M) U
  have := flat_sections_of_flat_stalk R M (hU.preimage f) fun x ↦ hM x.val
  have := Module.Flat.of_linearEquiv (pushforwardSectionsBaseLinearEquiv R f M U)
  exact flat_stalk_of_flat_sections R _ hU ⟨y, hyU⟩

/-- Let `γ` be a section of a morphism `π : Z ⟶ S` that is affine, for instance any section of a
separated `π`, and let `L` be a module sheaf on `S` with flat sections over every affine open. Then
`γ_* L` is flat over `S`: over an affine open `U` of `Z` lying over an affine open `W` of `S`, its
sections are flat over `Γ(S, W)`. -/
theorem flat_sections_pushforward_of_comp_eq_id {Z S : Scheme.{u}} {γ : S ⟶ Z} [IsAffineHom γ]
    {π : Z ⟶ S} (hγ : γ ≫ π = 𝟙 S) {L : S.Modules}
    (hL : ∀ V : S.affineOpens, Module.Flat Γ(S, V.val) Γ(L, V.val)) (W : S.affineOpens)
    (U : Z.affineOpens) (e : U.val ≤ π ⁻¹ᵁ W.val) :
    letI : Module Γ(S, W.val) Γ((pushforward γ).obj L, U.val) :=
      Module.compHom _ (π.appLE W U e).hom
    Module.Flat Γ(S, W.val) Γ((pushforward γ).obj L, U.val) := by
  have hV : IsAffineOpen (γ ⁻¹ᵁ U.val) := U.property.preimage γ
  have hVW : γ ⁻¹ᵁ U.val ≤ 𝟙 S ⁻¹ᵁ W.val :=
    (γ.preimage_mono e).trans_eq (by rw [← Scheme.Hom.comp_preimage, hγ])
  let : Module Γ(S, W.val) Γ((pushforward γ).obj L, U.val) := Module.compHom _ (π.appLE W U e).hom
  let : Algebra Γ(S, W.val) Γ(S, γ ⁻¹ᵁ U.val) := ((𝟙 S : S ⟶ S).appLE W _ hVW).hom.toAlgebra
  let : Module Γ(S, γ ⁻¹ᵁ U.val) Γ((pushforward γ).obj L, U.val) :=
    inferInstanceAs (Module Γ(S, γ ⁻¹ᵁ U.val) Γ(L, γ ⁻¹ᵁ U.val))
  -- `Γ(S, W)` acts on `Γ(γ_* L, U) = Γ(L, γ⁻¹ U)` by restriction of functions to `γ⁻¹ U`.
  have : IsScalarTower Γ(S, W.val) Γ(S, γ ⁻¹ᵁ U.val) Γ((pushforward γ).obj L, U.val) := by
    refine .of_algebraMap_smul fun r m ↦ ?_
    have h : (𝟙 S : S ⟶ S).appLE W _ hVW = π.appLE W U e ≫ γ.app U := by
      rw [γ.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      simp only [hγ]
    rw [RingHom.algebraMap_toAlgebra, h, CommRingCat.comp_apply]
    exact (TauCeti.AlgebraicGeometry.pushforward_obj_smul γ L _ m).symm
  have : Module.Flat Γ(S, W.val) Γ(S, γ ⁻¹ᵁ U.val) := (𝟙 S : S ⟶ S).flat_appLE W.property hV hVW
  have : Module.Flat Γ(S, γ ⁻¹ᵁ U.val) Γ((pushforward γ).obj L, U.val) := hL ⟨_, hV⟩
  exact Module.Flat.trans Γ(S, W.val) Γ(S, γ ⁻¹ᵁ U.val) _

section BaseChange

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- The first map of a short exact sequence whose last term is flat over the base stays injective
after base change, on sections over `g'⁻¹ U ⊓ f'⁻¹ W'`, where the affine opens `U` of `X` and `W'`
of `S'` lie over a common affine open `W` of `S`. -/
private theorem injective_pullback_map_app_of_flat (H : IsPullback g' f' f g)
    {T : ShortComplex X.Modules} (hT : T.ShortExact) [T.X₁.IsQuasicoherent]
    [T.X₃.IsQuasicoherent] {W : S.affineOpens} {U : X.affineOpens} {W' : S'.affineOpens}
    (hUW : U.val ≤ f ⁻¹ᵁ W.val) (hWW' : W'.val ≤ g ⁻¹ᵁ W.val)
    (h₃ : letI : Module Γ(S, W.val) Γ(T.X₃, U.val) := Module.compHom _ (f.appLE W U hUW).hom
      Module.Flat Γ(S, W.val) Γ(T.X₃, U.val)) :
    Function.Injective (((pullback g').map T.f).app (g' ⁻¹ᵁ U.val ⊓ f' ⁻¹ᵁ W'.val)) := by
  have : T.X₂.IsQuasicoherent := (isQuasicoherent X).prop_X₂_of_shortExact hT ‹_› ‹_›
  let V := g' ⁻¹ᵁ U.val ⊓ f' ⁻¹ᵁ W'.val
  let : Algebra Γ(S, W.val) Γ(S', W'.val) := (g.appLE W W' hWW').hom.toAlgebra
  let : Algebra Γ(S, W.val) Γ(X, U.val) := (f.appLE W U hUW).hom.toAlgebra
  let : Algebra Γ(S', W'.val) Γ(X', V) := (f'.appLE W' V inf_le_right).hom.toAlgebra
  let (M : X.Modules) : Module Γ(S, W.val) Γ(M, U.val) := Module.compHom _ (f.appLE W U hUW).hom
  have (M : X.Modules) : IsScalarTower Γ(S, W.val) Γ(X, U.val) Γ(M, U.val) :=
    .of_compHom ..
  let (N : X'.Modules) : Module Γ(S', W'.val) Γ(N, V) :=
    Module.compHom _ (f'.appLE W' V inf_le_right).hom
  have (N : X'.Modules) : IsScalarTower Γ(S', W'.val) Γ(X', V) Γ(N, V) :=
    .of_compHom ..
  let (N : X'.Modules) : Module Γ(S, W.val) Γ(N, V) :=
    Module.compHom _ (algebraMap Γ(S, W.val) Γ(S', W'.val))
  have (N : X'.Modules) : IsScalarTower Γ(S, W.val) Γ(S', W'.val) Γ(N, V) :=
    .of_compHom ..
  -- The sections of `g'^* M` over `V` are `Γ(S', W') ⊗[Γ(S, W)] Γ(M, U)`.
  have hbc (M : X.Modules) [M.IsQuasicoherent] :=
    Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear g' M H W.property W'.property hWW'
      hUW U.property (UY := V) rfl
  have hΓ := shortExact_map_sectionsFunctor hT U.property
  have hf : Function.Injective (T.f.app U.val) := hΓ.moduleCat_injective_f
  have hg : Function.Surjective (T.g.app U.val) := hΓ.moduleCat_surjective_g
  have hinj : Function.Injective
      ((((pullback g').map T.f).appₗ V).restrictScalars Γ(S', W'.val)) := by
    refine IsBaseChange.injective_of_exact_of_flat Γ(S', W'.val)
      (f := (T.f.appₗ U.val).restrictScalars Γ(S, W.val))
      (g := (T.g.appₗ U.val).restrictScalars Γ(S, W.val)) (LinearMap.ext fun m ↦ ?_)
      (hbc T.X₁) (hbc T.X₂)
      (by simpa only [LinearMap.coe_restrictScalars, Hom.coe_appₗ] using
        exact_app_of_isAffineOpen hT.exact U U.property)
      (by simpa only [LinearMap.coe_restrictScalars, Hom.coe_appₗ] using hf)
      (by simpa only [LinearMap.coe_restrictScalars, Hom.coe_appₗ] using hg)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Hom.appₗ_apply,
      Scheme.Hom.pullbackSectionsLEBaseLinear_apply, Scheme.Hom.pullbackSectionsLE_naturality]
  simpa only [LinearMap.coe_restrictScalars, Hom.coe_appₗ] using hinj

/-- **Base change of a short exact sequence with last term flat over the base.** Let
`X' = X ×[S] S'` and let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of quasi-coherent
sheaves on `X` with `M₃` flat over `S`: over an affine open of `X` lying over an affine open `W` of
`S`, the sections of `M₃` are flat over `Γ(S, W)`. Then the pullback of the sequence to `X'` is
short exact. Neither `S' ⟶ S` nor `X ⟶ S` need be flat. -/
theorem shortExact_map_pullback_of_isPullback_of_flat_X₃ (H : IsPullback g' f' f g)
    {T : ShortComplex X.Modules} (hT : T.ShortExact) [T.X₁.IsQuasicoherent]
    [T.X₃.IsQuasicoherent]
    (h₃ : ∀ (W : S.affineOpens) (U : X.affineOpens) (e : U.val ≤ f ⁻¹ᵁ W.val),
      letI : Module Γ(S, W.val) Γ(T.X₃, U.val) := Module.compHom _ (f.appLE W U e).hom
      Module.Flat Γ(S, W.val) Γ(T.X₃, U.val)) :
    (T.map (pullback g')).ShortExact := by
  have := hT.epi_g
  have : T.X₂.IsQuasicoherent := (isQuasicoherent X).prop_X₂_of_shortExact hT ‹_› ‹_›
  suffices Mono ((pullback g').map T.f) from
    { exact := hT.exact.map_of_epi_of_preservesCokernel (pullback g') inferInstance inferInstance
      mono_f := this
      epi_g := inferInstanceAs (Epi ((pullback g').map T.g)) }
  -- It suffices to consider sections over the affine opens `V = g'⁻¹ U ⊓ f'⁻¹ W'`.
  exact Hom.mono_of_forall_injective_app _
    (fun ⟨⟨W, U, W'⟩, hUW, hWW'⟩ ↦
      H.isAffineOpen_preimage_inf_preimage W.property U.property W'.property hUW hWW')
    H.toCommSq.iSup_preimage_inf_preimage_affineOpens_eq_top
    fun ⟨⟨W, U, _⟩, hUW, hWW'⟩ ↦ injective_pullback_map_app_of_flat H hT hUW hWW' (h₃ W U hUW)

end BaseChange

end AlgebraicGeometry.Scheme.Modules
