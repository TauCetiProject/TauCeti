/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Elementary modifications along a morphism

Let `γ : S ⟶ Z` be a morphism of schemes. A morphism `f : M ⟶ N` of `𝒪_Z`-modules is an
_elementary modification along `γ`_ if it is injective and its cokernel is the direct image
`γ_* L` of an invertible sheaf `L` on `S`. For the graph `γ` of an `S`-point of a curve `X` and
vector bundles on `S × X`, this is a modification of length one at the moving point: the
one-step Hecke modification.

The line bundle `L` is not part of the data. When `γ` is a section of a separated morphism
`π : Z ⟶ S`, the cokernel `γ_* L` is flat over `S`, so an elementary modification along `γ` stays
one after every base change `S' ⟶ S`, flat or not (`IsElementaryModification.pullback`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.IsElementaryModification`: elementary modifications along a
  morphism.
* `AlgebraicGeometry.Scheme.Modules.isElementaryModification_iff_exists_shortExact`: the
  description by a short exact sequence `0 → M → N → γ_* L → 0`.
* `AlgebraicGeometry.Scheme.Modules.isElementaryModification_iff_of_iso`: invariance under
  isomorphisms of the source and of the target.
* `AlgebraicGeometry.Scheme.Modules.IsElementaryModification.pullback`: stability under base change.
* `AlgebraicGeometry.Scheme.Modules.IsElementaryModification.pullback_baseChangeMap`: the case of
  the graph of a `T`-point `T ⟶ X` and the base change along `T' ⟶ T`.
* `AlgebraicGeometry.Scheme.Modules.isElementaryModification_sheafι`: the ideal sheaf of a closed
  subscheme `V` is an elementary modification of the structure sheaf along the inclusion of `V`.

## References

* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Chapter I, §1.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S S' Z Z' : Scheme.{u}} {γ : S ⟶ Z} {M N : Z.Modules} {f : M ⟶ N}

/-- A morphism `f : M ⟶ N` of `𝒪_Z`-modules is an **elementary modification along** `γ : S ⟶ Z` if
it is injective and its cokernel is isomorphic to the direct image `γ_* L` of some invertible sheaf
`L` on `S`. -/
structure IsElementaryModification (γ : S ⟶ Z) (f : M ⟶ N) : Prop where
  /-- An elementary modification is injective. -/
  mono : Mono f
  /-- The cokernel of an elementary modification is a line bundle on `S`, pushed forward. -/
  exists_cokernel_iso : ∃ L : S.Modules, SheafOfModules.isInvertible S L ∧
    Nonempty (cokernel f ≅ (pushforward γ).obj L)

/-- A morphism `f : M ⟶ N` is an elementary modification along `γ` exactly when it is the first map
of a short exact sequence `0 → M → N → γ_* L → 0` with `L` invertible. -/
theorem isElementaryModification_iff_exists_shortExact :
    IsElementaryModification γ f ↔ ∃ L : S.Modules, SheafOfModules.isInvertible S L ∧
      ∃ (g : N ⟶ (pushforward γ).obj L) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
  refine ⟨fun ⟨hf, L, hL, ⟨e⟩⟩ ↦ ⟨L, hL, cokernel.π f ≫ e.hom, by simp, ?_⟩,
    fun ⟨L, hL, g, w, h⟩ ↦ ⟨h.mono_f, L, hL, ?_⟩⟩
  · exact ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e)
      (S₁ := .mk f (cokernel.π f) (cokernel.condition f))
      { exact := ShortComplex.exact_cokernel f }
  · exact ⟨(cokernelIsCokernel f).coconePointUniqueUpToIso h.gIsCokernel⟩

/-- Being an elementary modification is invariant under isomorphisms of the source and of the
target. -/
theorem isElementaryModification_iff_of_iso {M' N' : Z.Modules} {f' : M' ⟶ N'} (eM : M ≅ M')
    (eN : N ≅ N') (w : f ≫ eN.hom = eM.hom ≫ f') :
    IsElementaryModification γ f ↔ IsElementaryModification γ f' := by
  have hf : f' = eM.inv ≫ f ≫ eN.hom := by rw [w, Iso.inv_hom_id_assoc]
  let e : cokernel f ≅ cokernel f' := cokernel.mapIso f f' eM eN w
  refine ⟨fun ⟨hm, L, hL, ⟨i⟩⟩ ↦ ⟨?_, L, hL, ⟨e.symm ≪≫ i⟩⟩,
    fun ⟨hm, L, hL, ⟨i⟩⟩ ↦ ⟨?_, L, hL, ⟨e ≪≫ i⟩⟩⟩
  · rw [hf]
    infer_instance
  · exact mono_of_mono_fac w

/-- Let `γ` be a section of a separated morphism `π : Z ⟶ S` and `L` an invertible sheaf on `S`.
Then `γ_* L` is flat over `S`: over an affine open `U` of `Z` lying over an affine open `W` of `S`,
its sections are flat over `Γ(S, W)`. -/
private theorem flat_pushforward_section {π : Z ⟶ S} [IsSeparated π] (hγ : γ ≫ π = 𝟙 S)
    {L : S.Modules} (hL : SheafOfModules.isInvertible S L) (W : S.affineOpens) (U : Z.affineOpens)
    (e : U.val ≤ π ⁻¹ᵁ W.val) :
    letI : Module Γ(S, W.val) Γ((pushforward γ).obj L, U.val) :=
      Module.compHom _ (π.appLE W U e).hom
    Module.Flat Γ(S, W.val) Γ((pushforward γ).obj L, U.val) := by
  have := γ.isClosedImmersion_of_comp_eq_id hγ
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
    exact (pushforward_obj_smul γ L _ m).symm
  have : Module.Flat Γ(S, W.val) Γ(S, γ ⁻¹ᵁ U.val) := (𝟙 S : S ⟶ S).flat_appLE W.property hV hVW
  have : Module.Projective Γ(S, γ ⁻¹ᵁ U.val) Γ((pushforward γ).obj L, U.val) :=
    ((L.isFiniteLocallyFree_iff_forall_isAffineOpen).mp ⟨inferInstance, inferInstance⟩ _ hV).2
  exact Module.Flat.trans Γ(S, W.val) Γ(S, γ ⁻¹ᵁ U.val) _

/-- **Base change of elementary modifications.** Let `γ` be a section of a separated morphism
`π : Z ⟶ S`, let `Z' = Z ×[S] S'`, and let `γ'` be the section of `Z' ⟶ S'` induced by `γ`. If
`f : M ⟶ N` is an elementary modification along `γ` with `N` quasi-coherent, then its pullback to
`Z'` is an elementary modification along `γ'`. No flatness of `S' ⟶ S` is needed. -/
theorem IsElementaryModification.pullback {π : Z ⟶ S} [IsSeparated π] {π' : Z' ⟶ S'} {g : S' ⟶ S}
    {g' : Z' ⟶ Z} {γ' : S' ⟶ Z'} (hf : IsElementaryModification γ f) [N.IsQuasicoherent]
    (H : IsPullback g' π' π g) (hγ : γ ≫ π = 𝟙 S) (hγ' : γ' ≫ π' = 𝟙 S')
    (w : γ' ≫ g' = g ≫ γ) :
    IsElementaryModification γ' ((Scheme.Modules.pullback g').map f) := by
  obtain ⟨L, hL, q, hq, hS⟩ := isElementaryModification_iff_exists_shortExact.mp hf
  have := γ.isClosedImmersion_of_comp_eq_id hγ
  have : M.IsQuasicoherent := (isQuasicoherent Z).prop_of_iso
    ((kernelIsKernel q).conePointUniqueUpToIso hS.fIsKernel)
    (inferInstanceAs (kernel q).IsQuasicoherent)
  have hS' :=
    shortExact_map_pullback_of_isPullback_of_flat_X₃ H hS (flat_pushforward_section hγ hL)
  -- The square formed by the two sections is cartesian, so `g'^* γ_* L ≅ γ'_* g^* L`.
  have Hγ : IsPullback g γ' γ g' := (IsPullback.of_right
    (by simpa only [hγ, hγ'] using IsPullback.id_horiz g) w H.flip).flip
  have := isIso_pushforwardBaseChange_app_of_isAffineHom Hγ L
  let e : (Scheme.Modules.pullback g').obj ((pushforward γ).obj L) ≅
      (pushforward γ').obj ((Scheme.Modules.pullback g).obj L) :=
    asIso ((pushforwardBaseChange Hγ.toCommSq).app L)
  refine isElementaryModification_iff_exists_shortExact.mpr
    ⟨(Scheme.Modules.pullback g).obj L, inferInstance, (Scheme.Modules.pullback g').map q ≫ e.hom,
      by rw [← Functor.map_comp_assoc, hq, Functor.map_zero, zero_comp], ?_⟩
  refine ShortComplex.shortExact_of_iso ?_ hS'
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e

/-- For a morphism `φ` of finite locally free sheaves, the pullback of `φ` in the category of finite
locally free sheaves is an elementary modification exactly when its pullback as a morphism of
modules is. -/
theorem isElementaryModification_pullback_map_hom_iff (g : Z' ⟶ Z) {γ : S ⟶ Z'}
    {E F : FiniteLocallyFreeSheaf Z} (φ : E ⟶ F) :
    IsElementaryModification γ ((FiniteLocallyFreeSheaf.pullback g).map φ).hom ↔
      IsElementaryModification γ ((Scheme.Modules.pullback g).map φ.hom) :=
  isElementaryModification_iff_of_iso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E))
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g F)) (by simp)

/-- Let `X` be separated over `B` and let `j : E ⟶ F` be a morphism of vector bundles on `T ×_B X`
that is an elementary modification along the graph of `x : T ⟶ X`. Then its pullback along
`φ × id_X`, for `φ : T' ⟶ T`, is an elementary modification along the graph of `φ ≫ x`. -/
theorem IsElementaryModification.pullback_baseChangeMap {B X : Scheme.{u}} {f : X ⟶ B}
    [IsSeparated f] {T T' : Over B} (φ : T' ⟶ T) {x : T ⟶ Over.mk f} {x' : T' ⟶ Over.mk f}
    (hx : φ ≫ x = x') {E F : FiniteLocallyFreeSheaf (Limits.pullback T.hom f)} {j : E ⟶ F}
    (hj : IsElementaryModification (graphSection x) j.hom) :
    IsElementaryModification (graphSection x')
      ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map j).hom := by
  subst hx
  rw [baseChangeMap_def]
  exact (isElementaryModification_pullback_map_hom_iff _ j).mpr
    (hj.pullback (Over.isPullback_pullback_map_left f φ) (graphSection_fst x)
      (graphSection_fst (φ ≫ x)) (graphSection_comp_pullback_map φ x))

/-- The ideal sheaf `I ⟶ 𝒪_X` of a closed subscheme `V(I)` is an elementary modification along the
inclusion `V(I) ⟶ X`: its cokernel is the direct image of the structure sheaf of `V(I)`. -/
theorem isElementaryModification_sheafι {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsElementaryModification I.subschemeι I.sheafι :=
  isElementaryModification_iff_exists_shortExact.mpr
    ⟨_, SheafOfModules.isInvertible_unit _, _, _, I.shortExact_toPushforwardSubscheme⟩

end AlgebraicGeometry.Scheme.Modules
