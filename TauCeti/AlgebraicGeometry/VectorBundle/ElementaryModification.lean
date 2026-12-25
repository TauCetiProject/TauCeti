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
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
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

The line bundle `L` is not part of the data. If `γ` is affine and `S` is flat over a base `B`
through a morphism `Z ⟶ B`, then the cokernel `γ_* L` is flat over `B`, so an elementary
modification `M ⟶ N` along `γ` with `N` quasi-coherent stays one after every base change `B' ⟶ B`,
flat or not (`Hom.IsElementaryModification.pullback`). This applies to a section `γ` of a separated
morphism `Z ⟶ S`, with `B = S`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification`: elementary modifications along a
  morphism.
* `AlgebraicGeometry.Scheme.Modules.Hom.isElementaryModification_iff_exists_shortExact`: the
  description by a short exact sequence `0 → M → N → γ_* L → 0`.
* `AlgebraicGeometry.Scheme.Modules.Hom.isElementaryModification_iff_of_iso`: invariance under
  isomorphisms of the source and of the target.
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.isIso_of_isIso`: along a closed
  immersion, a map of elementary modifications is an isomorphism if it is one on the targets.
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.pullback`: stability under base
  change.
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.pullback_baseChangeMap`: the case
  of the graph of a `T`-point `T ⟶ X` and the base change along `T' ⟶ T`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isElementaryModification_sheafι`: the ideal sheaf of a
  closed subscheme `V` is an elementary modification of the structure sheaf along the inclusion
  of `V`.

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
structure Hom.IsElementaryModification (f : M ⟶ N) (γ : S ⟶ Z) : Prop where
  /-- An elementary modification is injective. -/
  mono : Mono f
  /-- The cokernel of an elementary modification is a line bundle on `S`, pushed forward. -/
  exists_cokernel_iso : ∃ L : S.Modules, SheafOfModules.isInvertible S L ∧
    Nonempty (cokernel f ≅ (pushforward γ).obj L)

/-- A morphism `f : M ⟶ N` is an elementary modification along `γ` exactly when it is the first map
of a short exact sequence `0 → M → N → γ_* L → 0` with `L` invertible. -/
theorem Hom.isElementaryModification_iff_exists_shortExact :
    f.IsElementaryModification γ ↔ ∃ L : S.Modules, SheafOfModules.isInvertible S L ∧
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
theorem Hom.isElementaryModification_iff_of_iso {M' N' : Z.Modules} {f' : M' ⟶ N'} (eM : M ≅ M')
    (eN : N ≅ N') (w : f ≫ eN.hom = eM.hom ≫ f') :
    f.IsElementaryModification γ ↔ f'.IsElementaryModification γ := by
  have hf : f' = eM.inv ≫ f ≫ eN.hom := by rw [w, Iso.inv_hom_id_assoc]
  let e : cokernel f ≅ cokernel f' := cokernel.mapIso f f' eM eN w
  refine ⟨fun ⟨hm, L, hL, ⟨i⟩⟩ ↦ ⟨?_, L, hL, ⟨e.symm ≪≫ i⟩⟩,
    fun ⟨hm, L, hL, ⟨i⟩⟩ ↦ ⟨?_, L, hL, ⟨e ≪≫ i⟩⟩⟩
  · rw [hf]
    infer_instance
  · exact mono_of_mono_fac w

/-- Let `f : M ⟶ N` and `f' : M' ⟶ N'` be elementary modifications along a closed immersion. A map
from `f` to `f'` that is an isomorphism `N ≅ N'` on the targets is an isomorphism `M ≅ M'` on the
sources: it induces an epimorphism of the cokernels, which is an isomorphism because these are
direct images of line bundles. -/
theorem Hom.IsElementaryModification.isIso_of_isIso [IsClosedImmersion γ] {M' N' : Z.Modules}
    {f' : M' ⟶ N'} (hf : f.IsElementaryModification γ) (hf' : f'.IsElementaryModification γ)
    {a : M ⟶ M'} {b : N ⟶ N'} [IsIso b] (w : f ≫ b = a ≫ f') : IsIso a := by
  obtain ⟨L, hL, q, hq, hS⟩ := Hom.isElementaryModification_iff_exists_shortExact.mp hf
  obtain ⟨L', hL', q', hq', hS'⟩ := Hom.isElementaryModification_iff_exists_shortExact.mp hf'
  have := hS.mono_f
  have := hS'.mono_f
  have := hS'.epi_g
  let c : (pushforward γ).obj L ⟶ (pushforward γ).obj L' :=
    hS.gIsCokernel.desc (CokernelCofork.ofπ (b ≫ q') (by rw [reassoc_of% w, hq', comp_zero]))
  have hc : q ≫ c = b ≫ q' := hS.gIsCokernel.fac _ WalkingParallelPair.one
  have : Epi c := epi_of_epi_fac hc
  have := Hom.isIso_of_epi_pushforward_of_isInvertible c
  -- As `c` is injective, `f' ≫ b⁻¹` factors through the kernel `f` of `q`.
  let s : M' ⟶ M := hS.fIsKernel.lift (KernelFork.ofι (f' ≫ inv b) (by
    rw [← cancel_mono c, Category.assoc, Category.assoc, hc, IsIso.inv_hom_id_assoc, hq',
      zero_comp]))
  have hs : s ≫ f = f' ≫ inv b := hS.fIsKernel.fac _ WalkingParallelPair.zero
  refine ⟨s, ?_, ?_⟩
  · rw [← cancel_mono f, Category.assoc, hs, ← reassoc_of% w, IsIso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  · rw [← cancel_mono f', Category.assoc, ← w, reassoc_of% hs, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp]

/-- **Base change of elementary modifications.** Let `γ : Y ⟶ Z` be an affine morphism and
`π : Z ⟶ S` a morphism such that `Y` is flat over `S`, for instance a section of a separated `π`.
Let `Z' = Z ×[S] S'`, and let `γ' : Y' ⟶ Z'` be the base change of `γ`. If `f : M ⟶ N` is an
elementary modification along `γ` with `N` quasi-coherent, then its pullback to `Z'` is an
elementary modification along `γ'`. No flatness of `S' ⟶ S` is needed. -/
theorem Hom.IsElementaryModification.pullback {Y Y' : Scheme.{u}} {γ : Y ⟶ Z} [IsAffineHom γ]
    {π : Z ⟶ S} [Flat (γ ≫ π)] {π' : Z' ⟶ S'} {g : S' ⟶ S} {g' : Z' ⟶ Z} {γ' : Y' ⟶ Z'}
    {h : Y' ⟶ Y} (hf : f.IsElementaryModification γ) [N.IsQuasicoherent]
    (H : IsPullback g' π' π g) (Hγ : IsPullback h γ' γ g') :
    ((Scheme.Modules.pullback g').map f).IsElementaryModification γ' := by
  obtain ⟨L, hL, q, hq, hS⟩ := Hom.isElementaryModification_iff_exists_shortExact.mp hf
  have : M.IsQuasicoherent :=
    (isQuasicoherent Z).prop_of_isLimit_kernelFork hS.fIsKernel inferInstance inferInstance
  have hL' (V : Y.affineOpens) : Module.Flat Γ(Y, V.val) Γ(L, V.val) :=
    have := (L.isFiniteLocallyFree_iff_forall_isAffineOpen.mp ⟨inferInstance, inferInstance⟩ _
      V.property).2
    inferInstance
  have hS' := shortExact_map_pullback_of_isPullback_of_flat_X₃ H hS
    (flat_sections_pushforward_of_isAffineHom fun W V e ↦
      have := hL' V
      flat_sections_over_base (γ ≫ π) L W.property V.property e)
  -- As `γ` is affine, `g'^* γ_* L ≅ γ'_* h^* L`.
  have := isIso_pushforwardBaseChange_app_of_isAffineHom Hγ L
  let e : (Scheme.Modules.pullback g').obj ((pushforward γ).obj L) ≅
      (pushforward γ').obj ((Scheme.Modules.pullback h).obj L) :=
    asIso ((pushforwardBaseChange Hγ.toCommSq).app L)
  refine Hom.isElementaryModification_iff_exists_shortExact.mpr
    ⟨(Scheme.Modules.pullback h).obj L, inferInstance, (Scheme.Modules.pullback g').map q ≫ e.hom,
      by rw [← Functor.map_comp_assoc, hq, Functor.map_zero, zero_comp], ?_⟩
  refine ShortComplex.shortExact_of_iso ?_ hS'
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e

/-- For a morphism `φ` of finite locally free sheaves, the pullback of `φ` in the category of finite
locally free sheaves is an elementary modification exactly when its pullback as a morphism of
modules is. -/
theorem Hom.isElementaryModification_pullback_map_hom_iff (g : Z' ⟶ Z) {γ : S ⟶ Z'}
    {E F : FiniteLocallyFreeSheaf Z} (φ : E ⟶ F) :
    ((FiniteLocallyFreeSheaf.pullback g).map φ).hom.IsElementaryModification γ ↔
      ((Scheme.Modules.pullback g).map φ.hom).IsElementaryModification γ :=
  Hom.isElementaryModification_iff_of_iso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E))
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g F)) (by simp)

/-- Let `X` be separated over `B` and let `j : E ⟶ F` be a morphism of vector bundles on `T ×_B X`
that is an elementary modification along the graph of `x : T ⟶ X`. Then its pullback along
`φ × id_X`, for `φ : T' ⟶ T`, is an elementary modification along the graph of `φ ≫ x`. -/
theorem Hom.IsElementaryModification.pullback_baseChangeMap {B X : Scheme.{u}} {f : X ⟶ B}
    [IsSeparated f] {T T' : Over B} (φ : T' ⟶ T) {x : T ⟶ Over.mk f} {x' : T' ⟶ Over.mk f}
    (hx : φ ≫ x = x') {E F : FiniteLocallyFreeSheaf (Limits.pullback T.hom f)} {j : E ⟶ F}
    (hj : j.hom.IsElementaryModification (graphSection x)) :
    ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map j).hom.IsElementaryModification
      (graphSection x') := by
  subst hx
  have := (graphSection x).isClosedImmersion_of_comp_eq_id (graphSection_fst x)
  have : Flat (graphSection x ≫ Limits.pullback.fst T.hom f) := by
    rw [graphSection_fst]
    infer_instance
  refine (Hom.isElementaryModification_pullback_map_hom_iff _ j).mpr
    (hj.pullback (isPullback_baseChangeMap f φ) (isPullback_graphSection φ x).flip)

/-- The ideal sheaf `I ⟶ 𝒪_X` of a closed subscheme `V(I)` is an elementary modification along the
inclusion `V(I) ⟶ X`: its cokernel is the direct image of the structure sheaf of `V(I)`. -/
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.isElementaryModification_sheafι
    {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.sheafι.IsElementaryModification I.subschemeι :=
  Hom.isElementaryModification_iff_exists_shortExact.mpr
    ⟨_, SheafOfModules.isInvertible_unit _, _, _, I.shortExact_toPushforwardSubscheme⟩

end AlgebraicGeometry.Scheme.Modules
