/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward
import TauCeti.AlgebraicGeometry.Morphisms.Separated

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
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.isIso_of_isIso`: along a
  preimmersion, a map of elementary modifications is an isomorphism if it is one on the targets.
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.isIso_pullback_map`: elementary
  modifications along `γ` are isomorphisms over the opens that `γ` misses.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.ExtendsToElementaryModification`: morphisms of
  vector bundles over an open that extend to an elementary modification.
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

/-- Let `f : M ⟶ N` and `f' : M' ⟶ N'` be elementary modifications along a preimmersion. A map
from `f` to `f'` that is an isomorphism `N ≅ N'` on the targets is an isomorphism `M ≅ M'` on the
sources. -/
theorem Hom.IsElementaryModification.isIso_of_isIso [IsPreimmersion γ] {M' N' : Z.Modules}
    {f' : M' ⟶ N'} (hf : f.IsElementaryModification γ) (hf' : f'.IsElementaryModification γ)
    {a : M ⟶ M'} {b : N ⟶ N'} [IsIso b] (w : f ≫ b = a ≫ f') : IsIso a := by
  obtain ⟨L, hL, q, hq, hS⟩ := Hom.isElementaryModification_iff_exists_shortExact.mp hf
  obtain ⟨L', hL', q', hq', hS'⟩ := Hom.isElementaryModification_iff_exists_shortExact.mp hf'
  have := hS.mono_f
  have := hS.epi_g
  have := hS'.epi_g
  -- The map `c` of the cokernels is an epimorphism between direct images of line bundles.
  let c : (pushforward γ).obj L ⟶ (pushforward γ).obj L' :=
    hS.exact.desc (b ≫ q') (by rw [reassoc_of% w, hq', comp_zero])
  have hc : q ≫ c = b ≫ q' := hS.exact.g_desc _ _
  have : Epi c := epi_of_epi_fac hc
  have := Hom.isIso_of_epi_pushforward_of_isInvertible c
  let ψ : ShortComplex.mk f q hq ⟶ ShortComplex.mk f' q' hq' :=
    { τ₁ := a, τ₂ := b, τ₃ := c, comm₁₂ := w.symm, comm₂₃ := hc.symm }
  have : Epi a := ShortComplex.epi_of_mono_of_epi_of_mono ψ hS.exact hS'.mono_f
    (inferInstanceAs (Epi b)) (inferInstanceAs (Mono c))
  have : Mono a := mono_of_mono_fac w.symm
  exact isIso_of_mono_of_epi a

/-- An elementary modification along `γ` is an isomorphism over every open whose preimage under `γ`
is empty. -/
theorem Hom.IsElementaryModification.isIso_pullback_map (hf : f.IsElementaryModification γ)
    {U : Z.Opens} (hU : γ ⁻¹ᵁ U = ⊥) : IsIso ((Scheme.Modules.pullback U.ι).map f) := by
  obtain ⟨hm, L, -, ⟨e⟩⟩ := hf
  rw [← NatIso.isIso_map_iff (restrictFunctorIsoPullback U.ι) f]
  have : IsEmpty ((⊥ : S.Opens) : Scheme.{u}) := Set.isEmpty_coe_sort.mpr rfl
  have hL : IsZero (((pushforward γ).obj L).restrict U.ι) :=
    isZero_restrict_pushforward_of_preimage_le γ L hU.le (isZero_of_isEmpty _)
  have hc : IsZero (cokernel ((restrictFunctor U.ι).map f)) :=
    (hL.of_iso ((restrictFunctor U.ι).mapIso e)).of_iso
      (PreservesCokernel.iso (restrictFunctor U.ι) f).symm
  have := Preadditive.epi_of_isZero_cokernel _ hc
  exact isIso_of_mono_of_epi _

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
  have hL' : L.IsFlatOver (γ ≫ π) := .of_flat _
  have hS' := shortExact_map_pullback_of_isPullback_of_isFlatOver_X₃ H hS hL'.pushforward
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

/-- A morphism `e : E|_U ⟶ F|_U` of vector bundles over an open `U` **extends to an elementary
modification** along `γ` if it is the restriction of a morphism `E ⟶ F` that is an elementary
modification along `γ`. For the graph `γ` of a point of a curve, `U` its complement and `e` an
isomorphism, this says that `e` has no pole along `γ` and that the quotient of `F` by the image of
`E` is a line bundle on the graph. -/
def _root_.TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.ExtendsToElementaryModification
    {E F : FiniteLocallyFreeSheaf Z} {U : Z.Opens} (γ : S ⟶ Z)
    (e : (FiniteLocallyFreeSheaf.pullback U.ι).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback U.ι).obj F) : Prop :=
  ∃ g : E ⟶ F, g.hom.IsElementaryModification γ ∧ (FiniteLocallyFreeSheaf.pullback U.ι).map g = e

/-- A morphism over an open extends to an elementary modification exactly when it is the restriction
of one. -/
theorem _root_.TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.extendsToElementaryModification_iff
    {E F : FiniteLocallyFreeSheaf Z} {U : Z.Opens}
    {e : (FiniteLocallyFreeSheaf.pullback U.ι).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback U.ι).obj F} :
    FiniteLocallyFreeSheaf.ExtendsToElementaryModification γ e ↔
      ∃ g : E ⟶ F, g.hom.IsElementaryModification γ ∧
        (FiniteLocallyFreeSheaf.pullback U.ι).map g = e :=
  Iff.rfl

/-- The restriction of an elementary modification to an open extends to an elementary modification.
-/
theorem Hom.IsElementaryModification.extendsToElementaryModification
    {E F : FiniteLocallyFreeSheaf Z} {g : E ⟶ F} (hg : g.hom.IsElementaryModification γ)
    (U : Z.Opens) : FiniteLocallyFreeSheaf.ExtendsToElementaryModification γ
      ((FiniteLocallyFreeSheaf.pullback U.ι).map g) :=
  ⟨g, hg, rfl⟩

/-- Extending to an elementary modification is invariant under isomorphisms of the two bundles. -/
theorem
    _root_.TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.ExtendsToElementaryModification.of_iso
    {E F E' F' : FiniteLocallyFreeSheaf Z} {U : Z.Opens}
    {e : (FiniteLocallyFreeSheaf.pullback U.ι).obj E ⟶ (FiniteLocallyFreeSheaf.pullback U.ι).obj F}
    {e' : (FiniteLocallyFreeSheaf.pullback U.ι).obj E' ⟶
      (FiniteLocallyFreeSheaf.pullback U.ι).obj F'}
    (he : FiniteLocallyFreeSheaf.ExtendsToElementaryModification γ e) (a : E ≅ E') (b : F ≅ F')
    (w : e ≫ (FiniteLocallyFreeSheaf.pullback U.ι).map b.hom =
      (FiniteLocallyFreeSheaf.pullback U.ι).map a.hom ≫ e') :
    FiniteLocallyFreeSheaf.ExtendsToElementaryModification γ e' := by
  obtain ⟨g, hg, rfl⟩ := he
  refine ⟨a.inv ≫ g ≫ b.hom, ?_, ?_⟩
  · exact (Hom.isElementaryModification_iff_of_iso ((ObjectProperty.ι _).mapIso a)
      ((ObjectProperty.ι _).mapIso b) (by simp)).mp hg
  · rw [Functor.map_comp, Functor.map_comp, w, ← Functor.map_comp_assoc, a.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]

/-- The ideal sheaf `I ⟶ 𝒪_X` of a closed subscheme `V(I)` is an elementary modification along the
inclusion `V(I) ⟶ X`: its cokernel is the direct image of the structure sheaf of `V(I)`. -/
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.isElementaryModification_sheafι
    {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.sheafι.IsElementaryModification I.subschemeι :=
  Hom.isElementaryModification_iff_exists_shortExact.mpr
    ⟨_, SheafOfModules.isInvertible_unit _, _, _, I.shortExact_toPushforwardSubscheme⟩

end AlgebraicGeometry.Scheme.Modules
