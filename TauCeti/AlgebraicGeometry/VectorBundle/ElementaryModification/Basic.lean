/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenHom
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.FreeLocus
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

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

Two elementary modifications `M₂ ⟶ M₄` and `M₃ ⟶ M₄` of vector bundles along morphisms `γ` and `δ`
whose images have disjoint closures can be performed in either order. Away from the closure of the
image of `γ` the first one is an isomorphism, so on every stalk one of the two is. So their fibre
product `M₁` is again a vector bundle, the square is also a pushout, and `M₁ ⟶ M₃` and `M₁ ⟶ M₂` are
elementary modifications along `γ` and `δ`. The same holds for the pushout of two elementary
modifications `M₁ ⟶ M₂` and `M₁ ⟶ M₃` with the same source.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification`: elementary modifications along a
  morphism.
* `AlgebraicGeometry.Scheme.Modules.Hom.isElementaryModification_iff_exists_shortExact`: the
  description by a short exact sequence `0 → M → N → γ_* L → 0`.
* `AlgebraicGeometry.Scheme.Modules.Hom.isElementaryModification_iff_of_iso`: invariance under
  isomorphisms of the source and of the target;
  `AlgebraicGeometry.Scheme.Modules.Hom.isElementaryModification_hom_iff_of_iso` is the version for
  isomorphisms of vector bundles.
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.isIso_of_isIso`: along a
  preimmersion, a map of elementary modifications is an isomorphism if it is one on the targets.
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.isIso_pullback_map`: elementary
  modifications along `γ` are isomorphisms over the opens that `γ` misses.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.ExtendsToElementaryModification`: morphisms of
  vector bundles over an open that extend to an elementary modification. The lemmas
  `restrictOpenHom`, `pullbackOpenHom` and `tensorOpenHom` in its namespace give stability under
  restriction to smaller opens, base change and tensor products with line bundles.
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.whiskerLeft`: stability under
  tensor products with line bundles.
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.pullback`: stability under base
  change.
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.pullback_baseChangeMap`: the case
  of the graph of a `T`-point `T ⟶ X` and the base change along `T' ⟶ T`.
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.isIso_stalkFunctor_map_or`: of two
  elementary modifications along morphisms whose images have disjoint closures, at least one is an
  isomorphism on each stalk.
* `AlgebraicGeometry.Scheme.Modules.Hom.isElementaryModification_iff_of_bicartesianSq`: opposite
  sides of a bicartesian square are elementary modifications along the same morphisms.
* `AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.bicartesianSq_of_isPullback`: the
  fibre product of two elementary modifications along morphisms whose images have disjoint closures
  is a bicartesian square.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_isPullback_of_isElementaryModification`,
  `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_isPushout_of_isElementaryModification`:
  the fibre product and the pushout of such modifications of vector bundles are vector bundles.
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

/-- For morphisms of vector bundles, being an elementary modification is invariant under
isomorphisms of the source and of the target in the category of vector bundles. -/
theorem Hom.isElementaryModification_hom_iff_of_iso {E E' F F' : FiniteLocallyFreeSheaf Z}
    {φ : E ⟶ F} {φ' : E' ⟶ F'} (eE : E ≅ E') (eF : F ≅ F') (w : φ ≫ eF.hom = eE.hom ≫ φ') :
    φ.hom.IsElementaryModification γ ↔ φ'.hom.IsElementaryModification γ :=
  Hom.isElementaryModification_iff_of_iso ((ObjectProperty.ι _).mapIso eE)
    ((ObjectProperty.ι _).mapIso eF) ((ObjectProperty.ι _).map_commSq ⟨w⟩).w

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

section Disjoint

/-! ### Elementary modifications along morphisms whose images have disjoint closures -/

variable {T : Scheme.{u}} {δ : T ⟶ Z} {M₁ M₂ M₃ M₄ : Z.Modules} {t : M₁ ⟶ M₂} {l : M₁ ⟶ M₃}
  {r : M₂ ⟶ M₄} {b : M₃ ⟶ M₄}

/-- An elementary modification along `γ` is an isomorphism on the stalks outside the closure of the
image of `γ`. -/
theorem Hom.IsElementaryModification.isIso_stalkFunctor_map (hf : f.IsElementaryModification γ)
    {z : Z} (hz : z ∉ closure (Set.range γ)) : IsIso ((stalkFunctor z).map f) := by
  obtain ⟨_, L, -, ⟨e⟩⟩ := hf
  have : Subsingleton ((cokernel f).presheaf.stalk z) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp <|
      .of_iso (AddCommGrpCat.isZero_iff_subsingleton.mpr (subsingleton_stalk_pushforward γ L hz))
        ((stalkFunctor z).mapIso e)
  exact f.isIso_stalkFunctor_map_of_subsingleton_stalk_cokernel z

/-- Of two elementary modifications along morphisms whose images have disjoint closures, at least
one is an isomorphism on each stalk. -/
theorem Hom.IsElementaryModification.isIso_stalkFunctor_map_or {M' N' : Z.Modules} {g : M' ⟶ N'}
    (hf : f.IsElementaryModification γ) (hg : g.IsElementaryModification δ)
    (h : Disjoint (closure (Set.range γ)) (closure (Set.range δ))) (z : Z) :
    IsIso ((stalkFunctor z).map f) ∨ IsIso ((stalkFunctor z).map g) :=
  or_iff_not_imp_left.2 fun hz ↦ hg.isIso_stalkFunctor_map
    (h.notMem_of_mem_left (not_imp_comm.1 hf.isIso_stalkFunctor_map hz))

/-- In a bicartesian square, a side is an elementary modification along `γ` if and only if the
opposite side is. -/
theorem Hom.isElementaryModification_iff_of_bicartesianSq (sq : BicartesianSq t l r b) :
    t.IsElementaryModification γ ↔ b.IsElementaryModification γ := by
  have := isIso_cokernel_map_of_isPushout sq.toIsPushout
  let e := asIso (cokernel.map t b l r sq.w.symm)
  exact ⟨fun ⟨_, L, hL, ⟨i⟩⟩ ↦
      ⟨Abelian.mono_inr_of_isColimit _ _ sq.toIsPushout.isColimit, L, hL, ⟨e.symm ≪≫ i⟩⟩,
    fun ⟨_, L, hL, ⟨i⟩⟩ ↦ ⟨sq.toIsPullback.mono_fst_of_mono, L, hL, ⟨e ≪≫ i⟩⟩⟩

/-- The fibre product of two elementary modifications `M₂ ⟶ M₄` and `M₃ ⟶ M₄` along morphisms whose
images have disjoint closures is a bicartesian square. -/
theorem Hom.IsElementaryModification.bicartesianSq_of_isPullback
    (hr : r.IsElementaryModification γ) (hb : b.IsElementaryModification δ)
    (h : Disjoint (closure (Set.range γ)) (closure (Set.range δ))) (sq : IsPullback t l r b) :
    BicartesianSq t l r b :=
  bicartesianSq_of_isPullback_of_forall_isIso_stalkFunctor_map sq
    (hr.isIso_stalkFunctor_map_or hb h)

/-- The fibre product of two elementary modifications `E₂ ⟶ E₄` and `E₃ ⟶ E₄` of vector bundles
along morphisms whose images have disjoint closures is a vector bundle. -/
theorem isFiniteLocallyFree_of_isPullback_of_isElementaryModification
    {E₂ E₃ E₄ : FiniteLocallyFreeSheaf Z} {t : M₁ ⟶ E₂.obj} {l : M₁ ⟶ E₃.obj}
    {r : E₂.obj ⟶ E₄.obj} {b : E₃.obj ⟶ E₄.obj} (sq : IsPullback t l r b)
    (hr : r.IsElementaryModification γ) (hb : b.IsElementaryModification δ)
    (h : Disjoint (closure (Set.range γ)) (closure (Set.range δ))) :
    isFiniteLocallyFree Z M₁ :=
  isFiniteLocallyFree_of_bicartesianSq (hr.bicartesianSq_of_isPullback hb h sq)
    E₂.property E₃.property E₄.property

/-- The pushout of two elementary modifications `E₁ ⟶ E₂` and `E₁ ⟶ E₃` of vector bundles along
morphisms whose images have disjoint closures is a vector bundle. -/
theorem isFiniteLocallyFree_of_isPushout_of_isElementaryModification
    {E₁ E₂ E₃ : FiniteLocallyFreeSheaf Z} {t : E₁.obj ⟶ E₂.obj} {l : E₁.obj ⟶ E₃.obj}
    {r : E₂.obj ⟶ M₄} {b : E₃.obj ⟶ M₄} (sq : IsPushout t l r b)
    (ht : t.IsElementaryModification γ) (hl : l.IsElementaryModification δ)
    (h : Disjoint (closure (Set.range γ)) (closure (Set.range δ))) :
    isFiniteLocallyFree Z M₄ :=
  isFiniteLocallyFree_of_isPushout_of_forall_isIso_stalkFunctor_map sq
    (ht.isIso_stalkFunctor_map_or hl h)

end Disjoint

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

open MonoidalCategory in
/-- Tensoring an elementary modification `M ⟶ N` along `γ` with a line bundle `L` gives one along
`γ`: if the cokernel is `γ_* K`, the new cokernel is `γ_* (γ^* L ⊗ K)`, by the projection
formula. -/
theorem Hom.IsElementaryModification.whiskerLeft (hf : f.IsElementaryModification γ)
    (L : InvertibleSheaf Z) : (L.obj ◁ f).IsElementaryModification γ := by
  obtain ⟨hm, K, hK, ⟨e⟩⟩ := hf
  -- The module underlying the finite locally free sheaf `E` is `L.obj`, by definition.
  let E := (InvertibleSheaf.toFiniteLocallyFree Z).obj L
  refine ⟨?_, (Scheme.Modules.pullback γ).obj L.obj ⊗ K, inferInstance,
    ⟨(PreservesCokernel.iso (tensorLeft L.obj) f).symm ≪≫ whiskerLeftIso L.obj e ≪≫
      asIso (γ.tensorPushforwardHom E.obj K)⟩⟩
  have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  exact (shortExact_map_tensorLeft E.obj hS).mono_f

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

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.ExtendsToElementaryModification

open _root_.AlgebraicGeometry

/-- If a morphism over an open extends to an elementary modification, so does its restriction to a
smaller open. -/
theorem restrictOpenHom {S Z : Scheme.{u}} {γ : S ⟶ Z} {E F : FiniteLocallyFreeSheaf Z}
    {U V : Z.Opens}
    {e : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F}
    (he : ExtendsToElementaryModification γ e) (h : V ≤ U) :
    ExtendsToElementaryModification γ (FiniteLocallyFreeSheaf.restrictOpenHom h e) := by
  obtain ⟨g, hg, rfl⟩ := he
  exact ⟨g, hg, (FiniteLocallyFreeSheaf.restrictOpenHom_map h g).symm⟩

/-- **Base change.** Let `γ : Y ⟶ Z` be an affine morphism and `π : Z ⟶ S` a morphism such that `Y`
is flat over `S`, for instance a section of a separated `π`. Let `g : Z' ⟶ Z` be the base change of
a morphism `b : S' ⟶ S`, and `γ' : Y' ⟶ Z'` that of `γ`. If a morphism over an open of `Z` extends
to an elementary modification along `γ`, its pullback along `g` extends to one along `γ'`. -/
theorem pullbackOpenHom {S S' Y Y' Z Z' : Scheme.{u}} {γ : Y ⟶ Z} [IsAffineHom γ] {π : Z ⟶ S}
    [Flat (γ ≫ π)] {π' : Z' ⟶ S'} {b : S' ⟶ S} {g : Z' ⟶ Z} {γ' : Y' ⟶ Z'} {h : Y' ⟶ Y}
    (H : IsPullback g π' π b) (Hγ : IsPullback h γ' γ g) {E F : FiniteLocallyFreeSheaf Z}
    {U : Z.Opens} {V : Z'.Opens} {e : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F}
    (he : ExtendsToElementaryModification γ e) (hV : V ≤ g ⁻¹ᵁ U) :
    ExtendsToElementaryModification γ' (g.pullbackOpenHom hV e) := by
  obtain ⟨j, hj, rfl⟩ := he
  exact ⟨_, (Scheme.Modules.Hom.isElementaryModification_pullback_map_hom_iff g j).mpr
    (hj.pullback H Hγ), (Scheme.Hom.pullbackOpenHom_map g hV j).symm⟩

open MonoidalCategory in
/-- If a morphism over an open extends to an elementary modification, so does its tensor product
with a line bundle. -/
protected theorem tensorOpenHom {S Z : Scheme.{u}} {γ : S ⟶ Z} {E F : FiniteLocallyFreeSheaf Z}
    {U : Z.Opens} {e : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F}
    (he : ExtendsToElementaryModification γ e) (L : InvertibleSheaf Z) :
    ExtendsToElementaryModification γ
      (tensorOpenHom ((InvertibleSheaf.toFiniteLocallyFree Z).obj L) e) := by
  obtain ⟨g, hg, rfl⟩ := he
  -- The morphism of modules underlying `_ ◁ g` is `L.obj ◁ g.hom`, by definition: the tensor
  -- product of finite locally free sheaves is that of the underlying modules.
  exact ⟨_ ◁ g, hg.whiskerLeft L, (tensorOpenHom_map _ g).symm⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.ExtendsToElementaryModification
