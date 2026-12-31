/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FilteredColimit
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Pullback.ProjectionMorphism
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Presentation
import TauCeti.AlgebraicGeometry.Modules.Restriction.Tensor
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.CategoryTheory.Abelian.RightDerived.TensorIdentity
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-!
# The projection formula for higher direct images

For any scheme morphism `f : X ⟶ Y` and finite locally free sheaf `E` on `Y`, tensoring
`Rⁿf_* F` with `E` is naturally isomorphic to `Rⁿf_* (f^*E ⊗ F)`.
No quasi-coherence condition on `F` or finiteness condition on `f` is needed.

This is the tensor identity for right derived functors
(`CategoryTheory.Adjunction.rightDerivedTensorIdentityIso`), for the adjunction between pullback and
direct image. It applies because tensoring by a finite locally free sheaf is exact.

The form `higherDirectImageTensorLeftModulesIso` uses the pullback of the underlying module.
Its naturality in a bundle morphism is
`whiskerRight_comp_higherDirectImageTensorLeftModulesIso_hom_app`.
The bundled form `higherDirectImageTensorLeftIso` identifies this module with the underlying
module of the pulled-back bundle via `higherDirectImageTensorLeftIso_def`.

The structure-sheaf specialization computes the higher direct images of `f^*E` from those
of `𝒪_X`. In particular, vanishing of `Rⁿf_*𝒪_X` implies vanishing of `Rⁿf_*(f^*E)`,
a form used for pullbacks along contractions.

## Quasi-coherent coefficients

For a quasi-coherent module `N` on `Y` in place of `E`, the modules `N ⊗ Rⁿf_* G` and
`Rⁿf_* (f^*N ⊗ G)` need not be isomorphic. Let `f` be quasi-compact and quasi-separated and `G`
quasi-coherent, and suppose that `N ↦ f^*N ⊗ G` is exact, as it is for `f` flat and `G` locally
free. Then

* `AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_pullback_tensor`: if `R^q f_* G = 0` for
  all `q ≥ n`, then `R^q f_* (f^*N ⊗ G) = 0` for all `q ≥ n`;
* `AlgebraicGeometry.Scheme.Hom.isIso_tensorPushforwardHom_of_isQuasicoherent`: if `R^q f_* G = 0`
  for all `q ≥ 1`, then the projection morphism `N ⊗ f_* G ⟶ f_* (f^*N ⊗ G)` is an isomorphism.

For a free module `N` of any rank, neither the exactness of `N ↦ f^*N ⊗ G` nor the vanishing in
other degrees is needed
(`AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_pullback_free_tensor`,
`AlgebraicGeometry.Scheme.Hom.isIso_tensorPushforwardHom_free`).

Both statements are local on `Y`. Over an affine open `V` there is a presentation
`0 ⟶ K ⟶ 𝒪^(I) ⟶ N ⟶ 0`. The case of `𝒪^(I)` follows from that of finite free modules, since higher
direct images commute with filtered colimits. The general case follows by descending induction on
`q`, since the higher direct images of quasi-coherent modules over `V` vanish in large degrees.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter III, Exercise 8.3.
* The Stacks Project, Lemma 20.54.2, Tag 01E8.
-/

public section

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y)

/-- The higher projection formula with the pullback of the underlying module of `E`. -/
def higherDirectImageTensorLeftModulesIso (n : ℕ) :
    f.higherDirectImage n ⋙ tensorLeft E.obj ≅
      tensorLeft ((Scheme.Modules.pullback f).obj E.obj) ⋙ f.higherDirectImage n := by
  let F := Scheme.Modules.pullback f
  let := exactPairingObjDual E
  -- Tensoring with the pulled-back dual preserves monomorphisms, as it is finite locally free.
  have : Limits.PreservesLimits (tensorLeft (F.obj (dual E).obj)) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree (F.obj (dual E).obj)
      (pullback_obj_obj f (dual E) ▸ ((pullback f).obj (dual E)).property)
  have := (Scheme.Modules.pushforward f).additive_of_preserves_binary_products
  exact (Scheme.Modules.pullbackPushforwardAdjunction f).rightDerivedTensorIdentityIso
      E.obj (dual E).obj n

/-- The higher projection formula is natural in the finite locally free sheaf on `Y`. -/
@[reassoc]
theorem whiskerRight_comp_higherDirectImageTensorLeftModulesIso_hom_app
    {E₁ E₂ : FiniteLocallyFreeSheaf Y}
    (φ : E₁ ⟶ E₂) (n : ℕ) (F : X.Modules) :
    φ.hom ▷ (f.higherDirectImage n).obj F ≫
        (f.higherDirectImageTensorLeftModulesIso E₂ n).hom.app F =
      (f.higherDirectImageTensorLeftModulesIso E₁ n).hom.app F ≫
        (f.higherDirectImage n).map ((Scheme.Modules.pullback f).map φ.hom ▷ F) := by
  let P := Scheme.Modules.pullback f
  let := exactPairingObjDual E₁
  let := exactPairingObjDual E₂
  have hlim (E : FiniteLocallyFreeSheaf Y) :
      Limits.PreservesLimits (tensorLeft (P.obj (dual E).obj)) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree (P.obj (dual E).obj)
      (pullback_obj_obj f (dual E) ▸ ((pullback f).obj (dual E)).property)
  have := hlim E₁
  have := hlim E₂
  -- Both comparisons are the derived tensor identities for pullback and pushforward,
  -- before transport to the underlying modules of the bundled pullbacks.
  exact (Scheme.Modules.pullbackPushforwardAdjunction f)
    |>.whiskerRight_comp_rightDerivedTensorIdentityIso_hom_app (dual E₁).obj (dual E₂).obj φ.hom n F

end

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y)

/-- **The higher projection formula.** For a finite locally free sheaf `E` on `Y`,
`E ⊗ Rⁿf_* F ≅ Rⁿf_* (f^*E ⊗ F)`, naturally in every sheaf of modules `F` on `X`. -/
def higherDirectImageTensorLeftIso (n : ℕ) :
    f.higherDirectImage n ⋙ tensorLeft E.obj ≅
      tensorLeft ((pullback f).obj E).obj ⋙ f.higherDirectImage n :=
  f.higherDirectImageTensorLeftModulesIso E n ≪≫
    eqToIso (congrArg (fun M ↦ tensorLeft M ⋙ f.higherDirectImage n) (pullback_obj_obj f E).symm)

/-- The bundled projection formula for a finite locally free sheaf is the module comparison
transported along the identification of the two pullbacks. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.higherDirectImageTensorLeftIso_def (n : ℕ) :
    higherDirectImageTensorLeftIso f E n = f.higherDirectImageTensorLeftModulesIso E n ≪≫
      eqToIso (congrArg (fun M ↦ tensorLeft M ⋙ f.higherDirectImage n)
        (pullback_obj_obj f E).symm) :=
  (rfl)

/-- The higher direct images of a pulled-back finite locally free sheaf are obtained by
tensoring the higher direct images of the structure sheaf with that sheaf. -/
def higherDirectImagePullbackIso (n : ℕ) :
    E.obj ⊗ (f.higherDirectImage n).obj (𝟙_ X.Modules) ≅
      (f.higherDirectImage n).obj ((pullback f).obj E).obj :=
  (higherDirectImageTensorLeftIso f E n).app (𝟙_ X.Modules) ≪≫
    (f.higherDirectImage n).mapIso (ρ_ _)

/-- If `Rⁿf_*𝒪_X` vanishes, then so does `Rⁿf_*(f^*E)` for every finite locally free sheaf
`E` on the target. This applies in particular to higher-direct-image vanishing for pullbacks
along a contraction. -/
theorem isZero_higherDirectImage_pullback (n : ℕ)
    (h : Limits.IsZero ((f.higherDirectImage n).obj (𝟙_ X.Modules))) :
    Limits.IsZero ((f.higherDirectImage n).obj ((pullback f).obj E).obj) :=
  ((tensorLeft E.obj).map_isZero h).of_iso (higherDirectImagePullbackIso f E n).symm

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory.Limits TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (G : X.Modules)

/-! ### Restriction to an open subscheme of the target -/

/-- The restriction of `R^q f_* (f^* N ⊗ G)` to `V`, naturally in `N`, depends only on the
restriction of `N` to `V`. -/
private def higherDirectImagePullbackTensorRestrictIso (V : Y.Opens) (q : ℕ) :
    (Modules.pullback f ⋙ tensorRight G) ⋙ f.higherDirectImage q ⋙ Modules.restrictFunctor V.ι ≅
      Modules.restrictFunctor V.ι ⋙ (Modules.pullback (f.resLE V _ le_rfl) ⋙
        tensorRight (G.restrict (f ⁻¹ᵁ V).ι)) ⋙ (f ∣_ V).higherDirectImage q :=
  Functor.isoWhiskerLeft _ (f.higherDirectImageRestrictIso V q) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (Modules.pullback f)
      (Modules.tensorRightRestrictIso _ G) ≪≫ Functor.isoWhiskerRight
        (Modules.restrictPullbackIso f V _ le_rfl) (tensorRight _))
          ((f ∣_ V).higherDirectImage q)

/-! ### Free coefficients -/

section

variable [QuasiCompact f] [QuasiSeparated f] [G.IsQuasicoherent]

/-- `N ↦ R^q f_* (f^* N ⊗ G)` commutes with filtered colimits of finite locally free modules. -/
private theorem nonempty_isColimit_higherDirectImage_pullback_tensor {J : Type u} [SmallCategory J]
    [IsFiltered J] {K : J ⥤ Y.Modules} {c : Cocone K} (hc : IsColimit c)
    (hK : ∀ j, Modules.isFiniteLocallyFree Y (K.obj j)) (q : ℕ) :
    Nonempty (IsColimit (((Modules.pullback f ⋙ tensorRight G) ⋙
      f.higherDirectImage q).mapCocone c)) :=
  ⟨f.isColimitMapCoconeHigherDirectImage (K := K ⋙ Modules.pullback f ⋙ tensorRight G)
    (fun j ↦ by
      have := Modules.isQuasicoherent_of_isFiniteLocallyFree _ (hK j)
      exact inferInstanceAs ((Modules.pullback f).obj (K.obj j) ⊗ G).IsQuasicoherent)
    (isColimitOfPreserves (Modules.pullback f ⋙ tensorRight G) hc) q⟩

/-- If `R^q f_* G = 0` for one degree `q`, then `R^q f_* (f^* 𝒪_Y^(I) ⊗ G) = 0` for every type `I`.
Here `f` is quasi-compact and quasi-separated and `G` is quasi-coherent. -/
theorem isZero_higherDirectImage_pullback_free_tensor (I : Type u) {q : ℕ}
    (hq : IsZero ((f.higherDirectImage q).obj G)) :
    IsZero ((f.higherDirectImage q).obj
      ((Modules.pullback f).obj (SheafOfModules.free I) ⊗ G)) := by
  obtain ⟨J, _, _, ⟨K, _, hc⟩, hK⟩ :
      (Modules.isFiniteLocallyFree Y).ind.{u} (SheafOfModules.free I) :=
    TauCeti.SheafOfModules.ind_isFiniteLocallyFree_free (R := Y.ringCatSheaf) I
  obtain ⟨hc'⟩ := nonempty_isColimit_higherDirectImage_pullback_tensor f G hc hK q
  rw [IsZero.iff_id_eq_zero]
  refine hc'.hom_ext fun j ↦ IsZero.eq_of_src ?_ _ _
  have h := ((tensorLeft (K.obj j)).map_isZero hq).of_iso
    ((FiniteLocallyFreeSheaf.higherDirectImageTensorLeftIso f ⟨K.obj j, hK j⟩ q).app G).symm
  rwa [Functor.comp_obj, FiniteLocallyFreeSheaf.pullback_obj_obj] at h

/-- **The projection formula for free modules.** Let `f` be quasi-compact and quasi-separated and
`G` quasi-coherent. For every type `I` the projection morphism
`𝒪_Y^(I) ⊗ f_* G ⟶ f_* (f^* 𝒪_Y^(I) ⊗ G)`
is an isomorphism. -/
theorem isIso_tensorPushforwardHom_free (I : Type u) :
    IsIso (f.tensorPushforwardHom (SheafOfModules.free I) G) := by
  obtain ⟨J, _, _, ⟨K, _, hc⟩, hK⟩ :
      (Modules.isFiniteLocallyFree Y).ind.{u} (SheafOfModules.free I) :=
    TauCeti.SheafOfModules.ind_isFiniteLocallyFree_free (R := Y.ringCatSheaf) I
  obtain ⟨hc'⟩ := nonempty_isColimit_higherDirectImage_pullback_tensor f G hc hK 0
  have : PreservesColimit K ((Modules.pullback f ⋙ tensorRight G) ⋙ Modules.pushforward f) :=
    preservesColimit_of_preserves_colimit_cocone hc
      (hc'.mapCoconeEquiv (Functor.isoWhiskerLeft _ f.higherDirectImageZeroIso))
  have h := TauCeti.isIso_app_coconePt_of_forall_isIso_app (f.tensorPushforwardNatTrans G) hc
    fun j ↦ by
      rw [tensorPushforwardNatTrans_app]
      exact f.isIso_tensorPushforwardHom ⟨K.obj j, hK j⟩ G
  rwa [tensorPushforwardNatTrans_app] at h

/-! ### Quasi-coherent coefficients -/

variable [PreservesFiniteLimits (Modules.pullback f ⋙ tensorRight G)]

private theorem isZero_restrict_higherDirectImage_pullback_tensor {n : ℕ}
    (hG : ∀ q, n ≤ q → IsZero ((f.higherDirectImage q).obj G)) {V : Y.Opens}
    (hV : IsAffineOpen V) (N : Y.Modules) (hN : (N.restrict V.ι).IsQuasicoherent) {q : ℕ}
    (hq : n ≤ q) :
    IsZero (((f.higherDirectImage q).obj ((Modules.pullback f).obj N ⊗ G)).restrict V.ι) := by
  have : IsAffine V := hV
  -- Descend from the degrees `≥ d`, in which higher direct images along `f ∣_ V` vanish.
  obtain ⟨d, hd⟩ := (f ∣_ V).exists_isZero_higherDirectImage
  obtain ⟨k, hk⟩ : ∃ k, d ≤ q + k := ⟨d, by omega⟩
  let e := higherDirectImagePullbackTensorRestrictIso f G V q
  induction k generalizing N q with
  | zero =>
    have : ((Modules.pullback (f.resLE V _ le_rfl)).obj (N.restrict V.ι) ⊗
      G.restrict (f ⁻¹ᵁ V).ι).IsQuasicoherent := inferInstance
    exact (e.app N).isZero_iff.2
      (hd ((Modules.pullback (f.resLE V _ le_rfl)).obj (N.restrict V.ι) ⊗
        G.restrict (f ⁻¹ᵁ V).ι) q hk)
  | succ k ih =>
    obtain ⟨I, N', N'', a, b, p, ha, hb, hp, hK⟩ :=
      Modules.exists_epi_free_of_isQuasicoherent_restrict hV N hN
    have hS := TauCeti.kernelSequence_shortExact p
    let F := (Modules.pullback f ⋙ tensorRight G) ⋙ f.higherDirectImage q ⋙
      Modules.restrictFunctor V.ι
    have : IsIso (F.map a) := by
      rw [NatIso.isIso_map_iff e, Functor.comp_map]
      infer_instance
    have : IsIso (F.map b) := by
      rw [NatIso.isIso_map_iff e, Functor.comp_map]
      infer_instance
    refine IsZero.of_iso ?_ (asIso (F.map a) ≪≫ (asIso (F.map b)).symm)
    have hex := ((Modules.pushforward f).rightDerived_exact₃
      (hS.map_of_exact (Modules.pullback f ⋙ tensorRight G)) q (q + 1) rfl).map
        (Modules.restrictFunctor V.ι)
    refine hex.isZero_X₂ (IsZero.eq_of_src ?_ _ _) (IsZero.eq_of_tgt ?_ _ _)
    · exact (Modules.restrictFunctor V.ι).map_isZero
        (isZero_higherDirectImage_pullback_free_tensor f G I (hG q hq))
    · exact ih _ hK (by omega) (by omega)

/-- **Vanishing of higher direct images with quasi-coherent coefficients.** Let `f : X ⟶ Y` be
quasi-compact and quasi-separated and `G` a quasi-coherent module on `X` such that `N ↦ f^* N ⊗ G`
is exact, for instance `f` flat and `G` locally free. If `R^q f_* G = 0` for every `q ≥ n`, then
`R^q f_* (f^* N ⊗ G) = 0` for every `q ≥ n` and every quasi-coherent module `N` on `Y`. -/
theorem isZero_higherDirectImage_pullback_tensor {n : ℕ}
    (hG : ∀ q, n ≤ q → IsZero ((f.higherDirectImage q).obj G)) (N : Y.Modules) [N.IsQuasicoherent]
    {q : ℕ} (hq : n ≤ q) :
    IsZero ((f.higherDirectImage q).obj ((Modules.pullback f).obj N ⊗ G)) :=
  (Modules.isZero_iff_of_iSup_eq_top _ (iSup_affineOpens_eq_top Y) _).2 fun V ↦
    isZero_restrict_higherDirectImage_pullback_tensor f G hG V.property N inferInstance hq

/-- Suppose that `R^q f_* G = 0` for `q ≥ 1` and that `V` is affine. In a short exact sequence whose
first term is quasi-coherent over `V`, the last map stays an epimorphism over `V` after applying
`f_* (f^* - ⊗ G)`. -/
private theorem epi_restrict_pushforward_pullback_tensor_map
    (hG : ∀ q, 1 ≤ q → IsZero ((f.higherDirectImage q).obj G)) {V : Y.Opens}
    (hV : IsAffineOpen V) {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (hK : (S.X₁.restrict V.ι).IsQuasicoherent) :
    Epi ((((Modules.pullback f ⋙ tensorRight G) ⋙ Modules.pushforward f) ⋙
      Modules.restrictFunctor V.ι).map S.g) := by
  have := (((Modules.pushforward f).rightDerived_exact₃
    (hS.map_of_exact (Modules.pullback f ⋙ tensorRight G)) 0 1 rfl).map
      (Modules.restrictFunctor V.ι)).epi_f
        ((isZero_restrict_higherDirectImage_pullback_tensor f G hG hV S.X₁ hK le_rfl).eq_of_tgt
          _ _)
  exact ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso (Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (Modules.pullback f ⋙ tensorRight G) f.higherDirectImageZeroIso)
        (Modules.restrictFunctor V.ι))).app (Arrow.mk S.g))).1 this

omit [QuasiCompact f] [QuasiSeparated f] [G.IsQuasicoherent]
  [PreservesFiniteLimits (Modules.pullback f ⋙ tensorRight G)] in
/-- The restriction to `V` of the projection morphism is natural in `N`. -/
private theorem restrict_tensorPushforwardHom_naturality (V : Y.Opens) {M N : Y.Modules}
    (a : M ⟶ N) :
    (tensorRight ((Modules.pushforward f).obj G) ⋙ Modules.restrictFunctor V.ι).map a ≫
        (Modules.restrictFunctor V.ι).map (f.tensorPushforwardHom N G) =
      (Modules.restrictFunctor V.ι).map (f.tensorPushforwardHom M G) ≫
        (((Modules.pullback f ⋙ tensorRight G) ⋙ Modules.pushforward f) ⋙
          Modules.restrictFunctor V.ι).map a := by
  have h := (Functor.whiskerRight (f.tensorPushforwardNatTrans G)
    (Modules.restrictFunctor V.ι)).naturality a
  rwa [Functor.whiskerRight_app, Functor.whiskerRight_app, tensorPushforwardNatTrans_app,
    tensorPushforwardNatTrans_app] at h

omit [QuasiCompact f] [QuasiSeparated f] [G.IsQuasicoherent]
  [PreservesFiniteLimits (Modules.pullback f ⋙ tensorRight G)] in
/-- Whether the projection morphism for `N` has a property `P` over `V` depends only on the
restriction of `N` to `V`. -/
private theorem prop_restrict_tensorPushforwardHom_iff {V : Y.Opens}
    (P : MorphismProperty V.toScheme.Modules) [P.RespectsIso] {M N : Y.Modules} (a : M ⟶ N)
    [IsIso ((Modules.restrictFunctor V.ι).map a)] :
    P ((Modules.restrictFunctor V.ι).map (f.tensorPushforwardHom M G)) ↔
      P ((Modules.restrictFunctor V.ι).map (f.tensorPushforwardHom N G)) := by
  let F := tensorRight ((Modules.pushforward f).obj G) ⋙ Modules.restrictFunctor V.ι
  let F' := ((Modules.pullback f ⋙ tensorRight G) ⋙ Modules.pushforward f) ⋙
    Modules.restrictFunctor V.ι
  let e : F' ≅ _ := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Modules.pullback f ⋙ tensorRight G)
      (Functor.isoWhiskerRight f.higherDirectImageZeroIso.symm (Modules.restrictFunctor V.ι)) ≪≫
        higherDirectImagePullbackTensorRestrictIso f G V 0
  have : IsIso (F.map a) := by
    rw [NatIso.isIso_map_iff (Modules.tensorRightRestrictIso V.ι ((Modules.pushforward f).obj G)),
      Functor.comp_map]
    infer_instance
  have : IsIso (F'.map a) := by
    rw [NatIso.isIso_map_iff e, Functor.comp_map]
    infer_instance
  exact P.arrow_mk_iso_iff (Arrow.isoMk (asIso (F.map a)) (asIso (F'.map a))
    (restrict_tensorPushforwardHom_naturality f G V a))

omit [PreservesFiniteLimits (Modules.pullback f ⋙ tensorRight G)] in
/-- For `N` quasi-coherent over an affine open `V`, there is a short exact sequence `S`, whose first
term is quasi-coherent over `V`, such that over `V` the projection morphism for `S.X₂` is an
isomorphism, and that for `S.X₃` has the same properties, invariant under isomorphisms, as that for
`N`. -/
private theorem exists_shortExact_isIso_tensorPushforwardHom {V : Y.Opens} (hV : IsAffineOpen V)
    (N : Y.Modules) (hN : (N.restrict V.ι).IsQuasicoherent) :
    ∃ S : ShortComplex Y.Modules, S.ShortExact ∧ (S.X₁.restrict V.ι).IsQuasicoherent ∧
      IsIso ((Modules.restrictFunctor V.ι).map (f.tensorPushforwardHom S.X₂ G)) ∧
      ∀ (P : MorphismProperty V.toScheme.Modules) [P.RespectsIso],
        P ((Modules.restrictFunctor V.ι).map (f.tensorPushforwardHom N G)) ↔
          P ((Modules.restrictFunctor V.ι).map (f.tensorPushforwardHom S.X₃ G)) := by
  obtain ⟨I, N', N'', a, b, p, ha, hb, hp, hK⟩ :=
    Modules.exists_epi_free_of_isQuasicoherent_restrict hV N hN
  have := isIso_tensorPushforwardHom_free f G I
  exact ⟨.kernelSequence p, TauCeti.kernelSequence_shortExact p, hK,
    Functor.map_isIso _ (f.tensorPushforwardHom (SheafOfModules.free I) G), fun P _ ↦
      (prop_restrict_tensorPushforwardHom_iff f G P a).trans
        (prop_restrict_tensorPushforwardHom_iff f G P b).symm⟩

private theorem epi_restrict_tensorPushforwardHom
    (hG : ∀ q, 1 ≤ q → IsZero ((f.higherDirectImage q).obj G)) {V : Y.Opens}
    (hV : IsAffineOpen V) (N : Y.Modules) (hN : (N.restrict V.ι).IsQuasicoherent) :
    Epi ((Modules.restrictFunctor V.ι).map (f.tensorPushforwardHom N G)) := by
  obtain ⟨S, hS, hK, _, h⟩ := exists_shortExact_isIso_tensorPushforwardHom f G hV N hN
  have := epi_restrict_pushforward_pullback_tensor_map f G hG hV hS hK
  exact (h (.epimorphisms _)).2
    (epi_of_epi_fac (restrict_tensorPushforwardHom_naturality f G V S.g))

private theorem isIso_restrict_tensorPushforwardHom
    (hG : ∀ q, 1 ≤ q → IsZero ((f.higherDirectImage q).obj G)) {V : Y.Opens}
    (hV : IsAffineOpen V) (N : Y.Modules) (hN : (N.restrict V.ι).IsQuasicoherent) :
    IsIso ((Modules.restrictFunctor V.ι).map (f.tensorPushforwardHom N G)) := by
  have := epi_restrict_tensorPushforwardHom f G hG hV N hN
  suffices Mono ((Modules.restrictFunctor V.ι).map (f.tensorPushforwardHom N G)) from
    isIso_of_mono_of_epi _
  obtain ⟨S, hS, hK, _, h⟩ := exists_shortExact_isIso_tensorPushforwardHom f G hV N hN
  let γ := Functor.whiskerRight (f.tensorPushforwardNatTrans G) (Modules.restrictFunctor V.ι)
  have hγ (M : Y.Modules) :
      γ.app M = (Modules.restrictFunctor V.ι).map (f.tensorPushforwardHom M G) := by
    rw [Functor.whiskerRight_app, tensorPushforwardNatTrans_app]
  have h₁ : Epi (γ.app S.X₁) := hγ _ ▸ epi_restrict_tensorPushforwardHom f G hG hV S.X₁ hK
  have h₂ : IsIso (γ.app S.X₂) := (hγ _).symm ▸ inferInstance
  have hT := hS.map_of_exact (Modules.pullback f ⋙ tensorRight G)
  have := hS.epi_g
  -- The four lemma, for `S ⊗ f_* G ⟶ f_* (f^* S ⊗ G)` over `V`. By definition `S.map` of a
  -- composite functor is the iterated `map`, and the components of `S.mapNatTrans γ` are the
  -- `γ.app S.Xᵢ`.
  have h₃ : Mono (γ.app S.X₃) := ShortComplex.mono_of_epi_of_epi_of_mono (S.mapNatTrans γ)
    (hT.exact.map_of_mono_of_preservesKernel
      (Modules.pushforward f ⋙ Modules.restrictFunctor V.ι) hT.mono_f inferInstance)
    (inferInstanceAs (Epi ((tensorRight ((Modules.pushforward f).obj G) ⋙
      Modules.restrictFunctor V.ι).map S.g)))
    h₁ (inferInstanceAs (Mono (γ.app S.X₂)))
  rw [hγ] at h₃
  exact (h (.monomorphisms _)).2 h₃

/-- **The projection formula for quasi-coherent coefficients.** Let `f : X ⟶ Y` be quasi-compact and
quasi-separated and `G` a quasi-coherent module on `X` such that `N ↦ f^* N ⊗ G` is exact, for
instance `f` flat and `G` locally free. If `R^q f_* G = 0` for every `q ≠ 0`, then the projection
morphism `N ⊗ f_* G ⟶ f_* (f^* N ⊗ G)` is an isomorphism for every quasi-coherent module `N` on
`Y`. -/
theorem isIso_tensorPushforwardHom_of_isQuasicoherent
    (hG : ∀ q, q ≠ 0 → IsZero ((f.higherDirectImage q).obj G)) (N : Y.Modules)
    [N.IsQuasicoherent] : IsIso (f.tensorPushforwardHom N G) :=
  (Modules.isIso_iff_of_isOpenCover (iSup_affineOpens_eq_top Y) _).2 fun V ↦
    (NatIso.isIso_map_iff (Modules.restrictFunctorIsoPullback V.val.ι) _).1
      (isIso_restrict_tensorPushforwardHom f G (fun q hq ↦ hG q (by omega)) V.property N
        inferInstance)

end

end

end AlgebraicGeometry.Scheme.Hom
