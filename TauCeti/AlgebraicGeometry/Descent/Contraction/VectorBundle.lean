/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Descent of vector bundles along a contraction

Let `f : X ⟶ Y` be a morphism of schemes with `f_* 𝒪_X = 𝒪_Y`, stated here as the condition that
`Γ(Y, U) ⟶ Γ(X, f⁻¹ U)` is an isomorphism for every open `U` of `Y`. By the projection formula the
unit `F ⟶ f_* f^* F` is an isomorphism for every finite locally free sheaf `F` on `Y`. So a vector
bundle on `X` comes from `Y` in at most one way, and if it does then it comes from its direct image:

* pullback along `f` is fully faithful on finite locally free sheaves
  (`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.fullyFaithfulPullback`) and on invertible
  sheaves (`TauCeti.AlgebraicGeometry.InvertibleSheaf.fullyFaithfulPullback`), and it is injective
  on isomorphism classes of line bundles
  (`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_injective_of_isIso_app`);
* a finite locally free sheaf `E` on `X` is a pullback from `Y` if and only if `f_* E` is finite
  locally free and the evaluation map `f^* f_* E ⟶ E` is an isomorphism
  (`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.mem_essImage_pullback_iff`).

The second condition can be tested locally on `Y`, because direct images commute with restriction to
open subschemes, and with flat base change when `f` is quasi-compact and quasi-separated. This gives
descent criteria which are local for the Zariski topology
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.mem_essImage_pullback_iff_of_isOpenCover`) and
for the fpqc topology
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.mem_essImage_pullback_iff_of_mem_fpqcTopology`).
As vector bundles on `Y` are locally trivial, `E` is a pullback from `Y` if and only if every point
of `Y` has a neighbourhood over whose preimage `E` is trivial
(`FiniteLocallyFreeSheaf.mem_essImage_pullback_iff_forall_exists_iso_free`). In particular `E` is
then trivial on the fibres of `f`, and more generally on every base change of `f` to the spectrum of
a local ring
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_iso_free_of_mem_essImage_pullback`). An
invertible sheaf which is the pullback of a vector bundle is the pullback of an invertible sheaf
(`InvertibleSheaf.mem_essImage_pullback_iff_mem_essImage_pullback_toFiniteLocallyFree`), so these
criteria also apply to line bundles.

The hypothesis `f_* 𝒪_X = 𝒪_Y` holds for a contraction of varieties, and also for a universally
closed morphism with geometrically connected fibres from a reduced scheme to a perfect scheme
(`AlgebraicGeometry.Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyConnected`), such as a
perfected resolution of a Schubert variety in the Witt vector affine Grassmannian.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 6, for the use of these statements in descending the determinant line bundle
  along a resolution.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercises II.5.1(d) and III.12.4.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : ∀ U, IsIso (f.app U))
include hf

/-- If `f_* 𝒪_X = 𝒪_Y`, morphisms from any sheaf of modules `M` on `Y` to a finite locally free
sheaf `F` are the same as morphisms `f^* M ⟶ f^* F`. -/
theorem pullback_map_bijective_of_isIso_app (M : Y.Modules) {F : Y.Modules}
    (hF : isFiniteLocallyFree Y F) :
    Function.Bijective fun φ : M ⟶ F ↦ (Scheme.Modules.pullback f).map φ := by
  have := f.isIso_unit_app_of_isIso_app hf hF
  let adj := pullbackPushforwardAdjunction f
  -- The transpose of `f^* φ` is `φ` followed by the unit of `F`.
  have h : adj.homEquiv M ((Scheme.Modules.pullback f).obj F) ∘
      (fun φ : M ⟶ F ↦ (Scheme.Modules.pullback f).map φ) = fun φ ↦ φ ≫ adj.unit.app F := by
    funext φ
    rw [Function.comp_apply, adj.homEquiv_unit]
    exact adj.unit_naturality φ
  refine (Function.Bijective.of_comp_iff' (adj.homEquiv M _).bijective _).mp ?_
  rw [h]
  exact (asIso (adj.unit.app F)).homToEquiv.bijective

/-- If `f_* 𝒪_X = 𝒪_Y`, a sheaf of modules `M` on `X` is the pullback of a finite locally free sheaf
on `Y` if and only if `f_* M` is finite locally free and the evaluation map `f^* f_* M ⟶ M` is an
isomorphism. -/
theorem exists_pullback_iso_iff_of_isIso_app (M : X.Modules) :
    (∃ F : Y.Modules, isFiniteLocallyFree Y F ∧
        Nonempty ((Scheme.Modules.pullback f).obj F ≅ M)) ↔
      isFiniteLocallyFree Y ((pushforward f).obj M) ∧
        IsIso ((pullbackPushforwardAdjunction f).counit.app M) := by
  constructor
  · rintro ⟨F, hF, ⟨e⟩⟩
    have := f.isIso_unit_app_of_isIso_app hf hF
    refine ⟨(isFiniteLocallyFree Y).prop_of_iso
      (asIso ((pullbackPushforwardAdjunction f).unit.app F) ≪≫ (pushforward f).mapIso e) hF, ?_⟩
    exact (NatTrans.isIso_app_iff_of_iso _ e).mp <|
      .of_isIso_fac_left ((pullbackPushforwardAdjunction f).left_triangle_components F)
  · rintro ⟨hM, _⟩
    exact ⟨_, hM, ⟨asIso ((pullbackPushforwardAdjunction f).counit.app M)⟩⟩

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

namespace FiniteLocallyFreeSheaf

/-- **Pullback along a contraction is fully faithful on vector bundles.** If `f_* 𝒪_X = 𝒪_Y`, the
functor `f^*` from finite locally free sheaves on `Y` to those on `X` is fully faithful. -/
def fullyFaithfulPullback (hf : ∀ U, IsIso (f.app U)) : (pullback f).FullyFaithful :=
  have : ((isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f).Faithful :=
    ⟨fun {_ F _ _} h ↦ ObjectProperty.hom_ext _
      ((f.pullback_map_bijective_of_isIso_app hf _ F.property).1 h)⟩
  have : ((isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f).Full :=
    ⟨fun {_ F} φ ↦
      let ⟨ψ, hψ⟩ := (f.pullback_map_bijective_of_isIso_app hf _ F.property).2 φ
      ⟨ObjectProperty.homMk ψ, hψ⟩⟩
  .ofCompFaithful (G := (isFiniteLocallyFree X).ι)
    ((Functor.FullyFaithful.ofFullyFaithful _).ofIso (pullbackCompιIso f).symm)

variable {f} {E : FiniteLocallyFreeSheaf X}

/-- A finite locally free sheaf on `X` is in the essential image of `f^*` if and only if its
underlying module is isomorphic to the pullback of a finite locally free module on `Y`. -/
theorem mem_essImage_pullback_iff_exists :
    (pullback f).essImage E ↔ ∃ F : Y.Modules, isFiniteLocallyFree Y F ∧
      Nonempty ((Scheme.Modules.pullback f).obj F ≅ E.obj) := by
  constructor
  · rintro ⟨F, ⟨e⟩⟩
    exact ⟨F.obj, F.property,
      ⟨((pullbackCompιIso f).app F).symm ≪≫ (isFiniteLocallyFree X).ι.mapIso e⟩⟩
  · rintro ⟨F, hF, ⟨e⟩⟩
    exact ⟨⟨F, hF⟩, ⟨ObjectProperty.isoMk _ ((pullbackCompιIso f).app ⟨F, hF⟩ ≪≫ e)⟩⟩

/-- **Descent of vector bundles along a contraction.** If `f_* 𝒪_X = 𝒪_Y`, a finite locally free
sheaf `E` on `X` is a pullback from `Y` if and only if `f_* E` is finite locally free and the
evaluation map `f^* f_* E ⟶ E` is an isomorphism. -/
theorem mem_essImage_pullback_iff (hf : ∀ U, IsIso (f.app U)) :
    (pullback f).essImage E ↔ isFiniteLocallyFree Y ((pushforward f).obj E.obj) ∧
      IsIso ((pullbackPushforwardAdjunction f).counit.app E.obj) := by
  rw [mem_essImage_pullback_iff_exists, f.exists_pullback_iso_iff_of_isIso_app hf]

/-- Being a pullback from the target is stable under base change: in a commutative square
`g' ≫ f = f' ≫ g`, if `E` is a pullback along `f`, then `g'^* E` is a pullback along `f'`. -/
theorem mem_essImage_pullback_of_commSq {X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    {g : Y' ⟶ Y} (sq : CommSq g' f' f g) (hE : (pullback f).essImage E) :
    (pullback f').essImage ((pullback g').obj E) := by
  obtain ⟨F, ⟨e⟩⟩ := hE
  exact ⟨_, ⟨((pullbackCompIsoOfCommSq sq).app F).symm ≪≫ (pullback g').mapIso e⟩⟩

/-- One member of a covering family in the proof that descent is local on the target: if `g'^* E` is
a pullback along `f'` and the direct image of `E` commutes with base change along `g`, then the
conditions of `mem_essImage_pullback_iff` for `E` hold after pullback along `g` and `g'`. -/
private theorem isFiniteLocallyFree_and_isIso_of_commSq {X' Y' : Scheme.{u}} {g' : X' ⟶ X}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} (sq : CommSq g' f' f g) (hf' : ∀ U, IsIso (f'.app U))
    (hbc : IsIso ((pushforwardBaseChange sq).app E.obj))
    (h : (pullback f').essImage ((pullback g').obj E)) :
    isFiniteLocallyFree Y' ((Scheme.Modules.pullback g).obj ((pushforward f).obj E.obj)) ∧
      IsIso ((Scheme.Modules.pullback g').map
        ((pullbackPushforwardAdjunction f).counit.app E.obj)) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := mem_essImage_pullback_iff_exists.mp h
  have h' := (f'.exists_pullback_iso_iff_of_isIso_app hf' _).mp
    ⟨F, hF, ⟨e ≪≫ (pullbackCompιIso g').app E⟩⟩
  exact ⟨(isFiniteLocallyFree _).prop_of_iso
      (asIso ((pushforwardBaseChange sq).app E.obj)).symm h'.1,
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (pullbackCounitArrowIso sq E.obj)).mpr h'.2⟩

/-- The case of `mem_essImage_pullback_iff_of_mem_fpqcTopology` in which the members of the covering
family are flat. -/
private theorem mem_essImage_pullback_iff_of_flat [QuasiCompact f] [QuasiSeparated f]
    (hf : ∀ U, IsIso (f.app U)) {ι : Type*} {X' Y' : ι → Scheme.{u}} {g' : ∀ i, X' i ⟶ X}
    {f' : ∀ i, X' i ⟶ Y' i} {g : ∀ i, Y' i ⟶ Y} [∀ i, Flat (g i)]
    (H : ∀ i, IsPullback (g' i) (f' i) f (g i))
    (hg : Sieve.ofArrows Y' g ∈ Scheme.fpqcTopology Y) :
    (pullback f).essImage E ↔ ∀ i, (pullback (f' i)).essImage ((pullback (g' i)).obj E) := by
  refine ⟨fun h i ↦ mem_essImage_pullback_of_commSq (H i).toCommSq h, fun h ↦ ?_⟩
  have hloc (i) := isFiniteLocallyFree_and_isIso_of_commSq (H i).toCommSq
    (isIso_app_of_isPullback_of_flat (H i) fun V ↦ hf V)
    (isIso_pushforwardBaseChange_app (H i) E.obj) (h i)
  have : ((pushforward f).obj E.obj).IsQuasicoherent := isQuasicoherent_pushforward E.obj f
  have hg' : Sieve.ofArrows X' g' ∈ Scheme.fpqcTopology X := by
    rw [Sieve.ofArrows_eq_pullback_of_isPullback g H]
    exact Scheme.fpqcTopology.pullback_stable f hg
  exact (mem_essImage_pullback_iff hf).mpr
    ⟨(isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology g hg _).mpr fun i ↦ (hloc i).1,
      Scheme.Modules.Hom.isIso_of_fpqc _ g' hg' fun i ↦ (hloc i).2⟩

/-- **Descent along a contraction is fpqc local on the target.** Let `f` be quasi-compact and
quasi-separated with `f_* 𝒪_X = 𝒪_Y`, and let `g i : Y' i ⟶ Y` be a family of morphisms generating a
covering sieve for the fpqc topology. A finite locally free sheaf on `X` is a pullback from `Y` if
and only if, for every `i`, its restriction to `X ×_Y Y' i` is a pullback from `Y' i`. No
compatibility between the sheaves on the `Y' i` has to be assumed. For a cover by open subschemes,
see `mem_essImage_pullback_iff_of_isOpenCover`, which needs no hypothesis on `f` besides
`f_* 𝒪_X = 𝒪_Y`. -/
theorem mem_essImage_pullback_iff_of_mem_fpqcTopology [QuasiCompact f] [QuasiSeparated f]
    (hf : ∀ U, IsIso (f.app U)) {ι : Type*} {X' Y' : ι → Scheme.{u}} {g' : ∀ i, X' i ⟶ X}
    {f' : ∀ i, X' i ⟶ Y' i} {g : ∀ i, Y' i ⟶ Y} (H : ∀ i, IsPullback (g' i) (f' i) f (g i))
    (hg : Sieve.ofArrows Y' g ∈ Scheme.fpqcTopology Y) :
    (pullback f).essImage E ↔ ∀ i, (pullback (f' i)).essImage ((pullback (g' i)).obj E) := by
  refine ⟨fun h i ↦ mem_essImage_pullback_of_commSq (H i).toCommSq h, fun h ↦ ?_⟩
  -- Refine the family by a covering family of flat morphisms.
  rw [Scheme.fpqcTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hg
  obtain ⟨R, hR, hle⟩ := hg
  let κ := {a : Σ Z : Scheme.{u}, (Z ⟶ Y) // R a.2}
  have hflat (a : κ) : Flat a.val.2 := by
    rw [Scheme.fpqcPrecoverage] at hR
    have hflat : R ∈ Scheme.precoverage @Flat Y :=
      Scheme.propQCPrecoverage_le_precoverage _ hR
    exact hflat.2 a.property
  have hcov : Sieve.ofArrows (fun a : κ ↦ a.val.1) (fun a ↦ a.val.2) ∈ Scheme.fpqcTopology Y :=
    Scheme.fpqcTopology.superset_covering
      ((Sieve.generate_le_iff _ _).mpr fun _ b hb ↦ Sieve.ofArrows_mk _ _ (⟨⟨_, b⟩, hb⟩ : κ))
      (Precoverage.generate_mem_toGrothendieck hR)
  refine (mem_essImage_pullback_iff_of_flat hf
    (fun a : κ ↦ IsPullback.of_hasPullback f a.val.2) hcov).mpr fun a ↦ ?_
  obtain ⟨i, b, hb⟩ := Sieve.ofArrows.exists (hle _ _ a.property)
  let c := (H i).lift (pullback.fst f a.val.2) (pullback.snd f a.val.2 ≫ b) (by
    rw [Category.assoc, ← hb, pullback.condition])
  have hc : c ≫ g' i = pullback.fst f a.val.2 := (H i).lift_fst _ _ _
  rw [← hc]
  exact (mem_essImage_pullback_of_commSq ⟨(H i).lift_snd _ _ _⟩ (h i)).ofIso
    ((pullbackComp c (g' i)).app E)

/-- **Descent along a contraction is Zariski local on the target.** If `f_* 𝒪_X = 𝒪_Y` and the opens
`U i` cover `Y`, a finite locally free sheaf on `X` is a pullback from `Y` if and only if, for every
`i`, its restriction to `f⁻¹ (U i)` is a pullback from `U i`. -/
theorem mem_essImage_pullback_iff_of_isOpenCover (hf : ∀ U, IsIso (f.app U)) {ι : Type*}
    {U : ι → Y.Opens} (hU : TopologicalSpace.IsOpenCover U) :
    (pullback f).essImage E ↔
      ∀ i, (pullback (f ∣_ U i)).essImage ((pullback (f ⁻¹ᵁ U i).ι).obj E) := by
  have H (i) := (isPullback_morphismRestrict f (U i)).flip
  refine ⟨fun h i ↦ mem_essImage_pullback_of_commSq (H i).toCommSq h, fun h ↦ ?_⟩
  have hloc (i) := isFiniteLocallyFree_and_isIso_of_commSq (H i).toCommSq
    (fun V ↦ by
      rw [morphismRestrict_app]
      exact IsIso.comp_isIso' (hf _) (Functor.map_isIso _ _))
    (isIso_pushforwardBaseChange_app_of_isOpenImmersion (H i) E.obj) (h i)
  exact (mem_essImage_pullback_iff hf).mpr
    ⟨(isFiniteLocallyFree_iff_forall_pullback (Y.openCoverOfIsOpenCover U hU) _).mpr
        fun i ↦ (hloc i).1,
      (isIso_iff_of_isOpenCover (hU.comap f.base.hom) _).mpr fun i ↦ (hloc i).2⟩

/-- **Descent along a contraction means triviality locally on the target.** If `f_* 𝒪_X = 𝒪_Y`, a
finite locally free sheaf on `X` is a pullback from `Y` if and only if every point of `Y` has an
open neighbourhood `U` such that the sheaf is free on `f⁻¹ U`. -/
theorem mem_essImage_pullback_iff_forall_exists_iso_free (hf : ∀ U, IsIso (f.app U)) :
    (pullback f).essImage E ↔ ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ ∃ (I : Type u) (_ : Finite I),
      Nonempty ((pullback (f ⁻¹ᵁ U).ι).obj E ≅ free (f ⁻¹ᵁ U) I) := by
  constructor
  · rintro ⟨F, ⟨e⟩⟩ y
    obtain ⟨U, hyU, I, hI, ⟨e'⟩⟩ :=
      (isFiniteLocallyFree_iff_forall_exists_iso_free F.obj).mp F.property y
    let eU : (pullback U.ι).obj F ≅ free U I := ObjectProperty.isoMk _
      ((pullbackCompιIso U.ι).app F ≪≫ (restrictFunctorIsoPullback U.ι).symm.app F.obj ≪≫ e')
    exact ⟨U, hyU, I, hI, ⟨(pullback _).mapIso e.symm ≪≫
      (pullbackCompIsoOfCommSq ⟨morphismRestrict_ι f U⟩).symm.app F ≪≫
      (pullback (f ∣_ U)).mapIso eU ≪≫ pullbackFreeIso (f ∣_ U) I⟩⟩
  · intro h
    choose U hU I hI e using h
    refine (mem_essImage_pullback_iff_of_isOpenCover hf (U := U) (.mk
      (eq_top_iff.mpr fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hU y⟩))).mpr fun y ↦ ?_
    exact ⟨free (U y) (I y), ⟨pullbackFreeIso (f ∣_ U y) (I y) ≪≫ (e y).some.symm⟩⟩

/-- **A bundle which descends is trivial on the fibres.** If a finite locally free sheaf `E` on `X`
is a pullback along `f : X ⟶ Y`, it becomes free on every scheme `T` over `X` whose map to `Y`
factors through the spectrum of a local ring. This applies to the fibres of `f`, the local ring
then being a field, and to the base change of `f` to the local ring of `Y` at a point. -/
theorem exists_iso_free_of_mem_essImage_pullback (hE : (pullback f).essImage E)
    {R : CommRingCat.{u}} [IsLocalRing R] {T : Scheme.{u}} {g' : T ⟶ X} {t : T ⟶ Spec R}
    {g : Spec R ⟶ Y} (sq : CommSq g' t f g) :
    ∃ n : ℕ, Nonempty ((pullback g').obj E ≅ free T (ULift.{u} (Fin n))) := by
  obtain ⟨F, ⟨e⟩⟩ := mem_essImage_pullback_of_commSq sq hE
  exact ⟨_, ⟨e.symm ≪≫ (pullback t).mapIso (isoFreeOfIsLocalRing F rfl) ≪≫ pullbackFreeIso t _⟩⟩

end FiniteLocallyFreeSheaf

namespace InvertibleSheaf

/-- If `f_* 𝒪_X = 𝒪_Y`, the pullback functor from invertible sheaves on `Y` to invertible sheaves
on `X` is fully faithful. -/
def fullyFaithfulPullback (hf : ∀ U, IsIso (f.app U)) : (pullback f).FullyFaithful :=
  .ofCompFaithful (G := toFiniteLocallyFree X)
    (((Functor.FullyFaithful.ofFullyFaithful (toFiniteLocallyFree Y)).comp
      (FiniteLocallyFreeSheaf.fullyFaithfulPullback f hf)).ofIso
        (NatIso.ofComponents (pullbackToFiniteLocallyFreeIso f)
          (pullbackToFiniteLocallyFreeIso_naturality f)))

variable {f}

/-- For any morphism `f : X ⟶ Y`, an invertible sheaf on `X` is the pullback of an invertible sheaf
on `Y` as soon as it is the pullback of a finite locally free sheaf `F`, namely of the determinant
of `F`. So the criteria for finite locally free sheaves, such as
`FiniteLocallyFreeSheaf.mem_essImage_pullback_iff_forall_exists_iso_free`, apply to line bundles. -/
theorem mem_essImage_pullback_iff_mem_essImage_pullback_toFiniteLocallyFree
    {L : InvertibleSheaf X} :
    (pullback f).essImage L ↔
      (FiniteLocallyFreeSheaf.pullback f).essImage ((toFiniteLocallyFree X).obj L) := by
  constructor
  · rintro ⟨N, ⟨e⟩⟩
    exact ⟨_, ⟨pullbackToFiniteLocallyFreeIso f N ≪≫ (toFiniteLocallyFree X).mapIso e⟩⟩
  · rintro ⟨F, ⟨e⟩⟩
    exact ⟨F.det, ⟨FiniteLocallyFreeSheaf.pullbackDetIso f F ≪≫
      FiniteLocallyFreeSheaf.detCongr e ≪≫ detToFiniteLocallyFreeIso L⟩⟩

end InvertibleSheaf

/-- If `f_* 𝒪_X = 𝒪_Y`, two line bundles on `Y` with isomorphic pullbacks to `X` are isomorphic. -/
theorem LineBundleClass.pullback_injective_of_isIso_app (hf : ∀ U, IsIso (f.app U)) :
    Function.Injective (LineBundleClass.pullback f) := by
  intro a b h
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨N, rfl⟩ := mk_surjective b
  rw [pullback_mk, pullback_mk, mk_eq_mk_iff] at h
  obtain ⟨e⟩ := h
  exact mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible Y).ι.mapIso
    ((InvertibleSheaf.fullyFaithfulPullback f hf).preimageIso (ObjectProperty.isoMk _ e))⟩

end

end TauCeti.AlgebraicGeometry
