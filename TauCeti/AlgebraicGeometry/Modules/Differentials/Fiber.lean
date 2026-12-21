/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.CotangentSequence
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-!
# Base change of relative differentials and their restriction to fibers

For a morphism `f : X ⟶ Y` of schemes over `Spec R`, the sheaf `Ω_{X/Y}` of relative
differentials is the cokernel of the cotangent map `f^* Ω_{Y/R} ⟶ Ω_{X/R}`; over compatible affine
opens its sections are the Kähler differentials `Ω[Γ(X, U)⁄Γ(Y, W)]`
(`cotangentCokernelSectionsEquiv`). This file proves that its formation commutes with arbitrary
base change of schemes over `Spec R`, and identifies its restriction to a fiber of `f` over an
`R`-point of `Y` with the differentials of the fiber.

Let
```
X' --g--> X
|f'       |f
Y' --h--> Y
```
be a commutative square of schemes over `Spec R`. Pulling back along `g` and composing with the
cotangent map of `g` gives a morphism `g^* Ω_{X/Y} ⟶ Ω_{X'/Y'}`
(`cotangentCokernelPullbackHom`), sending the class of `d a` to the class of `d (g^* a)`. When the
square is cartesian it is an isomorphism (`cotangentCokernelPullbackIso`): on the affine opens
`g⁻¹ U ∩ f'⁻¹ W'` it is the base change isomorphism
`Γ(X', V) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄Γ(Y, W)] ≃ Ω[Γ(X', V)⁄Γ(Y', W')]` of Kähler differentials along the
pushout of coordinate rings (`KaehlerDifferential.tensorKaehlerEquiv`). No flatness or finiteness
hypothesis is needed.

A scheme formally unramified over `Spec R` has no relative differentials
(`isZero_relativeDifferentials_of_formallyUnramified`); in particular `Ω_{Spec R/R} = 0`. So for a
cartesian square `F = X ×_Y Spec R` along an `R`-point `y : Spec R ⟶ Y`, with projection
`i : F ⟶ X`, the cotangent map of `F ⟶ Spec R` vanishes, and the base change isomorphism becomes
`i^* Ω_{X/Y} ≅ Ω_{F/R}` (`fiberCotangentCokernelIso`), which on the generators is the cotangent map
of `i`. When `f` is smooth this is an isomorphism of finite locally free sheaves, and taking
determinants gives `i^* det Ω_{X/Y} ≅ det Ω_{F/R}` (`fiberDetCotangentCokernelIso`). Together with
the determinant of the cotangent sequence (`determinantCotangentIso`), this is the relative factor
of the comparison between the canonical line of `X` restricted to a smooth fiber and the canonical
line of the fiber.

## Main declarations

* `TauCeti.AlgebraicGeometry.isZero_relativeDifferentials_of_formallyUnramified`: `Ω_{X/R} = 0`
  when `X` is formally unramified over `Spec R`;
* `TauCeti.AlgebraicGeometry.cotangentCokernelPullbackIso`: base change `g^* Ω_{X/Y} ≅ Ω_{X'/Y'}`
  for a cartesian square over `Spec R`;
* `TauCeti.AlgebraicGeometry.fiberCotangentCokernelIso`: restriction `i^* Ω_{X/Y} ≅ Ω_{F/R}` to
  the fiber over an `R`-point;
* `TauCeti.AlgebraicGeometry.fiberDetCotangentCokernelIso`: its determinant
  `i^* det Ω_{X/Y} ≅ det Ω_{F/R}` for smooth `f`.

## References

* The Stacks Project, *Morphisms of Schemes*, Section 29.32 (Tag 01UM): the sheaf of differentials
  of a morphism and its base change.
* The Stacks Project, Tag 0FJB: determinants of short exact sequences, through which the relative
  factor enters the canonical line comparison of a smooth morphism.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R]

section Vanishing

variable (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- **A formally unramified scheme has no relative differentials.** If the structure morphism
`X ⟶ Spec R` is formally unramified, for instance an open immersion or an isomorphism, then
`Ω_{X/R} = 0`: over every affine open `V` its sections are the Kähler differentials of the formally
unramified `R`-algebra `Γ(X, V)`. -/
theorem isZero_relativeDifferentials_of_formallyUnramified
    [FormallyUnramified (X ↘ Spec (.of R))] : IsZero (X.relativeDifferentials R) := by
  refine (Scheme.Modules.isZero_iff_subsingleton_sections _).mpr fun W ↦ ⟨fun s t ↦ ?_⟩
  refine Scheme.Modules.sections_ext_of_iSup_eq_top (U := fun _ : Unit ↦ ⊤) (by simp)
    fun V hV _ _ _ ↦ ?_
  let : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
  have : Algebra.FormallyUnramified R Γ(X, V) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra,
      Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact (RingHom.FormallyUnramified.of_surjective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).surjective).comp
      (HasRingHomProperty.appLE @FormallyUnramified (X ↘ Spec (.of R)) ‹_›
        ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top)
  have : Subsingleton Γ(X.relativeDifferentials R, V) :=
    (relativeDifferentialsSectionsEquiv R X ⟨V, hV⟩).symm.injective.subsingleton
  exact Subsingleton.elim _ _

/-- The spectrum of `R`, over itself, has no relative differentials: `Ω_{Spec R/R} = 0`. -/
theorem isZero_relativeDifferentials_spec_self :
    IsZero ((Spec (.of R)).relativeDifferentials R) :=
  have : FormallyUnramified (Spec (.of R) ↘ Spec (.of R)) :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr
      (RingHom.FormallyUnramified.of_surjective fun x ↦ ⟨x, rfl⟩)
  isZero_relativeDifferentials_of_formallyUnramified R _

end Vanishing

section BaseChange

variable {R} {X Y X' Y' : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [X'.Over (Spec (.of R))] [Y'.Over (Spec (.of R))]
  {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : X' ⟶ X} {h : Y' ⟶ Y}
  [f.IsOver (Spec (.of R))] [f'.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))]
  [h.IsOver (Spec (.of R))]

variable (R) in
/-- **The base change map of relative differentials.** For a commutative square
`g ≫ f = f' ≫ h` of schemes over `Spec R`, the morphism `g^* Ω_{X/Y} ⟶ Ω_{X'/Y'}` induced by the
cotangent map `g^* Ω_{X/R} ⟶ Ω_{X'/R}` of `g` on cokernels: `g^*` preserves cokernels, and the
cotangent map of `g` carries the image of `g^* f^* Ω_{Y/R}` into that of `f'^* Ω_{Y'/R}`, because
`g ≫ f = f' ≫ h`. It is an isomorphism when the square is cartesian
(`isIso_cotangentCokernelPullbackHom`). -/
def cotangentCokernelPullbackHom (w : g ≫ f = f' ≫ h) :
    (Scheme.Modules.pullback g).obj (cokernel (cotangentMap R f)) ⟶
      cokernel (cotangentMap R f') :=
  (PreservesCokernel.iso (Scheme.Modules.pullback g) (cotangentMap R f)).hom ≫
    cokernel.desc _ (cotangentMap R g ≫ cokernel.π (cotangentMap R f')) (by
      have hgf : (Scheme.Modules.pullback g).map (cotangentMap R f) ≫ cotangentMap R g =
          (Scheme.Modules.pullbackComp g f).hom.app _ ≫ cotangentMap R (g ≫ f) := by
        rw [cotangentMap_comp, Iso.hom_inv_id_app_assoc]
      rw [reassoc_of% hgf, ← cotangentMap_congr R w, cotangentMap_comp]
      simp)

/-- The base change map of relative differentials is induced by the cotangent map of `g`. -/
@[reassoc (attr := simp)]
theorem pullback_map_π_comp_cotangentCokernelPullbackHom (w : g ≫ f = f' ≫ h) :
    (Scheme.Modules.pullback g).map (cokernel.π (cotangentMap R f)) ≫
        cotangentCokernelPullbackHom R w =
      cotangentMap R g ≫ cokernel.π (cotangentMap R f') := by
  rw [cotangentCokernelPullbackHom, PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]

/-- On sections over `V ≤ g⁻¹ U`, the base change map of relative differentials sends the
pulled-back class of `d a`, for `a ∈ Γ(X, U)`, to the class of `d (g.appLE U V hVU a)`. -/
theorem cotangentCokernelPullbackHom_app_pullbackSectionsLE (w : g ≫ f = f' ≫ h)
    (U : X.Opens) (V : X'.Opens) (hVU : V ≤ g ⁻¹ᵁ U) (a : Γ(X, U)) :
    (cotangentCokernelPullbackHom R w).app V
        (g.pullbackSectionsLE (cokernel (cotangentMap R f)) U V hVU
          ((cokernel.π (cotangentMap R f)).app U ((X.universalDerivation R).d (X := op U) a))) =
      (cokernel.π (cotangentMap R f')).app V
        ((X'.universalDerivation R).d (X := op V) (g.appLE U V hVU a)) := by
  have hn := g.pullbackSectionsLE_naturality (X.relativeDifferentials R) U V hVU
    (cokernel.π (cotangentMap R f)) ((X.universalDerivation R).d (X := op U) a)
  rw [← hn, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    pullback_map_π_comp_cotangentCokernelPullbackHom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, cotangentMap_app_pullbackSectionsLE_d]

/-- Over a cartesian square, the base change of `Ω_{X/Y}` is bijective on the sections over an
affine open `g⁻¹ U ∩ f'⁻¹ W'`, for affine opens `W` of `Y`, `W' ⊆ h⁻¹ W` of `Y'` and
`U ⊆ f⁻¹ W` of `X`. -/
private lemma bijective_cotangentCokernelPullbackHom_app (H : IsPullback g f' f h)
    {W : Y.Opens} (hW : IsAffineOpen W) {W' : Y'.Opens} (hW' : IsAffineOpen W')
    (hW'W : W' ≤ h ⁻¹ᵁ W) {U : X.Opens} (hU : IsAffineOpen U) (hUW : U ≤ f ⁻¹ᵁ W)
    (hV : IsAffineOpen (g ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ W')) :
    Function.Bijective ((cotangentCokernelPullbackHom R H.w).app (g ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ W')) := by
  set V := g ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ W' with hV_def
  have hVU : V ≤ g ⁻¹ᵁ U := inf_le_left
  have hVW' : V ≤ f' ⁻¹ᵁ W' := inf_le_right
  -- The coordinate rings of the four affine opens form an algebra pushout.
  let : Algebra Γ(Y, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  let : Algebra Γ(Y, W) Γ(Y', W') := (h.appLE W W' hW'W).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(X', V) := (g.appLE U V hVU).hom.toAlgebra
  let : Algebra Γ(Y', W') Γ(X', V) := (f'.appLE W' V hVW').hom.toAlgebra
  let : Algebra Γ(Y, W) Γ(X', V) := (f.appLE W U hUW ≫ g.appLE U V hVU).hom.toAlgebra
  have : IsScalarTower Γ(Y, W) Γ(X, U) Γ(X', V) := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, W) Γ(Y', W') Γ(X', V) := .of_algebraMap_eq' <| by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
      ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [H.w]
  have hpush : Algebra.IsPushout Γ(Y, W) Γ(Y', W') Γ(X, U) Γ(X', V) := by
    have := (isIso_pushoutSection_iff H hW'W hUW hV_def).mp
      (isIso_pushoutSection_of_isAffineOpen H hW'W hUW hV_def hW hW' hU)
    exact (CommRingCat.isPushout_iff_isPushout.mp this).symm
  -- Pulling back sections exhibits `Γ(g^* Ω_{X/Y}, V)` as a base change of `Γ(Ω_{X/Y}, U)`.
  let := Module.compHom Γ((Scheme.Modules.pullback g).obj (cokernel (cotangentMap R f)), V)
    (g.appLE U V hVU).hom
  let := IsScalarTower.of_compHom Γ(X, U) Γ(X', V)
    Γ((Scheme.Modules.pullback g).obj (cokernel (cotangentMap R f)), V)
  have hb := g.isBaseChange_pullbackSectionsLE_appLE (cokernel (cotangentMap R f)) hU hV hVU
  let eU := cotangentCokernelSectionsEquiv R f ⟨W, hW⟩ ⟨U, hU⟩ hUW
  let eV := cotangentCokernelSectionsEquiv R f' ⟨W', hW'⟩ ⟨V, hV⟩ hVW'
  let K := KaehlerDifferential.tensorKaehlerEquiv Γ(Y, W) Γ(Y', W') Γ(X, U) Γ(X', V)
  let φ := Scheme.Modules.Hom.appₗ (cotangentCokernelPullbackHom R H.w) V
  -- Under these identifications, the comparison is the base change of Kähler differentials.
  have key : φ ∘ₗ hb.equiv.toLinearMap ∘ₗ (eU.baseChange Γ(X, U) Γ(X', V)).toLinearMap =
      eV.toLinearMap ∘ₗ K.toLinearMap := by
    refine TauCeti.kaehlerBaseChange_linearMap_ext fun a ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
      IsBaseChange.equiv_tmul, one_smul, K, KaehlerDifferential.tensorKaehlerEquiv_tmul_D]
    rw [LinearMap.coe_toLinearMapOfCompHom, cotangentCokernelSectionsEquiv_D,
      cotangentCokernelSectionsEquiv_D, Scheme.Modules.Hom.appₗ_apply]
    exact cotangentCokernelPullbackHom_app_pullbackSectionsLE H.w U V hVU a
  have hcomp : Function.Bijective (φ ∘ (hb.equiv.toLinearMap ∘ₗ
      (eU.baseChange Γ(X, U) Γ(X', V)).toLinearMap)) := by
    rw [← LinearMap.coe_comp, key]
    exact (K.trans eV).bijective
  rw [← Scheme.Modules.Hom.coe_appₗ]
  exact (Function.Bijective.of_comp_iff φ
    ((eU.baseChange Γ(X, U) Γ(X', V)).trans hb.equiv).bijective).mp hcomp

variable (R) in
/-- **Relative differentials commute with base change.** For a cartesian square
`X' = X ×_Y Y'` of schemes over `Spec R`, the base change map `g^* Ω_{X/Y} ⟶ Ω_{X'/Y'}` is an
isomorphism. The opens `g⁻¹ U ∩ f'⁻¹ W'` for affine opens `W` of `Y`, `W' ⊆ h⁻¹ W` of `Y'` and
`U ⊆ f⁻¹ W` of `X` form an affine open cover of `X'`, on which the map is bijective. -/
theorem isIso_cotangentCokernelPullbackHom (H : IsPullback g f' f h) :
    IsIso (cotangentCokernelPullbackHom R H.w) := by
  let ι := {p : Y.affineOpens × Y'.affineOpens × X.affineOpens //
    p.snd.fst.val ≤ h ⁻¹ᵁ p.fst.val ∧ p.snd.snd.val ≤ f ⁻¹ᵁ p.fst.val}
  let V (p : ι) : X'.Opens := g ⁻¹ᵁ p.val.snd.snd.val ⊓ f' ⁻¹ᵁ p.val.snd.fst.val
  -- Each `V p` is affine: it is the fiber product of the affine schemes `U` and `W'` over `W`.
  have hA (p : ι) : IsAffineOpen (V p) := by
    have : IsAffine p.val.fst.val := p.val.fst.property
    have : IsAffine p.val.snd.fst.val := p.val.snd.fst.property
    have : IsAffine p.val.snd.snd.val := p.val.snd.snd.property
    exact .of_isIso
      (Scheme.Hom.isPullback_resLE H p.property.left p.property.right rfl).isoPullback.hom
  refine Scheme.Modules.Hom.isIso_of_bijective_app _ (U := V) hA (eq_top_iff.mpr fun x _ ↦ ?_)
    fun p ↦ bijective_cotangentCokernelPullbackHom_app H p.val.fst.property
      p.val.snd.fst.property p.property.left p.val.snd.snd.property p.property.right (hA p)
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (h (f' x)))
  obtain ⟨W', hW', hxW', hW'W⟩ :=
    exists_isAffineOpen_mem_and_subset (show f' x ∈ h ⁻¹ᵁ W from hxW)
  have hgx : g x ∈ f ⁻¹ᵁ W := by
    rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply]
    exact hxW
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset hgx
  exact Opens.mem_iSup.mpr ⟨⟨(⟨W, hW⟩, ⟨W', hW'⟩, ⟨U, hU⟩), hW'W, hUW⟩, ⟨hxU, hxW'⟩⟩

variable (R) in
/-- **Base change of relative differentials**: for a cartesian square `X' = X ×_Y Y'` of schemes
over `Spec R`, the isomorphism `g^* Ω_{X/Y} ≅ Ω_{X'/Y'}` induced by the cotangent map of `g`. -/
def cotangentCokernelPullbackIso (H : IsPullback g f' f h) :
    (Scheme.Modules.pullback g).obj (cokernel (cotangentMap R f)) ≅
      cokernel (cotangentMap R f') :=
  haveI := isIso_cotangentCokernelPullbackHom R H
  asIso (cotangentCokernelPullbackHom R H.w)

/-- The forward map of `cotangentCokernelPullbackIso` is `cotangentCokernelPullbackHom`. -/
@[simp]
lemma cotangentCokernelPullbackIso_hom (H : IsPullback g f' f h) :
    (cotangentCokernelPullbackIso R H).hom = cotangentCokernelPullbackHom R H.w :=
  (rfl)

end BaseChange

section Fiber

variable {R} {X Y F : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [F.Over (Spec (.of R))] {f : X ⟶ Y} [f.IsOver (Spec (.of R))] {i : F ⟶ X}
  {y : Spec (.of R) ⟶ Y} [y.IsOver (Spec (.of R))]

omit [y.IsOver (Spec (.of R))] in
/-- The projection from a fiber over an `R`-point to the total space is a morphism over `Spec R`. -/
private lemma isOver_of_comp_eq (w : i ≫ f = (F ↘ Spec (.of R)) ≫ y)
    (hy : y.IsOver (Spec (.of R))) : i.IsOver (Spec (.of R)) :=
  ⟨by rw [← comp_over f (Spec (.of R)), reassoc_of% w, comp_over y,
    specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id,
    Category.comp_id]⟩

variable (R) in
/-- **Relative differentials restricted to a fiber.** Let `y : Spec R ⟶ Y` be an `R`-point and
`F = X ×_Y Spec R` its fiber under `f`, with projection `i : F ⟶ X`. Then `i^* Ω_{X/Y} ≅ Ω_{F/R}`:
the base change isomorphism identifies `i^* Ω_{X/Y}` with the cokernel of the cotangent map of
`F ⟶ Spec R`, whose source is the pullback of `Ω_{Spec R/R} = 0`. -/
def fiberCotangentCokernelIso (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (Scheme.Modules.pullback i).obj (cokernel (cotangentMap R f)) ≅
      F.relativeDifferentials R :=
  haveI : (F ↘ Spec (.of R)).IsOver (Spec (.of R)) := ⟨by simp [specOverSpec_over]⟩
  haveI := isOver_of_comp_eq H.w ‹_›
  cotangentCokernelPullbackIso R H ≪≫
    cokernelIsoOfEq (((Scheme.Modules.pullback (F ↘ Spec (.of R))).map_isZero
      (isZero_relativeDifferentials_spec_self R)).eq_of_src _ 0) ≪≫
    cokernelZeroIsoTarget

/-- The restriction of relative differentials to a fiber is induced by the cotangent map of the
projection `i : F ⟶ X`. -/
@[reassoc (attr := simp)]
theorem pullback_map_π_comp_fiberCotangentCokernelIso_hom [i.IsOver (Spec (.of R))]
    (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (Scheme.Modules.pullback i).map (cokernel.π (cotangentMap R f)) ≫
        (fiberCotangentCokernelIso R H).hom =
      cotangentMap R i := by
  simp [fiberCotangentCokernelIso]

section Smooth

variable [Smooth f] [Smooth (F ↘ Spec (.of R))]

variable (R) in
/-- For smooth `f`, the restriction `i^* Ω_{X/Y} ≅ Ω_{F/R}` of relative differentials to a fiber
over an `R`-point, as an isomorphism of finite locally free sheaves. -/
def fiberCotangentCokernelFiniteLocallyFreeIso (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (FiniteLocallyFreeSheaf.pullback i).obj (FiniteLocallyFreeSheaf.cotangentCokernel R f) ≅
      FiniteLocallyFreeSheaf.relativeDifferentials R F :=
  ObjectProperty.isoMk _
    (eqToIso (by rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
        FiniteLocallyFreeSheaf.cotangentCokernel_obj]) ≪≫
      fiberCotangentCokernelIso R H ≪≫
      eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R F).symm)

/-- On underlying sheaves, `fiberCotangentCokernelFiniteLocallyFreeIso` is
`fiberCotangentCokernelIso`. The `eqToHom`s identify the underlying sheaves of the bundled sheaves
with `i^* Ω_{X/Y}` and `Ω_{F/R}`. -/
lemma fiberCotangentCokernelFiniteLocallyFreeIso_hom_hom
    (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (fiberCotangentCokernelFiniteLocallyFreeIso R H).hom.hom =
      eqToHom (by rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
          FiniteLocallyFreeSheaf.cotangentCokernel_obj]) ≫
        (fiberCotangentCokernelIso R H).hom ≫
        eqToHom (FiniteLocallyFreeSheaf.relativeDifferentials_obj R F).symm :=
  (rfl)

variable (R) in
/-- **The relative canonical line restricted to a fiber.** For smooth `f` and the fiber
`F = X ×_Y Spec R` over an `R`-point, with projection `i : F ⟶ X`, the determinant of the
restriction of relative differentials: `i^* det Ω_{X/Y} ≅ det Ω_{F/R}`. It is the pullback
comparison of determinants `FiniteLocallyFreeSheaf.pullbackDetIso` followed by the determinant of
`fiberCotangentCokernelFiniteLocallyFreeIso`. -/
def fiberDetCotangentCokernelIso (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    (InvertibleSheaf.pullback i).obj (FiniteLocallyFreeSheaf.cotangentCokernel R f).det ≅
      (FiniteLocallyFreeSheaf.relativeDifferentials R F).det :=
  FiniteLocallyFreeSheaf.pullbackDetIso i _ ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
    (FiniteLocallyFreeSheaf.determinantCore F).mapIso
      (Core.isoMk (x := ⟨(FiniteLocallyFreeSheaf.pullback i).obj
          (FiniteLocallyFreeSheaf.cotangentCokernel R f)⟩)
        (y := ⟨FiniteLocallyFreeSheaf.relativeDifferentials R F⟩)
        (fiberCotangentCokernelFiniteLocallyFreeIso R H)) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _)

/-- `fiberDetCotangentCokernelIso` is the pullback comparison of determinants followed by the
determinant of the restriction of relative differentials to the fiber. -/
lemma fiberDetCotangentCokernelIso_def (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    fiberDetCotangentCokernelIso R H =
      FiniteLocallyFreeSheaf.pullbackDetIso i _ ≪≫
        eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
        (FiniteLocallyFreeSheaf.determinantCore F).mapIso
          (Core.isoMk (x := ⟨(FiniteLocallyFreeSheaf.pullback i).obj
              (FiniteLocallyFreeSheaf.cotangentCokernel R f)⟩)
            (y := ⟨FiniteLocallyFreeSheaf.relativeDifferentials R F⟩)
            (fiberCotangentCokernelFiniteLocallyFreeIso R H)) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _) :=
  (rfl)

/-- In the Picard group of the fiber `F = X ×_Y Spec R` over an `R`-point, the pullback of the
class of `det Ω_{X/Y}` is the class of `det Ω_{F/R}`. -/
theorem LineBundleClass.pullback_mk_det_cotangentCokernel
    (H : IsPullback i (F ↘ Spec (.of R)) f y) :
    LineBundleClass.pullback i
        (LineBundleClass.mk (FiniteLocallyFreeSheaf.cotangentCokernel R f).det) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.relativeDifferentials R F).det := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (fiberDetCotangentCokernelIso R H)⟩

end Smooth

end Fiber

end

end TauCeti.AlgebraicGeometry
